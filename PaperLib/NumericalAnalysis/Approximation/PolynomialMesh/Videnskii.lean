module

public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.Basic
public import PaperLib.NumericalAnalysis.Approximation.PolynomialMesh.ChebyshevCube

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Real Trigonometric Polynomials and Videnskii's Subperiodic Differential Inequality

This module develops the real trigonometric polynomial API `Real.IsTrigPolyDegLE`, the subperiodic
Chebyshev angular map `NumericalAnalysis.sigmaMap` mapping $[-1, 1]$ bijectively onto $[a, b]$
for $0 < b - a \le 2\pi$, and proves Videnskii's subperiodic trigonometric differential inequality
$(2 n \, g(\omega))^2 + (g'(\omega))^2 \le (2 n \, \|f\|_{[a, b]})^2$ on $[0, \pi]$ for
strictly subperiodic intervals $0 < b - a < 2\pi$.

## Main declarations

* `Real.IsTrigPolyDegLE`, `Real.isTrigPolyDegLE_def`, `Real.isTrigPolyDegLE_iff`,
  `Real.IsTrigPolyDegLE.congr`, `Real.IsTrigPolyDegLE.mono`, `Real.isTrigPolyDegLE_const`,
  `Real.isTrigPolyDegLE_cos`, `Real.isTrigPolyDegLE_sin`, `Real.IsTrigPolyDegLE.add`,
  `Real.IsTrigPolyDegLE.smul`, `Real.IsTrigPolyDegLE.sub`, `Real.IsTrigPolyDegLE.neg`,
  `Real.IsTrigPolyDegLE.mul`, `Real.IsTrigPolyDegLE.pow`, `Real.IsTrigPolyDegLE.comp_add`,
  `Real.IsTrigPolyDegLE.comp_sub`, `Real.IsTrigPolyDegLE.comp_two_mul`,
  `Real.isTrigPolyDegLE_finsetSum`, `Real.isTrigPolyDegLE_finsetProd`,
  `Real.differentiable_of_isTrigPolyDegLE`, `Real.continuous_of_isTrigPolyDegLE`:
  real trigonometric polynomials of degree at most $n$ and closure/regularity API.
* `NumericalAnalysis.sigmaMap`, `NumericalAnalysis.sigmaMap_def`,
  `NumericalAnalysis.sigmaMap_zero`, `NumericalAnalysis.sigmaMap_neg`,
  `NumericalAnalysis.sigmaMap_neg_one`, `NumericalAnalysis.sigmaMap_one`,
  `NumericalAnalysis.sigmaMap_mem_Icc`, `NumericalAnalysis.sigmaMap_surjOn`,
  `NumericalAnalysis.sigmaMap_strictMonoOn`, `NumericalAnalysis.sigmaMap_injOn`,
  `NumericalAnalysis.sigmaMap_image_Icc`:
  subperiodic Chebyshev angular map $\sigma_{[a, b]}(u) = 2\arcsin(\sin((b-a)/4)\,u) + (b+a)/2$.
* `NumericalAnalysis.continuous_sigmaMap_comp_cos`,
  `NumericalAnalysis.continuousOn_sigmaMap_comp_cos`,
  `NumericalAnalysis.hasDerivAt_sigmaMap_comp_cos`,
  `NumericalAnalysis.differentiable_sigmaMap_comp_cos`,
  `NumericalAnalysis.differentiableOn_comp_sigmaMap_cos`,
  `NumericalAnalysis.continuousOn_comp_sigmaMap_cos`,
  `NumericalAnalysis.subperiodic_trig_diff_ineq`:
  regularity of $\omega \mapsto f(\sigma_{[a, b]}(\cos \omega))$ and Videnskii's subperiodic
  trigonometric differential inequality on $[0, \pi]$ for $0 < b - a < 2\pi$.

## References

* L. Bialas-Ciez, D. J. Kenne, A. Sommariva, M. Vianello, *Evaluating Lebesgue constants by
  Chebyshev polynomial meshes on cube, simplex and ball*, arXiv:2311.18656 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Polynomial

/-! ### 1. Real Trigonometric Polynomials -/

namespace Real

/-- A real-valued function $f : \mathbb{R} \to \mathbb{R}$ is a real trigonometric polynomial of
degree at most $n$ if $\theta \mapsto (f(\theta) : \mathbb{C})$ satisfies
`Complex.IsTrigPolyDegLE n`. -/
def IsTrigPolyDegLE (n : ℕ) (f : ℝ → ℝ) : Prop :=
  Complex.IsTrigPolyDegLE n (fun θ ↦ (f θ : ℂ))

/-- Definitional equation for `Real.IsTrigPolyDegLE`. -/
theorem isTrigPolyDegLE_def (n : ℕ) (f : ℝ → ℝ) :
    IsTrigPolyDegLE n f = Complex.IsTrigPolyDegLE n (fun θ ↦ (f θ : ℂ)) := rfl

/-- Real harmonic expansion characterization of `Real.IsTrigPolyDegLE`. -/
@[grind =]
theorem isTrigPolyDegLE_iff {n : ℕ} {f : ℝ → ℝ} :
    IsTrigPolyDegLE n f ↔
      ∃ a b : ℕ → ℝ, ∀ θ : ℝ,
        f θ = ∑ k ∈ Finset.range (n + 1), (a k * Real.cos (k * θ) + b k * Real.sin (k * θ)) := by
  rw [isTrigPolyDegLE_def, Complex.isTrigPolyDegLE_iff]
  constructor
  · rintro ⟨a, b, hfab⟩
    refine ⟨fun k ↦ (a k).re, fun k ↦ (b k).re, fun θ ↦ ?_⟩
    have hre := congr_arg Complex.re (hfab θ)
    simp only [Complex.ofReal_re, Complex.re_sum, Complex.add_re, Complex.mul_re] at hre
    rw [hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcos_re : (Complex.cos ((k : ℂ) * (θ : ℂ))).re = Real.cos ((k : ℝ) * θ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]
    have hcos_im : (Complex.cos ((k : ℂ) * (θ : ℂ))).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_im]
    have hsin_re : (Complex.sin ((k : ℂ) * (θ : ℂ))).re = Real.sin ((k : ℝ) * θ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_re]
    have hsin_im : (Complex.sin ((k : ℂ) * (θ : ℂ))).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_im]
    rw [hcos_re, hcos_im, hsin_re, hsin_im]
    ring
  · rintro ⟨a, b, hfab⟩
    refine ⟨fun k ↦ (a k : ℂ), fun k ↦ (b k : ℂ), fun θ ↦ ?_⟩
    rw [hfab θ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_cos, Complex.ofReal_sin]

/-- Pointwise congruence for `Real.IsTrigPolyDegLE`. -/
theorem IsTrigPolyDegLE.congr {n : ℕ} {f g : ℝ → ℝ} (hf : IsTrigPolyDegLE n f)
    (hfg : ∀ θ, f θ = g θ) : IsTrigPolyDegLE n g :=
  Complex.IsTrigPolyDegLE.congr hf fun θ ↦ congr_arg Complex.ofReal (hfg θ)

/-- Monotonicity of `Real.IsTrigPolyDegLE` in the degree bound $n$. -/
theorem IsTrigPolyDegLE.mono {m n : ℕ} (hmn : m ≤ n) {f : ℝ → ℝ} (hf : IsTrigPolyDegLE m f) :
    IsTrigPolyDegLE n f :=
  Complex.IsTrigPolyDegLE.mono hmn hf

/-- Every real constant function is a real trigonometric polynomial of degree at most $n$. -/
@[simp]
theorem isTrigPolyDegLE_const (c : ℝ) (n : ℕ) : IsTrigPolyDegLE n (fun _ ↦ c) :=
  Complex.isTrigPolyDegLE_const (c : ℂ) n

/-- For $k \le n$, $\theta \mapsto \cos(k \theta)$ is a real trigonometric polynomial of degree at
most $n$. -/
theorem isTrigPolyDegLE_cos {k n : ℕ} (hk : k ≤ n) :
    IsTrigPolyDegLE n (fun θ ↦ Real.cos (k * θ)) :=
  (Complex.isTrigPolyDegLE_cos_sin hk 1 0).congr fun θ ↦ by simp [Complex.ofReal_cos]

/-- For $k \le n$, $\theta \mapsto \sin(k \theta)$ is a real trigonometric polynomial of degree at
most $n$. -/
theorem isTrigPolyDegLE_sin {k n : ℕ} (hk : k ≤ n) :
    IsTrigPolyDegLE n (fun θ ↦ Real.sin (k * θ)) :=
  (Complex.isTrigPolyDegLE_cos_sin hk 0 1).congr fun θ ↦ by simp [Complex.ofReal_sin]

/-- Closure of `Real.IsTrigPolyDegLE` under addition. -/
theorem IsTrigPolyDegLE.add {n : ℕ} {f g : ℝ → ℝ} (hf : IsTrigPolyDegLE n f)
    (hg : IsTrigPolyDegLE n g) : IsTrigPolyDegLE n (f + g) :=
  (Complex.IsTrigPolyDegLE.add hf hg).congr fun θ ↦ by simp

/-- Closure of `Real.IsTrigPolyDegLE` under real scalar multiplication. -/
theorem IsTrigPolyDegLE.smul {n : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : IsTrigPolyDegLE n f) :
    IsTrigPolyDegLE n (c • f) :=
  (Complex.IsTrigPolyDegLE.smul (c : ℂ) hf).congr fun θ ↦ by simp

/-- Closure of `Real.IsTrigPolyDegLE` under negation. -/
theorem IsTrigPolyDegLE.neg {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLE n f) :
    IsTrigPolyDegLE n (-f) :=
  (hf.smul (-1)).congr fun θ ↦ by simp

/-- Closure of `Real.IsTrigPolyDegLE` under subtraction. -/
theorem IsTrigPolyDegLE.sub {n : ℕ} {f g : ℝ → ℝ} (hf : IsTrigPolyDegLE n f)
    (hg : IsTrigPolyDegLE n g) : IsTrigPolyDegLE n (f - g) :=
  (hf.add hg.neg).congr fun θ ↦ (sub_eq_add_neg (f θ) (g θ)).symm

/-- Closure of `Real.IsTrigPolyDegLE` under pointwise multiplication. -/
theorem IsTrigPolyDegLE.mul {m n : ℕ} {f g : ℝ → ℝ} (hf : IsTrigPolyDegLE m f)
    (hg : IsTrigPolyDegLE n g) : IsTrigPolyDegLE (m + n) (f * g) :=
  (Complex.IsTrigPolyDegLE.mul hf hg).congr fun θ ↦ by simp

/-- Closure of `Real.IsTrigPolyDegLE` under natural powers. -/
theorem IsTrigPolyDegLE.pow {d : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLE d f) (n : ℕ) :
    IsTrigPolyDegLE (n * d) (f ^ n) :=
  (Complex.IsTrigPolyDegLE.pow hf n).congr fun θ ↦ by simp

/-- Closure of `Real.IsTrigPolyDegLE` under left translation $\theta \mapsto f(\theta_0 + \theta)$.
-/
theorem IsTrigPolyDegLE.comp_add {n : ℕ} (θ₀ : ℝ) {f : ℝ → ℝ} (hf : IsTrigPolyDegLE n f) :
    IsTrigPolyDegLE n (fun θ ↦ f (θ₀ + θ)) :=
  Complex.IsTrigPolyDegLE.comp_add θ₀ hf

/-- Closure of `Real.IsTrigPolyDegLE` under reflection-translation
$\theta \mapsto f(\theta_0 - \theta)$. -/
theorem IsTrigPolyDegLE.comp_sub {n : ℕ} (θ₀ : ℝ) {f : ℝ → ℝ} (hf : IsTrigPolyDegLE n f) :
    IsTrigPolyDegLE n (fun θ ↦ f (θ₀ - θ)) := by
  rcases isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  refine isTrigPolyDegLE_iff.mpr
    ⟨fun k ↦ a k * Real.cos (k * θ₀) + b k * Real.sin (k * θ₀),
     fun k ↦ a k * Real.sin (k * θ₀) - b k * Real.cos (k * θ₀), fun θ ↦ ?_⟩
  rw [hfab (θ₀ - θ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_sub, Real.cos_sub, Real.sin_sub]
  ring

/-- Closure of `Real.IsTrigPolyDegLE` under finite sums. -/
theorem isTrigPolyDegLE_finsetSum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ s, IsTrigPolyDegLE n (F i)) :
    IsTrigPolyDegLE n (fun θ ↦ ∑ i ∈ s, F i θ) :=
  (Complex.isTrigPolyDegLE_finsetSum s hF).congr fun θ ↦ by simp

/-- Closure of `Real.IsTrigPolyDegLE` under argument doubling $\theta \mapsto f(2\theta)$. -/
theorem IsTrigPolyDegLE.comp_two_mul {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLE n f) :
    IsTrigPolyDegLE (2 * n) (fun θ ↦ f (2 * θ)) := by
  rcases isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  have hsum : (fun θ ↦ f (2 * θ)) = fun θ ↦
      ∑ k ∈ Finset.range (n + 1),
        (a k * Real.cos (((2 * k : ℕ) : ℝ) * θ) +
          b k * Real.sin (((2 * k : ℕ) : ℝ) * θ)) := by
    ext θ; rw [hfab (2 * θ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring_nf
  rw [hsum]
  refine isTrigPolyDegLE_finsetSum (Finset.range (n + 1)) fun k hk ↦ ?_
  have hk2 : 2 * k ≤ 2 * n := by have := Finset.mem_range.mp hk; omega
  exact ((isTrigPolyDegLE_cos hk2).smul (a k)).add ((isTrigPolyDegLE_sin hk2).smul (b k))

/-- Closure of `Real.IsTrigPolyDegLE` under finite products. -/
theorem isTrigPolyDegLE_finsetProd {ι : Type*} (s : Finset ι) (deg : ι → ℕ)
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, IsTrigPolyDegLE (deg i) (F i)) :
    IsTrigPolyDegLE (∑ i ∈ s, deg i) (fun θ ↦ ∏ i ∈ s, F i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Every real trigonometric polynomial is everywhere differentiable on $\mathbb{R}$. -/
theorem differentiable_of_isTrigPolyDegLE {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLE n f) :
    Differentiable ℝ f := by
  rcases isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  rw [funext hfab]; fun_prop

/-- Every real trigonometric polynomial is continuous on $\mathbb{R}$. -/
theorem continuous_of_isTrigPolyDegLE {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPolyDegLE n f) :
    Continuous f :=
  (differentiable_of_isTrigPolyDegLE hf).continuous

end Real

/-! ### 2. Subperiodic Chebyshev Transformation `sigmaMap` -/

namespace NumericalAnalysis

section SigmaMap

/-- Subperiodic Chebyshev angular transformation mapping $u \in [-1, 1]$ onto $[a, b]$ via
$\sigma_{[a, b]}(u) = 2 \arcsin\bigl(\sin((b - a) / 4)\,u\bigr) + (b + a) / 2$. -/
noncomputable def sigmaMap (a b u : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sin ((b - a) / 4) * u) + (b + a) / 2

/-- Definitional equation for `NumericalAnalysis.sigmaMap`. -/
theorem sigmaMap_def (a b u : ℝ) :
    sigmaMap a b u = 2 * Real.arcsin (Real.sin ((b - a) / 4) * u) + (b + a) / 2 := rfl

/-- At $u = 0$, `sigmaMap a b 0` equals the midpoint $(b + a) / 2$. -/
@[simp, grind =]
theorem sigmaMap_zero (a b : ℝ) : sigmaMap a b 0 = (b + a) / 2 := by
  simp [sigmaMap_def]

/-- Odd reflection symmetry of `sigmaMap` around $u = 0$. -/
theorem sigmaMap_neg (a b u : ℝ) :
    sigmaMap a b (-u) = a + b - sigmaMap a b u := by
  simp only [sigmaMap_def, mul_neg, Real.arcsin_neg]
  ring

/-- Left-endpoint evaluation `sigmaMap a b (-1) = a` for $a \le b$ with $b - a \le 2\pi$. -/
theorem sigmaMap_neg_one {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi) :
    sigmaMap a b (-1) = a := by
  have hδ0 : -(Real.pi / 2) ≤ (b - a) / 4 := by linarith [Real.pi_pos]
  have hδ1 : (b - a) / 4 ≤ Real.pi / 2 := by linarith
  rw [sigmaMap_def, mul_neg_one, Real.arcsin_neg, Real.arcsin_sin hδ0 hδ1]
  ring

/-- Right-endpoint evaluation `sigmaMap a b 1 = b` for $a \le b$ with $b - a \le 2\pi$. -/
theorem sigmaMap_one {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi) :
    sigmaMap a b 1 = b := by
  have hδ0 : -(Real.pi / 2) ≤ (b - a) / 4 := by linarith [Real.pi_pos]
  have hδ1 : (b - a) / 4 ≤ Real.pi / 2 := by linarith
  rw [sigmaMap_def, mul_one, Real.arcsin_sin hδ0 hδ1]
  ring

/-- For $a \le b$ with $b - a \le 2\pi$ and $u \in [-1, 1]$, `sigmaMap a b u` lies in $[a, b]$. -/
theorem sigmaMap_mem_Icc {a b u : ℝ} (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    sigmaMap a b u ∈ Set.Icc a b := by
  have hδ_nonneg : 0 ≤ (b - a) / 4 := by linarith
  have hδ_le_pi2 : (b - a) / 4 ≤ Real.pi / 2 := by linarith
  have hsin_nonneg : 0 ≤ Real.sin ((b - a) / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ_nonneg (by linarith [Real.pi_pos])
  have hlo : -Real.sin ((b - a) / 4) ≤ Real.sin ((b - a) / 4) * u := by nlinarith [hu.1]
  have hhi : Real.sin ((b - a) / 4) * u ≤ Real.sin ((b - a) / 4) := by nlinarith [hu.2]
  have harc_lo : -((b - a) / 4) ≤ Real.arcsin (Real.sin ((b - a) / 4) * u) := by
    have h1 := Real.arcsin_le_arcsin hlo
    rw [Real.arcsin_neg, Real.arcsin_sin (by linarith [Real.pi_pos]) hδ_le_pi2] at h1
    exact h1
  have harc_hi : Real.arcsin (Real.sin ((b - a) / 4) * u) ≤ (b - a) / 4 := by
    have h1 := Real.arcsin_le_arcsin hhi
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) hδ_le_pi2] at h1
    exact h1
  rw [sigmaMap_def]
  exact ⟨by linarith, by linarith⟩

/-- For $a \le b$ with $b - a \le 2\pi$, `sigmaMap a b` maps $[-1, 1]$ surjectively onto $[a, b]$.
-/
theorem sigmaMap_surjOn {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi) :
    Set.SurjOn (sigmaMap a b) (Set.Icc (-1 : ℝ) 1) (Set.Icc a b) := by
  intro θ hθ
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hθa : θ = a := le_antisymm hθ.2 hθ.1
    refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [hθa]
  · set δ : ℝ := (b - a) / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_le : δ ≤ Real.pi / 2 := by dsimp [δ]; linarith
    have hsin_pos : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
    set ψ : ℝ := (θ - (b + a) / 2) / 2
    have hψ_lo : -δ ≤ ψ := by dsimp [δ, ψ]; linarith [hθ.1]
    have hψ_hi : ψ ≤ δ := by dsimp [δ, ψ]; linarith [hθ.2]
    have hψ_mem : ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith, by linarith⟩
    have hsin_le : Real.sin ψ ≤ Real.sin δ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two hψ_mem.1 hδ_le hψ_hi
    have hneg_sin_le : -Real.sin δ ≤ Real.sin ψ := by
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hψ_mem.2 hψ_lo
    set u : ℝ := Real.sin ψ / Real.sin δ
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, le_div_iff₀ hsin_pos, div_le_iff₀ hsin_pos]
      exact ⟨by linarith, by linarith⟩
    refine ⟨u, hu_mem, ?_⟩
    rw [sigmaMap_def]
    have hmul : Real.sin δ * u = Real.sin ψ := mul_div_cancel₀ _ hsin_pos.ne'
    change 2 * Real.arcsin (Real.sin δ * u) + (b + a) / 2 = θ
    rw [hmul, Real.arcsin_sin hψ_mem.1 hψ_mem.2]
    dsimp [ψ]
    ring

/-- For $a < b$ with $b - a \le 2\pi$, `sigmaMap a b` is strictly increasing on $[-1, 1]$. -/
theorem sigmaMap_strictMonoOn {a b : ℝ} (hab : a < b) (hba : b - a ≤ 2 * Real.pi) :
    StrictMonoOn (sigmaMap a b) (Set.Icc (-1 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ hu
  have hδ_pos : 0 < (b - a) / 4 := by linarith
  have hsin_pos : 0 < Real.sin ((b - a) / 4) :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hsin_le : Real.sin ((b - a) / 4) ≤ 1 := Real.sin_le_one _
  have h1 : Real.sin ((b - a) / 4) * u₁ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [hu₁.1], by nlinarith [hu₁.2]⟩
  have h2 : Real.sin ((b - a) / 4) * u₂ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith [hu₂.1], by nlinarith [hu₂.2]⟩
  have harc : Real.arcsin (Real.sin ((b - a) / 4) * u₁) <
      Real.arcsin (Real.sin ((b - a) / 4) * u₂) :=
    Real.strictMonoOn_arcsin h1 h2 (mul_lt_mul_of_pos_left hu hsin_pos)
  rw [sigmaMap_def, sigmaMap_def]
  linarith

/-- For $a < b$ with $b - a \le 2\pi$, `sigmaMap a b` is injective on $[-1, 1]$. -/
theorem sigmaMap_injOn {a b : ℝ} (hab : a < b) (hba : b - a ≤ 2 * Real.pi) :
    Set.InjOn (sigmaMap a b) (Set.Icc (-1 : ℝ) 1) :=
  (sigmaMap_strictMonoOn hab hba).injOn

/-- For $a \le b$ with $b - a \le 2\pi$, the image of $[-1, 1]$ under `sigmaMap a b` equals
$[a, b]$. -/
theorem sigmaMap_image_Icc {a b : ℝ} (hab : a ≤ b) (hba : b - a ≤ 2 * Real.pi) :
    sigmaMap a b '' Set.Icc (-1 : ℝ) 1 = Set.Icc a b :=
  Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun _ hu ↦ sigmaMap_mem_Icc hab hba hu)
    (sigmaMap_surjOn hab hba)

end SigmaMap

/-! ### 3. Videnskii's Subperiodic Trigonometric Differential Inequality -/

section VidenskiiInequality

/-- Global continuity of $\omega \mapsto \sigma_{[a, b]}(\cos \omega)$. -/
theorem continuous_sigmaMap_comp_cos (a b : ℝ) :
    Continuous (fun ω : ℝ ↦ sigmaMap a b (Real.cos ω)) :=
  (continuous_const.mul
    (Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos))).add continuous_const

/-- Continuity of $\omega \mapsto \sigma_{[a, b]}(\cos \omega)$ on $[0, \pi]$. -/
theorem continuousOn_sigmaMap_comp_cos (a b : ℝ) :
    ContinuousOn (fun ω : ℝ ↦ sigmaMap a b (Real.cos ω)) (Set.Icc 0 Real.pi) :=
  (continuous_sigmaMap_comp_cos a b).continuousOn

/-- Interior derivative of $\omega \mapsto \sigma_{[a, b]}(\cos \omega)$ on $(0, \pi)$ for
$a < b$ with $b - a \le 2\pi$. -/
theorem hasDerivAt_sigmaMap_comp_cos {a b : ℝ} (hab : a < b) (hba : b - a ≤ 2 * Real.pi)
    {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun t : ℝ ↦ sigmaMap a b (Real.cos t))
      (-2 * Real.sin ((b - a) / 4) * Real.sin ω /
        Real.sqrt (1 - (Real.sin ((b - a) / 4) * Real.cos ω) ^ 2)) ω := by
  have hδ_pos : 0 < (b - a) / 4 := by linarith
  have hδ_lt_pi : (b - a) / 4 < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin ((b - a) / 4) := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
  have hsin_le : Real.sin ((b - a) / 4) ≤ 1 := Real.sin_le_one _
  have hcos_lt : Real.cos ω < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hω.1.le, hω.2.le⟩ hω.1
  have hneg_lt_cos : -1 < Real.cos ω := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hω.1.le, hω.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hω.2
  have harg_ne_neg1 : Real.sin ((b - a) / 4) * Real.cos ω ≠ -1 := by nlinarith
  have harg_ne_1 : Real.sin ((b - a) / 4) * Real.cos ω ≠ 1 := by nlinarith
  have harc := (Real.hasDerivAt_arcsin harg_ne_neg1 harg_ne_1).comp ω
    ((Real.hasDerivAt_cos ω).const_mul (Real.sin ((b - a) / 4)))
  exact ((harc.const_mul 2).add_const ((b + a) / 2)).congr_deriv (by ring)

/-- Global differentiability of $\omega \mapsto \sigma_{[a, b]}(\cos \omega)$ when $a < b$ and
$b - a < 2\pi$ (since $|\sin((b - a)/4)\cos\omega| \le \sin((b - a)/4) < 1$ everywhere). -/
theorem differentiable_sigmaMap_comp_cos {a b : ℝ} (hab : a < b) (hba : b - a < 2 * Real.pi) :
    Differentiable ℝ (fun ω : ℝ ↦ sigmaMap a b (Real.cos ω)) := fun ω ↦ by
  have hδ_lt : (b - a) / 4 < Real.pi / 2 := by linarith
  have hsin_lt_one : Real.sin ((b - a) / 4) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hδ_lt
  have hsin_nn : 0 ≤ Real.sin ((b - a) / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have harc := (Real.hasDerivAt_arcsin (by nlinarith [Real.neg_one_le_cos ω])
    (by nlinarith [Real.cos_le_one ω])).comp ω
    ((Real.hasDerivAt_cos ω).const_mul (Real.sin ((b - a) / 4)))
  exact ((harc.const_mul 2).add_const ((b + a) / 2)).differentiableAt

/-- Interior differentiability of $\omega \mapsto f(\sigma_{[a, b]}(\cos \omega))$ on $(0, \pi)$
for a real trigonometric polynomial $f$. -/
theorem differentiableOn_comp_sigmaMap_cos {n : ℕ} {a b : ℝ} (hab : a < b)
    (hba : b - a ≤ 2 * Real.pi) {f : ℝ → ℝ} (hf : Real.IsTrigPolyDegLE n f) :
    DifferentiableOn ℝ (fun t : ℝ ↦ f (sigmaMap a b (Real.cos t))) (Set.Ioo 0 Real.pi) :=
  fun _ hω ↦
    ((Real.differentiable_of_isTrigPolyDegLE hf _).hasDerivAt.comp _
      (hasDerivAt_sigmaMap_comp_cos hab hba hω)).differentiableAt.differentiableWithinAt

/-- Continuity of $\omega \mapsto f(\sigma_{[a, b]}(\cos \omega))$ on $[0, \pi]$ for a real
trigonometric polynomial $f$. -/
theorem continuousOn_comp_sigmaMap_cos {n : ℕ} (a b : ℝ) {f : ℝ → ℝ}
    (hf : Real.IsTrigPolyDegLE n f) :
    ContinuousOn (fun t : ℝ ↦ f (sigmaMap a b (Real.cos t))) (Set.Icc 0 Real.pi) :=
  ((Real.continuous_of_isTrigPolyDegLE hf).comp
    (continuous_sigmaMap_comp_cos a b)).continuousOn

private lemma deriv_comp_cos_zero {F : ℝ → ℝ}
    (hd : DifferentiableAt ℝ (fun t : ℝ ↦ F (Real.cos t)) 0) :
    deriv (fun t : ℝ ↦ F (Real.cos t)) 0 = 0 := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ F (Real.cos t))
      (deriv (fun t : ℝ ↦ F (Real.cos t)) 0) (-0) := by
    convert hd.hasDerivAt using 2; ring
  have hneg : HasDerivAt (fun t : ℝ ↦ F (Real.cos (-t)))
      (-deriv (fun t : ℝ ↦ F (Real.cos t)) 0) 0 := by
    simpa [Function.comp_def] using hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : (fun t : ℝ ↦ F (Real.cos (-t))) = fun t : ℝ ↦ F (Real.cos t) := by
    ext t; rw [Real.cos_neg]
  rw [heq] at hneg
  linarith [hd.hasDerivAt.unique hneg]

private lemma deriv_comp_cos_pi {F : ℝ → ℝ}
    (hd : DifferentiableAt ℝ (fun t : ℝ ↦ F (Real.cos t)) Real.pi) :
    deriv (fun t : ℝ ↦ F (Real.cos t)) Real.pi = 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi - t) (-1) Real.pi := by
    simpa using (hasDerivAt_id Real.pi).const_sub (2 * Real.pi)
  have hd_at : HasDerivAt (fun t : ℝ ↦ F (Real.cos t))
      (deriv (fun t : ℝ ↦ F (Real.cos t)) Real.pi) (2 * Real.pi - Real.pi) := by
    convert hd.hasDerivAt using 2; ring
  have hsub : HasDerivAt (fun t : ℝ ↦ F (Real.cos (2 * Real.pi - t)))
      (-deriv (fun t : ℝ ↦ F (Real.cos t)) Real.pi) Real.pi := by
    simpa [Function.comp_def, mul_neg, mul_one] using hd_at.comp Real.pi hlin
  have heq : (fun t : ℝ ↦ F (Real.cos (2 * Real.pi - t))) =
      fun t : ℝ ↦ F (Real.cos t) := by
    ext t; rw [Real.cos_two_pi_sub]
  rw [heq] at hsub
  linarith [hd.hasDerivAt.unique hsub]

lemma periodic_int_two_pi_of_isTrigPolyDegLE {n : ℕ} {f : ℝ → ℝ}
    (hf : Real.IsTrigPolyDegLE n f) (k : ℤ) (θ : ℝ) :
    f (θ + (k : ℝ) * (2 * Real.pi)) = f θ := by
  rcases Real.isTrigPolyDegLE_iff.mp hf with ⟨a, b, hfab⟩
  rw [hfab (θ + (k : ℝ) * (2 * Real.pi)), hfab θ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : (j : ℝ) * (θ + (k : ℝ) * (2 * Real.pi)) =
      (j : ℝ) * θ + ((2 * ((j : ℤ) * k) : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  have heven : (-1 : ℝ) ^ (2 * ((j : ℤ) * k)) = 1 := by
    rw [zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
  rw [harg, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, heven]
  ring

lemma abs_le_supNormOn_Icc_of_two_pi {n : ℕ} {a b : ℝ} (hba : b - a = 2 * Real.pi)
    {f : ℝ → ℝ} (hf : Real.IsTrigPolyDegLE n f) (θ : ℝ) :
    |f θ| ≤ FiniteElement.supNormOn (Set.Icc a b) f := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(θ - a) / (2 * Real.pi)⌋
  set θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hk_le : (k : ℝ) ≤ (θ - a) / (2 * Real.pi) := Int.floor_le _
  have hk_lt : (θ - a) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hθ₀_mem : θ₀ ∈ Set.Icc a b := by
    rw [le_div_iff₀ h2pi_pos] at hk_le
    rw [div_lt_iff₀ h2pi_pos] at hk_lt
    exact ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  have hfeq : f θ = f θ₀ := by
    have h1 := periodic_int_two_pi_of_isTrigPolyDegLE hf k θ₀
    rw [show θ₀ + (k : ℝ) * (2 * Real.pi) = θ by dsimp [θ₀]; ring] at h1
    exact h1
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) :=
    (isCompact_Icc.image (Real.continuous_of_isTrigPolyDegLE hf).abs).bddAbove
  rw [hfeq]
  exact FiniteElement.abs_apply_le_supNormOn hbdd hθ₀_mem

private lemma one_add_rho_sin_add_I_cos (ρ τ : ℝ) :
    ((1 + ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
      1 + Complex.I * (ρ : ℂ) * Complex.exp (-Complex.I * (τ : ℂ)) := by
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_sin, Complex.ofReal_cos, Complex.sin, Complex.cos,
    show -(τ : ℂ) * Complex.I = -Complex.I * (τ : ℂ) by ring,
    show (τ : ℂ) * Complex.I = Complex.I * (τ : ℂ) by ring]
  ring_nf

private lemma ofReal_add_I_mul_eq_norm_mul_exp_arctan {x y : ℝ} (hx : 0 < x) :
    ((x : ℂ) + Complex.I * (y : ℂ)) =
      ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.arctan (y / x) : ℂ)) := by
  set s : ℝ := Real.sqrt (1 + (y / x) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_eq : Real.sqrt (x ^ 2 + y ^ 2) = x * s := by
    have hxy : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by field_simp [hx.ne']
    rw [hxy, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  rw [mul_comm Complex.I (Real.arctan (y / x) : ℂ), Complex.exp_ofReal_mul_I,
    Real.cos_arctan, Real.sin_arctan, hsqrt_eq]
  have hs_ne : Real.sqrt (1 + (y / x) ^ 2) ≠ 0 := hs_pos.ne'
  apply Complex.ext
  · simp [s]
    field_simp [hs_ne]
  · simp [s]
    field_simp [hx.ne', hs_ne]

private lemma ofReal_sub_I_mul_eq_norm_mul_exp_neg_arctan {x y : ℝ} (hx : 0 < x) :
    ((x : ℂ) - Complex.I * (y : ℂ)) =
      ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (Real.arctan (y / x) : ℂ)) := by
  simpa [neg_div, Real.arctan_neg, neg_mul, sub_eq_add_neg] using
    ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := -y) hx

private lemma exp_I_ofReal_add₃ (a b c : ℝ) :
    Complex.exp (Complex.I * ((a + b + c : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (Complex.I * (b : ℂ)) *
        Complex.exp (Complex.I * (c : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

private noncomputable def subOmega (ρ τ : ℝ) : ℝ :=
  τ + Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) -
    Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ))

private noncomputable def subRp (ρ τ : ℝ) : ℝ :=
  Real.sqrt ((1 + ρ * Real.sin τ) ^ 2 + (ρ * Real.cos τ) ^ 2)

private noncomputable def subRm (ρ τ : ℝ) : ℝ :=
  Real.sqrt ((1 - ρ * Real.sin τ) ^ 2 + (ρ * Real.cos τ) ^ 2)

private noncomputable def subAplus (ρ : ℝ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (Complex.I * (ρ : ℂ))) *
    (1 + Polynomial.C (Complex.I * (ρ : ℂ)) * Polynomial.X)

private noncomputable def subAminus (ρ : ℝ) : ℂ[X] :=
  (Polynomial.X - Polynomial.C (Complex.I * (ρ : ℂ))) *
    (1 - Polynomial.C (Complex.I * (ρ : ℂ)) * Polynomial.X)

private noncomputable def subTrigPoly (n : ℕ) (a b : ℕ → ℝ) (θ₀ ρ : ℝ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    (Polynomial.C (((a k - Complex.I * b k) / 2) * Complex.exp (Complex.I * k * θ₀)) *
      subAplus ρ ^ (n + k) * subAminus ρ ^ (n - k) +
     Polynomial.C (((a k + Complex.I * b k) / 2) * Complex.exp (-Complex.I * k * θ₀)) *
      subAplus ρ ^ (n - k) * subAminus ρ ^ (n + k))

private noncomputable def subCompPoly (n : ℕ) (a b : ℕ → ℝ) (θ₀ ρ R β₀ : ℝ) : ℂ[X] :=
  Polynomial.C ((R : ℂ) * Complex.exp (Complex.I * β₀) / (4 * (n : ℂ))) *
    (Polynomial.X ^ 2 + Polynomial.C ((ρ : ℂ) ^ 2)) ^ (2 * n) +
  Polynomial.C ((R : ℂ) * Complex.exp (-Complex.I * β₀) / (4 * (n : ℂ))) *
    (1 + Polynomial.C ((ρ : ℂ) ^ 2) * Polynomial.X ^ 2) ^ (2 * n) -
  subTrigPoly n a b θ₀ ρ

private lemma hasDerivAt_arctan_rho_cos_div (ρ τ : ℝ) (hpos : 0 < 1 + ρ * Real.sin τ) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan (ρ * Real.cos t / (1 + ρ * Real.sin t)))
      ((-(ρ ^ 2) - ρ * Real.sin τ) / (1 + ρ ^ 2 + 2 * ρ * Real.sin τ)) τ := by
  have hden : 1 + ρ * Real.sin τ ≠ 0 := hpos.ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ ρ * Real.cos t) (-ρ * Real.sin τ) τ := by
    simpa [mul_neg] using (Real.hasDerivAt_cos τ).const_mul ρ
  have hden_d : HasDerivAt (fun t : ℝ ↦ 1 + ρ * Real.sin t) (ρ * Real.cos τ) τ :=
    ((Real.hasDerivAt_sin τ).const_mul ρ).const_add 1
  have hq : HasDerivAt (fun t : ℝ ↦ ρ * Real.cos t / (1 + ρ * Real.sin t))
      ((-(ρ ^ 2) - ρ * Real.sin τ) / (1 + ρ * Real.sin τ) ^ 2) τ := by
    refine (hnum.div hden_d hden).congr_deriv ?_
    have hcos2 : Real.cos τ ^ 2 = 1 - Real.sin τ ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ]
    field_simp [hden]; rw [hcos2]; ring
  have hpos2 : 0 < 1 + ρ ^ 2 + 2 * ρ * Real.sin τ := by
    have hcos2 : Real.cos τ ^ 2 = 1 - Real.sin τ ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ]
    nlinarith [sq_nonneg (1 + ρ * Real.sin τ), sq_nonneg (ρ * Real.cos τ)]
  refine ((Real.hasDerivAt_arctan _).comp τ hq).congr_deriv ?_
  have hsum_sq : (1 + ρ * Real.sin τ) ^ 2 + (ρ * Real.cos τ) ^ 2 =
      1 + ρ ^ 2 + 2 * ρ * Real.sin τ := by linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq τ
  rw [show 1 + (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) ^ 2 =
    (1 + ρ ^ 2 + 2 * ρ * Real.sin τ) / (1 + ρ * Real.sin τ) ^ 2 by
    rw [← hsum_sq]; field_simp [hden]]
  field_simp [hden, hpos2.ne']

private lemma hasDerivAt_subOmega (ρ τ : ℝ) (hp : 0 < 1 + ρ * Real.sin τ)
    (hm : 0 < 1 - ρ * Real.sin τ) :
    HasDerivAt (subOmega ρ)
      ((1 - ρ ^ 4) / ((1 + ρ ^ 2) ^ 2 - 4 * ρ ^ 2 * Real.sin τ ^ 2)) τ := by
  have hd1 := hasDerivAt_arctan_rho_cos_div ρ τ hp
  have hd2_raw := hasDerivAt_arctan_rho_cos_div (-ρ) τ (by simpa [neg_mul, sub_eq_add_neg] using hm)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (ρ * Real.cos t / (1 - ρ * Real.sin t)))
      ((ρ ^ 2 - ρ * Real.sin τ) / (1 + ρ ^ 2 - 2 * ρ * Real.sin τ)) τ := by
    have hfun : (fun t : ℝ ↦ Real.arctan (ρ * Real.cos t / (1 - ρ * Real.sin t))) =
        fun t : ℝ ↦ -Real.arctan ((-ρ) * Real.cos t / (1 + (-ρ) * Real.sin t)) := by
      ext t; rw [← Real.arctan_neg]; congr 1; ring
    rw [hfun]
    exact hd2_raw.neg.congr_deriv (by ring)
  have hpos1 : 0 < 1 + ρ ^ 2 + 2 * ρ * Real.sin τ := by
    have hcos2 : Real.cos τ ^ 2 = 1 - Real.sin τ ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ]
    nlinarith [sq_nonneg (1 + ρ * Real.sin τ), sq_nonneg (ρ * Real.cos τ)]
  have hpos2 : 0 < 1 + ρ ^ 2 - 2 * ρ * Real.sin τ := by
    have hcos2 : Real.cos τ ^ 2 = 1 - Real.sin τ ^ 2 := by linarith [Real.sin_sq_add_cos_sq τ]
    nlinarith [sq_nonneg (1 - ρ * Real.sin τ), sq_nonneg (ρ * Real.cos τ)]
  have hpos3 : 0 < (1 + ρ ^ 2) ^ 2 - 4 * ρ ^ 2 * Real.sin τ ^ 2 := by
    nlinarith [Real.sin_sq_le_one τ, sq_nonneg ρ]
  refine (((hasDerivAt_id τ).add hd1).sub hd2).congr_deriv ?_
  rw [one_add_div hpos1.ne', div_sub_div _ _ hpos1.ne' hpos2.ne',
    div_eq_div_iff (mul_ne_zero hpos1.ne' hpos2.ne') hpos3.ne']
  ring

private lemma subRp_sq (ρ τ : ℝ) : subRp ρ τ ^ 2 = 1 + ρ ^ 2 + 2 * ρ * Real.sin τ := by
  rw [subRp, Real.sq_sqrt (by positivity)]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq τ

private lemma subRm_sq (ρ τ : ℝ) : subRm ρ τ ^ 2 = 1 + ρ ^ 2 - 2 * ρ * Real.sin τ := by
  rw [subRm, Real.sq_sqrt (by positivity)]
  linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq τ

private lemma cos_subOmega_eq (ρ τ : ℝ) (hp : 0 < 1 + ρ * Real.sin τ)
    (hm : 0 < 1 - ρ * Real.sin τ) :
    Real.cos (subOmega ρ τ) = (1 + ρ ^ 2) * Real.cos τ / (subRp ρ τ * subRm ρ τ) := by
  have hrp : 0 < subRp ρ τ := Real.sqrt_pos.mpr (by positivity)
  have hrm : 0 < subRm ρ τ := Real.sqrt_pos.mpr (by positivity)
  have hwp := ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := ρ * Real.cos τ) hp
  have hwm := ofReal_sub_I_mul_eq_norm_mul_exp_neg_arctan (y := ρ * Real.cos τ) hm
  have hexp : Complex.exp (Complex.I * (subOmega ρ τ : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ)) *
        Complex.exp (Complex.I * (Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) : ℂ)) *
        Complex.exp (-Complex.I * (Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [subOmega]; push_cast; ring
  have hmul : ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) * Complex.exp (Complex.I * (subOmega ρ τ : ℂ)) =
      Complex.exp (Complex.I * (τ : ℂ)) *
        (((1 + ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) *
        (((1 - ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) := by
    rw [hexp, subRp, subRm, hwp, hwm]; push_cast; ring
  have hre := congr_arg Complex.re hmul
  rw [mul_comm Complex.I (subOmega ρ τ : ℂ), Complex.exp_ofReal_mul_I,
    mul_comm Complex.I (τ : ℂ), Complex.exp_ofReal_mul_I] at hre
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
    mul_one, add_zero, Complex.mul_im, Complex.add_im, Complex.sub_im] at hre
  have hcos_id : Real.cos (subOmega ρ τ) * (subRp ρ τ * subRm ρ τ) = (1 + ρ ^ 2) * Real.cos τ := by
    linear_combination hre + ρ ^ 2 * Real.cos τ * Real.sin_sq_add_cos_sq τ
  exact (eq_div_iff (mul_pos hrp hrm).ne').mpr hcos_id

private lemma subAplus_natDegree_le (ρ : ℝ) : (subAplus ρ).natDegree ≤ 2 := by
  have hC : (Polynomial.C (Complex.I * (ρ : ℂ))).natDegree = 0 := Polynomial.natDegree_C _
  have hX : (Polynomial.X : ℂ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
  have h1 : (Polynomial.X + Polynomial.C (Complex.I * (ρ : ℂ))).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hX (by omega))
  have h2 : (1 + Polynomial.C (Complex.I * (ρ : ℂ)) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by omega)))
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)

private lemma subAminus_natDegree_le (ρ : ℝ) : (subAminus ρ).natDegree ≤ 2 := by
  have hC : (Polynomial.C (Complex.I * (ρ : ℂ))).natDegree = 0 := Polynomial.natDegree_C _
  have hX : (Polynomial.X : ℂ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
  have h1 : (Polynomial.X - Polynomial.C (Complex.I * (ρ : ℂ))).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hX (by omega))
  have h2 : (1 - Polynomial.C (Complex.I * (ρ : ℂ)) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by omega)))
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)

private lemma subTrigPoly_natDegree_le (n : ℕ) (a b : ℕ → ℝ) (θ₀ ρ : ℝ) :
    (subTrigPoly n a b θ₀ ρ).natDegree ≤ 4 * n := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  have hkd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · have h1 : (Polynomial.C (((a k - Complex.I * b k) / 2) * Complex.exp (Complex.I * k * θ₀)) *
        subAplus ρ ^ (n + k)).natDegree ≤ 2 * (n + k) :=
      Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (Polynomial.natDegree_C _).le
          (Polynomial.natDegree_pow_le.trans
            (Nat.mul_le_mul_left (n + k) (subAplus_natDegree_le ρ)))).trans (by omega))
    have h2 : (subAminus ρ ^ (n - k)).natDegree ≤ 2 * (n - k) :=
      Polynomial.natDegree_pow_le.trans
        ((Nat.mul_le_mul_left (n - k) (subAminus_natDegree_le ρ)).trans (by omega))
    exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans (by omega))
  · have h1 : (Polynomial.C (((a k + Complex.I * b k) / 2) * Complex.exp (-Complex.I * k * θ₀)) *
        subAplus ρ ^ (n - k)).natDegree ≤ 2 * (n - k) :=
      Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add (Polynomial.natDegree_C _).le
          (Polynomial.natDegree_pow_le.trans
            (Nat.mul_le_mul_left (n - k) (subAplus_natDegree_le ρ)))).trans (by omega))
    have h2 : (subAminus ρ ^ (n + k)).natDegree ≤ 2 * (n + k) :=
      Polynomial.natDegree_pow_le.trans
        ((Nat.mul_le_mul_left (n + k) (subAminus_natDegree_le ρ)).trans (by omega))
    exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans (by omega))

private lemma subCompPoly_natDegree_le (n : ℕ) (a b : ℕ → ℝ) (θ₀ ρ R β₀ : ℝ) :
    (subCompPoly n a b θ₀ ρ R β₀).natDegree ≤ 4 * n := by
  refine (Polynomial.natDegree_sub_le _ _).trans
    (max_le ?_ (subTrigPoly_natDegree_le n a b θ₀ ρ))
  have hC2 : (Polynomial.C ((ρ : ℂ) ^ 2)).natDegree = 0 := Polynomial.natDegree_C _
  have hX2 : (Polynomial.X ^ 2 : ℂ[X]).natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
  have hdeg1 : (Polynomial.X ^ 2 + Polynomial.C ((ρ : ℂ) ^ 2)).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hX2 (by omega))
  have hdeg2 : (1 + Polynomial.C ((ρ : ℂ) ^ 2) * Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by omega)))
  have ht1 : (Polynomial.C ((R : ℂ) * Complex.exp (Complex.I * β₀) / (4 * (n : ℂ))) *
      (Polynomial.X ^ 2 + Polynomial.C ((ρ : ℂ) ^ 2)) ^ (2 * n)).natDegree ≤ 4 * n :=
    Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (Polynomial.natDegree_C _).le
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (2 * n) hdeg1))).trans (by omega))
  have ht2 : (Polynomial.C ((R : ℂ) * Complex.exp (-Complex.I * β₀) / (4 * (n : ℂ))) *
      (1 + Polynomial.C ((ρ : ℂ) ^ 2) * Polynomial.X ^ 2) ^ (2 * n)).natDegree ≤ 4 * n :=
    Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (Polynomial.natDegree_C _).le
        (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (2 * n) hdeg2))).trans (by omega))
  exact (Polynomial.natDegree_add_le _ _).trans (max_le ht1 ht2)

private lemma subAplus_eval (ρ τ : ℝ) (hp : 0 < 1 + ρ * Real.sin τ)
    (hm : 0 < 1 - ρ * Real.sin τ) :
    (subAplus ρ).eval (Complex.exp (Complex.I * τ)) =
      ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((τ + Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
          Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ)) := by
  have hwp := ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := ρ * Real.cos τ) hp
  have hwm := ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := ρ * Real.cos τ) hm
  have hfac : (subAplus ρ).eval (Complex.exp (Complex.I * τ)) =
      Complex.exp (Complex.I * τ) *
        (((1 + ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) *
        (((1 - ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) := by
    have h2 : ((1 - ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
        1 + Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) := by
      simpa [Real.sin_neg, Real.cos_neg, mul_neg, sub_eq_add_neg] using
        one_add_rho_sin_add_I_cos ρ (-τ)
    rw [one_add_rho_sin_add_I_cos ρ τ, h2]
    simp only [subAplus, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one]
    set e : ℂ := Complex.exp (Complex.I * (τ : ℂ))
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hneg : Complex.exp (-Complex.I * (τ : ℂ)) = e⁻¹ := by
      dsimp [e]; rw [← Complex.exp_neg]; congr 1; ring
    rw [hneg]
    field_simp [he]
  rw [hfac, subRp, subRm, hwp, hwm, exp_I_ofReal_add₃]
  push_cast
  ring

private lemma subAminus_eval (ρ τ : ℝ) (hp : 0 < 1 + ρ * Real.sin τ)
    (hm : 0 < 1 - ρ * Real.sin τ) :
    (subAminus ρ).eval (Complex.exp (Complex.I * τ)) =
      ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((τ - Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) -
          Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ)) := by
  have hwp := ofReal_sub_I_mul_eq_norm_mul_exp_neg_arctan (y := ρ * Real.cos τ) hp
  have hwm := ofReal_sub_I_mul_eq_norm_mul_exp_neg_arctan (y := ρ * Real.cos τ) hm
  have hfac : (subAminus ρ).eval (Complex.exp (Complex.I * τ)) =
      Complex.exp (Complex.I * τ) *
        (((1 + ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) *
        (((1 - ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) := by
    have h1 : ((1 + ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
        1 - Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) := by
      simpa [Real.sin_neg, Real.cos_neg, sub_eq_add_neg] using
        one_add_rho_sin_add_I_cos (-ρ) (-τ)
    have h2 : ((1 - ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
        1 - Complex.I * (ρ : ℂ) * Complex.exp (-Complex.I * (τ : ℂ)) := by
      simpa [sub_eq_add_neg] using one_add_rho_sin_add_I_cos (-ρ) τ
    rw [h1, h2]
    simp only [subAminus, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one]
    set e : ℂ := Complex.exp (Complex.I * (τ : ℂ))
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hneg : Complex.exp (-Complex.I * (τ : ℂ)) = e⁻¹ := by
      dsimp [e]; rw [← Complex.exp_neg]; congr 1; ring
    rw [hneg]
    field_simp [he]
  rw [hfac, subRp, subRm, hwp, hwm,
    show τ - Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) -
      Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) =
      τ + -Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
      -Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) by ring,
    exp_I_ofReal_add₃]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, mul_neg]; ring

private lemma one_add_rho_sq_exp_eval (ρ τ : ℝ) (hp : 0 < 1 + ρ * Real.sin τ)
    (hm : 0 < 1 - ρ * Real.sin τ) :
    1 + (ρ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * τ) =
      ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) -
          Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) : ℝ) : ℂ)) := by
  have hwp := ofReal_sub_I_mul_eq_norm_mul_exp_neg_arctan (y := ρ * Real.cos τ) hp
  have hwm := ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := ρ * Real.cos τ) hm
  have hfac : 1 + (ρ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * τ) =
      (((1 + ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) *
        (((1 - ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) := by
    have h1 : ((1 + ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
        1 - Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) := by
      simpa [Real.sin_neg, Real.cos_neg, sub_eq_add_neg] using
        one_add_rho_sin_add_I_cos (-ρ) (-τ)
    have h2 : ((1 - ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
        1 + Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) := by
      simpa [Real.sin_neg, Real.cos_neg, mul_neg, sub_eq_add_neg] using
        one_add_rho_sin_add_I_cos ρ (-τ)
    rw [h1, h2]
    set e : ℂ := Complex.exp (Complex.I * (τ : ℂ))
    have h2e : Complex.exp (2 * Complex.I * (τ : ℂ)) = e ^ 2 := by
      dsimp [e]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h2e]
    ring_nf; simp only [Complex.I_sq]; ring
  have hexp_rhs : Complex.exp (Complex.I *
      ((Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) -
        Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) : ℂ)) *
        Complex.exp (Complex.I * (Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfac, subRp, subRm, hwp, hwm, hexp_rhs]
  push_cast
  ring

private lemma exp_add_rho_sq_eval (ρ τ : ℝ) (hp : 0 < 1 + ρ * Real.sin τ)
    (hm : 0 < 1 - ρ * Real.sin τ) :
    Complex.exp (2 * Complex.I * τ) + (ρ : ℂ) ^ 2 =
      ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((2 * τ + Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) -
          Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ)) := by
  have hwp := ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := ρ * Real.cos τ) hp
  have hwm := ofReal_sub_I_mul_eq_norm_mul_exp_neg_arctan (y := ρ * Real.cos τ) hm
  have hfac : Complex.exp (2 * Complex.I * τ) + (ρ : ℂ) ^ 2 =
      Complex.exp (2 * Complex.I * τ) *
        (((1 + ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) *
        (((1 - ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) := by
    have h2 : ((1 - ρ * Real.sin τ : ℝ) : ℂ) - Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
        1 - Complex.I * (ρ : ℂ) * Complex.exp (-Complex.I * (τ : ℂ)) := by
      simpa [sub_eq_add_neg] using one_add_rho_sin_add_I_cos (-ρ) τ
    rw [one_add_rho_sin_add_I_cos ρ τ, h2]
    set e : ℂ := Complex.exp (Complex.I * (τ : ℂ))
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hneg : Complex.exp (-Complex.I * (τ : ℂ)) = e⁻¹ := by
      dsimp [e]; rw [← Complex.exp_neg]; congr 1; ring
    have h2e : Complex.exp (2 * Complex.I * (τ : ℂ)) = e ^ 2 := by
      dsimp [e]; rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hneg, h2e]
    field_simp [he]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hfac, subRp, subRm, hwp, hwm,
    show 2 * τ + Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) -
      Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) =
      2 * τ + Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
      -Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) by ring,
    exp_I_ofReal_add₃]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, mul_neg]; ring

private lemma exp_arctan_subOmega {ρ T : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hT : T = 2 * ρ / (1 - ρ ^ 2)) (τ : ℝ) :
    Complex.exp (Complex.I * (Real.arctan (T * Real.cos τ) : ℂ)) =
      Complex.exp (Complex.I *
        ((Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
          Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ)) := by
  have hp : 0 < 1 + ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  have hm : 0 < 1 - ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  have h1_sub : 0 < 1 - ρ ^ 2 := by nlinarith
  have hrp : 0 < subRp ρ τ := Real.sqrt_pos.mpr (by positivity)
  have hrm : 0 < subRm ρ τ := Real.sqrt_pos.mpr (by positivity)
  have hwp := ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := ρ * Real.cos τ) hp
  have hwm := ofReal_add_I_mul_eq_norm_mul_exp_arctan (y := ρ * Real.cos τ) hm
  have hu := ofReal_add_I_mul_eq_norm_mul_exp_arctan
    (y := (1 - ρ ^ 2) * (T * Real.cos τ)) h1_sub
  rw [mul_div_cancel_left₀ _ h1_sub.ne'] at hu
  have hsqrt_eq : Real.sqrt ((1 - ρ ^ 2) ^ 2 + ((1 - ρ ^ 2) * (T * Real.cos τ)) ^ 2) =
      subRp ρ τ * subRm ρ τ := by
    have h1 : (1 - ρ ^ 2) ^ 2 + ((1 - ρ ^ 2) * (T * Real.cos τ)) ^ 2 =
        subRp ρ τ ^ 2 * subRm ρ τ ^ 2 := by
      rw [subRp_sq ρ τ, subRm_sq ρ τ, hT]
      have hsc := Real.sin_sq_add_cos_sq τ
      field_simp [h1_sub.ne']
      linear_combination 4 * ρ ^ 2 * hsc
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrp.le, Real.sqrt_sq hrm.le]
  have hprod_c : (((1 + ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) *
      (((1 - ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) =
      ((1 - ρ ^ 2 : ℝ) : ℂ) + Complex.I * (((1 - ρ ^ 2) * (T * Real.cos τ) : ℝ) : ℂ) := by
    have him : (1 - ρ ^ 2) * (T * Real.cos τ) = 2 * ρ * Real.cos τ := by
      rw [hT]; field_simp [h1_sub.ne']
    have h2 : ((1 - ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ) =
        1 + Complex.I * (ρ : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) := by
      simpa [Real.sin_neg, Real.cos_neg, mul_neg, sub_eq_add_neg] using
        one_add_rho_sin_add_I_cos ρ (-τ)
    rw [him, one_add_rho_sin_add_I_cos ρ τ, h2]
    push_cast
    rw [Complex.cos]
    set e : ℂ := Complex.exp (Complex.I * (τ : ℂ))
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hneg1 : Complex.exp (-(τ : ℂ) * Complex.I) = e⁻¹ := by
      dsimp [e]; rw [← Complex.exp_neg]; congr 1; ring
    have hneg2 : Complex.exp (-Complex.I * (τ : ℂ)) = e⁻¹ := by
      dsimp [e]; rw [← Complex.exp_neg]; congr 1; ring
    have hpos1 : Complex.exp ((τ : ℂ) * Complex.I) = e := by
      dsimp [e]; congr 1; ring
    rw [hneg1, hneg2, hpos1]
    field_simp [he]
    ring_nf; simp only [Complex.I_sq]; ring
  have hexp_lhs : Complex.exp (Complex.I *
      ((Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
        Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) : ℂ)) *
        Complex.exp (Complex.I * (Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have heq_prod : ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
          Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ)) =
      ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Real.arctan (T * Real.cos τ) : ℂ)) := by
    calc ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
                Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ))
        = (((1 + ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) *
            (((1 - ρ * Real.sin τ : ℝ) : ℂ) + Complex.I * ((ρ * Real.cos τ : ℝ) : ℂ)) := by
              rw [subRp, subRm, hwp, hwm, hexp_lhs]
              push_cast
              ring
      _ = ((1 - ρ ^ 2 : ℝ) : ℂ) + Complex.I * (((1 - ρ ^ 2) * (T * Real.cos τ) : ℝ) : ℂ) :=
          hprod_c
      _ = ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.arctan (T * Real.cos τ) : ℂ)) := by
              rw [hu, hsqrt_eq]
  have hr_ne : ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hrp hrm).ne'
  exact (mul_left_cancel₀ hr_ne heq_prod).symm

private lemma trig_term_identity (r e_n e_0 e_t : ℂ) (he0 : e_0 ≠ 0) (het : e_t ≠ 0)
    (a b : ℂ) :
    (a - Complex.I * b) / 2 * (e_0 * (r * e_n * e_t)) +
      (a + Complex.I * b) / 2 * (e_0⁻¹ * (r * e_n * e_t⁻¹)) =
    r * (e_n * (a * ((e_0 * e_t + e_0⁻¹ * e_t⁻¹) / 2) +
                b * ((e_0 * e_t - e_0⁻¹ * e_t⁻¹) / (2 * Complex.I)))) := by
  field_simp [Complex.I_ne_zero, he0, het]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma subTrigPoly_eval {n : ℕ} (a b : ℕ → ℝ) (θ₀ : ℝ) {ρ T : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hT : T = 2 * ρ / (1 - ρ ^ 2)) (τ : ℝ) :
    (subTrigPoly n a b θ₀ ρ).eval (Complex.exp (Complex.I * τ)) =
      (1 + (ρ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * τ)) ^ (2 * n) *
        Complex.exp (Complex.I * ((2 * (n : ℝ) * subOmega ρ τ : ℝ) : ℂ)) *
        ((∑ k ∈ Finset.range (n + 1),
          (a k * Real.cos (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ))) +
           b k * Real.sin (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ)))) : ℝ) : ℂ) := by
  have hp : 0 < 1 + ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  have hm : 0 < 1 - ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  have hγ_eq : (1 + (ρ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * τ)) ^ (2 * n) *
      Complex.exp (Complex.I * ((2 * (n : ℝ) * subOmega ρ τ : ℝ) : ℂ)) =
      ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ (2 * n) * Complex.exp (2 * Complex.I * n * τ) := by
    rw [one_add_rho_sq_exp_eval ρ τ hp hm, mul_pow, ← Complex.exp_natCast_mul, mul_assoc,
      ← Complex.exp_add]
    congr 2; simp only [subOmega]; push_cast; ring
  have hpow_AB : ∀ (p q : ℕ) (m : ℤ),
      p + q = 2 * n → (p : ℤ) - (q : ℤ) = 2 * m →
      (subAplus ρ).eval (Complex.exp (Complex.I * τ)) ^ p *
        (subAminus ρ).eval (Complex.exp (Complex.I * τ)) ^ q =
        ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ (2 * n) * Complex.exp (2 * Complex.I * n * τ) *
          Complex.exp (2 * Complex.I * m * (Real.arctan (T * Real.cos τ) : ℂ)) := by
    intro p q m hpq hsub
    rw [subAplus_eval ρ τ hp hm, subAminus_eval ρ τ hp hm, mul_pow, mul_pow,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    have hexp_m : Complex.exp (2 * Complex.I * m * (Real.arctan (T * Real.cos τ) : ℂ)) =
        Complex.exp (2 * Complex.I * m *
          ((Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) +
            Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℝ) : ℂ)) := by
      have h1 := congr_arg (fun z : ℂ ↦ z ^ (2 * m)) (exp_arctan_subOmega hρ0 hρ1 hT τ)
      rw [← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul] at h1
      convert h1 using 2 <;> push_cast <;> ring
    rw [hexp_m]
    have hr_pow : ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ p *
        ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ q =
        ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ (2 * n) := by rw [← pow_add, hpq]
    have hpqC : (p : ℂ) + (q : ℂ) = 2 * (n : ℂ) := by exact_mod_cast hpq
    have hsubC : (p : ℂ) - (q : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hsub
    rw [mul_assoc _ (Complex.exp _) _, mul_left_comm (Complex.exp _) _ _,
      ← mul_assoc, hr_pow, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [Complex.ofReal_add, Complex.ofReal_sub]
    linear_combination Complex.I * (τ : ℂ) * hpqC +
      Complex.I * ((Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) : ℂ) +
        (Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) : ℂ)) * hsubC
  rw [hγ_eq, Complex.ofReal_sum, Finset.mul_sum]
  simp only [subTrigPoly, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, mul_assoc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hpow_AB (n + k) (n - k) (k : ℤ) (by omega) (by omega),
    hpow_AB (n - k) (n + k) (-(k : ℤ)) (by omega) (by omega)]
  set e0 : ℂ := Complex.exp (Complex.I * (k : ℂ) * (θ₀ : ℂ))
  set et : ℂ := Complex.exp (2 * Complex.I * (k : ℂ) * (Real.arctan (T * Real.cos τ) : ℂ))
  have he0_pos : Complex.exp (Complex.I * ((k : ℂ) * (θ₀ : ℂ))) = e0 := by
    dsimp [e0]; congr 1; ring
  have he0_inv : Complex.exp (-Complex.I * ((k : ℂ) * (θ₀ : ℂ))) = e0⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have het_pos : Complex.exp (2 * Complex.I * ((k : ℤ) : ℂ) *
      (Real.arctan (T * Real.cos τ) : ℂ)) = et := by
    congr 1
  have het_neg : Complex.exp (2 * Complex.I * ((-(k : ℤ) : ℤ) : ℂ) *
      (Real.arctan (T * Real.cos τ) : ℂ)) = et⁻¹ := by
    dsimp [et]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have h1 : Complex.exp
      (-(((k : ℝ) * (θ₀ + 2 * Real.arctan (T * Real.cos τ)) : ℝ) : ℂ) * Complex.I) =
      (e0 * et)⁻¹ := by
    dsimp [e0, et]; rw [← Complex.exp_add, ← Complex.exp_neg]; congr 1; push_cast; ring
  have h2 : Complex.exp
      ((((k : ℝ) * (θ₀ + 2 * Real.arctan (T * Real.cos τ)) : ℝ) : ℂ) * Complex.I) =
      e0 * et := by
    dsimp [e0, et]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcos_θ : ((Real.cos ((k : ℝ) * (θ₀ + 2 * Real.arctan (T * Real.cos τ))) : ℝ) : ℂ) =
      (e0 * et + e0⁻¹ * et⁻¹) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, h1, h2, mul_inv, add_comm]
  have hsin_θ : ((Real.sin ((k : ℝ) * (θ₀ + 2 * Real.arctan (T * Real.cos τ))) : ℝ) : ℂ) =
      (e0 * et - e0⁻¹ * et⁻¹) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, h1, h2]
    field_simp [Complex.I_ne_zero]
    ring_nf; simp only [Complex.I_sq]; ring
  have hen : Complex.exp (2 * (Complex.I * ((n : ℂ) * (τ : ℂ)))) =
      Complex.exp (2 * Complex.I * (n : ℂ) * (τ : ℂ)) := by congr 1; ring
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  rw [he0_pos, he0_inv, het_pos, het_neg, hcos_θ, hsin_θ, hen]
  exact trig_term_identity (((subRp ρ τ : ℂ) * (subRm ρ τ : ℂ)) ^ (2 * n))
    (Complex.exp (2 * Complex.I * (n : ℂ) * (τ : ℂ))) e0 et
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (a k : ℂ) (b k : ℂ)

private lemma subCompPoly_eval (n : ℕ) (a b : ℕ → ℝ) (θ₀ : ℝ) {ρ T : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hT : T = 2 * ρ / (1 - ρ ^ 2)) (R β₀ τ : ℝ) :
    (subCompPoly n a b θ₀ ρ R β₀).eval (Complex.exp (Complex.I * τ)) =
      (1 + (ρ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * τ)) ^ (2 * n) *
        Complex.exp (Complex.I * ((2 * (n : ℝ) * subOmega ρ τ : ℝ) : ℂ)) *
        (((R / (2 * (n : ℝ))) * Real.cos (2 * (n : ℝ) * subOmega ρ τ + β₀) -
          ∑ k ∈ Finset.range (n + 1),
            (a k * Real.cos (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ))) +
             b k * Real.sin (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ)))) : ℝ) : ℂ) := by
  have hp : 0 < 1 + ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  have hm : 0 < 1 - ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  set Θ : ℝ := 2 * (n : ℝ) * subOmega ρ τ
  set base : ℂ := (1 + (ρ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * τ)) ^ (2 * n)
  set γ : ℂ := base * Complex.exp (Complex.I * (Θ : ℂ))
  have hbase_eq : base = ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ (2 * n) *
      Complex.exp (Complex.I * ((2 * (n : ℝ) *
        (Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ)) -
         Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ))) : ℝ) : ℂ)) := by
    dsimp [base]
    rw [one_add_rho_sq_exp_eval ρ τ hp hm, mul_pow, ← Complex.exp_natCast_mul]
    congr 2; push_cast; ring
  have hpow2 : (1 + (ρ : ℂ) ^ 2 * Complex.exp (Complex.I * τ) ^ 2) ^ (2 * n) =
      γ * Complex.exp (-Complex.I * (Θ : ℂ)) := by
    have hexp2 : Complex.exp (Complex.I * (τ : ℂ)) ^ 2 = Complex.exp (2 * Complex.I * τ) := by
      rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hexp2]
    change base = (base * Complex.exp (Complex.I * (Θ : ℂ))) * Complex.exp (-Complex.I * (Θ : ℂ))
    rw [mul_assoc, ← Complex.exp_add,
      show Complex.I * (Θ : ℂ) + -Complex.I * (Θ : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
  have hpow1 : (Complex.exp (Complex.I * τ) ^ 2 + (ρ : ℂ) ^ 2) ^ (2 * n) =
      γ * Complex.exp (Complex.I * (Θ : ℂ)) := by
    rw [← Complex.exp_natCast_mul, show (2 : ℕ) * (Complex.I * τ) = 2 * Complex.I * τ by
      push_cast; ring, exp_add_rho_sq_eval ρ τ hp hm, mul_pow, ← Complex.exp_natCast_mul]
    change ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ (2 * n) *
        Complex.exp (↑(2 * n) * (Complex.I * ↑(2 * τ +
          Real.arctan (ρ * Real.cos τ / (1 + ρ * Real.sin τ)) -
          Real.arctan (ρ * Real.cos τ / (1 - ρ * Real.sin τ))))) =
      (base * Complex.exp (Complex.I * (Θ : ℂ))) * Complex.exp (Complex.I * (Θ : ℂ))
    rw [hbase_eq, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [Θ, subOmega]
    push_cast
    ring
  simp only [subCompPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [subTrigPoly_eval a b θ₀ hρ0 hρ1 hT τ]
  change ((R : ℂ) * Complex.exp (Complex.I * β₀) / (4 * (n : ℂ))) *
      (Complex.exp (Complex.I * τ) ^ 2 + (ρ : ℂ) ^ 2) ^ (2 * n) +
    ((R : ℂ) * Complex.exp (-Complex.I * β₀) / (4 * (n : ℂ))) *
      (1 + (ρ : ℂ) ^ 2 * Complex.exp (Complex.I * τ) ^ 2) ^ (2 * n) -
    γ * ((∑ k ∈ Finset.range (n + 1),
      (a k * Real.cos (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ))) +
       b k * Real.sin (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ)))) : ℝ) : ℂ) =
    γ * (((R / (2 * (n : ℝ))) * Real.cos (Θ + β₀) -
      ∑ k ∈ Finset.range (n + 1),
        (a k * Real.cos (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ))) +
         b k * Real.sin (k * (θ₀ + 2 * Real.arctan (T * Real.cos τ)))) : ℝ) : ℂ)
  rw [hpow1, hpow2]
  push_cast
  rw [Complex.cos]
  have hexp_p : Complex.exp (Complex.I * (Θ : ℂ)) * Complex.exp (Complex.I * β₀) =
      Complex.exp (((Θ : ℂ) + β₀) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_m : Complex.exp (-Complex.I * (Θ : ℂ)) * Complex.exp (-Complex.I * β₀) =
      Complex.exp (-((Θ : ℂ) + β₀) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination ((R : ℂ) * γ / (4 * (n : ℂ))) * (hexp_p + hexp_m)

private lemma subperiodic_sigma_omega_props {a b ρ T : ℝ}
    (hδ_lt : (b - a) / 4 < Real.pi / 2)
    (hsin_δ : Real.sin ((b - a) / 4) = 2 * ρ / (1 + ρ ^ 2))
    (hT : T = 2 * ρ / (1 - ρ ^ 2)) (hT_arctan : Real.arctan T = (b - a) / 4)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (τ : ℝ) :
    sigmaMap a b (Real.cos (subOmega ρ τ)) =
      (b + a) / 2 + 2 * Real.arctan (T * Real.cos τ) ∧
    (b + a) / 2 + 2 * Real.arctan (T * Real.cos τ) ∈ Set.Icc a b := by
  set δ : ℝ := (b - a) / 4
  have h1_sub : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1_add : 0 < 1 + ρ ^ 2 := by positivity
  have hp : 0 < 1 + ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  have hm : 0 < 1 - ρ * Real.sin τ := by nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
  have hrp : 0 < subRp ρ τ := Real.sqrt_pos.mpr (by positivity)
  have hrm : 0 < subRm ρ τ := Real.sqrt_pos.mpr (by positivity)
  have hT_pos : 0 < T := by rw [hT]; positivity
  have harc_lo : -δ ≤ Real.arctan (T * Real.cos τ) := by
    calc -δ = -Real.arctan T := by rw [hT_arctan]
      _ = Real.arctan (-T) := by rw [Real.arctan_neg]
      _ ≤ Real.arctan (T * Real.cos τ) := Real.arctan_mono (by nlinarith [Real.neg_one_le_cos τ])
  have harc_hi : Real.arctan (T * Real.cos τ) ≤ δ := by
    calc Real.arctan (T * Real.cos τ) ≤ Real.arctan T :=
          Real.arctan_mono (by nlinarith [Real.cos_le_one τ])
      _ = δ := hT_arctan
  have hsqrt_T : (1 - ρ ^ 2) * Real.sqrt (1 + (T * Real.cos τ) ^ 2) = subRp ρ τ * subRm ρ τ := by
    have h1 : (1 - ρ ^ 2) ^ 2 * (1 + (T * Real.cos τ) ^ 2) = subRp ρ τ ^ 2 * subRm ρ τ ^ 2 := by
      rw [subRp_sq ρ τ, subRm_sq ρ τ, hT]
      have hsc := Real.sin_sq_add_cos_sq τ
      field_simp [h1_sub.ne']
      linear_combination 4 * ρ ^ 2 * hsc
    rw [← Real.sqrt_sq h1_sub.le, ← Real.sqrt_mul (sq_nonneg _), h1,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hrp.le, Real.sqrt_sq hrm.le]
  have hsin_eq : Real.sin δ * Real.cos (subOmega ρ τ) =
      Real.sin (Real.arctan (T * Real.cos τ)) := by
    rw [hsin_δ, cos_subOmega_eq ρ τ hp hm, Real.sin_arctan, ← hsqrt_T, hT]
    have hsqrt_pos : 0 < Real.sqrt (1 + (T * Real.cos τ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [h1_add.ne', h1_sub.ne', hsqrt_pos.ne']
  refine ⟨?_, ⟨by dsimp [δ] at harc_lo; linarith, by dsimp [δ] at harc_hi; linarith⟩⟩
  rw [sigmaMap_def]
  change 2 * Real.arcsin (Real.sin δ * Real.cos (subOmega ρ τ)) + (b + a) / 2 =
    (b + a) / 2 + 2 * Real.arctan (T * Real.cos τ)
  rw [hsin_eq, Real.arcsin_sin (by linarith [Real.pi_pos, hδ_lt])
    (by linarith [Real.pi_pos, hδ_lt])]
  ring

private lemma false_of_phase_shift {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]} (hP : P.natDegree ≤ 4 * n)
    {γ : ℝ → ℂ} (hγ_ne : ∀ τ : ℝ, γ τ ≠ 0) {τStar : ℝ} (hγ_cont : ContinuousAt γ τStar)
    {f θ Φ : ℝ → ℝ} (hΦ_mono : StrictMono Φ)
    (hΦ_per : ∀ τ : ℝ, Φ (τ + 2 * Real.pi) = Φ τ + 4 * (n : ℝ) * Real.pi)
    (hΦ_surj : ∀ ψ : ℝ, ∃ τ : ℝ, Φ τ = ψ)
    {R M : ℝ} (hM_lt : M < R / (2 * (n : ℝ))) (hf_bd : ∀ τ : ℝ, |f (θ τ)| ≤ M)
    {h : ℝ → ℝ} (hh_def : h = fun τ ↦ (R / (2 * (n : ℝ))) * Real.cos (Φ τ) - f (θ τ))
    (hh_cont : Continuous h)
    (hP_eq : ∀ τ : ℝ, P.eval (Complex.exp (Complex.I * τ)) = γ τ * (h τ : ℂ))
    (hh_zero : h τStar = 0) (hh_deriv : HasDerivAt h 0 τStar)
    {s shift : ℝ} (hs : s = 1 ∨ s = -1)
    (hcos_shift : ∀ k : ℕ, Real.cos (((k : ℝ) + shift) * Real.pi) = s * (-1 : ℝ) ^ k)
    (hΦ_lo : shift * Real.pi < Φ τStar)
    (hΦ_hi : Φ τStar < (1 + shift) * Real.pi) : False := by
  choose τ hτ_eq using fun k : Fin (4 * n + 1) ↦ hΦ_surj (((k : ℝ) + shift) * Real.pi)
  have hτ_mono : StrictMono τ := fun j k hjk ↦ by
    refine hΦ_mono.lt_iff_lt.mp ?_
    rw [hτ_eq j, hτ_eq k]
    have hjkR : (j : ℝ) < k := Nat.cast_lt.mpr hjk
    gcongr
  have hτ_per : τ ⟨4 * n, Nat.lt_succ_self (4 * n)⟩ = τ 0 + 2 * Real.pi := by
    refine hΦ_mono.injective ?_
    rw [hτ_eq ⟨4 * n, Nat.lt_succ_self (4 * n)⟩, hΦ_per, hτ_eq 0]
    simp only [Fin.val_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_add]
    ring
  let k₀ : Fin (4 * n) := ⟨0, by omega⟩
  have hτStar_int : τStar ∈ Set.Ioo (τ k₀.castSucc) (τ k₀.succ) := by
    refine ⟨hΦ_mono.lt_iff_lt.mp ?_, hΦ_mono.lt_iff_lt.mp ?_⟩
    · rw [hτ_eq k₀.castSucc]
      simpa [k₀] using hΦ_lo
    · rw [hτ_eq k₀.succ]
      simpa [k₀] using hΦ_hi
  have halt : ∀ k : Fin (4 * n + 1), 0 < s * (-1 : ℝ) ^ (k : ℕ) * h (τ k) := by
    intro k
    have hcos_k : Real.cos (Φ (τ k)) = s * (-1 : ℝ) ^ (k : ℕ) := by
      rw [hτ_eq k]
      exact hcos_shift k
    have hsq : (s * (-1 : ℝ) ^ (k : ℕ)) * (s * (-1 : ℝ) ^ (k : ℕ)) = 1 := by
      rcases hs with rfl | rfl <;> simp [← mul_pow]
    have hval : s * (-1 : ℝ) ^ (k : ℕ) * h (τ k) =
        R / (2 * (n : ℝ)) - s * (-1 : ℝ) ^ (k : ℕ) * f (θ (τ k)) := by
      rw [hh_def]
      dsimp only
      rw [hcos_k]
      calc s * (-1 : ℝ) ^ (k : ℕ) *
              ((R / (2 * (n : ℝ))) * (s * (-1 : ℝ) ^ (k : ℕ)) - f (θ (τ k)))
          = (R / (2 * (n : ℝ))) * ((s * (-1 : ℝ) ^ (k : ℕ)) * (s * (-1 : ℝ) ^ (k : ℕ))) -
              s * (-1 : ℝ) ^ (k : ℕ) * f (θ (τ k)) := by ring
        _ = R / (2 * (n : ℝ)) - s * (-1 : ℝ) ^ (k : ℕ) * f (θ (τ k)) := by rw [hsq, mul_one]
    have hbd : s * (-1 : ℝ) ^ (k : ℕ) * f (θ (τ k)) ≤ M := by
      have habs : |s * (-1 : ℝ) ^ (k : ℕ) * f (θ (τ k))| ≤ M := by
        rcases hs with rfl | rfl <;> simpa [abs_mul] using hf_bd (τ k)
      exact (le_abs_self _).trans habs
    linarith
  exact Complex.false_of_unitCircle_alternating_and_double_root (by omega : 1 ≤ 4 * n)
    hP hγ_ne hh_cont hP_eq hτ_mono hτ_per hs halt hτStar_int hh_zero hh_deriv hγ_cont

private lemma periodic_surjective_of_continuous {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    {T P : ℝ} (hT : 0 ≤ T) (hP : 0 < P) (hper : ∀ τ : ℝ, Φ (τ + T) = Φ τ + P)
    (ψ : ℝ) : ∃ τ : ℝ, Φ τ = ψ := by
  obtain ⟨m, hm⟩ := exists_nat_ge (|ψ - Φ 0| / P)
  have hstep : ∀ k : ℕ, Φ ((k : ℝ) * T) = Φ 0 + (k : ℝ) * P := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) * T = (k : ℝ) * T + T by push_cast; ring, hper, ih]
      push_cast; ring
  have hstep_neg : ∀ k : ℕ, Φ (-((k : ℝ) * T)) = Φ 0 - (k : ℝ) * P := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hneg : -(((k + 1 : ℕ) : ℝ) * T) + T = -((k : ℝ) * T) := by push_cast; ring
      have h1 := hper (-(((k + 1 : ℕ) : ℝ) * T))
      rw [hneg, ih] at h1
      have hlin : Φ 0 - ((k + 1 : ℕ) : ℝ) * P = (Φ 0 - (k : ℝ) * P) - P := by push_cast; ring
      linarith
  have hm_mul : |ψ - Φ 0| ≤ (m : ℝ) * P := (div_le_iff₀ hP).mp hm
  have hmT_nonneg : 0 ≤ (m : ℝ) * T := mul_nonneg (Nat.cast_nonneg m) hT
  have himg : ψ ∈ Φ '' Set.Icc (-((m : ℝ) * T)) ((m : ℝ) * T) :=
    intermediate_value_Icc (by linarith : -((m : ℝ) * T) ≤ (m : ℝ) * T) hΦ_cont.continuousOn
      ⟨by rw [hstep_neg m]; linarith [(abs_le.mp hm_mul).1],
       by rw [hstep m]; linarith [(abs_le.mp hm_mul).2]⟩
  rcases himg with ⟨τ, _, hτ⟩
  exact ⟨τ, hτ⟩

private lemma sq_two_mul_le_of_abs_le {n : ℕ} {x M : ℝ} (hM : 0 ≤ M) (hx : |x| ≤ M) :
    ((2 * (n : ℝ)) * x) ^ 2 ≤ ((2 * (n : ℝ)) * M) ^ 2 := by
  have h2n : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  refine sq_le_sq.mpr ?_
  rw [abs_mul, abs_of_nonneg h2n, abs_of_nonneg (mul_nonneg h2n hM)]
  exact mul_le_mul_of_nonneg_left hx h2n

private lemma subperiodic_trig_diff_ineq_lt {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (hab : a < b) (hba_lt : b - a < 2 * Real.pi)
    {f : ℝ → ℝ} (hf : Real.IsTrigPolyDegLE n f)
    {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ((2 * (n : ℝ)) * f (sigmaMap a b (Real.cos ω₀))) ^ 2 +
        (deriv (fun t : ℝ ↦ f (sigmaMap a b (Real.cos t))) ω₀) ^ 2 ≤
      ((2 * (n : ℝ)) * FiniteElement.supNormOn (Set.Icc a b) f) ^ 2 := by
  set M : ℝ := FiniteElement.supNormOn (Set.Icc a b) f
  have hM0 : 0 ≤ M := FiniteElement.supNormOn_nonneg f
  set g : ℝ → ℝ := fun t ↦ f (sigmaMap a b (Real.cos t))
  by_cases hdg0 : deriv g ω₀ = 0
  · rw [hdg0, zero_pow two_ne_zero, add_zero]
    have hbdd : BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) :=
      (isCompact_Icc.image (Real.continuous_of_isTrigPolyDegLE hf).abs).bddAbove
    exact sq_two_mul_le_of_abs_le hM0 (FiniteElement.abs_apply_le_supNormOn hbdd
      (sigmaMap_mem_Icc hab.le hba_lt.le ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩))
  · by_contra! hcontra
    set R : ℝ := Real.sqrt (((2 * (n : ℝ)) * g ω₀) ^ 2 + (deriv g ω₀) ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = ((2 * (n : ℝ)) * g ω₀) ^ 2 + (deriv g ω₀) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have h2nM_lt_R : (2 * (n : ℝ)) * M < R := by
      by_contra! hle
      have hsq : R ^ 2 ≤ ((2 * (n : ℝ)) * M) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hR_pos, abs_of_nonneg (mul_nonneg h2n_pos.le hM0)]; exact hle)
      linarith
    have hM_lt_R2n : M < R / (2 * (n : ℝ)) := (lt_div_iff₀ h2n_pos).mpr (by linarith)
    set δ : ℝ := (b - a) / 4
    set α : ℝ := (b - a) / 8
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_lt_pi2 : δ < Real.pi / 2 := by dsimp [δ]; linarith
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hα_lt_pi4 : α < Real.pi / 4 := by dsimp [α]; linarith
    have hα_lt_pi2 : α < Real.pi / 2 := by linarith [Real.pi_pos]
    set ρ : ℝ := Real.tan α
    have hcos_α_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt_pi2⟩
    have hρ_pos : 0 < ρ := by
      rw [show ρ = Real.sin α / Real.cos α from Real.tan_eq_sin_div_cos α]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])) hcos_α_pos
    have hρ_lt_one : ρ < 1 := by
      simpa [ρ, Real.tan_pi_div_four] using Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], hα_lt_pi2⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_lt_pi4
    set T : ℝ := Real.tan δ
    have hT_eq : T = 2 * ρ / (1 - ρ ^ 2) := by
      have hδ2 : δ = 2 * α := by dsimp [δ, α]; ring
      rw [show T = Real.tan δ from rfl, hδ2, Real.tan_two_mul]
    have hsin_δ_eq : Real.sin δ = 2 * ρ / (1 + ρ ^ 2) := by
      have hδ2 : δ = 2 * α := by dsimp [δ, α]; ring
      rw [hδ2, Real.sin_two_mul, show ρ = Real.sin α / Real.cos α from Real.tan_eq_sin_div_cos α]
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      rw [show 1 + (Real.sin α / Real.cos α) ^ 2 =
        (Real.cos α ^ 2 + Real.sin α ^ 2) / Real.cos α ^ 2 by field_simp [hcos_α_pos.ne'],
        add_comm (Real.cos α ^ 2), hsc, one_div]
      field_simp [hcos_α_pos.ne']
    have hp_pos : ∀ τ : ℝ, 0 < 1 + ρ * Real.sin τ := fun τ ↦ by
      nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
    have hm_pos : ∀ τ : ℝ, 0 < 1 - ρ * Real.sin τ := fun τ ↦ by
      nlinarith [Real.neg_one_le_sin τ, Real.sin_le_one τ]
    have hrp_pos : ∀ τ : ℝ, 0 < subRp ρ τ := fun τ ↦ Real.sqrt_pos.mpr (by positivity [hp_pos τ])
    have hrm_pos : ∀ τ : ℝ, 0 < subRm ρ τ := fun τ ↦ Real.sqrt_pos.mpr (by positivity [hm_pos τ])
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
    let ω' : ℝ → ℝ := fun τ ↦ (1 - ρ ^ 4) / ((1 + ρ ^ 2) ^ 2 - 4 * ρ ^ 2 * Real.sin τ ^ 2)
    have hω_deriv : ∀ τ : ℝ, HasDerivAt (subOmega ρ) (ω' τ) τ :=
      fun τ ↦ hasDerivAt_subOmega ρ τ (hp_pos τ) (hm_pos τ)
    have hω'_pos : ∀ τ : ℝ, 0 < ω' τ := fun τ ↦
      div_pos (by nlinarith) (by nlinarith [Real.sin_sq_le_one τ])
    have hω_cont : Continuous (subOmega ρ) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (hω_deriv τ).continuousAt
    have hω0 : subOmega ρ 0 = 0 := by simp [subOmega]
    have hωpi : subOmega ρ Real.pi = Real.pi := by simp [subOmega]
    obtain ⟨τStar, hτStar_mem, hτStar_ω⟩ := intermediate_value_Ioo Real.pi_pos.le
      hω_cont.continuousOn (by simpa [hω0, hωpi] using hω₀)
    have hT_arctan : Real.arctan T = (b - a) / 4 :=
      Real.arctan_tan (by linarith [Real.pi_pos, hδ_pos]) hδ_lt_pi2
    let θ : ℝ → ℝ := fun τ ↦ (b + a) / 2 + 2 * Real.arctan (T * Real.cos τ)
    let Θ : ℝ → ℝ := fun τ ↦ 2 * (n : ℝ) * subOmega ρ τ
    have hsigma_eq : ∀ τ : ℝ, sigmaMap a b (Real.cos (subOmega ρ τ)) = θ τ := fun τ ↦
      (subperiodic_sigma_omega_props hδ_lt_pi2 hsin_δ_eq hT_eq hT_arctan hρ_pos hρ_lt_one τ).1
    have hθ_mem : ∀ τ : ℝ, θ τ ∈ Set.Icc a b := fun τ ↦
      (subperiodic_sigma_omega_props hδ_lt_pi2 hsin_δ_eq hT_eq hT_arctan hρ_pos hρ_lt_one τ).2
    set γ : ℝ → ℂ := fun τ ↦
      (1 + (ρ : ℂ) ^ 2 * Complex.exp (2 * Complex.I * τ)) ^ (2 * n) *
        Complex.exp (Complex.I * Θ τ)
    have hγ_eq : ∀ τ : ℝ, γ τ =
        ((subRp ρ τ * subRm ρ τ : ℝ) : ℂ) ^ (2 * n) * Complex.exp (2 * Complex.I * n * τ) := by
      intro τ; dsimp [γ, Θ]
      rw [one_add_rho_sq_exp_eval ρ τ (hp_pos τ) (hm_pos τ), mul_pow,
        ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
      congr 2; simp only [subOmega]; push_cast; ring
    have hγ_ne : ∀ τ : ℝ, γ τ ≠ 0 := fun τ ↦ by
      rw [hγ_eq τ]
      exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
        (mul_pos (hrp_pos τ) (hrm_pos τ)).ne')) (Complex.exp_ne_zero _)
    have hγ_cont : ContinuousAt γ τStar := by
      have hΘ_cont : Continuous Θ := continuous_const.mul hω_cont
      dsimp [γ]; fun_prop
    set w : ℂ := ((2 * (n : ℝ) * g ω₀ : ℝ) : ℂ) - Complex.I * ((deriv g ω₀ : ℝ) : ℂ)
    have hw_norm : ‖w‖ = R := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [w, R, sq]
    set α₀ : ℝ := Complex.arg w
    have hR_cos : R * Real.cos α₀ = 2 * (n : ℝ) * g ω₀ := by
      have h := Complex.norm_mul_cos_arg w; rw [hw_norm] at h; simpa [w, α₀] using h
    have hR_sin : R * Real.sin α₀ = -deriv g ω₀ := by
      have h := Complex.norm_mul_sin_arg w; rw [hw_norm] at h; simpa [w, α₀] using h
    have hα₀_neg_pi : -Real.pi < α₀ := Complex.neg_pi_lt_arg w
    have hα₀_le_pi : α₀ ≤ Real.pi := Complex.arg_le_pi w
    have hα₀_ne_zero : α₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Real.sin_zero, mul_zero] at hR_sin; exact hdg0 (by linarith)
    have hα₀_ne_pi : α₀ ≠ Real.pi := fun hpi ↦ by
      rw [hpi, Real.sin_pi, mul_zero] at hR_sin; exact hdg0 (by linarith)
    have hα₀_lt_pi : α₀ < Real.pi := lt_of_le_of_ne hα₀_le_pi hα₀_ne_pi
    set β₀ : ℝ := α₀ - Θ τStar
    let Φ : ℝ → ℝ := fun τ ↦ Θ τ + β₀
    let h : ℝ → ℝ := fun τ ↦ (R / (2 * (n : ℝ))) * Real.cos (Φ τ) - f (θ τ)
    rcases Real.isTrigPolyDegLE_iff.mp hf with ⟨a_coef, b_coef, hfab⟩
    set P : ℂ[X] := subCompPoly n a_coef b_coef ((b + a) / 2) ρ R β₀
    have hP_deg : P.natDegree ≤ 4 * n :=
      subCompPoly_natDegree_le n a_coef b_coef ((b + a) / 2) ρ R β₀
    have hP_eq : ∀ τ : ℝ, P.eval (Complex.exp (Complex.I * τ)) = γ τ * (h τ : ℂ) := fun τ ↦ by
      have hev := subCompPoly_eval n a_coef b_coef ((b + a) / 2) hρ_pos hρ_lt_one hT_eq R β₀ τ
      have hsum_eq : ∑ k ∈ Finset.range (n + 1),
          (a_coef k * Real.cos (k * ((b + a) / 2 + 2 * Real.arctan (T * Real.cos τ))) +
           b_coef k * Real.sin (k * ((b + a) / 2 + 2 * Real.arctan (T * Real.cos τ)))) =
          f (θ τ) := (hfab (θ τ)).symm
      simpa [P, γ, h, Φ, Θ, hsum_eq] using hev
    have hh_cont : Continuous h := by
      have hΘ_cont : Continuous Θ := continuous_const.mul hω_cont
      have hθ_cont : Continuous θ := by dsimp [θ]; fun_prop
      have hf_cont : Continuous f := Real.continuous_of_isTrigPolyDegLE hf
      dsimp [h, Φ]
      fun_prop
    have hh_zero : h τStar = 0 := by
      dsimp [h, Φ, β₀]
      rw [add_sub_cancel, ← hsigma_eq τStar, hτStar_ω]
      change (R / (2 * (n : ℝ))) * Real.cos α₀ - g ω₀ = 0
      rw [show (R / (2 * (n : ℝ))) * Real.cos α₀ = (R * Real.cos α₀) / (2 * (n : ℝ)) by ring,
        hR_cos, mul_div_cancel_left₀ _ h2n_pos.ne', sub_self]
    have hh_deriv : HasDerivAt h 0 τStar := by
      have hg_diff : DifferentiableAt ℝ g ω₀ :=
        (differentiableOn_comp_sigmaMap_cos hab hba_lt.le hf ω₀ hω₀).differentiableAt
          (isOpen_Ioo.mem_nhds hω₀)
      have hg_comp : HasDerivAt (fun τ ↦ f (θ τ)) (deriv g ω₀ * ω' τStar) τStar := by
        have hg_at : HasDerivAt g (deriv g ω₀) (subOmega ρ τStar) := by
          rw [hτStar_ω]; exact hg_diff.hasDerivAt
        have h1 : HasDerivAt (fun τ ↦ g (subOmega ρ τ)) (deriv g ω₀ * ω' τStar) τStar :=
          hg_at.comp τStar (hω_deriv τStar)
        refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
        dsimp [g]; rw [hsigma_eq τ]
      have hcos_d : HasDerivAt (fun τ ↦ (R / (2 * (n : ℝ))) * Real.cos (Φ τ))
          ((R / (2 * (n : ℝ))) * (-Real.sin (Φ τStar) * (2 * (n : ℝ) * ω' τStar))) τStar :=
        (((hω_deriv τStar).const_mul (2 * (n : ℝ))).add_const β₀).cos.const_mul
          (R / (2 * (n : ℝ)))
      have hcos_val : (R / (2 * (n : ℝ))) *
          (-Real.sin (Φ τStar) * (2 * (n : ℝ) * ω' τStar)) =
          deriv g ω₀ * ω' τStar := by
        dsimp [Φ, β₀]; rw [add_sub_cancel]
        have h1 : (R / (2 * (n : ℝ))) * (-Real.sin α₀ * (2 * (n : ℝ) * ω' τStar)) =
            -(R * Real.sin α₀) * ω' τStar := by field_simp [h2n_pos.ne']
        rw [h1, hR_sin, neg_neg]
      simpa [h] using (hcos_d.congr_deriv hcos_val).fun_sub hg_comp
    have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (2 * (n : ℝ) * ω' τ) τ := fun τ ↦
      ((hω_deriv τ).const_mul (2 * (n : ℝ))).add_const β₀
    have hΦ_mono : StrictMono Φ := strictMono_of_deriv_pos fun τ ↦ by
      rw [(hΦ_deriv τ).deriv]; exact mul_pos h2n_pos (hω'_pos τ)
    have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr
      fun τ ↦ (hΦ_deriv τ).continuousAt
    have hΦ_per : ∀ τ : ℝ, Φ (τ + 2 * Real.pi) = Φ τ + 4 * (n : ℝ) * Real.pi := fun τ ↦ by
      have hω_per : subOmega ρ (τ + 2 * Real.pi) = subOmega ρ τ + 2 * Real.pi := by
        simp only [subOmega, Real.sin_add_two_pi, Real.cos_add_two_pi]; ring
      dsimp [Φ, Θ]; rw [hω_per]; ring
    have hΦ_surj : ∀ ψ : ℝ, ∃ τ : ℝ, Φ τ = ψ :=
      periodic_surjective_of_continuous hΦ_cont (by positivity) (by positivity) hΦ_per
    have hbdd_f : BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) :=
      (isCompact_Icc.image (Real.continuous_of_isTrigPolyDegLE hf).abs).bddAbove
    have hf_θ_bd : ∀ τ : ℝ, |f (θ τ)| ≤ M := fun τ ↦
      FiniteElement.abs_apply_le_supNormOn hbdd_f (hθ_mem τ)
    have hΦ_τStar : Φ τStar = α₀ := by dsimp [Φ, β₀]; ring
    rcases lt_or_gt_of_ne hα₀_ne_zero with hα₀_neg | hα₀_pos
    · exact false_of_phase_shift (shift := -1) hn hP_deg hγ_ne hγ_cont hΦ_mono hΦ_per hΦ_surj
        hM_lt_R2n hf_θ_bd rfl hh_cont hP_eq hh_zero hh_deriv (Or.inr rfl)
        (fun k ↦ by
          rw [show ((k : ℝ) + -1) * Real.pi = (k : ℝ) * Real.pi - Real.pi by ring,
            Real.cos_sub_pi, Real.cos_nat_mul_pi]
          ring)
        (by simpa [hΦ_τStar] using hα₀_neg_pi)
        (by simpa [hΦ_τStar] using hα₀_neg)
    · exact false_of_phase_shift (shift := 0) hn hP_deg hγ_ne hγ_cont hΦ_mono hΦ_per hΦ_surj
        hM_lt_R2n hf_θ_bd rfl hh_cont hP_eq hh_zero hh_deriv (Or.inl rfl)
        (fun k ↦ by simpa using Real.cos_nat_mul_pi k)
        (by simpa [hΦ_τStar] using hα₀_pos)
        (by simpa [hΦ_τStar] using hα₀_lt_pi)

/-- **Videnskii's Subperiodic Trigonometric Differential Inequality**: if $n \ge 1$, $a < b$,
$b - a < 2\pi$, and $f : \mathbb{R} \to \mathbb{R}$ is a real trigonometric polynomial of degree
at most $n$ with $M = \sup_{\theta \in [a, b]} \lvert f(\theta) \rvert$, then for
$g(\omega) = f(\sigma_{[a, b]}(\cos \omega))$ and every $\omega \in [0, \pi]$,
$$
  \bigl(2 n \, g(\omega)\bigr)^2 + \bigl(g'(\omega)\bigr)^2 \le (2 n \, M)^2.
$$ -/
theorem subperiodic_trig_diff_ineq {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hab : a < b)
    (hba : b - a < 2 * Real.pi) {f : ℝ → ℝ} (hf : Real.IsTrigPolyDegLE n f)
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) Real.pi) :
    ((2 * (n : ℝ)) * f (sigmaMap a b (Real.cos ω))) ^ 2 +
        (deriv (fun t : ℝ ↦ f (sigmaMap a b (Real.cos t))) ω) ^ 2 ≤
      ((2 * (n : ℝ)) * FiniteElement.supNormOn (Set.Icc a b) f) ^ 2 := by
  set M : ℝ := FiniteElement.supNormOn (Set.Icc a b) f
  have hM0 : 0 ≤ M := FiniteElement.supNormOn_nonneg f
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) :=
    (isCompact_Icc.image (Real.continuous_of_isTrigPolyDegLE hf).abs).bddAbove
  have hg_diff : Differentiable ℝ (fun t : ℝ ↦ f (sigmaMap a b (Real.cos t))) :=
    (Real.differentiable_of_isTrigPolyDegLE hf).comp (differentiable_sigmaMap_comp_cos hab hba)
  rcases eq_or_lt_of_le hω.1 with rfl | hω_pos
  · rw [deriv_comp_cos_zero (F := fun u ↦ f (sigmaMap a b u)) (hg_diff 0),
      zero_pow two_ne_zero, add_zero]
    exact sq_two_mul_le_of_abs_le hM0 (FiniteElement.abs_apply_le_supNormOn hbdd
      (sigmaMap_mem_Icc hab.le hba.le ⟨Real.neg_one_le_cos 0, Real.cos_le_one 0⟩))
  · rcases eq_or_lt_of_le hω.2 with rfl | hω_lt
    · rw [deriv_comp_cos_pi (F := fun u ↦ f (sigmaMap a b u)) (hg_diff Real.pi),
        zero_pow two_ne_zero, add_zero]
      exact sq_two_mul_le_of_abs_le hM0 (FiniteElement.abs_apply_le_supNormOn hbdd
        (sigmaMap_mem_Icc hab.le hba.le ⟨Real.neg_one_le_cos Real.pi, Real.cos_le_one Real.pi⟩))
    · exact subperiodic_trig_diff_ineq_lt hn hab hba hf ⟨hω_pos, hω_lt⟩

end VidenskiiInequality

end NumericalAnalysis

end
