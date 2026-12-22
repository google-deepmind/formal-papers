module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.Geometry.Sphere.Circle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar Unit Circle Harmonics, Chebyshev Zonal Kernels, and Circle Funk–Hecke Formula

Complements `PaperLib.Analysis.MvPolynomial.SphericalZonal` (which covers dimensions `3 ≤ n`)
on the planar unit circle $\mathbb{S}^1 \subset \mathbb{R}^2$
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`)
equipped with polar surface measure `volume.toSphere` and uniform probability law
`uniformSphereMeasure`.

## Main declarations

1. **Planar harmonic dimension and circular harmonics**:
   `finrank_harmonicSubmodule_fin_two` proves `Module.finrank ℝ (harmonicSubmodule (Fin 2) ℝ j) =
   if j = 0 then 1 else 2`, while `circularCosHarmonic j` ($u \mapsto T_j(u_0)$) and
   `circularSinHarmonic j` ($u \mapsto u_1 U_{j-1}(u_0)$) span
   `sphericalHarmonicSubmodule (Fin 2) j`.
2. **Chebyshev zonal harmonic identification**: `zonalHarmonic_fin_two_apply` identifies
   `zonalHarmonic j ξ η = (if j = 0 then 1 else 2) * (Polynomial.Chebyshev.T ℝ j).eval ⟪ξ, η⟫`.
3. **Circle integration and Funk–Hecke formula**: `integral_toSphere_fin_two_eq`,
   `integral_uniformSphereMeasure_fin_two_eq`, `integral_toSphere_funkHecke_fin_two`,
   `integral_toSphere_funkHecke_fin_two_weighted`,
   `integral_uniformSphereMeasure_funkHecke_fin_two`,
   and `integral_uniformSphereMeasure_funkHecke_fin_two_weighted`.
4. **Chebyshev orthogonality and nonnegative monomial expansion**:
   `integral_chebyshevT_cos_mul_eq`, `monomChebyshevCoeff`, `monomChebyshevCoeff_nonneg`,
   `monomChebyshevCoeff_pos`, `X_pow_eq_sum_chebyshevT`, and `pow_eq_sum_chebyshevT`.
5. **Non-vacuity witnesses**: `finrank_harmonicSubmodule_fin_two_witness`,
   `zonalHarmonic_fin_two_two_witness`, and `monomChebyshevCoeff_two_witness`.

## References

* Jaroslav Borodavka, Bruno Ebner, *A general maximal projection approach to uniformity testing
  on the hypersphere*, arXiv:2301.03482 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

local instance factTwoPiPosCircleZonal : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Planar harmonic dimension and circular harmonic basis -/

section PlanarHarmonicDimension

/-- Planar harmonic dimension: $\dim \mathcal{H}_j(\mathbb{R}^2) = 1$ for $j = 0$ and $2$ for
$j \ge 1$. -/
theorem finrank_harmonicSubmodule_fin_two (j : ℕ) :
    Module.finrank ℝ (harmonicSubmodule (Fin 2) ℝ j) = if j = 0 then 1 else 2 := by
  have hmult (k : ℕ) : (2 : ℕ).multichoose k = k + 1 := by
    rw [Nat.multichoose_eq, show 2 + k - 1 = k + 1 by omega, Nat.choose_succ_self_right]
  rcases j with _ | _ | e
  · simp [finrank_harmonicSubmodule_of_le_one]
  · simp [finrank_harmonicSubmodule_of_le_one]
  · rw [finrank_harmonicSubmodule_add_two, Fintype.card_fin, hmult (e + 2), hmult e]
    simp

/-- Degree-`j` cosine circular harmonic $u \mapsto T_j(u_0)$ on $\mathbb{S}^1 \subset \mathbb{R}^2$.
-/
def circularCosHarmonic (j : ℕ) : C(𝕊 2, ℝ) :=
  ⟨fun u ↦ (Polynomial.Chebyshev.T ℝ j).eval ((u : 𝔼 2) 0), by fun_prop⟩

/-- Definitional unfolding of `MvPolynomial.circularCosHarmonic`. -/
theorem circularCosHarmonic_def (j : ℕ) :
    circularCosHarmonic j =
      ⟨fun u ↦ (Polynomial.Chebyshev.T ℝ j).eval ((u : 𝔼 2) 0), by fun_prop⟩ := rfl

/-- Pointwise evaluation of `MvPolynomial.circularCosHarmonic`. -/
@[simp, grind =]
theorem circularCosHarmonic_apply (j : ℕ) (u : 𝕊 2) :
    circularCosHarmonic j u = (Polynomial.Chebyshev.T ℝ j).eval ((u : 𝔼 2) 0) := rfl

/-- Degree-`j` sine circular harmonic $u \mapsto u_1 U_{j-1}(u_0)$ (`0` at `j = 0`) on
$\mathbb{S}^1 \subset \mathbb{R}^2$. -/
def circularSinHarmonic (j : ℕ) : C(𝕊 2, ℝ) :=
  if j = 0 then 0 else
    ⟨fun u ↦ (u : 𝔼 2) 1 * (Polynomial.Chebyshev.U ℝ ((j - 1 : ℕ) : ℤ)).eval ((u : 𝔼 2) 0),
      by fun_prop⟩

/-- Definitional unfolding of `MvPolynomial.circularSinHarmonic`. -/
theorem circularSinHarmonic_def (j : ℕ) :
    circularSinHarmonic j =
      if j = 0 then 0 else
        ⟨fun u ↦ (u : 𝔼 2) 1 * (Polynomial.Chebyshev.U ℝ ((j - 1 : ℕ) : ℤ)).eval ((u : 𝔼 2) 0),
          by fun_prop⟩ := rfl

/-- Pointwise evaluation of `MvPolynomial.circularSinHarmonic`. -/
@[simp, grind =]
theorem circularSinHarmonic_apply (j : ℕ) (u : 𝕊 2) :
    circularSinHarmonic j u =
      if j = 0 then 0 else
        (u : 𝔼 2) 1 * (Polynomial.Chebyshev.U ℝ ((j - 1 : ℕ) : ℤ)).eval ((u : 𝔼 2) 0) := by
  by_cases hj : j = 0 <;> simp [circularSinHarmonic, hj]

/-- Trigonometric evaluation of `circularCosHarmonic`: `C_j(cos θ, sin θ) = cos (j * θ)`. -/
theorem circularCosHarmonic_circleSphereHomeomorph (j : ℕ) (θ : ℝ) :
    circularCosHarmonic j (circleSphereHomeomorph θ) = Real.cos ((j : ℝ) * θ) := by
  rw [circularCosHarmonic_apply, circleSphereHomeomorph_coe]
  simp [Polynomial.Chebyshev.T_real_cos]

/-- Trigonometric evaluation of `circularSinHarmonic`: `S_j(cos θ, sin θ) = sin (j * θ)`. -/
theorem circularSinHarmonic_circleSphereHomeomorph (j : ℕ) (θ : ℝ) :
    circularSinHarmonic j (circleSphereHomeomorph θ) = Real.sin ((j : ℝ) * θ) := by
  rw [circularSinHarmonic_apply, circleSphereHomeomorph_coe]
  rcases j with _ | k
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero, Nat.add_sub_cancel]
    rw [mul_comm, Polynomial.Chebyshev.U_real_cos θ (k : ℤ)]
    push_cast; ring

private noncomputable def reMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ p.support, monomial s (p.coeff s).re

private noncomputable def imMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ s ∈ p.support, monomial s (p.coeff s).im

private lemma coeff_reMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) (s : σ →₀ ℕ) :
    (reMvPoly p).coeff s = (p.coeff s).re := by
  classical
  rw [reMvPoly, coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq]
  by_cases hs : s ∈ p.support
  · simp [hs]
  · simp [hs, notMem_support_iff.mp hs]

private lemma coeff_imMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) (s : σ →₀ ℕ) :
    (imMvPoly p).coeff s = (p.coeff s).im := by
  classical
  rw [imMvPoly, coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq]
  by_cases hs : s ∈ p.support
  · simp [hs]
  · simp [hs, notMem_support_iff.mp hs]

private lemma eval_reMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (reMvPoly p) = (eval (fun i ↦ (x i : ℂ)) p).re := by
  classical
  rw [reMvPoly, map_sum, eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod : (∏ i ∈ s.support, (x i : ℂ) ^ s i) = ((s.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    rw [Finsupp.prod]
    push_cast
    rfl
  rw [eval_monomial, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

private lemma eval_imMvPoly {σ : Type*} (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    eval x (imMvPoly p) = (eval (fun i ↦ (x i : ℂ)) p).im := by
  classical
  rw [imMvPoly, map_sum, eval_eq, Complex.im_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod : (∏ i ∈ s.support, (x i : ℂ) ^ s i) = ((s.prod fun i e ↦ x i ^ e : ℝ) : ℂ) := by
    rw [Finsupp.prod]
    push_cast
    rfl
  rw [eval_monomial, hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add]

private lemma pderiv_reMvPoly {σ : Type*} (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i (reMvPoly p) = reMvPoly (pderiv i p) := by
  ext s
  rw [coeff_reMvPoly, coeff_pderiv, coeff_pderiv, coeff_reMvPoly]
  simp

private lemma pderiv_imMvPoly {σ : Type*} (i : σ) (p : MvPolynomial σ ℂ) :
    pderiv i (imMvPoly p) = imMvPoly (pderiv i p) := by
  ext s
  rw [coeff_imMvPoly, coeff_pderiv, coeff_pderiv, coeff_imMvPoly]
  simp

private lemma isHomogeneous_reMvPoly {σ : Type*} {d : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous d) : (reMvPoly p).IsHomogeneous d := fun s hs ↦
  hp fun h0 ↦ hs (by rw [coeff_reMvPoly, h0]; simp)

private lemma isHomogeneous_imMvPoly {σ : Type*} {d : ℕ} {p : MvPolynomial σ ℂ}
    (hp : p.IsHomogeneous d) : (imMvPoly p).IsHomogeneous d := fun s hs ↦
  hp fun h0 ↦ hs (by rw [coeff_imMvPoly, h0]; simp)

private lemma laplacian_reMvPoly {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ}
    (hp : laplacian p = 0) : laplacian (reMvPoly p) = 0 := by
  ext s
  rw [laplacian_apply, coeff_sum]
  simp_rw [pderiv_reMvPoly, coeff_reMvPoly]
  rw [← Complex.re_sum, ← coeff_sum, ← laplacian_apply, hp]
  simp

private lemma laplacian_imMvPoly {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℂ}
    (hp : laplacian p = 0) : laplacian (imMvPoly p) = 0 := by
  ext s
  rw [laplacian_apply, coeff_sum]
  simp_rw [pderiv_imMvPoly, coeff_imMvPoly]
  rw [← Complex.im_sum, ← coeff_sum, ← laplacian_apply, hp]
  simp

private noncomputable def holomPlaneLinear : MvPolynomial (Fin 2) ℂ :=
  X 0 + C Complex.I * X 1

private lemma holomPlaneLinear_pow_mem_harmonicSubmodule (j : ℕ) :
    holomPlaneLinear ^ j ∈ harmonicSubmodule (Fin 2) ℂ j := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · have hz : holomPlaneLinear.IsHomogeneous 1 :=
      (isHomogeneous_X ℂ (0 : Fin 2)).add ((isHomogeneous_C (Fin 2) Complex.I).mul
        (isHomogeneous_X ℂ (1 : Fin 2)))
    simpa using hz.pow j
  · have hZ0 : pderiv (0 : Fin 2) holomPlaneLinear = 1 := by simp [holomPlaneLinear]
    have hZ1 : pderiv (1 : Fin 2) holomPlaneLinear = C Complex.I := by simp [holomPlaneLinear]
    have hp0 (k : ℕ) : pderiv (0 : Fin 2) (holomPlaneLinear ^ k) =
        (k : MvPolynomial (Fin 2) ℂ) * holomPlaneLinear ^ (k - 1) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Derivation.leibniz_pow, hZ0, smul_eq_mul, mul_one, nsmul_eq_mul,
          Nat.add_sub_cancel]
    have hp1 (k : ℕ) : pderiv (1 : Fin 2) (holomPlaneLinear ^ k) =
        C Complex.I * ((k : MvPolynomial (Fin 2) ℂ) * holomPlaneLinear ^ (k - 1)) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Derivation.leibniz_pow, hZ1, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        push_cast; ring
    have hnat (i : Fin 2) (m : ℕ) : pderiv i (m : MvPolynomial (Fin 2) ℂ) = 0 :=
      (pderiv i).map_natCast m
    rw [laplacian_apply, Fin.sum_univ_two, hp0, hp1, pderiv_mul, hnat, zero_mul, zero_add,
      pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_mul, hnat, zero_mul, zero_add, hp0, hp1]
    have hI2 : C Complex.I * C Complex.I = (-1 : MvPolynomial (Fin 2) ℂ) := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination ((j : MvPolynomial (Fin 2) ℂ) * ((j - 1 : ℕ) : MvPolynomial (Fin 2) ℂ) *
      holomPlaneLinear ^ (j - 1 - 1)) * hI2

private lemma eval_holomPlaneLinear_pow_circleSphereHomeomorph (j : ℕ) (θ : ℝ) :
    eval (fun i ↦ ((circleSphereHomeomorph θ : 𝔼 2) i : ℂ)) (holomPlaneLinear ^ j) =
      (Real.cos ((j : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((j : ℝ) * θ) : ℂ) := by
  rw [map_pow, holomPlaneLinear, map_add, map_mul, eval_X, eval_C, eval_X,
    circleSphereHomeomorph_coe]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) = Complex.exp (θ * Complex.I) by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring,
    ← Complex.exp_natCast_mul, show (j : ℂ) * ((θ : ℂ) * Complex.I) = (((j : ℝ) * θ : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Every cosine circular harmonic `circularCosHarmonic j` belongs to
`sphericalHarmonicSubmodule (Fin 2) j`. -/
theorem circularCosHarmonic_mem_sphericalHarmonicSubmodule (j : ℕ) :
    circularCosHarmonic j ∈ sphericalHarmonicSubmodule (Fin 2) j := by
  have hmem := holomPlaneLinear_pow_mem_harmonicSubmodule j
  obtain ⟨hhom, hlap⟩ := mem_harmonicSubmodule_iff.mp hmem
  refine mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨reMvPoly (holomPlaneLinear ^ j),
      mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_reMvPoly hhom, laplacian_reMvPoly hlap⟩, ?_⟩
  ext u
  obtain ⟨α, rfl⟩ := circleSphereHomeomorph.surjective u
  induction α using QuotientAddGroup.induction_on with | H θ =>
  rw [sphereEval_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [eval_reMvPoly, eval_holomPlaneLinear_pow_circleSphereHomeomorph,
    circularCosHarmonic_circleSphereHomeomorph]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im]
  ring

/-- Every sine circular harmonic `circularSinHarmonic j` belongs to
`sphericalHarmonicSubmodule (Fin 2) j`. -/
theorem circularSinHarmonic_mem_sphericalHarmonicSubmodule (j : ℕ) :
    circularSinHarmonic j ∈ sphericalHarmonicSubmodule (Fin 2) j := by
  have hmem := holomPlaneLinear_pow_mem_harmonicSubmodule j
  obtain ⟨hhom, hlap⟩ := mem_harmonicSubmodule_iff.mp hmem
  refine mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨imMvPoly (holomPlaneLinear ^ j),
      mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_imMvPoly hhom, laplacian_imMvPoly hlap⟩, ?_⟩
  ext u
  obtain ⟨α, rfl⟩ := circleSphereHomeomorph.surjective u
  induction α using QuotientAddGroup.induction_on with | H θ =>
  rw [sphereEval_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [eval_imMvPoly, eval_holomPlaneLinear_pow_circleSphereHomeomorph,
    circularSinHarmonic_circleSphereHomeomorph]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    Complex.I_im]
  ring

/-- Spanning characterization of `sphericalHarmonicSubmodule (Fin 2) j`: every planar degree-`j`
spherical harmonic is a linear combination
`a • circularCosHarmonic j + b • circularSinHarmonic j`. -/
theorem mem_sphericalHarmonicSubmodule_fin_two_iff {j : ℕ} {Y : C(𝕊 2, ℝ)} :
    Y ∈ sphericalHarmonicSubmodule (Fin 2) j ↔
      ∃ a b : ℝ, Y = a • circularCosHarmonic j + b • circularSinHarmonic j := by
  constructor
  · intro hY
    rcases eq_or_ne j 0 with rfl | hj
    · refine ⟨Y (circleSphereHomeomorph 0), 0, ?_⟩
      have hdim : Module.finrank ℝ (sphericalHarmonicSubmodule (Fin 2) 0) = 1 := by
        rw [finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_fin_two]; simp
      have hne : (⟨circularCosHarmonic 0, circularCosHarmonic_mem_sphericalHarmonicSubmodule 0⟩ :
          sphericalHarmonicSubmodule (Fin 2) 0) ≠ 0 := by
        intro h0
        have hev := congrArg (fun f : sphericalHarmonicSubmodule (Fin 2) 0 ↦
          (f : C(𝕊 2, ℝ)) (circleSphereHomeomorph 0)) h0
        simp at hev
      obtain ⟨c, hc⟩ := finrank_eq_one_iff_of_ne_zero' _ hne |>.mp hdim ⟨Y, hY⟩
      have hY0 : c = Y (circleSphereHomeomorph 0) := by
        have := congrArg (fun f : sphericalHarmonicSubmodule (Fin 2) 0 ↦
          (f : C(𝕊 2, ℝ)) (circleSphereHomeomorph 0)) hc
        simpa using this
      rw [← hY0]
      simpa using congrArg Subtype.val hc.symm
    · have hdim : Module.finrank ℝ (sphericalHarmonicSubmodule (Fin 2) j) = 2 := by
        rw [finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_fin_two]
        simp [hj]
      let v : Fin 2 → sphericalHarmonicSubmodule (Fin 2) j :=
        ![⟨circularCosHarmonic j, circularCosHarmonic_mem_sphericalHarmonicSubmodule j⟩,
          ⟨circularSinHarmonic j, circularSinHarmonic_mem_sphericalHarmonicSubmodule j⟩]
      have hli : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have h0 := congrArg (fun f : sphericalHarmonicSubmodule (Fin 2) j ↦
          (f : C(𝕊 2, ℝ)) (circleSphereHomeomorph ((0 : ℝ) : AddCircle (2 * Real.pi)))) hc
        have h1 := congrArg (fun f : sphericalHarmonicSubmodule (Fin 2) j ↦
          (f : C(𝕊 2, ℝ))
            (circleSphereHomeomorph ((Real.pi / (2 * (j : ℝ)) : ℝ) : AddCircle (2 * Real.pi)))) hc
        simp only [Fin.sum_univ_two, Submodule.coe_add, add_apply,
          Submodule.coe_smul_of_tower, smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
          zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          circularCosHarmonic_circleSphereHomeomorph, circularSinHarmonic_circleSphereHomeomorph,
          mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at h0 h1
        have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
        rw [show (j : ℝ) * (Real.pi / (2 * (j : ℝ))) = Real.pi / 2 by field_simp [hjr],
          Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at h1
        fin_cases i <;> assumption
      have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim])
      have hmem : (⟨Y, hY⟩ : sphericalHarmonicSubmodule (Fin 2) j) ∈
          Submodule.span ℝ (Set.range v) :=
        hspan ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      refine ⟨c 0, c 1, ?_⟩
      have hv := congrArg Subtype.val hc
      simpa [v, Fin.sum_univ_two] using hv.symm
  · rintro ⟨a, b, rfl⟩
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (circularCosHarmonic_mem_sphericalHarmonicSubmodule j))
      (Submodule.smul_mem _ _ (circularSinHarmonic_mem_sphericalHarmonicSubmodule j))

end PlanarHarmonicDimension

/-! ### Section 2: Circle integrals and Chebyshev zonal harmonic identification -/

section CircleIntegralAndZonal

/-- Polar surface integral on $\mathbb{S}^1 \subset \mathbb{R}^2$ equals the `[0, 2π]`
arc-length integral along `TauCeti.circleSphereHomeomorph`. -/
theorem integral_toSphere_fin_two_eq (f : 𝕊 2 → ℝ) :
    ∫ y : 𝕊 2, f y ∂(σₛ 2) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleSphereHomeomorph θ) := by
  rw [toSphere_eq_smul_uniformSphereMeasure (by omega), sphereSurfaceArea_two,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← map_circleSphereHomeomorph_haarAddCircle,
    circleSphereHomeomorph.measurableEmbedding.integral_map,
    AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]

/-- Uniform probability integral on $\mathbb{S}^1 \subset \mathbb{R}^2$ equals `(2 * π)⁻¹`
times the `[0, 2π]` arc-length integral along `TauCeti.circleSphereHomeomorph`. -/
theorem integral_uniformSphereMeasure_fin_two_eq (f : 𝕊 2 → ℝ) :
    ∫ y : 𝕊 2, f y ∂uniformSphereMeasure (𝔼 2) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleSphereHomeomorph θ) := by
  rw [← map_circleSphereHomeomorph_haarAddCircle,
    circleSphereHomeomorph.measurableEmbedding.integral_map,
    AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]

private lemma integral_cos_mul_cos_two_pi {j : ℕ} (hj : j ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * θ) * Real.cos ((j : ℝ) * θ) = Real.pi := by
  have hfun : (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) =
      fun θ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * (j : ℝ) * θ) := by
    ext θ; rw [mul_assoc, Real.cos_two_mul]; ring
  rw [hfun, intervalIntegral.integral_add (intervalIntegrable_const)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        (1 / 2 : ℝ) * Real.cos (2 * (j : ℝ) * θ)).intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
  have hsin : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * (j : ℝ) * θ) = 0 := by
    have hjr : 2 * (j : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left Real.cos hjr, mul_zero, integral_cos,
      show 2 * (j : ℝ) * (2 * Real.pi) = ((2 * (2 * j) : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, Real.sin_zero, sub_zero, smul_zero]
  rw [hsin, mul_zero, add_zero]; ring

private lemma integral_sin_mul_sin_two_pi {j : ℕ} (hj : j ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ) = Real.pi := by
  have hfun : (fun θ : ℝ ↦ Real.sin ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) =
      fun θ ↦ (1 : ℝ) - Real.cos ((j : ℝ) * θ) * Real.cos ((j : ℝ) * θ) := by
    ext θ; linear_combination Real.sin_sq_add_cos_sq ((j : ℝ) * θ)
  have hcont : Continuous fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * Real.cos ((j : ℝ) * θ) := by
    fun_prop
  rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_cos_mul_cos_two_pi hj]
  ring

private lemma integral_cos_mul_sin_two_pi (j : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ) = 0 := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · have hfun : (fun θ : ℝ ↦ Real.cos ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) =
        fun θ ↦ (1 / 2 : ℝ) * Real.sin (2 * (j : ℝ) * θ) := by
      ext θ; rw [mul_assoc, Real.sin_two_mul]; ring
    have hjr : 2 * (j : ℝ) ≠ 0 := by positivity
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left Real.sin hjr, mul_zero, integral_sin, Real.cos_zero,
      show 2 * (j : ℝ) * (2 * Real.pi) = ((2 * (2 * j) : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi, show (-1 : ℝ) ^ (2 * (2 * j)) = 1 by
        rw [pow_mul, neg_one_sq, one_pow], sub_self, smul_zero, mul_zero]

/-- **Chebyshev zonal harmonic identification on $\mathbb{S}^1 \subset \mathbb{R}^2$**:
for every `j : ℕ` and `ξ, η ∈ S¹`,
`zonalHarmonic j ξ η = (if j = 0 then 1 else 2) * T_j(⟪ξ, η⟫)`. -/
theorem zonalHarmonic_fin_two_apply (j : ℕ) (ξ η : 𝕊 2) :
    (zonalHarmonic j ξ : C(𝕊 2, ℝ)) η =
      (if j = 0 then 1 else 2) *
        (Polynomial.Chebyshev.T ℝ j).eval ⟪(ξ : 𝔼 2), (η : 𝔼 2)⟫ := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [zonalHarmonic_zero]
  · simp only [hj, ↓reduceIte]
    let Zcand : C(𝕊 2, ℝ) :=
      (2 * circularCosHarmonic j ξ) • circularCosHarmonic j +
        (2 * circularSinHarmonic j ξ) • circularSinHarmonic j
    have hZ_mem : Zcand ∈ sphericalHarmonicSubmodule (Fin 2) j :=
      mem_sphericalHarmonicSubmodule_fin_two_iff.mpr ⟨_, _, rfl⟩
    have hZ_val (u : 𝕊 2) :
        Zcand u = 2 * (Polynomial.Chebyshev.T ℝ j).eval ⟪(ξ : 𝔼 2), (u : 𝔼 2)⟫ := by
      obtain ⟨α, rfl⟩ := circleSphereHomeomorph.surjective ξ
      obtain ⟨β, rfl⟩ := circleSphereHomeomorph.surjective u
      induction α using QuotientAddGroup.induction_on with | H a =>
      induction β using QuotientAddGroup.induction_on with | H b =>
      rw [inner_circleSphereHomeomorph, ← AddCircle.coe_sub, Function.Periodic.lift_coe,
        Polynomial.Chebyshev.T_real_cos]
      simp only [Zcand, add_apply, smul_apply, smul_eq_mul,
        circularCosHarmonic_circleSphereHomeomorph, circularSinHarmonic_circleSphereHomeomorph,
        Int.cast_natCast]
      rw [show (j : ℝ) * (b - a) = (j : ℝ) * b - (j : ℝ) * a by ring, Real.cos_sub]
      ring
    suffices hEq : (⟨Zcand, hZ_mem⟩ : sphericalHarmonicSubmodule (Fin 2) j) = zonalHarmonic j ξ by
      rw [← congrArg (fun f : sphericalHarmonicSubmodule (Fin 2) j ↦ (f : C(𝕊 2, ℝ)) η) hEq,
        hZ_val η]
    refine eq_zonalHarmonic_of_forall_integral_mul_eq fun Y ↦ ?_
    obtain ⟨a, b, hY⟩ := mem_sphericalHarmonicSubmodule_fin_two_iff.mp Y.property
    have hY_apply (u : 𝕊 2) :
        (Y : C(𝕊 2, ℝ)) u = a * circularCosHarmonic j u + b * circularSinHarmonic j u := by
      rw [hY]; rfl
    rw [integral_uniformSphereMeasure_fin_two_eq]
    have hfun : (fun θ : ℝ ↦ Zcand (circleSphereHomeomorph θ) *
          (Y : C(𝕊 2, ℝ)) (circleSphereHomeomorph θ)) =
        fun θ ↦ (2 * circularCosHarmonic j ξ * a) *
            (Real.cos ((j : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) +
          (2 * circularSinHarmonic j ξ * b) *
            (Real.sin ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) +
          (2 * circularCosHarmonic j ξ * b + 2 * circularSinHarmonic j ξ * a) *
            (Real.cos ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) := by
      ext θ
      have hZc : Zcand (circleSphereHomeomorph θ) =
          (2 * circularCosHarmonic j ξ) * Real.cos ((j : ℝ) * θ) +
            (2 * circularSinHarmonic j ξ) * Real.sin ((j : ℝ) * θ) := by
        simp only [Zcand, add_apply, smul_apply, smul_eq_mul,
          circularCosHarmonic_circleSphereHomeomorph, circularSinHarmonic_circleSphereHomeomorph]
      rw [hZc, hY_apply]
      simp only [circularCosHarmonic_circleSphereHomeomorph,
        circularSinHarmonic_circleSphereHomeomorph]
      ring
    simp_rw [hfun]
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (2 * circularCosHarmonic j ξ * a) *
        (Real.cos ((j : ℝ) * θ) * Real.cos ((j : ℝ) * θ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (2 * circularSinHarmonic j ξ * b) *
        (Real.sin ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ ↦
        (2 * circularCosHarmonic j ξ * b + 2 * circularSinHarmonic j ξ * a) *
          (Real.cos ((j : ℝ) * θ) * Real.sin ((j : ℝ) * θ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_mul_cos_two_pi hj,
      integral_sin_mul_sin_two_pi hj, integral_cos_mul_sin_two_pi, mul_zero, add_zero, hY_apply ξ]
    field_simp [Real.pi_pos.ne']

end CircleIntegralAndZonal

/-! ### Section 3: Circle Funk–Hecke formula and Chebyshev orthogonality -/

section CircleFunkHeckeAndOrthogonality

private lemma integral_even_neg_pi_to_pi {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (heven : ∀ θ : ℝ, f (-θ) = f θ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
  have h1 : IntervalIntegrable f volume (-Real.pi) 0 := hf_int.mono_set (by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc le_rfl Real.pi_pos.le)
  have h2 : IntervalIntegrable f volume 0 Real.pi := hf_int.mono_set (by
    rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ θ in (-Real.pi)..0, f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    conv_lhs => rw [← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ heven θ
  rw [hneg, two_mul]

private lemma integral_odd_neg_pi_to_pi {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-Real.pi) Real.pi)
    (hodd : ∀ θ : ℝ, f (-θ) = -f θ) :
    ∫ θ in (-Real.pi)..Real.pi, f θ = 0 := by
  have h1 : IntervalIntegrable f volume (-Real.pi) 0 := hf_int.mono_set (by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc le_rfl Real.pi_pos.le)
  have h2 : IntervalIntegrable f volume 0 Real.pi := hf_int.mono_set (by
    rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact Set.Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ θ in (-Real.pi)..0, f θ = -∫ θ in (0 : ℝ)..Real.pi, f θ := by
    conv_lhs => rw [← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg]
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ ↦ hodd θ
  linarith

/-- **Circle Funk–Hecke formula (`volume.toSphere`)**: for every `g` continuous on `[-1, 1]`,
`ξ ∈ S¹`, and degree-`j` circular harmonic `Y ∈ sphericalHarmonicSubmodule (Fin 2) j`,
$$\int_{S^1} g(\langle \xi, y \rangle)\,Y(y)\,d\sigma(y)
  = \Bigl(2 \int_0^\pi g(\cos\theta)\,T_j(\cos\theta)\,d\theta\Bigr) Y(\xi).$$ -/
theorem integral_toSphere_funkHecke_fin_two {j : ℕ} (ξ : 𝕊 2) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (Y : sphericalHarmonicSubmodule (Fin 2) j) :
    ∫ y : 𝕊 2, g ⟪(ξ : 𝔼 2), (y : 𝔼 2)⟫ * (Y : C(𝕊 2, ℝ)) y ∂(σₛ 2) =
      (2 * ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ)) *
        (Y : C(𝕊 2, ℝ)) ξ := by
  obtain ⟨α, rfl⟩ := circleSphereHomeomorph.surjective ξ
  induction α using QuotientAddGroup.induction_on with | H a =>
  obtain ⟨c₁, c₂, hY⟩ := mem_sphericalHarmonicSubmodule_fin_two_iff.mp Y.property
  have hY_apply (u : 𝕊 2) :
      (Y : C(𝕊 2, ℝ)) u = c₁ * circularCosHarmonic j u + c₂ * circularSinHarmonic j u := by
    rw [hY]; rfl
  let F : 𝕊 2 → ℝ := fun y ↦
    g ⟪(circleSphereHomeomorph (a : AddCircle (2 * Real.pi)) : 𝔼 2), (y : 𝔼 2)⟫ *
      (Y : C(𝕊 2, ℝ)) y
  rw [toSphere_eq_smul_uniformSphereMeasure (by omega), sphereSurfaceArea_two,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← map_circleSphereHomeomorph_haarAddCircle,
    circleSphereHomeomorph.measurableEmbedding.integral_map]
  change (2 * Real.pi) *
      ∫ θ : AddCircle (2 * Real.pi), F (circleSphereHomeomorph θ) ∂AddCircle.haarAddCircle = _
  rw [← integral_add_left_eq_self (μ := AddCircle.haarAddCircle)
      (fun θ : AddCircle (2 * Real.pi) ↦ F (circleSphereHomeomorph θ))
      (a : AddCircle (2 * Real.pi)),
    AddCircle.integral_haarAddCircle, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  let A : ℝ := (Y : C(𝕊 2, ℝ)) (circleSphereHomeomorph (a : AddCircle (2 * Real.pi)))
  let B : ℝ := c₂ * Real.cos ((j : ℝ) * a) - c₁ * Real.sin ((j : ℝ) * a)
  have hF_eval (ψ : ℝ) :
      F (circleSphereHomeomorph ((a : AddCircle (2 * Real.pi)) + (ψ : AddCircle (2 * Real.pi)))) =
        A * (g (Real.cos ψ) * Real.cos ((j : ℝ) * ψ)) +
        B * (g (Real.cos ψ) * Real.sin ((j : ℝ) * ψ)) := by
    dsimp only [F]
    rw [← AddCircle.coe_add, inner_circleSphereHomeomorph, ← AddCircle.coe_sub,
      show a + ψ - a = ψ by ring, Function.Periodic.lift_coe, hY_apply,
      circularCosHarmonic_circleSphereHomeomorph, circularSinHarmonic_circleSphereHomeomorph]
    have hA : A = c₁ * Real.cos ((j : ℝ) * a) + c₂ * Real.sin ((j : ℝ) * a) := by
      dsimp only [A]; rw [hY_apply, circularCosHarmonic_circleSphereHomeomorph,
        circularSinHarmonic_circleSphereHomeomorph]
    rw [hA, show (j : ℝ) * (a + ψ) = (j : ℝ) * a + (j : ℝ) * ψ by ring,
      Real.cos_add, Real.sin_add]
    dsimp only [B]; ring
  have hcont_cos : Continuous (fun ψ : ℝ ↦ g (Real.cos ψ) * Real.cos ((j : ℝ) * ψ)) :=
    (hg.comp_continuous Real.continuous_cos fun ψ ↦
      ⟨Real.neg_one_le_cos ψ, Real.cos_le_one ψ⟩).mul (by fun_prop)
  have hcont_sin : Continuous (fun ψ : ℝ ↦ g (Real.cos ψ) * Real.sin ((j : ℝ) * ψ)) :=
    (hg.comp_continuous Real.continuous_cos fun ψ ↦
      ⟨Real.neg_one_le_cos ψ, Real.cos_le_one ψ⟩).mul (by fun_prop)
  have heq : (∫ ψ in (-Real.pi)..Real.pi,
      F (circleSphereHomeomorph ((a : AddCircle (2 * Real.pi)) +
        (ψ : AddCircle (2 * Real.pi))))) =
      ∫ ψ in (-Real.pi)..Real.pi, (A * (g (Real.cos ψ) * Real.cos ((j : ℝ) * ψ)) +
        B * (g (Real.cos ψ) * Real.sin ((j : ℝ) * ψ))) :=
    intervalIntegral.integral_congr fun ψ _ ↦ hF_eval ψ
  rw [heq, intervalIntegral.integral_add
      ((hcont_cos.const_mul A).intervalIntegrable _ _)
      ((hcont_sin.const_mul B).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_even_neg_pi_to_pi (hcont_cos.intervalIntegrable _ _)
      (fun ψ ↦ by simp [Real.cos_neg]),
    integral_odd_neg_pi_to_pi (hcont_sin.intervalIntegrable _ _)
      (fun ψ ↦ by simp [Real.cos_neg, Real.sin_neg]),
    mul_zero, add_zero]
  have hT : ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.cos ((j : ℝ) * θ) =
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [Polynomial.Chebyshev.T_real_cos]; simp
  rw [hT]; dsimp only [A]; ring

/-- **Circle Funk–Hecke formula (`uniformSphereMeasure`)**:
$$\int_{S^1} g(\langle \xi, y \rangle)\,Y(y)\,d\sigma_1(y)
  = \Bigl(\pi^{-1} \int_0^\pi g(\cos\theta)\,T_j(\cos\theta)\,d\theta\Bigr) Y(\xi).$$ -/
theorem integral_uniformSphereMeasure_funkHecke_fin_two {j : ℕ} (ξ : 𝕊 2) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (Y : sphericalHarmonicSubmodule (Fin 2) j) :
    ∫ y : 𝕊 2, g ⟪(ξ : 𝔼 2), (y : 𝔼 2)⟫ * (Y : C(𝕊 2, ℝ)) y ∂uniformSphereMeasure (𝔼 2) =
      ((Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        g (Real.cos θ) * (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ)) *
        (Y : C(𝕊 2, ℝ)) ξ := by
  have h := integral_toSphere_funkHecke_fin_two ξ hg Y
  rw [toSphere_eq_smul_uniformSphereMeasure (by omega), sphereSurfaceArea_two,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at h
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  calc ∫ y : 𝕊 2, g ⟪(ξ : 𝔼 2), (y : 𝔼 2)⟫ * (Y : C(𝕊 2, ℝ)) y ∂uniformSphereMeasure (𝔼 2)
    _ = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ∫ y : 𝕊 2, g ⟪(ξ : 𝔼 2), (y : 𝔼 2)⟫ *
          (Y : C(𝕊 2, ℝ)) y ∂uniformSphereMeasure (𝔼 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
    _ = (2 * Real.pi)⁻¹ * ((2 * ∫ θ in (0 : ℝ)..Real.pi,
          g (Real.cos θ) * (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ)) *
          (Y : C(𝕊 2, ℝ)) ξ) := by rw [h]
    _ = ((Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
          g (Real.cos θ) * (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ)) *
          (Y : C(𝕊 2, ℝ)) ξ := by field_simp [Real.pi_pos.ne']

private lemma integral_cos_eq_integral_rpow_weight (f : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) =
      ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (-(1 : ℝ) / 2) := by
  rw [← Polynomial.Chebyshev.integral_measureT_eq_integral_cos,
    Polynomial.Chebyshev.integral_measureT]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hnn]
  ring_nf

/-- **Circle Funk–Hecke formula (`volume.toSphere`, Chebyshev-weighted `[-1, 1]` form)**:
$$\int_{S^1} g(\langle \xi, y \rangle)\,Y(y)\,d\sigma(y)
  = \Bigl(2 \int_{-1}^1 g(t)\,T_j(t)\,(1 - t^2)^{-1/2}\,dt\Bigr) Y(\xi).$$ -/
theorem integral_toSphere_funkHecke_fin_two_weighted {j : ℕ} (ξ : 𝕊 2) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (Y : sphericalHarmonicSubmodule (Fin 2) j) :
    ∫ y : 𝕊 2, g ⟪(ξ : 𝔼 2), (y : 𝔼 2)⟫ * (Y : C(𝕊 2, ℝ)) y ∂(σₛ 2) =
      (2 * ∫ t in (-1 : ℝ)..1,
        g t * (Polynomial.Chebyshev.T ℝ j).eval t * (1 - t ^ 2) ^ (-(1 : ℝ) / 2)) *
        (Y : C(𝕊 2, ℝ)) ξ := by
  rw [integral_toSphere_funkHecke_fin_two ξ hg Y,
    integral_cos_eq_integral_rpow_weight (fun t ↦ g t * (Polynomial.Chebyshev.T ℝ j).eval t)]

/-- **Circle Funk–Hecke formula (`uniformSphereMeasure`, Chebyshev-weighted `[-1, 1]` form)**:
$$\int_{S^1} g(\langle \xi, y \rangle)\,Y(y)\,d\sigma_1(y)
  = \Bigl(\pi^{-1} \int_{-1}^1 g(t)\,T_j(t)\,(1 - t^2)^{-1/2}\,dt\Bigr) Y(\xi).$$ -/
theorem integral_uniformSphereMeasure_funkHecke_fin_two_weighted {j : ℕ} (ξ : 𝕊 2) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (Y : sphericalHarmonicSubmodule (Fin 2) j) :
    ∫ y : 𝕊 2, g ⟪(ξ : 𝔼 2), (y : 𝔼 2)⟫ * (Y : C(𝕊 2, ℝ)) y ∂uniformSphereMeasure (𝔼 2) =
      ((Real.pi)⁻¹ * ∫ t in (-1 : ℝ)..1,
        g t * (Polynomial.Chebyshev.T ℝ j).eval t * (1 - t ^ 2) ^ (-(1 : ℝ) / 2)) *
        (Y : C(𝕊 2, ℝ)) ξ := by
  rw [integral_uniformSphereMeasure_funkHecke_fin_two ξ hg Y,
    integral_cos_eq_integral_rpow_weight (fun t ↦ g t * (Polynomial.Chebyshev.T ℝ j).eval t)]

/-- **Chebyshev orthogonality on `[0, π]`**:
$\int_0^\pi T_j(\cos\theta)\,T_k(\cos\theta)\,d\theta$ equals $\pi$ if $j = k = 0$,
$\pi / 2$ if $j = k \ne 0$, and $0$ if $j \ne k$. -/
theorem integral_chebyshevT_cos_mul_eq (j k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ) *
          (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ) =
      if j = k then (if j = 0 then Real.pi else Real.pi / 2) else 0 := by
  rw [← Polynomial.Chebyshev.integral_measureT_eq_integral_cos (f := fun t ↦
    (Polynomial.Chebyshev.T ℝ j).eval t * (Polynomial.Chebyshev.T ℝ k).eval t)]
  split_ifs with hjk hj0
  · subst hjk hj0; exact Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero
  · subst hjk; exact Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hj0
  · exact Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjk

end CircleFunkHeckeAndOrthogonality

/-! ### Section 4: Monomial-to-Chebyshev expansion and witnesses -/

section MonomialChebyshevExpansion

/-- Coefficient of $T_j$ in the Chebyshev expansion of $t^n$:
$2^{-n} \binom{n}{n / 2}$ if $j = 0$ and $n$ is even; $2^{1 - n} \binom{n}{(n - j)/2}$ if
$1 \le j \le n$ and $n - j$ is even; and $0$ otherwise. -/
def monomChebyshevCoeff (j n : ℕ) : ℝ :=
  if j ≤ n ∧ Even (n - j) then
    (if j = 0 then (1 : ℝ) else 2) * (2 : ℝ)⁻¹ ^ n * (n.choose ((n - j) / 2) : ℝ)
  else 0

/-- Definitional unfolding of `MvPolynomial.monomChebyshevCoeff`. -/
theorem monomChebyshevCoeff_def (j n : ℕ) :
    monomChebyshevCoeff j n =
      if j ≤ n ∧ Even (n - j) then
        (if j = 0 then (1 : ℝ) else 2) * (2 : ℝ)⁻¹ ^ n * (n.choose ((n - j) / 2) : ℝ)
      else 0 := rfl

/-- Nonnegativity of `monomChebyshevCoeff j n` for all `j, n : ℕ`. -/
theorem monomChebyshevCoeff_nonneg (j n : ℕ) : 0 ≤ monomChebyshevCoeff j n := by
  rw [monomChebyshevCoeff_def]
  split_ifs <;> positivity

/-- Strict positivity of `monomChebyshevCoeff j n` whenever `j ≤ n` and `Even (n - j)`. -/
theorem monomChebyshevCoeff_pos {j n : ℕ} (hjn : j ≤ n) (heven : Even (n - j)) :
    0 < monomChebyshevCoeff j n := by
  rw [monomChebyshevCoeff_def]
  simp only [hjn, heven, and_self, ↓reduceIte]
  have hch : 0 < n.choose ((n - j) / 2) := Nat.choose_pos (by omega)
  split_ifs <;> positivity

private lemma pow_cos_eq_sum_chebyshevT (n : ℕ) (θ : ℝ) :
    (Real.cos θ) ^ n = ∑ j ∈ Finset.range (n + 1),
      monomChebyshevCoeff j n * (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ) := by
  have hcos : ((Real.cos θ : ℝ) : ℂ) =
      (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; ring
  have hpowC : (((Real.cos θ) ^ n : ℝ) : ℂ) =
      ((2 : ℂ)⁻¹) ^ n * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * Complex.exp (((((n : ℤ) - 2 * k : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_pow, hcos, div_eq_inv_mul, mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    have harg : (k : ℂ) * (-(θ : ℂ) * Complex.I) + ((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
        (((((n : ℤ) - 2 * k : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      rw [Nat.cast_sub hkn]; push_cast; ring
    have hexp : Complex.exp ((k : ℂ) * (-(θ : ℂ) * Complex.I)) *
        Complex.exp (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
        Complex.exp (((((n : ℤ) - 2 * k : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, harg]
    calc (2 : ℂ)⁻¹ ^ n *
          (Complex.exp ((k : ℂ) * (-(θ : ℂ) * Complex.I)) *
            Complex.exp (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) * (n.choose k : ℂ))
      _ = (2 : ℂ)⁻¹ ^ n *
            ((n.choose k : ℂ) *
              (Complex.exp ((k : ℂ) * (-(θ : ℂ) * Complex.I)) *
                Complex.exp (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)))) := by ring
      _ = (2 : ℂ)⁻¹ ^ n * ((n.choose k : ℂ) *
            Complex.exp (((((n : ℤ) - 2 * k : ℤ) : ℝ) * θ : ℝ) * Complex.I)) := by rw [hexp]
  have hpowR : (Real.cos θ) ^ n = (2 : ℝ)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) *
        (Polynomial.Chebyshev.T ℝ (Int.natAbs ((n : ℤ) - 2 * k))).eval (Real.cos θ) := by
    have hre := congrArg Complex.re hpowC
    rw [Complex.ofReal_re, show ((2 : ℂ)⁻¹ ^ n) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, Complex.re_sum] at hre
    rw [hre]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (n.choose k : ℂ) = ((n.choose k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [Polynomial.Chebyshev.T_natAbs, Polynomial.Chebyshev.T_real_cos]
  rw [hpowR]
  let g : ℕ → ℕ := fun k ↦ Int.natAbs ((n : ℤ) - 2 * k)
  have hmaps : Set.MapsTo g (Finset.range (n + 1)) (Finset.range (n + 1)) := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.coe_range, Set.mem_Iio]
    dsimp only [g]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfib_congr : ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ g k = j),
      (n.choose k : ℝ) * (Polynomial.Chebyshev.T ℝ (g k)).eval (Real.cos θ) =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ g k = j), (n.choose k : ℝ)) *
        (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hfib_congr, ← mul_assoc]
  congr 1
  rw [monomChebyshevCoeff_def]
  by_cases hev : Even (n - j)
  · simp only [hjn, hev, and_self, ↓reduceIte]
    rcases hev with ⟨m, hm⟩
    have hkm : n - j = 2 * m := by omega
    have hm_le : m ≤ n := by omega
    rcases eq_or_ne j 0 with rfl | hj0
    · have hfilt : (Finset.range (n + 1)).filter (fun k ↦ g k = 0) = {m} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, g]
        constructor
        · intro ⟨_, hk⟩; omega
        · rintro rfl; exact ⟨by omega, by omega⟩
      rw [hfilt, Finset.sum_singleton, show (if (0 : ℕ) = 0 then (1 : ℝ) else 2) = 1 by rfl,
        show (n - 0) / 2 = m by omega]
      ring
    · have hne : m ≠ m + j := by omega
      have hfilt : (Finset.range (n + 1)).filter (fun k ↦ g k = j) = {m, m + j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, g]
        constructor
        · intro ⟨_, hk⟩; omega
        · rintro (rfl | rfl) <;> exact ⟨by omega, by omega⟩
      have hch_eq : n.choose (m + j) = n.choose m := by
        rw [← Nat.choose_symm (by omega : m + j ≤ n), show n - (m + j) = m by omega]
      rw [hfilt, Finset.sum_pair hne, hch_eq, hkm, Nat.mul_div_right _ two_pos]
      simp [hj0]
      ring
  · simp only [hjn, hev, and_false, ↓reduceIte]
    have hfilt : (Finset.range (n + 1)).filter (fun k ↦ g k = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      dsimp only [g] at hk
      apply hev
      rcases le_or_gt (2 * k) n with hle | hgt
      · exact ⟨k, by omega⟩
      · exact ⟨k - j, by omega⟩
    rw [hfilt, Finset.sum_empty, mul_zero]

/-- Monomial-to-Chebyshev polynomial expansion:
$X^n = \sum_{j=0}^n \mathrm{monomChebyshevCoeff}(j, n)\,T_j$ in $\mathbb{R}[X]$. -/
theorem X_pow_eq_sum_chebyshevT (n : ℕ) :
    (Polynomial.X : ℝ[X]) ^ n = ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (monomChebyshevCoeff j n) * Polynomial.Chebyshev.T ℝ j := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht ↦ ?_)
  simp only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  nth_rw 1 [← Real.cos_arccos ht.1 ht.2]
  rw [pow_cos_eq_sum_chebyshevT n (Real.arccos t)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.cos_arccos ht.1 ht.2]

/-- Monomial-to-Chebyshev pointwise expansion for every `t : ℝ` and `n : ℕ`:
$t^n = \sum_{j=0}^n \mathrm{monomChebyshevCoeff}(j, n)\,T_j(t)$. -/
theorem pow_eq_sum_chebyshevT (n : ℕ) (t : ℝ) :
    t ^ n = ∑ j ∈ Finset.range (n + 1),
      monomChebyshevCoeff j n * (Polynomial.Chebyshev.T ℝ j).eval t := by
  have h := congrArg (Polynomial.eval t) (X_pow_eq_sum_chebyshevT n)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] using h

/-- Non-vacuity witness for planar harmonic dimensions at degrees `0`, `1`, and `2`. -/
theorem finrank_harmonicSubmodule_fin_two_witness :
    Module.finrank ℝ (harmonicSubmodule (Fin 2) ℝ 0) = 1 ∧
      Module.finrank ℝ (harmonicSubmodule (Fin 2) ℝ 1) = 2 ∧
      Module.finrank ℝ (harmonicSubmodule (Fin 2) ℝ 2) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [finrank_harmonicSubmodule_fin_two]

/-- Non-vacuity witness for degree-`2` planar zonal harmonics:
`zonalHarmonic 2 ξ η = 2 * (2 * ⟪ξ, η⟫ ^ 2 - 1)`, and at orthogonal directions
`(1, 0)` and `(0, 1)` this equals `-2`. -/
theorem zonalHarmonic_fin_two_two_witness :
    (∀ ξ η : 𝕊 2, (zonalHarmonic 2 ξ : C(𝕊 2, ℝ)) η =
        2 * (2 * ⟪(ξ : 𝔼 2), (η : 𝔼 2)⟫ ^ 2 - 1)) ∧
      (zonalHarmonic 2 Sphere1.east : C(𝕊 2, ℝ))
        (circleSphereHomeomorph ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) = -2 := by
  have hgen (ξ η : 𝕊 2) :
      (zonalHarmonic 2 ξ : C(𝕊 2, ℝ)) η = 2 * (2 * ⟪(ξ : 𝔼 2), (η : 𝔼 2)⟫ ^ 2 - 1) := by
    rw [zonalHarmonic_fin_two_apply 2 ξ η]
    simp [Polynomial.Chebyshev.T_two]
  refine ⟨hgen, ?_⟩
  rw [hgen]
  have h0 : (Sphere1.east : 𝔼 2) =
      (circleSphereHomeomorph ((0 : ℝ) : AddCircle (2 * Real.pi)) : 𝔼 2) := by
    rw [Sphere1.coe_east, circleSphereHomeomorph_coe]
    ext i; fin_cases i <;> simp
  have hinner : ⟪(Sphere1.east : 𝔼 2),
      (circleSphereHomeomorph ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) : 𝔼 2)⟫ = 0 := by
    rw [h0, inner_circleSphereHomeomorph, ← AddCircle.coe_sub, Function.Periodic.lift_coe]
    simp
  rw [hinner]; norm_num

/-- Non-vacuity witness for the Chebyshev coefficients of `t ^ 2`: `(1 / 2, 0, 1 / 2)`. -/
theorem monomChebyshevCoeff_two_witness :
    monomChebyshevCoeff 0 2 = 1 / 2 ∧
      monomChebyshevCoeff 1 2 = 0 ∧
      monomChebyshevCoeff 2 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [monomChebyshevCoeff_def] <;> norm_num

end MonomialChebyshevExpansion

end MvPolynomial
