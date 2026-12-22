module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Three-Dimensional Cartesian Solid Harmonics and Complex Spherical Harmonics

Develops the three-dimensional Cartesian solid harmonic theory on $\mathbb{R}^3$ and
$\mathbb{S}^2$: colatitude-azimuth parametrization (`SphericalHarmonic.polarPoint3D`,
`SphericalHarmonic.colatSpherePoint`) and surface integration
(`SphericalHarmonic.integral_unitSphere3D`), exact dimension $2\ell + 1$ for three-dimensional
complex harmonic homogeneous polynomials (`MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ`) and
complex spherical harmonics (`(MvPolynomial.harmonicSphereRestriction (Fin 3) ℓ).range`),
explicit regular solid harmonic polynomials (`SphericalHarmonic.solidHarmonicPoly3D`) lifting
$r^\ell Y_\ell^m(\theta, \varphi)$ to harmonic homogeneous polynomials in
$\mathbb{C}[X_0, X_1, X_2]$, spherical restriction `SphericalHarmonic.sphereHarmonic3D`,
conjugation symmetry `SphericalHarmonic.star_sphereHarmonic3D`, and real/imaginary harmonic
polynomial decomposition.

## Main declarations

* `SphericalHarmonic.polarPoint3D`, `SphericalHarmonic.colatSpherePoint`,
  `SphericalHarmonic.coe_colatSpherePoint`,
  `SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint`,
  `SphericalHarmonic.exists_colatSpherePoint_eq`.
* `SphericalHarmonic.integral_unitSphere3D_general`, `SphericalHarmonic.integral_unitSphere3D`,
  `SphericalHarmonic.integral_unitSphere3D_real`.
* `SphericalHarmonic.exists_realHarmonic_decomp_complexHarmonicHomog3D`,
  `SphericalHarmonic.finrank_complexHarmonicHomog3D`,
  `SphericalHarmonic.finrank_complexSphericalHarmonicSubmodule3D`.
* `SphericalHarmonic.solidZonal3D`, `SphericalHarmonic.solidHarmonicPoly3D`,
  `SphericalHarmonic.eval_solidHarmonicPoly3D_polarPoint3D`,
  `SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D`,
  `SphericalHarmonic.sphereHarmonic3D`, `SphericalHarmonic.star_sphereHarmonic3D`,
  `SphericalHarmonic.star_eval_solidHarmonicPoly3D`.

## Source correspondence

Extends `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics` and
`PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure` with explicit 3D
Cartesian solid harmonic polynomial lifts and complex spherical harmonic spaces.

## References

* Henrik Garde, Markus Hirvensalo, *Linearised Calderón problem: Reconstruction of unbounded
  perturbations in 3D*, arXiv:2403.16588 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set PaperLib.SphericalHarmonic
open scoped Real

namespace SphericalHarmonic

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Section 1: Colatitude parametrization and surface integration on `S2` -/

/-- Spherical coordinate embedding $(r, \theta, \varphi) \mapsto
(r \sin\theta \cos\varphi, r \sin\theta \sin\varphi, r \cos\theta)$ with colatitude $\theta$
and azimuth $\varphi$. -/
@[expose]
def polarPoint3D (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  r • sphereParam φ (π / 2 - θ)

lemma polarPoint3D_def (r θ φ : ℝ) : polarPoint3D r θ φ =
    WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] := by
  rw [polarPoint3D, sphereParam_colatitude]
  ext i; fin_cases i <;> simp [mul_assoc]

@[simp, grind =] lemma polarPoint3D_zero (r θ φ : ℝ) :
    polarPoint3D r θ φ 0 = r * Real.sin θ * Real.cos φ := by
  rw [polarPoint3D_def]; rfl

@[simp, grind =] lemma polarPoint3D_one (r θ φ : ℝ) :
    polarPoint3D r θ φ 1 = r * Real.sin θ * Real.sin φ := by
  rw [polarPoint3D_def]; rfl

@[simp, grind =] lemma polarPoint3D_two (r θ φ : ℝ) :
    polarPoint3D r θ φ 2 = r * Real.cos θ := by
  rw [polarPoint3D_def]; rfl

/-- Unit-sphere colatitude-azimuth parametrization $(\theta, \varphi) \mapsto
(\sin\theta \cos\varphi, \sin\theta \sin\varphi, \cos\theta) \in \mathbb{S}^2$. -/
@[expose]
def colatSpherePoint (θ φ : ℝ) : S2 := sphereParamSphere φ (π / 2 - θ)

lemma colatSpherePoint_def (θ φ : ℝ) :
    colatSpherePoint θ φ = sphereParamSphere φ (π / 2 - θ) := rfl

/-- Ambient Euclidean coordinates of `colatSpherePoint θ φ`. -/
@[simp, grind =]
theorem coe_colatSpherePoint (θ φ : ℝ) :
    (colatSpherePoint θ φ : E3) = polarPoint3D 1 θ φ := by
  rw [colatSpherePoint_def, coe_sphereParamSphere, polarPoint3D, one_smul]

/-- Radial scaling factorization `polarPoint3D r θ φ = r • colatSpherePoint θ φ`. -/
theorem polarPoint3D_eq_smul_colatSpherePoint (r θ φ : ℝ) :
    polarPoint3D r θ φ = r • (colatSpherePoint θ φ : E3) := rfl

/-- Every point of $\mathbb{S}^2$ admits colatitude $\theta \in [0, \pi]$ and azimuth
$\varphi \in [-\pi, \pi]$. -/
theorem exists_colatSpherePoint_eq (ω : S2) :
    ∃ θ ∈ Set.Icc (0 : ℝ) π, ∃ φ ∈ Set.Icc (-π) π, colatSpherePoint θ φ = ω := by
  obtain ⟨φ, hφ, β, hβ, hsp⟩ := exists_sphereParam_eq ((mem_sphere_zero_iff_norm).mp ω.property)
  refine ⟨π / 2 - β, ⟨by linarith [hβ.2], by linarith [hβ.1]⟩, φ, hφ, Subtype.ext ?_⟩
  rw [colatSpherePoint_def, coe_sphereParamSphere, sub_sub_cancel, hsp]

/-- Surface integral formula on $\mathbb{S}^2$ in colatitude $\theta \in [0, \pi]$ and azimuth
$\varphi \in [0, 2\pi]$ for any normed real vector space `F`. -/
theorem integral_unitSphere3D_general {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : S2 → F} (hf : Integrable f (volume : Measure E3).toSphere) :
    ∫ ω : S2, f ω ∂(volume : Measure E3).toSphere =
      ∫ θ in (0 : ℝ)..π, Real.sin θ • ∫ φ in (0 : ℝ)..(2 * π), f (colatSpherePoint θ φ) := by
  rw [integral_toSphere_fin_three hf]
  have hazim (β : ℝ) : ∫ φ in (-π)..π, f (sphereParamSphere φ β) =
      ∫ φ in (0 : ℝ)..(2 * π), f (sphereParamSphere φ β) := by
    have hper : Function.Periodic (fun φ ↦ f (sphereParamSphere φ β)) (2 * π) := fun φ ↦
      congrArg f <| Subtype.ext <| by
        rw [coe_sphereParamSphere, coe_sphereParamSphere]
        ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0
  simp_rw [hazim]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
    (fun β : ℝ ↦ Real.cos β • ∫ φ in (0 : ℝ)..(2 * π), f (sphereParamSphere φ β)) (π / 2)
  rw [sub_zero, show π / 2 - π = -π / 2 by ring] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [Real.cos_pi_div_two_sub]; rfl

/-- Complex-valued surface integral identity on $\mathbb{S}^2$ in colatitude $\theta \in [0, \pi]$
and azimuth $\varphi \in [0, 2\pi]$. -/
theorem integral_unitSphere3D {f : S2 → ℂ} (hf : Integrable f (volume : Measure E3).toSphere) :
    ∫ ω : S2, f ω ∂(volume : Measure E3).toSphere =
      ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π), f (colatSpherePoint θ φ)) * (Real.sin θ : ℂ) := by
  rw [integral_unitSphere3D_general hf]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [Complex.real_smul, mul_comm]

/-- Real-valued surface integral identity on $\mathbb{S}^2$ in colatitude $\theta \in [0, \pi]$
and azimuth $\varphi \in [0, 2\pi]$. -/
theorem integral_unitSphere3D_real {f : S2 → ℝ} (hf : Integrable f (volume : Measure E3).toSphere) :
    ∫ ω : S2, f ω ∂(volume : Measure E3).toSphere =
      ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), f (colatSpherePoint θ φ)) * Real.sin θ := by
  rw [integral_unitSphere3D_general hf]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [smul_eq_mul, mul_comm]

/-! ### Section 2: Complex harmonic homogeneous polynomials and spherical harmonics -/

private def polyPart3D (f : ℂ → ℝ) (p : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℝ :=
  ∑ s ∈ p.support, MvPolynomial.monomial s (f (p.coeff s))

private lemma coeff_polyPart3D {f : ℂ → ℝ} (hf0 : f 0 = 0)
    (p : MvPolynomial (Fin 3) ℂ) (s : Fin 3 →₀ ℕ) :
    (polyPart3D f p).coeff s = f (p.coeff s) := by
  classical
  simp only [polyPart3D, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ p.support
  · rw [Finset.sum_eq_single s (fun t _ hts ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hts)
      (fun h ↦ absurd hs h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Finset.sum_eq_zero (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ by
        subst h; exact absurd ht hs),
      MvPolynomial.notMem_support_iff.mp hs, hf0]

private lemma polyPart3D_isHomogeneous {f : ℂ → ℝ} (hf0 : f 0 = 0)
    {p : MvPolynomial (Fin 3) ℂ} {ℓ : ℕ} (hp : p.IsHomogeneous ℓ) :
    (polyPart3D f p).IsHomogeneous ℓ :=
  fun s hs ↦ hp fun hc ↦ hs (by rw [coeff_polyPart3D hf0, hc, hf0])

private lemma poly_eq_map_re_add_I_mul_im (p : MvPolynomial (Fin 3) ℂ) :
    p = MvPolynomial.map (algebraMap ℝ ℂ) (polyPart3D Complex.re p) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (polyPart3D Complex.im p) := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [polyPart3D, map_sum, MvPolynomial.map_monomial, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.C_mul_monomial, Complex.coe_algebraMap]
  ext d
  by_cases hd : d = s <;> simp [hd, Complex.ext_iff]

/-- Every complex harmonic homogeneous polynomial splits into real and imaginary parts in
`MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ`. -/
theorem exists_realHarmonic_decomp_complexHarmonicHomog3D {ℓ : ℕ}
    {p : MvPolynomial (Fin 3) ℂ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ) :
    ∃ pRe ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ,
      ∃ pIm ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ,
        p = MvPolynomial.map (algebraMap ℝ ℂ) pRe +
          MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) pIm := by
  obtain ⟨hdeg, hlap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  rw [MvPolynomial.laplacian_apply] at hlap
  have h1 : MvPolynomial.map (algebraMap ℝ ℂ)
        (MvPolynomial.laplacian (polyPart3D Complex.re p)) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ)
        (MvPolynomial.laplacian (polyPart3D Complex.im p)) = 0 := by
    have hsum : ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) =
        MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.laplacian (polyPart3D Complex.re p)) +
          MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ)
            (MvPolynomial.laplacian (polyPart3D Complex.im p)) := by
      conv_lhs => rw [poly_eq_map_re_add_I_mul_im p]
      simp only [map_add, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_map,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, ← MvPolynomial.laplacian_apply]
    rw [hlap] at hsum; exact hsum.symm
  refine ⟨polyPart3D Complex.re p, MvPolynomial.mem_harmonicSubmodule_iff.mpr
      ⟨polyPart3D_isHomogeneous Complex.zero_re hdeg, ?_⟩,
    polyPart3D Complex.im p, MvPolynomial.mem_harmonicSubmodule_iff.mpr
      ⟨polyPart3D_isHomogeneous Complex.zero_im hdeg, ?_⟩,
    poly_eq_map_re_add_I_mul_im p⟩ <;> ext s <;>
    (have hcoeff := congrArg (fun q : MvPolynomial (Fin 3) ℂ ↦ q.coeff s) h1
     change (MvPolynomial.map (algebraMap ℝ ℂ)
         (MvPolynomial.laplacian (polyPart3D Complex.re p))).coeff s +
       (MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ)
         (MvPolynomial.laplacian (polyPart3D Complex.im p))).coeff s = 0 at hcoeff
     rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
       Complex.coe_algebraMap] at hcoeff)
  · simpa using congrArg Complex.re hcoeff
  · simpa using congrArg Complex.im hcoeff

/-- Dimension of $\mathcal{A}_\ell$: $\dim_{\mathbb{C}} \mathcal{A}_\ell = 2\ell + 1$. -/
theorem finrank_complexHarmonicHomog3D (ℓ : ℕ) :
    Module.finrank ℂ (MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ) = 2 * ℓ + 1 := by
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ _ =>
    rcases ℓ with _ | _ | e
    · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
    · simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
    · have hrec := MvPolynomial.finrank_harmonicSubmodule_add_two (σ := Fin 3) (K := ℂ) e
      rw [Fintype.card_fin] at hrec
      have h3 (n : ℕ) : (3 : ℕ).multichoose n = (n + 2).choose 2 := by
        rw [Nat.multichoose_eq, show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]
      rw [h3 (e + 2), h3 e, show e + 2 + 2 = e + 4 by omega] at hrec
      have h1 : (e + 4).choose 2 * 2 = (e + 4) * (e + 3) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (e + 4)).two_dvd,
          show e + 4 - 1 = e + 3 by omega]
      have h2 : (e + 2).choose 2 * 2 = (e + 2) * (e + 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (e + 2)).two_dvd,
          show e + 2 - 1 = e + 1 by omega]
      have hdiff : (e + 4) * (e + 3) = (e + 2) * (e + 1) + 2 * (2 * (e + 2) + 1) := by ring
      have hmul : Module.finrank ℂ (MvPolynomial.harmonicSubmodule (Fin 3) ℂ (e + 2)) * 2 =
          (2 * (e + 2) + 1) * 2 := by
        rw [hrec, Nat.sub_mul, h1, h2, hdiff, Nat.add_sub_cancel_left]; ring
      exact Nat.mul_right_cancel zero_lt_two hmul

/-- Dimension of $\mathcal{H}_\ell$: $\dim_{\mathbb{C}} \mathcal{H}_\ell = 2\ell + 1$. -/
theorem finrank_complexSphericalHarmonicSubmodule3D (ℓ : ℕ) :
    Module.finrank ℂ (MvPolynomial.harmonicSphereRestriction (Fin 3) (R := ℂ) ℓ).range =
      2 * ℓ + 1 := by
  rw [MvPolynomial.finrank_range_harmonicSphereRestriction, finrank_complexHarmonicHomog3D]

/-! ### Section 3: Explicit solid harmonics, evaluation bridge, harmonicity, and conjugation -/

/-- Zonal Legendre homogenization factor in `solidHarmonicPoly3D`. -/
@[expose]
def solidZonal3D (ℓ k : ℕ) : MvPolynomial (Fin 3) ℂ :=
  ∑ j ∈ Finset.range (ℓ - k + 1),
    if (ℓ - k - j) % 2 = 0 then
      MvPolynomial.C (((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).coeff j : ℂ) *
        MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ ((ℓ - k - j) / 2)
    else 0

lemma solidZonal3D_def (ℓ k : ℕ) :
    solidZonal3D ℓ k =
      ∑ j ∈ Finset.range (ℓ - k + 1),
        if (ℓ - k - j) % 2 = 0 then
          MvPolynomial.C (((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).coeff j : ℂ) *
            MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ ((ℓ - k - j) / 2)
        else 0 := rfl

/-- Explicit regular solid harmonic polynomial lifting $r^\ell Y_\ell^m(\theta, \varphi)$ to
$\mathbb{C}[X_0, X_1, X_2]$, returning $0$ for $|m| > \ell$. -/
@[expose]
def solidHarmonicPoly3D (ℓ : ℕ) (m : ℤ) : MvPolynomial (Fin 3) ℂ :=
  if |m| ≤ (ℓ : ℤ) then
    MvPolynomial.C
        ((normFactor ℓ m * (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
          else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)) : ℝ) : ℂ) *
      (MvPolynomial.X 0 +
        MvPolynomial.C (if 0 ≤ m then Complex.I else -Complex.I) * MvPolynomial.X 1) ^ m.natAbs *
      solidZonal3D ℓ m.natAbs
  else 0

lemma solidHarmonicPoly3D_def (ℓ : ℕ) (m : ℤ) :
    solidHarmonicPoly3D ℓ m =
      if |m| ≤ (ℓ : ℤ) then
        MvPolynomial.C
            ((normFactor ℓ m * (if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
              else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)) : ℝ) : ℂ) *
          (MvPolynomial.X 0 +
            MvPolynomial.C (if 0 ≤ m then Complex.I else -Complex.I) * MvPolynomial.X 1) ^
              m.natAbs *
          solidZonal3D ℓ m.natAbs
      else 0 := rfl

private lemma coeff_comp_neg_X (Q : Polynomial ℝ) (j : ℕ) :
    (Q.comp (-Polynomial.X)).coeff j = (-1 : ℝ) ^ j * Q.coeff j := by
  have hpow (i : ℕ) : (-Polynomial.X : Polynomial ℝ) ^ i =
      Polynomial.C ((-1 : ℝ) ^ i) * Polynomial.X ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ih, pow_succ, pow_succ]; simp; ring
  have hcs : (∑ i ∈ Finset.range (Q.natDegree + 1),
        Polynomial.C (Q.coeff i) * (-Polynomial.X) ^ i).coeff j =
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        (Polynomial.C (Q.coeff i) * (-Polynomial.X) ^ i).coeff j :=
    map_sum (Polynomial.lcoeff ℝ j) _ _
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, hcs]
  simp_rw [hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · by_cases hj : j < Q.natDegree + 1
    · simp only [↓reduceIte]; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]; simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (by have := Finset.mem_range.not.mp hj; omega)]; simp

private lemma coeff_iterDeriv_legendre_eq_zero_of_odd {ℓ k j : ℕ} (hk : k ≤ ℓ)
    (hodd : (ℓ - k - j) % 2 ≠ 0) (hj : j ≤ ℓ - k) :
    ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).coeff j = 0 := by
  have hneg := congrArg (fun p : Polynomial ℝ ↦ p.coeff j)
    (Polynomial.iterate_derivative_legendre_comp_neg ℓ k)
  rw [coeff_comp_neg_X, Polynomial.coeff_C_mul] at hneg
  have hopp : (-1 : ℝ) ^ (ℓ + k) = -((-1 : ℝ) ^ j) := by
    have : (ℓ + k - j) % 2 = 1 := by omega
    rw [show ℓ + k = (ℓ + k - j) + j by omega, pow_add,
      show ℓ + k - j = 2 * ((ℓ + k - j) / 2) + 1 by omega, pow_add, pow_mul]; norm_num
  rw [hopp] at hneg
  have hmul := congrArg (fun t : ℝ ↦ (-1 : ℝ) ^ j * t) hneg
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp only [← mul_assoc, hsq, one_mul, mul_neg, neg_mul] at hmul
  linarith

private lemma eval_solidZonal3D_polarPoint3D {ℓ k : ℕ} (hk : k ≤ ℓ) (r θ φ : ℝ) :
    MvPolynomial.eval (fun i ↦ ((polarPoint3D r θ φ i : ℝ) : ℂ)) (solidZonal3D ℓ k) =
      (r : ℂ) ^ (ℓ - k) *
        ((((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (Real.cos θ) : ℝ) : ℂ) := by
  set Q := (Polynomial.derivative^[k]) (Polynomial.legendre ℓ)
  have hnormSq :
      MvPolynomial.eval (fun i ↦ ((polarPoint3D r θ φ i : ℝ) : ℂ))
        (MvPolynomial.normSq (Fin 3) ℂ) = (r : ℂ) ^ 2 := by
    rw [MvPolynomial.eval_normSq, Fin.sum_univ_three]
    simp only [polarPoint3D_zero, polarPoint3D_one, polarPoint3D_two, Complex.ofReal_mul]
    have hc1 : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    have hc2 : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination (r : ℂ) ^ 2 * ((Real.sin θ : ℂ) ^ 2 * hc1 + hc2)
  have hdeg : Q.natDegree ≤ ℓ - k := by
    have h := Polynomial.natDegree_iterate_derivative (Polynomial.legendre ℓ) k
    rwa [Polynomial.natDegree_legendre] at h
  have hQeval : ((Q.eval (Real.cos θ) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (ℓ - k + 1), (Q.coeff j : ℂ) * (Real.cos θ : ℂ) ^ j := by
    simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [solidZonal3D_def, map_sum, hQeval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ ℓ - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  split_ifs with hev
  · simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, polarPoint3D_two,
      hnormSq, Complex.ofReal_mul, ← pow_mul]
    rw [mul_pow, show (Q.coeff j : ℂ) * ((r : ℂ) ^ j * (Real.cos θ : ℂ) ^ j) *
        (r : ℂ) ^ (2 * ((ℓ - k - j) / 2)) =
      ((r : ℂ) ^ j * (r : ℂ) ^ (2 * ((ℓ - k - j) / 2))) *
        ((Q.coeff j : ℂ) * (Real.cos θ : ℂ) ^ j) by ring,
      ← pow_add, show j + 2 * ((ℓ - k - j) / 2) = ℓ - k by omega]
  · rw [map_zero, coeff_iterDeriv_legendre_eq_zero_of_odd hk hev hjle]; simp

/-- **Spherical evaluation bridge**: evaluating `solidHarmonicPoly3D ℓ m` at
`polarPoint3D r θ φ` equals `(r : ℂ) ^ ℓ * sphericalHarmonic ℓ m φ θ` for all `r : ℝ`,
`θ ∈ [0, π]`, and `φ : ℝ`. -/
theorem eval_solidHarmonicPoly3D_polarPoint3D (ℓ : ℕ) (m : ℤ) (r : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    MvPolynomial.eval (fun i ↦ ((polarPoint3D r θ φ i : ℝ) : ℂ)) (solidHarmonicPoly3D ℓ m) =
      (r : ℂ) ^ ℓ * sphericalHarmonic ℓ m φ θ := by
  rw [solidHarmonicPoly3D_def]
  by_cases hm : |m| ≤ (ℓ : ℤ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hk : m.natAbs ≤ ℓ := by rw [abs_le] at hm; omega
    have haz : MvPolynomial.eval (fun i ↦ ((polarPoint3D r θ φ i : ℝ) : ℂ))
        ((MvPolynomial.X 0 + MvPolynomial.C (if 0 ≤ m then Complex.I else -Complex.I) *
          MvPolynomial.X 1) ^ m.natAbs) =
        (r : ℂ) ^ m.natAbs * (Real.sin θ : ℂ) ^ m.natAbs *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
      simp only [map_pow, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        polarPoint3D_zero, polarPoint3D_one, Complex.ofReal_mul]
      rcases le_or_gt 0 m with hm0 | hm0
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
        rw [Int.natAbs_natCast, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg k) h]
        have hexp : ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) =
            Complex.exp (Complex.I * (φ : ℂ)) := by
          rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin]; ring
        rw [show (r : ℂ) * (Real.sin θ : ℂ) * (Real.cos φ : ℂ) +
              Complex.I * ((r : ℂ) * (Real.sin θ : ℂ) * (Real.sin φ : ℂ)) =
            (r : ℂ) * (Real.sin θ : ℂ) * ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) by
          ring, hexp, mul_pow, mul_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
      · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
        rw [Int.natAbs_neg, Int.natAbs_natCast, ite_eq_right_iff.mpr fun h ↦ absurd h hm0.not_ge]
        have hexp : ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) =
            Complex.exp (-Complex.I * (φ : ℂ)) := by
          rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]; push_cast; ring
        rw [show (r : ℂ) * (Real.sin θ : ℂ) * (Real.cos φ : ℂ) +
              -Complex.I * ((r : ℂ) * (Real.sin θ : ℂ) * (Real.sin φ : ℂ)) =
            (r : ℂ) * (Real.sin θ : ℂ) * ((Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)) by
          ring, hexp, mul_pow, mul_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
    rw [map_mul, map_mul, MvPolynomial.eval_C, haz, eval_solidZonal3D_polarPoint3D hk,
      sphericalHarmonic_def, Real.assocLegendre_cos ℓ m hθ]
    have hrpow : (r : ℂ) ^ m.natAbs * (r : ℂ) ^ (ℓ - m.natAbs) = (r : ℂ) ^ ℓ := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    set sgn : ℝ := if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
      else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)
    set leg : ℝ := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval (Real.cos θ)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    calc ((normFactor ℓ m : ℂ) * (sgn : ℂ)) *
          ((r : ℂ) ^ m.natAbs * (Real.sin θ : ℂ) ^ m.natAbs *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) *
          ((r : ℂ) ^ (ℓ - m.natAbs) * (leg : ℂ))
      _ = (r : ℂ) ^ m.natAbs * (r : ℂ) ^ (ℓ - m.natAbs) *
            ((normFactor ℓ m : ℂ) * ((sgn : ℂ) * (Real.sin θ : ℂ) ^ m.natAbs * (leg : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by ring
      _ = _ := by rw [hrpow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    simp only [map_zero]
    rcases lt_abs.mp (not_le.mp hm) with hgt | hlt
    · rw [sphericalHarmonic_eq_zero_of_gt hgt, mul_zero]
    · rw [sphericalHarmonic_eq_zero_of_lt (by omega), mul_zero]

private lemma pderiv_azFactor_pow (s : ℂ) (k : ℕ) :
    let Z : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1
    MvPolynomial.pderiv 0 (Z ^ k) = (k : MvPolynomial (Fin 3) ℂ) * Z ^ (k - 1) ∧
    MvPolynomial.pderiv 1 (Z ^ k) = (k : MvPolynomial (Fin 3) ℂ) * MvPolynomial.C s * Z ^ (k - 1) ∧
    MvPolynomial.pderiv 2 (Z ^ k) = 0 := by
  intro Z
  have hp (i : Fin 3) : MvPolynomial.pderiv i (Z ^ k) =
      (k : MvPolynomial (Fin 3) ℂ) * Z ^ (k - 1) * MvPolynomial.pderiv i Z := by
    rw [MvPolynomial.pderiv_pow]
  refine ⟨by rw [hp 0]; simp [Z], by rw [hp 1]; simp [Z]; ring, by simp [hp, Z]⟩

private lemma laplacian_az_mul_zonal_term {s : ℂ} (hs : s ^ 2 = -1) (k j a : ℕ) :
    let Z : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1
    MvPolynomial.laplacian (Z ^ k * (MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ a)) =
      Z ^ k * (((j * (j - 1) : ℕ) : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2 ^ (j - 2) *
          MvPolynomial.normSq (Fin 3) ℂ ^ a +
        ((2 * a * (2 * a + 2 * j + 2 * k + 1) : ℕ) : MvPolynomial (Fin 3) ℂ) *
          MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ (a - 1)) := by
  intro Z
  have hnat (n : ℕ) (i : Fin 3) : MvPolynomial.pderiv i (n : MvPolynomial (Fin 3) ℂ) = 0 := by
    simp
  have hlapZ : MvPolynomial.laplacian (Z ^ k) = 0 := by
    obtain ⟨h0, h1, h2⟩ := pderiv_azFactor_pow s k
    obtain ⟨h0', _, _⟩ := pderiv_azFactor_pow s (k - 1)
    obtain ⟨_, h1', _⟩ := pderiv_azFactor_pow s (k - 1)
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, h0, h1, h2, map_zero, add_zero,
      MvPolynomial.pderiv_mul, hnat, zero_mul, zero_add, h0',
      show (k : MvPolynomial (Fin 3) ℂ) * MvPolynomial.C s * Z ^ (k - 1) =
        MvPolynomial.C s * ((k : MvPolynomial (Fin 3) ℂ) * Z ^ (k - 1)) by ring,
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, hnat, zero_mul, zero_add, h1']
    have hC : (MvPolynomial.C s : MvPolynomial (Fin 3) ℂ) * MvPolynomial.C s = -1 := by
      rw [← map_mul, ← sq, hs, map_neg, map_one]
    linear_combination ((k : MvPolynomial (Fin 3) ℂ) * ((k - 1 : ℕ) : MvPolynomial (Fin 3) ℂ) *
      Z ^ (k - 1 - 1)) * hC
  have hlapM : MvPolynomial.laplacian (MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ a) =
      ((j * (j - 1) : ℕ) : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2 ^ (j - 2) *
          MvPolynomial.normSq (Fin 3) ℂ ^ a +
        ((2 * a * (2 * a + 2 * j + 1) : ℕ) : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2 ^ j *
          MvPolynomial.normSq (Fin 3) ℂ ^ (a - 1) := by
    have hbase : MvPolynomial.laplacian (MvPolynomial.X (2 : Fin 3) ^ j : MvPolynomial (Fin 3) ℂ) =
        ((j * (j - 1) : ℕ) : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2 ^ (j - 2) := by
      have hp (m : ℕ) (i : Fin 3) : MvPolynomial.pderiv i (MvPolynomial.X (2 : Fin 3) ^ m :
          MvPolynomial (Fin 3) ℂ) = if i = 2 then
            (m : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2 ^ (m - 1) else 0 := by
        rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
        split_ifs with hi
        · subst hi; rcases m with _ | m <;> simp
        · simp [hi]
      rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, hp j 0, hp j 1, hp j 2]
      simp only [Fin.reduceEq, ↓reduceIte, map_zero, zero_add]
      rw [MvPolynomial.pderiv_mul, hnat, zero_mul, zero_add, hp (j - 1) 2,
        ite_eq_left_iff.mpr (by simp)]
      rcases j with _ | _ | j <;> simp [Nat.cast_mul]; ring
    induction a with
    | zero => simpa using hbase
    | succ a ih =>
      have hhom : (MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ a).IsHomogeneous
          (j + 2 * a) := by
        simpa only [one_mul] using ((MvPolynomial.isHomogeneous_X ℂ 2).pow j).mul
          ((MvPolynomial.isHomogeneous_normSq (Fin 3) ℂ).pow a)
      rw [pow_succ', ← mul_assoc, mul_comm _ (MvPolynomial.normSq (Fin 3) ℂ),
        mul_assoc (MvPolynomial.normSq (Fin 3) ℂ), MvPolynomial.laplacian_normSq_mul hhom, ih,
        Fintype.card_fin]
      rcases a with _ | a
      · simp only [pow_zero, mul_one, mul_zero, Nat.cast_zero, zero_mul, add_zero, zero_add,
          Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring
      · simp only [Nat.add_sub_cancel, pow_succ']; push_cast; ring
  have hcross : 2 * ∑ i : Fin 3, MvPolynomial.pderiv i (Z ^ k) *
      MvPolynomial.pderiv i (MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ a) =
      Z ^ k * (((4 * k * a : ℕ) : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X 2 ^ j *
        MvPolynomial.normSq (Fin 3) ℂ ^ (a - 1)) := by
    obtain ⟨hz0, hz1, hz2⟩ := pderiv_azFactor_pow s k
    have hn (i : Fin 3) : MvPolynomial.pderiv i (MvPolynomial.normSq (Fin 3) ℂ ^ a) =
        (a : MvPolynomial (Fin 3) ℂ) * 2 * MvPolynomial.X i *
          MvPolynomial.normSq (Fin 3) ℂ ^ (a - 1) := by
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_normSq]; rcases a with _ | a <;> simp; ring
    have hx0 : MvPolynomial.pderiv 0 (MvPolynomial.X (2 : Fin 3) ^ j :
        MvPolynomial (Fin 3) ℂ) = 0 := by simp [MvPolynomial.pderiv_X]
    have hx1 : MvPolynomial.pderiv 1 (MvPolynomial.X (2 : Fin 3) ^ j :
        MvPolynomial (Fin 3) ℂ) = 0 := by simp [MvPolynomial.pderiv_X]
    rw [Fin.sum_univ_three, hz0, hz1, hz2, zero_mul, add_zero, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_mul, hx0, hx1]
    simp only [zero_mul, zero_add, hn 0, hn 1]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      dsimp only [Z]
      rw [pow_succ (MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1)]
      push_cast; ring
  rw [MvPolynomial.laplacian_mul, hlapZ, zero_mul, zero_add, hlapM, hcross, ← mul_add]
  congr 1; push_cast; ring

private lemma iterate_derivative_legendre_coeff_relation (ℓ k j : ℕ) :
    let Q := (Polynomial.derivative^[k]) (Polynomial.legendre ℓ)
    (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * Q.coeff (j + 2)) +
      (((ℓ : ℝ) - k - j) * ((ℓ : ℝ) + k + j + 1) * Q.coeff j) = 0 := by
  intro Q
  have hode := congrArg (fun p : Polynomial ℝ ↦ p.coeff j)
    (Polynomial.iterate_derivative_legendre_ode ℓ k)
  rw [mul_assoc (Polynomial.C (2 * ((k : ℝ) + 1)))] at hode
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero, sub_mul, one_mul] at hode
  have hX (p : Polynomial ℝ) (n : ℕ) : (Polynomial.X * p).coeff n =
      if 1 ≤ n then p.coeff (n - 1) else 0 := by
    rw [← pow_one (Polynomial.X : Polynomial ℝ), Polynomial.coeff_X_pow_mul']
  have hX2 (p : Polynomial ℝ) (n : ℕ) : (Polynomial.X ^ 2 * p).coeff n =
      if 2 ≤ n then p.coeff (n - 2) else 0 := Polynomial.coeff_X_pow_mul' p 2 n
  have hd1 (p : Polynomial ℝ) (n : ℕ) :
      (Polynomial.derivative p).coeff n = p.coeff (n + 1) * (n + 1) :=
    Polynomial.coeff_derivative p n
  have hd2 (p : Polynomial ℝ) (n : ℕ) :
      (Polynomial.derivative^[2] p).coeff n = p.coeff (n + 2) * (n + 2) * (n + 1) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, hd1]; push_cast; ring
  have h1 : (Polynomial.derivative^[k + 1] (Polynomial.legendre ℓ)) =
      Polynomial.derivative Q :=
    Function.iterate_succ_apply' Polynomial.derivative k (Polynomial.legendre ℓ)
  have h2 : (Polynomial.derivative^[k + 2] (Polynomial.legendre ℓ)) =
      (Polynomial.derivative^[2] Q) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply', h1]; rfl
  rw [hX, hX2, h2, h1] at hode
  by_cases hj1 : 1 ≤ j
  · by_cases hj2 : 2 ≤ j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      simp only [show 2 ≤ j' + 2 by omega, show 1 ≤ j' + 2 by omega, ↓reduceIte,
        show j' + 2 - 2 = j' by omega, show j' + 2 - 1 = j' + 1 by omega] at hode
      rw [hd1, hd2, hd2, show j' + 1 + 1 = j' + 2 by omega] at hode
      push_cast at hode ⊢; linear_combination hode
    · have hj_eq : j = 1 := by omega
      subst hj_eq
      simp only [show ¬(2 ≤ 1) by omega, show (1 : ℕ) ≤ 1 by omega, ↓reduceIte, Nat.sub_self,
        sub_zero] at hode
      rw [hd1, hd2] at hode; push_cast; linear_combination hode
  · have hj_eq : j = 0 := by omega
    subst hj_eq
    simp only [show ¬(2 ≤ 0) by omega, show ¬(1 ≤ 0) by omega, ↓reduceIte, sub_zero,
      mul_zero] at hode
    rw [hd2] at hode; push_cast; linear_combination hode

private lemma sum_range_shift_two {M : Type*} [AddCommMonoid M] (d : ℕ) (f g : ℕ → M)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (ht : ∀ j, d ≤ j + 1 → g j = 0)
    (hfg : ∀ j, j + 2 ≤ d → f (j + 2) = g j) :
    ∑ j ∈ Finset.range (d + 1), f j = ∑ j ∈ Finset.range (d + 1), g j := by
  rcases lt_or_ge d 2 with hd2 | hd2
  · have hL : ∀ j ∈ Finset.range (d + 1), f j = 0 := fun j hj ↦ by
      have := Finset.mem_range.mp hj; rcases j with _ | _ | j <;> [exact h0; exact h1; omega]
    rw [Finset.sum_eq_zero hL, Finset.sum_eq_zero fun j hj ↦
      ht j (by have := Finset.mem_range.mp hj; omega)]
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    have hL : ∑ j ∈ Finset.range (d' + 2 + 1), f j = ∑ j ∈ Finset.range (d' + 1), f (j + 2) := by
      rw [show d' + 2 + 1 = 2 + (d' + 1) by omega, Finset.sum_range_add,
        show ∑ j ∈ Finset.range 2, f j = 0 by simp [Finset.sum_range_succ, h0, h1], zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 2 j]
    have hR : ∑ j ∈ Finset.range (d' + 2 + 1), g j = ∑ j ∈ Finset.range (d' + 1), g j := by
      rw [show d' + 2 + 1 = (d' + 1) + 2 by omega, Finset.sum_range_add]
      have hz : ∑ x ∈ Finset.range 2, g (d' + 1 + x) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, ht (d' + 1) (by omega),
          ht (d' + 1 + 1) (by omega), zero_add]
      rw [hz, add_zero]
    rw [hL, hR]
    exact Finset.sum_congr rfl fun j hj ↦ hfg j (by have := Finset.mem_range.mp hj; omega)

private lemma laplacian_az_sum_zonal_eq_zero (s : ℂ) (hs : s ^ 2 = -1) (k d : ℕ)
    (c : ℕ → ℝ)
    (hc : ∀ j, j + 2 ≤ d → (d - j) % 2 = 0 →
      c (j + 2) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) +
        c j * ((d - j : ℕ) : ℝ) * ((d + j + 2 * k + 1 : ℕ) : ℝ) = 0) :
    MvPolynomial.laplacian
      ((MvPolynomial.X (0 : Fin 3) + MvPolynomial.C s * MvPolynomial.X 1) ^ k *
        ∑ j ∈ Finset.range (d + 1), if (d - j) % 2 = 0 then
          MvPolynomial.C (c j : ℂ) *
            (MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ ((d - j) / 2))
        else 0) = 0 := by
  set Z : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1
  rw [Finset.mul_sum, map_sum]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
      MvPolynomial.laplacian (Z ^ k * if (d - j) % 2 = 0 then
          MvPolynomial.C (c j : ℂ) *
            (MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ ((d - j) / 2))
        else 0) =
      Z ^ k *
        ((if (d - j) % 2 = 0 ∧ 2 ≤ j then
            MvPolynomial.C ((c j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              MvPolynomial.X 2 ^ (j - 2) * MvPolynomial.normSq (Fin 3) ℂ ^ ((d - j) / 2)
          else 0) +
         (if (d - j) % 2 = 0 ∧ j + 2 ≤ d then
            MvPolynomial.C ((c j * ((d - j : ℕ) : ℝ) *
                ((d + j + 2 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ ((d - j) / 2 - 1)
          else 0)) := by
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hev : (d - j) % 2 = 0
    · have hdist (a b : MvPolynomial (Fin 3) ℂ) :
          MvPolynomial.C (c j : ℂ) * (Z ^ k * (a + b)) =
            Z ^ k * (MvPolynomial.C (c j : ℂ) * a + MvPolynomial.C (c j : ℂ) * b) := by ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, ← mul_assoc,
        mul_comm (Z ^ k) (MvPolynomial.C _), mul_assoc, ← MvPolynomial.smul_eq_C_mul,
        map_smul, laplacian_az_mul_zonal_term hs, MvPolynomial.smul_eq_C_mul, hdist]
      congr 1
      simp only [hev, true_and]
      congr 1
      · by_cases hj2 : 2 ≤ j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj2 h, ← mul_assoc, ← mul_assoc,
            ← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ), ← map_mul]
          congr 1; congr 1; congr 1; push_cast [(by omega : 1 ≤ j)]; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
          have hj01 : j = 0 ∨ j = 1 := by omega
          rcases hj01 with rfl | rfl <;> simp
      · by_cases hjd : j + 2 ≤ d
        · have hN : 2 * ((d - j) / 2) * (2 * ((d - j) / 2) + 2 * j + 2 * k + 1) =
              (d - j) * (d + j + 2 * k + 1) := by
            have h2 : 2 * ((d - j) / 2) = d - j := by omega
            rw [h2, show d - j + 2 * j + 2 * k + 1 = d + j + 2 * k + 1 by omega]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hjd h, ← mul_assoc, ← mul_assoc,
            ← map_natCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ), ← map_mul, hN]
          congr 1; congr 1; congr 1; push_cast; ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjd, show d - j = 0 by omega]; simp
    · simp [hev]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hshift :
      (∑ j ∈ Finset.range (d + 1), if (d - j) % 2 = 0 ∧ 2 ≤ j then
          MvPolynomial.C ((c j * (j : ℝ) * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            MvPolynomial.X 2 ^ (j - 2) * MvPolynomial.normSq (Fin 3) ℂ ^ ((d - j) / 2)
        else 0) =
      ∑ j ∈ Finset.range (d + 1), if (d - j) % 2 = 0 ∧ j + 2 ≤ d then
          MvPolynomial.C ((c (j + 2) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ ((d - j) / 2 - 1)
        else 0 := by
    refine sum_range_shift_two d _ _ (by simp) (by simp)
      (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by omega) fun j hj ↦ ?_
    have hev : (d - (j + 2)) % 2 = 0 ↔ (d - j) % 2 = 0 := by omega
    simp only [show 2 ≤ j + 2 by omega, and_true, hj, hev]
    split_ifs with h
    · rw [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega,
        show (d - (j + 2)) / 2 = (d - j) / 2 - 1 by omega]
    · rfl
  rw [hshift, ← Finset.sum_add_distrib]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
  split_ifs with h
  · rw [← add_mul, ← add_mul, ← map_add, ← Complex.ofReal_add, hc j h.2 h.1,
      Complex.ofReal_zero, map_zero, zero_mul, zero_mul]
  · simp

/-- Every `solidHarmonicPoly3D ℓ m` belongs to `MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ`. -/
theorem solidHarmonicPoly3D_mem_complexHarmonicHomog3D (ℓ : ℕ) (m : ℤ) :
    solidHarmonicPoly3D ℓ m ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ ℓ := by
  rw [solidHarmonicPoly3D_def]
  by_cases hm : |m| ≤ (ℓ : ℤ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    have hk : m.natAbs ≤ ℓ := by rw [abs_le] at hm; omega
    set d : ℕ := ℓ - m.natAbs
    set Q := (Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)
    set phaseC : ℂ := if 0 ≤ m then Complex.I else -Complex.I
    have hphase_sq : phaseC ^ 2 = -1 := by dsimp only [phaseC]; split_ifs <;> simp [Complex.I_sq]
    set Z : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.C phaseC * MvPolynomial.X 1
    have hZhom : Z.IsHomogeneous 1 := (MvPolynomial.isHomogeneous_X ℂ 0).add
      ((MvPolynomial.isHomogeneous_C (Fin 3) phaseC).mul (MvPolynomial.isHomogeneous_X ℂ 1))
    have hzhom : (solidZonal3D ℓ m.natAbs).IsHomogeneous d := by
      rw [solidZonal3D_def]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
      split_ifs with hev
      · have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show d = 0 + 1 * j + 2 * ((ℓ - m.natAbs - j) / 2) by omega]
        exact (((MvPolynomial.isHomogeneous_C (Fin 3) (Q.coeff j : ℂ)).mul
          ((MvPolynomial.isHomogeneous_X ℂ 2).pow j)).mul
          ((MvPolynomial.isHomogeneous_normSq (Fin 3) ℂ).pow _))
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    set signC : ℝ := if 0 ≤ m then (-1 : ℝ) ^ m.natAbs
      else ((ℓ - m.natAbs).factorial : ℝ) / ((ℓ + m.natAbs).factorial : ℝ)
    have hhom : (MvPolynomial.C ((normFactor ℓ m * signC : ℝ) : ℂ) *
        Z ^ m.natAbs * solidZonal3D ℓ m.natAbs).IsHomogeneous ℓ := by
      have h1 := ((MvPolynomial.isHomogeneous_C (Fin 3)
        ((normFactor ℓ m * signC : ℝ) : ℂ)).mul (hZhom.pow m.natAbs)).mul hzhom
      rwa [show 0 + 1 * m.natAbs + d = ℓ by omega] at h1
    refine MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hhom, ?_⟩
    rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul,
      map_smul, ← smul_zero ((normFactor ℓ m * signC : ℝ) : ℂ)]
    congr 1
    have hz_eq : solidZonal3D ℓ m.natAbs = ∑ j ∈ Finset.range (d + 1), if (d - j) % 2 = 0 then
        MvPolynomial.C (Q.coeff j : ℂ) *
          (MvPolynomial.X 2 ^ j * MvPolynomial.normSq (Fin 3) ℂ ^ ((d - j) / 2))
      else 0 := by
      rw [solidZonal3D_def]
      exact Finset.sum_congr rfl fun j _ ↦ by
        split_ifs with h
        · rw [mul_assoc]
        · rfl
    rw [hz_eq]
    refine laplacian_az_sum_zonal_eq_zero phaseC hphase_sq m.natAbs d Q.coeff fun j hj _ ↦ ?_
    have hrel := iterate_derivative_legendre_coeff_relation ℓ m.natAbs j
    have hd_eq : (ℓ : ℝ) - (m.natAbs : ℝ) = (d : ℝ) := by simp [d, Nat.cast_sub hk]
    push_cast [(by omega : j ≤ d)] at hrel ⊢
    rw [← hd_eq]
    linear_combination hrel
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; exact Submodule.zero_mem _

/-- Continuous unit-sphere spherical harmonic $Y_\ell^m \in \mathcal{H}_\ell \subset
C(\mathbb{S}^2, \mathbb{C})$ defined as the restriction of `solidHarmonicPoly3D ℓ m`. -/
@[expose]
def sphereHarmonic3D (ℓ : ℕ) (m : ℤ) : C(S2, ℂ) :=
  MvPolynomial.sphereEval (solidHarmonicPoly3D ℓ m)

lemma sphereHarmonic3D_def (ℓ : ℕ) (m : ℤ) :
    sphereHarmonic3D ℓ m = MvPolynomial.sphereEval (solidHarmonicPoly3D ℓ m) := rfl

/-- Every `sphereHarmonic3D ℓ m` belongs to
`(MvPolynomial.harmonicSphereRestriction (Fin 3) (R := ℂ) ℓ).range`. -/
theorem sphereHarmonic3D_mem_complexSphericalHarmonicSubmodule3D (ℓ : ℕ) (m : ℤ) :
    sphereHarmonic3D ℓ m ∈
      (MvPolynomial.harmonicSphereRestriction (Fin 3) (R := ℂ) ℓ).range :=
  ⟨⟨solidHarmonicPoly3D ℓ m, solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ m⟩,
    MvPolynomial.harmonicSphereRestriction_coe ℓ _⟩

/-- Spherical evaluation `sphereHarmonic3D ℓ m (colatSpherePoint θ φ) =
sphericalHarmonic ℓ m φ θ` on `θ ∈ [0, π]`. -/
@[simp, grind =]
theorem sphereHarmonic3D_colatSpherePoint (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    sphereHarmonic3D ℓ m (colatSpherePoint θ φ) = sphericalHarmonic ℓ m φ θ := by
  rw [sphereHarmonic3D_def, MvPolynomial.sphereEval_apply, coe_colatSpherePoint]
  simpa [Complex.coe_algebraMap] using eval_solidHarmonicPoly3D_polarPoint3D ℓ m 1 hθ φ

/-- **Eq. (3.1)** conjugation symmetry on the unit sphere:
$\overline{Y_\ell^m(\omega)} = (-1)^m Y_\ell^{-m}(\omega)$ for all $\omega \in \mathbb{S}^2$. -/
theorem star_sphereHarmonic3D (ℓ : ℕ) (m : ℤ) (ω : S2) :
    star (sphereHarmonic3D ℓ m ω) = (-1 : ℂ) ^ m * sphereHarmonic3D ℓ (-m) ω := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  rw [sphereHarmonic3D_colatSpherePoint ℓ m hθ φ, sphereHarmonic3D_colatSpherePoint ℓ (-m) hθ φ]
  have h := star_sphericalHarmonic_neg ℓ (-m) φ θ
  rw [neg_neg] at h
  rw [h, zpow_neg, show ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m by
    have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
    exact inv_eq_of_mul_eq_one_right hsq]

/-- Conjugation symmetry of `solidHarmonicPoly3D` evaluated at any point of $\mathbb{R}^3$. -/
theorem star_eval_solidHarmonicPoly3D (ℓ : ℕ) (m : ℤ) (x : E3) :
    star (MvPolynomial.eval (fun i ↦ (x i : ℂ)) (solidHarmonicPoly3D ℓ m)) =
      (-1 : ℂ) ^ m * MvPolynomial.eval (fun i ↦ (x i : ℂ)) (solidHarmonicPoly3D ℓ (-m)) := by
  have hhom : (solidHarmonicPoly3D ℓ m).IsHomogeneous ℓ :=
    (MvPolynomial.mem_harmonicSubmodule_iff.mp
      (solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ m)).1
  have hhom' : (solidHarmonicPoly3D ℓ (-m)).IsHomogeneous ℓ :=
    (MvPolynomial.mem_harmonicSubmodule_iff.mp
      (solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ (-m))).1
  by_cases hx : x = 0
  · subst hx
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · have h0 : (fun i : Fin 3 ↦ ((0 : E3) i : ℂ)) =
          fun i ↦ ((polarPoint3D 0 0 0 i : ℝ) : ℂ) := by
        ext i; fin_cases i <;> simp [polarPoint3D_def]
      rw [h0, eval_solidHarmonicPoly3D_polarPoint3D 0 m 0 ⟨le_rfl, Real.pi_pos.le⟩ 0,
        eval_solidHarmonicPoly3D_polarPoint3D 0 (-m) 0 ⟨le_rfl, Real.pi_pos.le⟩ 0]
      simp only [Complex.ofReal_zero, pow_zero, one_mul]
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · rw [sphericalHarmonic_eq_zero_of_lt (by omega),
          sphericalHarmonic_eq_zero_of_gt (by omega)]; simp
      · simp [sphericalHarmonic_zero_right]
      · rw [sphericalHarmonic_eq_zero_of_gt (by omega),
          sphericalHarmonic_eq_zero_of_lt (by omega)]; simp
    · have hz (q : MvPolynomial (Fin 3) ℂ) (hq : q.IsHomogeneous ℓ) :
          MvPolynomial.eval (fun i : Fin 3 ↦ ((0 : E3) i : ℂ)) q = 0 := by
        simpa [zero_pow hℓ.ne'] using hq.eval_smul 0 (fun _ : Fin 3 ↦ (1 : ℂ))
      rw [hz _ hhom, hz _ hhom', star_zero, mul_zero]
  · set ω : S2 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hcoord : (fun i ↦ (x i : ℂ)) = (‖x‖ : ℂ) • fun i ↦ (ω.val i : ℂ) := by
      ext i
      simp only [ω, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hnorm, Complex.ofReal_one, one_mul]
    have heval (q : MvPolynomial (Fin 3) ℂ) :
        MvPolynomial.eval (fun i ↦ (ω.val i : ℂ)) q = MvPolynomial.sphereEval q ω := by
      rw [MvPolynomial.sphereEval_apply]; simp [Complex.coe_algebraMap]
    rw [hcoord, hhom.eval_smul, hhom'.eval_smul, heval, heval, ← sphereHarmonic3D_def,
      ← sphereHarmonic3D_def, star_mul', ← Complex.ofReal_pow, Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def, star_sphereHarmonic3D]
    ring

end SphericalHarmonic
