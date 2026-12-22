module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import PaperLib.Geometry.Sphere.LinearIsometry
public import PaperLib.Geometry.Sphere.SphericalDistanceGraph.CompactTheta

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Zonal Harmonic Kernels, Householder Slices, and the Slice Funk–Hecke Formula

On unit spheres of Euclidean spaces `EuclideanSpace ℝ (Fin d)` (`3 ≤ d`), we develop continuous
positive-semidefinite zonal harmonic and ultraspherical kernels, the Householder spherical slice
parametrization, the spherical Poisson kernel and its uniform approximate identity, and the
spherical slice Funk–Hecke formula.

## Main declarations

* `PaperLib.MvPolynomial.zonalHarmonicKernel`, `PaperLib.MvPolynomial.sphericalLegendreKernel`,
  `PaperLib.MvPolynomial.zonalHarmonicKernel_eq_finrank_smul_sphericalLegendreKernel`,
  `PaperLib.MvPolynomial.isPosSemidefKernel_zonalHarmonicKernel`,
  `PaperLib.MvPolynomial.isPosSemidefKernel_sphericalLegendreKernel`,
  `PaperLib.MvPolynomial.integral_zonalHarmonicKernel_right`,
  `PaperLib.MvPolynomial.integral_sphericalLegendreKernel_right`.
* `PaperLib.MvPolynomial.sphereNorthPole`, `PaperLib.MvPolynomial.sphereEquatorialEmb`,
  `PaperLib.MvPolynomial.sphereEquatorialProj`, `PaperLib.MvPolynomial.sphereHouseholder`,
  `PaperLib.MvPolynomial.sphericalSliceSphere`, `PaperLib.MvPolynomial.range_sphericalSliceSphere`,
  `PaperLib.MvPolynomial.sphericalSliceHomeomorph`.
* `PaperLib.MvPolynomial.spherePoissonKernel`, `PaperLib.MvPolynomial.hasSum_spherePoissonKernel`,
  `PaperLib.MvPolynomial.tendstoUniformly_spherePoissonKernel`,
  `PaperLib.MvPolynomial.tendsto_sup_spherePoissonKernel_approx`,
  `PaperLib.MvPolynomial.tendstoUniformly_integral_spherePoissonKernel_mul`,
  `PaperLib.MvPolynomial.integral_sphericalSliceSphere_harmonic`,
  `PaperLib.MvPolynomial.integral_sphericalSliceSphere_zonalHarmonic`.

## References

* Y. Xu, *Funk-Hecke formula for orthogonal polynomials on spheres and on balls*, Bull. London
  Math. Soc. **32** (2000), no. 4, 447–457, `doi:10.1112/s0024609300007001`.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*, Springer
  Monogr. Math., Springer, New York, 2013, `doi:10.1007/978-1-4614-6660-4`.
* C. Müller, *Spherical Harmonics*, Lecture Notes in Math. **17**, Springer, Berlin, 1966,
  `doi:10.1007/bfb0094775`.
* K. Castillo, *A proof of the Szegő conjecture on Jacobi extrema*, arXiv:2608.01404 (2026) (CC0
  1.0). -/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Nat Topology

namespace PaperLib

open _root_.MvPolynomial

namespace MvPolynomial

section ZonalKernels

/-- Bundled **zonal spherical harmonic kernel** `Z_l(η, ξ)` of degree `l` on `S^{d-1}`. -/
def zonalHarmonicKernel (d l : ℕ) : C((sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1), ℝ) where
  toFun p := (zonalHarmonic l p.1 : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) p.2
  continuous_toFun := by
    let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin d) l)
    rw [show (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ
      (Fin d)) 1) ↦ (zonalHarmonic l p.1 : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) p.2) =
      fun p ↦ ∑ j,
        ((sphericalHarmonicEquivLp l).symm (b j) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ℝ)) p.2 *
        ((sphericalHarmonicEquivLp l).symm (b j) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ℝ)) p.1 from
      funext fun p ↦ zonalHarmonic_apply_eq_sum_orthonormalBasis l b p.1 p.2]; fun_prop

/-- Definitional unfolding of `PaperLib.MvPolynomial.zonalHarmonicKernel`. -/
theorem zonalHarmonicKernel_def (d l : ℕ) : (zonalHarmonicKernel d l : (sphere (0 : EuclideanSpace
  ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ) =
    fun p ↦ (zonalHarmonic l p.1 : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) p.2 := (rfl)

@[simp, grind =] theorem zonalHarmonicKernel_apply (d l : ℕ) (p : (sphere (0 : EuclideanSpace ℝ
  (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    zonalHarmonicKernel d l p =
      (zonalHarmonic l p.1 : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) p.2 := (rfl)

/-- Symmetry of `zonalHarmonicKernel`: `Z_l(η, ξ) = Z_l(ξ, η)`. -/
theorem zonalHarmonicKernel_symm (d l : ℕ) (η ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    zonalHarmonicKernel d l (η, ξ) = zonalHarmonicKernel d l (ξ, η) := zonalHarmonic_symm l η ξ

/-- Orthonormal-basis outer-product expansion of `zonalHarmonicKernel d l`. -/
theorem zonalHarmonicKernel_eq_sum_outerProdKernel (d l : ℕ) {J : Type*} [Fintype J]
    (b : OrthonormalBasis J ℝ (sphericalHarmonicLpSubmodule (Fin d) l)) : zonalHarmonicKernel d l =
      ∑ j : J, ContinuousMap.outerProdKernel
        (((sphericalHarmonicEquivLp l).symm (b j) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ℝ))) := by
  ext p; rw [zonalHarmonicKernel_apply, zonalHarmonic_apply_eq_sum_orthonormalBasis l b p.1 p.2,
    sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [ContinuousMap.outerProdKernel_apply, mul_comm]

/-- For every `d` and `l`, `zonalHarmonicKernel d l` is a continuous positive-semidefinite
kernel. -/
theorem isPosSemidefKernel_zonalHarmonicKernel (d l : ℕ) :
    ContinuousMap.IsPosSemidefKernel (zonalHarmonicKernel d l) := by
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule (Fin d) l)
  rw [zonalHarmonicKernel_eq_sum_outerProdKernel d l b]
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) l))),
      ContinuousMap.IsPosSemidefKernel (∑ j ∈ s, ContinuousMap.outerProdKernel
        (((sphericalHarmonicEquivLp l).symm (b j) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ℝ)))) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ContinuousMap.isPosSemidefKernel_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ContinuousMap.IsPosSemidefKernel.add
        (ContinuousMap.isPosSemidefKernel_outerProdKernel _) ih
  exact hsum Finset.univ

/-- Continuous bundled **normalized ultraspherical kernel** `(η, ξ) ↦ P_l^(d)(⟪η, ξ⟫)` on
`S^{d-1}`. -/
def sphericalLegendreKernel (d l : ℕ) : C((sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1), ℝ) where
  toFun p := (sphericalLegendrePoly d l).eval ⟪(p.1 : EuclideanSpace ℝ (Fin d)),
    (p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ
  continuous_toFun := (sphericalLegendrePoly d l).continuous.comp
    (continuous_inner.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)))

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalLegendreKernel`. -/
theorem sphericalLegendreKernel_def (d l : ℕ) : (sphericalLegendreKernel d l : (sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ) =
    fun p ↦ (sphericalLegendrePoly d l).eval ⟪(p.1 : EuclideanSpace ℝ (Fin d)),
      (p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := (rfl)

@[simp, grind =] theorem sphericalLegendreKernel_apply (d l : ℕ) (p : (sphere (0 : EuclideanSpace ℝ
  (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    sphericalLegendreKernel d l p =
      (sphericalLegendrePoly d l).eval ⟪(p.1 : EuclideanSpace ℝ (Fin d)),
        (p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := (rfl)

/-- Symmetry of `sphericalLegendreKernel`. -/
theorem sphericalLegendreKernel_symm (d l : ℕ) (η ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphericalLegendreKernel d l (η, ξ) = sphericalLegendreKernel d l (ξ, η) := by
  simp [real_inner_comm]

private lemma finrank_harmonicSubmodule_fin_pos {d : ℕ} (hd : 3 ≤ d) (l : ℕ) :
    0 < (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ l) : ℝ) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [finrank_harmonicSubmodule_fin hd l]
  exact mul_pos (div_pos (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))
    (Polynomial.eval_one_gegenbauerPoly_pos (by linarith) l)

/-- For `3 ≤ d`, `zonalHarmonicKernel d l` equals `dim H_l(ℝ^d) • sphericalLegendreKernel d l`. -/
theorem zonalHarmonicKernel_eq_finrank_smul_sphericalLegendreKernel {d : ℕ} (hd : 3 ≤ d) (l : ℕ) :
    zonalHarmonicKernel d l =
      (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ l) : ℝ) • sphericalLegendreKernel d l := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  ext ⟨η, ξ⟩
  rw [zonalHarmonicKernel_apply, smul_apply, smul_eq_mul,
    sphericalLegendreKernel_apply, zonalHarmonic_fin_apply hd l η ξ,
    finrank_harmonicSubmodule_fin hd l, eval_sphericalLegendrePoly_eq_div]
  have hpos := (Polynomial.eval_one_gegenbauerPoly_pos (by linarith : 0 < ((d : ℝ) - 2) / 2) l).ne'
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hpos, hd2]

/-- For `3 ≤ d`, `sphericalLegendreKernel d l` equals
`(dim H_l(ℝ^d))⁻¹ • zonalHarmonicKernel d l`. -/
theorem sphericalLegendreKernel_eq_inv_finrank_smul_zonalHarmonicKernel {d : ℕ} (hd : 3 ≤ d)
    (l : ℕ) : sphericalLegendreKernel d l =
      (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ l) : ℝ)⁻¹ • zonalHarmonicKernel d l := by
  rw [zonalHarmonicKernel_eq_finrank_smul_sphericalLegendreKernel hd l, smul_smul,
    inv_mul_cancel₀ (finrank_harmonicSubmodule_fin_pos hd l).ne', one_smul]

/-- For `3 ≤ d`, `sphericalLegendreKernel d l` is a continuous positive-semidefinite kernel. -/
theorem isPosSemidefKernel_sphericalLegendreKernel {d : ℕ} (hd : 3 ≤ d) (l : ℕ) :
    ContinuousMap.IsPosSemidefKernel (sphericalLegendreKernel d l) := by
  rw [sphericalLegendreKernel_eq_inv_finrank_smul_zonalHarmonicKernel hd l]
  exact ContinuousMap.IsPosSemidefKernel.smul
    (inv_nonneg.mpr (finrank_harmonicSubmodule_fin_pos hd l).le)
    (isPosSemidefKernel_zonalHarmonicKernel d l)

/-- Integrating `zonalHarmonicKernel d l (η, ξ)` in `ξ` against `uniformSphereMeasure` gives `1`
when `l = 0` and `0` when `l ≠ 0` (`3 ≤ d`). -/
theorem integral_zonalHarmonicKernel_right {d : ℕ} (hd : 3 ≤ d) (l : ℕ) (η : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) :
    ∫ ξ, zonalHarmonicKernel d l (η, ξ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      if l = 0 then 1 else 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rcases eq_or_ne l 0 with rfl | hl; · simp [zonalHarmonicKernel_apply, zonalHarmonic_zero]
  simp only [hl, ↓reduceIte]
  rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic l η).property with ⟨p, hp, hpeq⟩
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ harmonicSubmodule (Fin d) ℝ 0 :=
    mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one (Fin d) ℝ,
      (isHomogeneous_one (Fin d) ℝ).laplacian_eq_zero_of_le_one (by omega)⟩
  refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans
    (integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp h1 hl)
  change (zonalHarmonic l η : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) ξ =
    sphereEval p ξ * sphereEval 1 ξ
  rw [hpeq, map_one, one_apply, mul_one]

/-- Integrating `sphericalLegendreKernel d l (η, ξ)` in `ξ` against `uniformSphereMeasure` gives
`1` when `l = 0` and `0` when `l ≠ 0` (`3 ≤ d`). -/
theorem integral_sphericalLegendreKernel_right {d : ℕ} (hd : 3 ≤ d) (l : ℕ) (η : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) :
    ∫ ξ, sphericalLegendreKernel d l (η, ξ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      if l = 0 then 1 else 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rcases eq_or_ne l 0 with rfl | hl; · simp [sphericalLegendreKernel_apply]
  rw [show (fun ξ ↦ sphericalLegendreKernel d l (η, ξ)) =
    fun ξ ↦ (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ l) : ℝ)⁻¹ *
      zonalHarmonicKernel d l (η, ξ) by
        ext ξ; simpa using congrArg (fun K : C(_, ℝ) ↦ K (η, ξ))
          (sphericalLegendreKernel_eq_inv_finrank_smul_zonalHarmonicKernel hd l),
    integral_const_mul, integral_zonalHarmonicKernel_right hd l η]; simp [hl]

end ZonalKernels

/-! ### Householder slice parametrization -/

section HouseholderSlice

/-- The **north pole** `e_d = (0, …, 0, 1)` on `S^{d-1}` (`[NeZero d]`). -/
def sphereNorthPole (d : ℕ) [NeZero d] : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ 1, by simp⟩

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphereNorthPole`. -/
theorem sphereNorthPole_def (d : ℕ) [NeZero d] : sphereNorthPole d =
    ⟨EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ 1, by simp⟩ := (rfl)

/-- Coercion of `PaperLib.MvPolynomial.sphereNorthPole` to `EuclideanSpace ℝ (Fin d)`. -/
@[grind =] theorem coe_sphereNorthPole (d : ℕ) [NeZero d] : (sphereNorthPole d : EuclideanSpace ℝ
  (Fin d)) =
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ 1 := (rfl)

/-- The **equatorial isometric embedding** `ι : ℝ^{d-1} →ₗᵢ[ℝ] ℝ^d` (`0` in the north-pole
coordinate). -/
def sphereEquatorialEmb (d : ℕ) : (EuclideanSpace ℝ (Fin (d - 1))) →ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin
  d)) where
  toFun u := WithLp.toLp 2 fun i : Fin d ↦ if h : (i : ℕ) < d - 1 then u.ofLp ⟨i, h⟩ else 0
  map_add' _ _ := by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext i; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  norm_map' u := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
    let emb : Fin (d - 1) ↪ Fin d := Fin.castLEEmb (Nat.sub_le d 1)
    have hmap : ∑ j : Fin (d - 1), ‖u.ofLp j‖ ^ 2 = ∑ i ∈ Finset.univ.map emb,
        ‖(if h : (i : ℕ) < d - 1 then u.ofLp ⟨i, h⟩ else 0 : ℝ)‖ ^ 2 := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by
        have hj : ((emb j : Fin d) : ℕ) = (j : ℕ) := rfl; simp [hj, j.isLt]
    rw [hmap]; refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hnot : ¬ ((i : ℕ) < d - 1) := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

/-- Definitional coordinate formula for `PaperLib.MvPolynomial.sphereEquatorialEmb`. -/
theorem sphereEquatorialEmb_def (d : ℕ) (u : EuclideanSpace ℝ (Fin (d - 1))) : sphereEquatorialEmb
  d u =
    WithLp.toLp 2 fun i : Fin d ↦ if h : (i : ℕ) < d - 1 then u.ofLp ⟨i, h⟩ else 0 := (rfl)

@[simp, grind =] theorem sphereEquatorialEmb_apply_castLE (d : ℕ) (u : EuclideanSpace ℝ (Fin (d -
  1)))
    (j : Fin (d - 1)) : (sphereEquatorialEmb d u) (Fin.castLE (Nat.sub_le d 1) j) = u j := by
  change (if h : ((Fin.castLE (Nat.sub_le d 1) j : Fin d) : ℕ) < d - 1 then u.ofLp ⟨_, h⟩
    else 0) = u.ofLp j; simp [j.isLt]

@[simp, grind =] theorem sphereEquatorialEmb_apply_last (d : ℕ) [NeZero d] (u : EuclideanSpace ℝ
  (Fin (d - 1))) :
    (sphereEquatorialEmb d u) ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ = 0 := by
  change (if h : d - 1 < d - 1 then u.ofLp ⟨d - 1, h⟩ else 0) = 0; simp

@[simp, grind =] theorem inner_sphereNorthPole_sphereEquatorialEmb (d : ℕ) [NeZero d]
    (u : EuclideanSpace ℝ (Fin (d - 1))) : ⟪(sphereNorthPole d : EuclideanSpace ℝ (Fin d)),
      sphereEquatorialEmb d u⟫_ℝ = 0 := by
  rw [coe_sphereNorthPole, EuclideanSpace.inner_single_left]; simp

@[simp, grind =] theorem inner_sphereEquatorialEmb_sphereNorthPole (d : ℕ) [NeZero d]
    (u : EuclideanSpace ℝ (Fin (d - 1))) : ⟪sphereEquatorialEmb d u,
      (sphereNorthPole d : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_sphereNorthPole_sphereEquatorialEmb]

/-- Continuous linear projection `ℝ^d →L[ℝ] ℝ^{d-1}` onto the first `d - 1` coordinates. -/
def sphereEquatorialProj (d : ℕ) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin (d -
  1))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun j : Fin (d - 1) ↦ z.ofLp (Fin.castLE (Nat.sub_le d 1) j)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphereEquatorialProj`. -/
theorem sphereEquatorialProj_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : sphereEquatorialProj d z =
    WithLp.toLp 2 fun j : Fin (d - 1) ↦ z.ofLp (Fin.castLE (Nat.sub_le d 1) j) := (rfl)

@[simp, grind =] theorem sphereEquatorialProj_apply (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) (j : Fin
  (d - 1)) :
    (sphereEquatorialProj d z) j = z (Fin.castLE (Nat.sub_le d 1) j) := (rfl)

@[simp, grind =] theorem sphereEquatorialProj_emb (d : ℕ) (u : EuclideanSpace ℝ (Fin (d - 1))) :
    sphereEquatorialProj d (sphereEquatorialEmb d u) = u := by
  ext j; exact sphereEquatorialEmb_apply_castLE d u j

@[simp, grind =] theorem sphereEquatorialProj_northPole (d : ℕ) [NeZero d] :
    sphereEquatorialProj d (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext j
  have hne : Fin.castLE (Nat.sub_le d 1) j ≠ ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ :=
    fun h ↦ (Nat.ne_of_lt j.isLt) (congrArg Fin.val h)
  simp [sphereEquatorialProj_apply, coe_sphereNorthPole, hne]

private lemma eq_inner_northPole_smul_add_emb_proj {d : ℕ} [NeZero d] (z : EuclideanSpace ℝ (Fin
  d)) :
    z = ⟪(sphereNorthPole d : EuclideanSpace ℝ (Fin d)),
      z⟫_ℝ • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
        sphereEquatorialEmb d (sphereEquatorialProj d z) := by
  ext i; rw [coe_sphereNorthPole, EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_trivial, one_mul]
  by_cases hi : (i : ℕ) < d - 1
  · have hne : i ≠ ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ :=
      fun h ↦ (Nat.ne_of_lt hi) (congrArg Fin.val h)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hne, ↓reduceIte, smul_eq_mul,
      mul_zero, zero_add]
    exact (sphereEquatorialEmb_apply_castLE d (sphereEquatorialProj d z) ⟨i, hi⟩).symm
  · have hi_eq : i = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ :=
      Fin.ext (by dsimp only; have := i.isLt; omega)
    subst hi_eq; simp [PiLp.add_apply, PiLp.smul_apply]

/-- The **Householder reflection** `R_x ∈ O(d)` sending `sphereNorthPole d` to `x`. -/
def sphereHouseholder {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
  (EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin d)) :=
  (ℝ ∙ ((x : EuclideanSpace ℝ (Fin d)) - (sphereNorthPole d : EuclideanSpace ℝ (Fin
    d))))ᗮ.reflection

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphereHouseholder`. -/
theorem sphereHouseholder_def {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereHouseholder x =
      (ℝ ∙ ((x : EuclideanSpace ℝ (Fin d)) - (sphereNorthPole d : EuclideanSpace ℝ (Fin
      d))))ᗮ.reflection := (rfl)

@[simp, grind =] theorem sphereHouseholder_symm {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace
  ℝ (Fin d)) 1) :
    (sphereHouseholder x).symm = sphereHouseholder x := Submodule.reflection_symm

@[simp, grind =] theorem sphereHouseholder_sphereHouseholder {d : ℕ} [NeZero d] (x : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) : sphereHouseholder x (sphereHouseholder x z) = z :=
  Submodule.reflection_reflection _ z

@[simp, grind =] theorem sphereHouseholder_apply_coe_self {d : ℕ} [NeZero d] (x : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) :
    sphereHouseholder x (x : EuclideanSpace ℝ (Fin d)) =
      (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) :=
  Submodule.reflection_sub
    ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere (sphereNorthPole d)).symm)

/-- The Householder reflection `sphereHouseholder x` sends `sphereNorthPole d` to `x`. -/
@[simp, grind =] theorem sphereHouseholder_sphereNorthPole {d : ℕ} [NeZero d] (x : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) :
    sphereHouseholder x (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) =
      (x : EuclideanSpace ℝ (Fin d)) := by
  rw [← sphereHouseholder_apply_coe_self x, sphereHouseholder_sphereHouseholder]

/-- At `x = sphereNorthPole d`, `sphereHouseholder` is `LinearIsometryEquiv.refl`. -/
@[simp, grind =] theorem sphereHouseholder_self (d : ℕ) [NeZero d] :
    sphereHouseholder (sphereNorthPole d) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearIsometryEquiv.ext fun z ↦ by
    rw [sphereHouseholder_def]; exact Submodule.reflection_mem_subspace_eq_self (by simp)

/-- Explicit Householder reflection formula when `x ≠ sphereNorthPole d`:
`R_x(z) = z - 2 * (⟪z, x - e_d⟫ / ‖x - e_d‖^2) • (x - e_d)`. -/
theorem sphereHouseholder_apply_of_ne {d : ℕ} [NeZero d] {x : sphere (0 : EuclideanSpace ℝ (Fin d))
  1} (hx : x ≠ sphereNorthPole d)
    (z : EuclideanSpace ℝ (Fin d)) : sphereHouseholder x z =
      z - (2 * (⟪z,
      (x : EuclideanSpace ℝ (Fin d)) - (sphereNorthPole d : EuclideanSpace ℝ (Fin d))⟫_ℝ /
      ‖(x : EuclideanSpace ℝ (Fin d)) - (sphereNorthPole d : EuclideanSpace ℝ (Fin d))‖ ^ 2)) •
      ((x : EuclideanSpace ℝ (Fin d)) - (sphereNorthPole d : EuclideanSpace ℝ (Fin d))) := by
  set v : EuclideanSpace ℝ (Fin d) :=
    (x : EuclideanSpace ℝ (Fin d)) - (sphereNorthPole d : EuclideanSpace ℝ (Fin d))
  have hv_sq : 0 < ‖v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hx)))
  let c : ℝ := ⟪z, v⟫_ℝ / ‖v‖ ^ 2
  have hw_orth : z - c • v ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial,
      div_mul_cancel₀ _ hv_sq.ne', sub_self]
  conv_lhs => rw [(sub_add_cancel z (c • v)).symm]
  rw [sphereHouseholder_def, map_add, map_smul, Submodule.reflection_mem_subspace_eq_self hw_orth,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg]; module

/-- Unit-norm identity `‖t • e_d + √(1 - t^2) • ι u‖ = 1` for `t ∈ [-1, 1]` and `u ∈ S^{d-2}`. -/
theorem norm_smul_sphereNorthPole_add_sqrt_emb {d : ℕ} [NeZero d] {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    ‖t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
        Real.sqrt (1 - t ^ 2) • sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1)))‖ = 1 :=
          by
  have hsq : ‖t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
      Real.sqrt (1 - t ^ 2) • sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1)))‖ ^ 2 =
        1 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right,
      inner_sphereNorthPole_sphereEquatorialEmb, mul_zero, mul_zero, mul_zero, add_zero,
      norm_smul, norm_eq_of_mem_sphere (sphereNorthPole d), mul_one, Real.norm_eq_abs, sq_abs,
      norm_smul, LinearIsometry.norm_map, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by nlinarith [ht.1, ht.2])]; ring
  nlinarith [norm_nonneg (t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
    Real.sqrt (1 - t ^ 2) • sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1))))]

/-- The **spherical slice parametrization** `y(x, t, u) = R_x(t • e_d + √(1 - t^2) • ι u)`
mapping `S^{d-2}` into `{y ∈ S^{d-1} | ⟪x, y⟫ = t}` for `t ∈ [-1, 1]`. -/
def sphericalSliceSphere {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
  (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (sphereHouseholder x).sphereHomeomorph 1
    ⟨t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
      Real.sqrt (1 - t ^ 2) • sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1))),
      mem_sphere_zero_iff_norm.mpr (norm_smul_sphereNorthPole_add_sqrt_emb ht u)⟩

/-- Definitional unfolding of `PaperLib.MvPolynomial.sphericalSliceSphere`. -/
theorem sphericalSliceSphere_def {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
      sphericalSliceSphere x ht u =
      (sphereHouseholder x).sphereHomeomorph 1
        ⟨t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
            Real.sqrt (1 - t ^ 2) • sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1))),
          mem_sphere_zero_iff_norm.mpr (norm_smul_sphereNorthPole_add_sqrt_emb ht u)⟩ := (rfl)

/-- Coercion of `PaperLib.MvPolynomial.sphericalSliceSphere` via `sphereHouseholder`. -/
@[grind =] theorem coe_sphericalSliceSphere {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ
  (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
      (sphericalSliceSphere x ht u : EuclideanSpace ℝ (Fin d)) =
      sphereHouseholder x (t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
        Real.sqrt (1 - t ^ 2) • sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1)))) := by
  rw [sphericalSliceSphere_def, LinearIsometryEquiv.coe_sphereHomeomorph_apply]

/-- Orthogonal decomposition form `y(x, t, u) = t • x + √(1 - t^2) • R_x(ι u)`. -/
theorem coe_sphericalSliceSphere_eq_add {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin
  d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
      (sphericalSliceSphere x ht u : EuclideanSpace ℝ (Fin d)) =
      t • (x : EuclideanSpace ℝ (Fin d)) +
        Real.sqrt (1 - t ^ 2) • sphereHouseholder x (sphereEquatorialEmb d (u : EuclideanSpace ℝ
          (Fin (d - 1)))) := by
  rw [coe_sphericalSliceSphere, map_add, map_smul, map_smul, sphereHouseholder_sphereNorthPole]

/-- Continuity of `sphericalSliceSphere x ht : S^{d-2} → S^{d-1}`. -/
theorem continuous_sphericalSliceSphere {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin
  d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Continuous (sphericalSliceSphere x ht) := by
  have hc : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
    (⟨t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) +
      Real.sqrt (1 - t ^ 2) • sphereEquatorialEmb d (u : EuclideanSpace ℝ (Fin (d - 1))),
    mem_sphere_zero_iff_norm.mpr (norm_smul_sphereNorthPole_add_sqrt_emb ht u)⟩ : sphere (0 :
      EuclideanSpace ℝ (Fin d)) 1)) :=
    Continuous.subtype_mk (by fun_prop) _
  exact ((sphereHouseholder x).sphereHomeomorph 1).continuous.comp hc

/-- Every point `sphericalSliceSphere x ht u` has inner product `t` with `x`. -/
@[simp, grind =] theorem inner_sphericalSliceSphere {d : ℕ} [NeZero d] (x : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin d)), (sphericalSliceSphere x ht u : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      t := by
  conv_lhs => rw [← sphereHouseholder_sphereNorthPole x]
  rw [coe_sphericalSliceSphere, (sphereHouseholder x).inner_map_map, inner_add_right,
    inner_smul_right, inner_smul_right, inner_sphereNorthPole_sphereEquatorialEmb,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (sphereNorthPole d)]; ring

private lemma norm_sphereEquatorialProj_householder {d : ℕ} [NeZero d] {x y : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1} {t : ℝ}
    (hy : ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = t) :
    ‖sphereEquatorialProj d (sphereHouseholder x (y : EuclideanSpace ℝ (Fin d)))‖ =
      Real.sqrt (1 - t ^ 2) := by
  set z : EuclideanSpace ℝ (Fin d) := sphereHouseholder x (y : EuclideanSpace ℝ (Fin d))
  have hz_inner : ⟪(sphereNorthPole d : EuclideanSpace ℝ (Fin d)), z⟫_ℝ = t := by
    rw [← (sphereHouseholder x).inner_map_map, sphereHouseholder_sphereNorthPole,
      sphereHouseholder_sphereHouseholder, hy]
  have hz_decomp := eq_inner_northPole_smul_add_emb_proj z; rw [hz_inner] at hz_decomp
  have hz_norm : ‖z‖ ^ 2 = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere y, one_pow]
  have hpyth : ‖z‖ ^ 2 = t ^ 2 + ‖sphereEquatorialProj d z‖ ^ 2 := by
    conv_lhs => rw [hz_decomp]
    rw [norm_add_sq_real, inner_smul_left, inner_sphereNorthPole_sphereEquatorialEmb, mul_zero,
      mul_zero, add_zero, norm_smul, norm_eq_of_mem_sphere (sphereNorthPole d), mul_one,
      Real.norm_eq_abs, sq_abs, LinearIsometry.norm_map]
  rw [← Real.sqrt_sq (norm_nonneg (sphereEquatorialProj d z)),
    show ‖sphereEquatorialProj d z‖ ^ 2 = 1 - t ^ 2 by linarith]

/-- For `2 ≤ d` and `t ∈ [-1, 1]`, `Set.range (sphericalSliceSphere x ht)` is
`{y ∈ S^{d-1} | ⟪x, y⟫ = t}`. -/
theorem range_sphericalSliceSphere {d : ℕ} [NeZero d] (hd : 2 ≤ d) (x : sphere (0 : EuclideanSpace
  ℝ (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Set.range (sphericalSliceSphere x ht) =
      {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ⟪(x : EuclideanSpace ℝ (Fin d)),
      (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = t} := by
  refine Set.Subset.antisymm (by rintro _ ⟨u, rfl⟩; exact inner_sphericalSliceSphere x ht u) ?_
  intro y hy; set z : EuclideanSpace ℝ (Fin d) := sphereHouseholder x (y : EuclideanSpace ℝ (Fin d))
  set w : EuclideanSpace ℝ (Fin (d - 1)) := sphereEquatorialProj d z
  have hz_inner : ⟪(sphereNorthPole d : EuclideanSpace ℝ (Fin d)), z⟫_ℝ = t := by
    rw [← (sphereHouseholder x).inner_map_map, sphereHouseholder_sphereNorthPole,
      sphereHouseholder_sphereHouseholder, hy]
  have hz_decomp := eq_inner_northPole_smul_add_emb_proj z; rw [hz_inner] at hz_decomp
  have hw_norm : ‖w‖ = Real.sqrt (1 - t ^ 2) := norm_sphereEquatorialProj_householder hy
  set r : ℝ := Real.sqrt (1 - t ^ 2)
  by_cases hr : r = 0
  · have : NeZero (d - 1) := ⟨by omega⟩
    have hw0 : sphereEquatorialProj d z = 0 := norm_eq_zero.mp (hw_norm.trans hr)
    refine ⟨sphereNorthPole (d - 1), Subtype.ext ?_⟩
    rw [coe_sphericalSliceSphere, show Real.sqrt (1 - t ^ 2) = 0 from hr, zero_smul, add_zero]
    have hz0 : z = t • (sphereNorthPole d : EuclideanSpace ℝ (Fin d)) := by
      rw [hz_decomp, hw0, map_zero, add_zero]
    rw [← hz0]; exact sphereHouseholder_sphereHouseholder x (y : EuclideanSpace ℝ (Fin d))
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    refine ⟨⟨r⁻¹ • w, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr_pos.le, hw_norm, inv_mul_cancel₀ hr]⟩,
      Subtype.ext ?_⟩
    rw [coe_sphericalSliceSphere, show Real.sqrt (1 - t ^ 2) = r from rfl, map_smul,
      smul_inv_smul₀ hr,
        ← hz_decomp]; exact sphereHouseholder_sphereHouseholder x (y : EuclideanSpace ℝ (Fin d))

private lemma sliceInv_mem_sphere {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  {t : ℝ} (ht : |t| < 1)
    (y : {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ⟪(x : EuclideanSpace ℝ (Fin d)),
      (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = t}) :
    (Real.sqrt (1 - t ^ 2))⁻¹ •
        sphereEquatorialProj d (sphereHouseholder x (y.val : EuclideanSpace ℝ (Fin d))) ∈
      sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hr : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp ht])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    norm_sphereEquatorialProj_householder y.property, inv_mul_cancel₀ hr.ne']

/-- When `|t| < 1`, `sphericalSliceSphere` restricts to a homeomorphism between `S^{d-2}` and
`{y ∈ S^{d-1} | ⟪x, y⟫ = t}`. -/
def sphericalSliceHomeomorph {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t :
  ℝ} (ht : |t| < 1) :
    (sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) ≃ₜ {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      | ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = t} where
  toFun u := ⟨sphericalSliceSphere x (Set.mem_Icc.mpr (abs_le.mp ht.le)) u,
    inner_sphericalSliceSphere x (Set.mem_Icc.mpr (abs_le.mp ht.le)) u⟩
  invFun y := ⟨(Real.sqrt (1 - t ^ 2))⁻¹ • sphereEquatorialProj d (sphereHouseholder x (y.val :
    EuclideanSpace ℝ (Fin d))),
    sliceInv_mem_sphere x ht y⟩
  left_inv u := by
    have hr : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp ht])).ne'
    refine Subtype.ext ?_
    change (Real.sqrt (1 - t ^ 2))⁻¹ • sphereEquatorialProj d (sphereHouseholder x
      (sphericalSliceSphere x (Set.mem_Icc.mpr (abs_le.mp ht.le)) u : EuclideanSpace ℝ (Fin d))) =
        (u : EuclideanSpace ℝ (Fin (d - 1)))
    rw [coe_sphericalSliceSphere, sphereHouseholder_sphereHouseholder, map_add, map_smul,
      sphereEquatorialProj_northPole, smul_zero, zero_add, map_smul, sphereEquatorialProj_emb,
      inv_smul_smul₀ hr]
  right_inv y := by
    have hr : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp ht])).ne'
    refine Subtype.ext (Subtype.ext ?_)
    change (sphericalSliceSphere x (Set.mem_Icc.mpr (abs_le.mp ht.le))
      ⟨(Real.sqrt (1 - t ^ 2))⁻¹ • sphereEquatorialProj d (sphereHouseholder x (y.val :
        EuclideanSpace ℝ (Fin d))),
        sliceInv_mem_sphere x ht y⟩ : EuclideanSpace ℝ (Fin d)) = (y.val : EuclideanSpace ℝ (Fin d))
    rw [coe_sphericalSliceSphere, map_smul, smul_inv_smul₀ hr]
    set z : EuclideanSpace ℝ (Fin d) := sphereHouseholder x (y.val : EuclideanSpace ℝ (Fin d))
    have hz_inner : ⟪(sphereNorthPole d : EuclideanSpace ℝ (Fin d)), z⟫_ℝ = t := by
      rw [← (sphereHouseholder x).inner_map_map, sphereHouseholder_sphereNorthPole,
        sphereHouseholder_sphereHouseholder, y.property]
    have hz_decomp := eq_inner_northPole_smul_add_emb_proj z; rw [hz_inner] at hz_decomp
    rw [← hz_decomp]; exact sphereHouseholder_sphereHouseholder x (y.val : EuclideanSpace ℝ (Fin d))
  continuous_toFun := (continuous_sphericalSliceSphere x
    (Set.mem_Icc.mpr (abs_le.mp ht.le))).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) (sliceInv_mem_sphere x ht)

/-- Definitional forward formula for `PaperLib.MvPolynomial.sphericalSliceHomeomorph`. -/
theorem sphericalSliceHomeomorph_def {d : ℕ} [NeZero d] (x : sphere (0 : EuclideanSpace ℝ (Fin d))
  1) {t : ℝ} (ht : |t| < 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) : (sphericalSliceHomeomorph x ht u : sphere
      (0 : EuclideanSpace ℝ (Fin d)) 1) =
      sphericalSliceSphere x (Set.mem_Icc.mpr (abs_le.mp ht.le)) u := by
  rw [sphericalSliceHomeomorph]; rfl

@[simp, grind =] theorem coe_sphericalSliceHomeomorph_apply {d : ℕ} [NeZero d] (x : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
    (ht : |t| < 1) (u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) : (sphericalSliceHomeomorph
      x ht u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =
      sphericalSliceSphere x (Set.mem_Icc.mpr (abs_le.mp ht.le)) u :=
  sphericalSliceHomeomorph_def x ht u

@[simp, grind =] theorem coe_sphericalSliceHomeomorph_symm_apply {d : ℕ} [NeZero d] (x : sphere (0
  : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht : |t| < 1) (y : {y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ⟪(x : EuclideanSpace
      ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ = t}) :
    ((sphericalSliceHomeomorph x ht).symm y : EuclideanSpace ℝ (Fin (d - 1))) =
      (Real.sqrt (1 - t ^ 2))⁻¹ •
        sphereEquatorialProj d (sphereHouseholder x (y.val : EuclideanSpace ℝ (Fin d))) := by
  rw [sphericalSliceHomeomorph]; rfl

end HouseholderSlice

/-! ### Spherical Poisson kernel and uniform approximate identity -/

section PoissonKernel

/-- The **spherical Poisson kernel** `P_r(η, ξ) = (1 - r^2) / (1 - 2 r ⟪η, ξ⟫ + r^2)^(d / 2)`. -/
def spherePoissonKernel (d : ℕ) (r : ℝ) (η ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ +
    r ^ 2) ^ ((d : ℝ) / 2)

/-- Definitional unfolding of `PaperLib.MvPolynomial.spherePoissonKernel`. -/
theorem spherePoissonKernel_def (d : ℕ) (r : ℝ) (η ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    spherePoissonKernel d r η ξ =
    (1 - r ^ 2) / (1 - 2 * r * ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ +
      r ^ 2) ^ ((d : ℝ) / 2) := (rfl)

/-- Symmetry of `spherePoissonKernel` in `(η, ξ)`. -/
theorem spherePoissonKernel_symm (d : ℕ) (r : ℝ) (η ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    spherePoissonKernel d r η ξ = spherePoissonKernel d r ξ η := by
  simp [spherePoissonKernel_def, real_inner_comm]

private lemma poisson_denom_eq_sq_add_norm_sub_sq {d : ℕ} (r : ℝ) (η ξ : sphere (0 : EuclideanSpace
  ℝ (Fin d)) 1) :
    1 - 2 * r * ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ + r ^ 2 =
      (1 - r) ^ 2 + r * ‖(η : EuclideanSpace ℝ (Fin d)) - (ξ : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere ξ]; ring

private lemma poisson_denom_pos {d : ℕ} {r : ℝ} (hr : |r| < 1) (η ξ : sphere (0 : EuclideanSpace ℝ
  (Fin d)) 1) :
    0 < 1 - 2 * r * ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ + r ^ 2 := by
  have hcs := abs_real_inner_le_norm (η : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d))
  rw [norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere ξ, mul_one] at hcs
  have hprod : r * ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ ≤ |r| :=
    (le_abs_self _).trans <| by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hcs (abs_nonneg r)).trans_eq (mul_one _)
  have hsq : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  have hid : (1 - |r|) ^ 2 = 1 - 2 * |r| + r ^ 2 := by rw [sub_sq, sq_abs]; ring
  linarith

/-- Strict positivity of `spherePoissonKernel d r η ξ` for `r ∈ [0, 1)`. -/
theorem spherePoissonKernel_pos (d : ℕ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (η ξ : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1) :
    0 < spherePoissonKernel d r η ξ := by
  rw [spherePoissonKernel_def]
  exact div_pos (by nlinarith [hr.1, hr.2]) (Real.rpow_pos_of_pos
    (poisson_denom_pos (by rw [abs_of_nonneg hr.1]; exact hr.2) η ξ) _)

/-- Joint continuity of `spherePoissonKernel d r` on `S^{d-1} × S^{d-1}` whenever `|r| < 1`. -/
theorem continuous_spherePoissonKernel (d : ℕ) {r : ℝ} (hr : |r| < 1) :
    Continuous (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ
      (Fin d)) 1) ↦ spherePoissonKernel d r p.1 p.2) := by
  have hden : Continuous (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 :
    EuclideanSpace ℝ (Fin d)) 1) ↦
      1 - 2 * r * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), (p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ + r ^ 2) :=
    (continuous_const.sub (continuous_const.mul (continuous_inner.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))))).add continuous_const
  exact continuous_const.div
    (hden.rpow_const fun p ↦ Or.inl (poisson_denom_pos hr p.1 p.2).ne')
    (fun p ↦ (Real.rpow_pos_of_pos (poisson_denom_pos hr p.1 p.2) _).ne')

private lemma integrable_of_continuous_sphere {d : ℕ} {f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  → ℝ} (hf : Continuous f) :
    Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma mul_gegenbauerPoly_eq_sub_shift (lam : ℝ) (l : ℕ) (s : ℝ) :
    ((l : ℝ) + lam) * (Polynomial.gegenbauerPoly ℝ lam l).eval s =
      lam * ((Polynomial.gegenbauerPoly ℝ (lam + 1) l).eval s -
        if 2 ≤ l then (Polynomial.gegenbauerPoly ℝ (lam + 1) (l - 2)).eval s else 0) := by
  rcases l with _ | _ | m; · simp
  · simp [Polynomial.gegenbauerPoly_one]; ring
  · simp only [show 2 ≤ m + 2 by omega, ↓reduceIte]; rw [show m + 1 + 1 - 2 = m by omega]
    have hd := congrArg (fun P : Polynomial ℝ ↦ (Polynomial.derivative P).eval s)
      (Polynomial.gegenbauerPoly_recurrence ℝ lam (m + 1))
    rw [Polynomial.smul_eq_C_mul] at hd
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_gegenbauerPoly, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add, Nat.cast_one] at hd
    have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ (lam + 1) m s
    push_cast; exact (by linear_combination -(1 / 2 : ℝ) * hd - lam * hrec)

private lemma hasSum_spherePoissonKernel_of_abs_lt_one {d : ℕ} (hd : 3 ≤ d) {r : ℝ}
    (hr : |r| < 1) (η ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    HasSum (fun l : ℕ ↦ r ^ l * zonalHarmonicKernel d l (η, ξ))
      (spherePoissonKernel d r η ξ) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set lam : ℝ := ((d : ℝ) - 2) / 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  set s : ℝ := ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ
  have hs : s ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (η : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d))
    rw [norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere ξ, mul_one] at h; exact abs_le.mp h
  have hgen := Polynomial.hasSum_gegenbauerPoly_mul_pow (by linarith : 0 < lam + 1) hs hr
  have hshift : HasSum
      (fun l : ℕ ↦ (if 2 ≤ l then (Polynomial.gegenbauerPoly ℝ (lam + 1) (l - 2)).eval s
        else 0) * r ^ l) (r ^ 2 * (1 - 2 * s * r + r ^ 2) ^ (-(lam + 1))) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_mul, add_zero, sub_zero,
      show ∀ m : ℕ, 2 ≤ m + 2 by omega, Nat.add_sub_cancel]
    exact (hgen.mul_left (r ^ 2)).congr_fun fun m ↦ by rw [pow_add]; ring
  have hlim : (1 - 2 * s * r + r ^ 2) ^ (-(lam + 1)) -
      r ^ 2 * (1 - 2 * s * r + r ^ 2) ^ (-(lam + 1)) = spherePoissonKernel d r η ξ := by
    rw [spherePoissonKernel_def, show 1 - 2 * s * r + r ^ 2 = 1 - 2 * r * s + r ^ 2 by ring,
      show lam + 1 = (d : ℝ) / 2 by dsimp [lam]; ring,
      Real.rpow_neg (poisson_denom_pos hr η ξ).le, div_eq_mul_inv]; ring
  rw [← hlim]; refine (hgen.sub hshift).congr_fun fun l ↦ ?_
  rw [zonalHarmonicKernel_apply, zonalHarmonic_fin_apply hd l η ξ,
    show (2 * (l : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2) = ((l : ℝ) + lam) / lam by
      dsimp [lam]; field_simp [show (d : ℝ) - 2 ≠ 0 by linarith]; ring,
    div_mul_eq_mul_div, mul_gegenbauerPoly_eq_sub_shift lam l s, mul_div_cancel_left₀ _ hlam.ne']
  ring

/-- **Pointwise zonal series expansion of the spherical Poisson kernel** (`3 ≤ d`, `r ∈ [0, 1)`):
`∑' l, r^l * Z_l(η, ξ) = P_r(η, ξ)`. -/
theorem hasSum_spherePoissonKernel {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (η ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : HasSum (fun l : ℕ ↦
      r ^ l * zonalHarmonicKernel d l (η, ξ))
      (spherePoissonKernel d r η ξ) :=
  hasSum_spherePoissonKernel_of_abs_lt_one hd (by rw [abs_of_nonneg hr.1]; exact hr.2) η ξ

/-- **Uniform convergence of the zonal series to the spherical Poisson kernel** on
`S^{d-1} × S^{d-1}` (`3 ≤ d`, `r ∈ [0, 1)`). -/
theorem tendstoUniformly_spherePoissonKernel {d : ℕ} (hd : 3 ≤ d) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : TendstoUniformly
      (fun (N : ℕ) (p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ
        (Fin d)) 1)) ↦ ∑ l ∈ Finset.range N, r ^ l * zonalHarmonicKernel d l p)
      (fun p ↦ spherePoissonKernel d r p.1 p.2) atTop := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hmaj : Summable (fun l : ℕ ↦
      |r| ^ l * (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ l) : ℝ)) :=
    (hasSum_spherePoissonKernel hd hr (sphereNorthPole d)
      (sphereNorthPole d)).summable.congr fun l ↦ by
        rw [zonalHarmonicKernel_apply, zonalHarmonic_apply_self, abs_of_nonneg hr.1]
  have hunif := tendstoUniformly_tsum_nat
    (f := fun (l : ℕ) (p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace
      ℝ (Fin d)) 1)) ↦ r ^ l * zonalHarmonicKernel d l p) hmaj fun l p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, zonalHarmonicKernel_apply]
      exact mul_le_mul_of_nonneg_left (abs_zonalHarmonic_apply_le l p.1 p.2) (by positivity)
  rwa [show (fun p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin
    d)) 1) ↦ ∑' l : ℕ, r ^ l * zonalHarmonicKernel d l p) =
    fun p ↦ spherePoissonKernel d r p.1 p.2 from
      funext fun p ↦ (hasSum_spherePoissonKernel hd hr p.1 p.2).tsum_eq] at hunif

/-- For `3 ≤ d` and `r ∈ [0, 1)`, `spherePoissonKernel d r η` integrates to `1` against
`uniformSphereMeasure`. -/
theorem integral_spherePoissonKernel_right {d : ℕ} (hd : 3 ≤ d) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ ξ, spherePoissonKernel d r η ξ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 1 := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  set μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let F : ℕ → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
    fun l ξ ↦ r ^ l * zonalHarmonicKernel d l (η, ξ)
  have hF_int : ∀ l : ℕ, Integrable (F l) μ := fun l ↦ integrable_of_continuous_sphere
    (continuous_const.mul ((zonalHarmonicKernel d l).continuous.comp
      (continuous_const.prodMk continuous_id)))
  have hmaj : Summable (fun l : ℕ ↦
      r ^ l * (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ l) : ℝ)) :=
    (hasSum_spherePoissonKernel hd hr (sphereNorthPole d)
      (sphereNorthPole d)).summable.congr fun l ↦ by
        rw [zonalHarmonicKernel_apply, zonalHarmonic_apply_self]
  have hsum_norm : Summable (fun l : ℕ ↦ ∫ ξ, ‖F l ξ‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun l ↦ (integral_mono (hF_int l).norm (integrable_const _) fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr.1, zonalHarmonicKernel_apply]
        exact mul_le_mul_of_nonneg_left (abs_zonalHarmonic_apply_le l η ξ)
          (pow_nonneg hr.1 l)).trans_eq (by simp [μ])) hmaj
  rw [show (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ spherePoissonKernel d r η ξ) =
    fun ξ ↦ ∑' l : ℕ, F l ξ from
    funext fun ξ ↦ (hasSum_spherePoissonKernel hd hr η ξ).tsum_eq.symm,
    (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm,
    show (fun l : ℕ ↦ ∫ ξ, F l ξ ∂μ) = fun l ↦ if l = 0 then (1 : ℝ) else 0 from funext fun l ↦ by
      dsimp [F]; rw [integral_const_mul, integral_zonalHarmonicKernel_right hd l η]
      split_ifs with hl <;> simp [hl],
    tsum_ite_eq]

/-- **Bivariate uniform approximate identity** for `spherePoissonKernel` (`3 ≤ d`): for every
`K : C(S^{d-1} × S^{d-1}, ℝ)`, `(x, η) ↦ ∫ ξ, P_r(η, ξ) K(x, ξ) dσ(ξ)` converges uniformly to
`K(x, η)` on `S^{d-1} × S^{d-1}` as `r → 1⁻`. -/
theorem tendstoUniformly_integral_spherePoissonKernel_mul {d : ℕ} (hd : 3 ≤ d)
    (K : C((sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      ℝ)) : TendstoUniformly (fun (r : ℝ) (p : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × (sphere
      (0 : EuclideanSpace ℝ (Fin d)) 1)) ↦
      ∫ ξ, spherePoissonKernel d r p.2 ξ *
        K (p.1, ξ) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      K (𝓝[<] (1 : ℝ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  set μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn K.continuous.continuousOn
  set M : ℝ := max M₀ 0
  have hK_bound : ∀ q, |K q| ≤ M := fun q ↦
    (Real.norm_eq_abs (K q) ▸ hM₀ q (Set.mem_univ q)).trans (le_max_left _ _)
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous K.continuous) (ε / 2) (half_pos hε)
  have hden_pos : 0 < (δ ^ 2 / 2) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have htend0 : Tendsto (fun r : ℝ ↦ 2 * M * ((1 - r ^ 2) / (δ ^ 2 / 2) ^ ((d : ℝ) / 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ 2 * M * ((1 - r ^ 2) / (δ ^ 2 / 2) ^ ((d : ℝ) / 2))) :=
      by fun_prop
    simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    (tendsto_order.mp htend0).2 (ε / 2) (half_pos hε)] with r hrIoo hr_tail ⟨x, η⟩
  have hrIco : r ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hrIoo.1], hrIoo.2⟩
  have hP2 := continuous_spherePoissonKernel d (by rw [abs_of_nonneg hrIco.1]; exact hrIco.2)
  have hintP := integrable_of_continuous_sphere
    (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      spherePoissonKernel d r η ξ) (by fun_prop)
  have hintPK := integrable_of_continuous_sphere
    (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      spherePoissonKernel d r η ξ * K (x, ξ)) (by fun_prop)
  have hdiff_eq : (∫ ξ, spherePoissonKernel d r η ξ * K (x, ξ) ∂μ) - K (x, η) =
      ∫ ξ, spherePoissonKernel d r η ξ * (K (x, ξ) - K (x, η)) ∂μ := by
    calc
      _ = (∫ ξ, spherePoissonKernel d r η ξ * K (x, ξ) ∂μ) -
            K (x, η) * ∫ ξ, spherePoissonKernel d r η ξ ∂μ := by
          rw [integral_spherePoissonKernel_right hd hrIco η, mul_one]
      _ = (∫ ξ, spherePoissonKernel d r η ξ * K (x, ξ) ∂μ) -
            ∫ ξ, spherePoissonKernel d r η ξ * K (x, η) ∂μ := by
          rw [← integral_const_mul]; congr 1
          exact integral_congr_ae (ae_of_all _ fun ξ ↦ mul_comm _ _)
      _ = _ := (integral_sub hintPK (hintP.mul_const _)).symm.trans
          (integral_congr_ae (ae_of_all _ fun ξ ↦ by ring))
  set tail : ℝ := 2 * M * ((1 - r ^ 2) / (δ ^ 2 / 2) ^ ((d : ℝ) / 2))
  have hpoint : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖spherePoissonKernel d r η ξ *
    (K (x, ξ) - K (x, η))‖ ≤
      (ε / 2) * spherePoissonKernel d r η ξ + tail := fun ξ ↦ by
    have hPpos := spherePoissonKernel_pos d hrIco η ξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hPpos]
    by_cases hnear : dist ξ η < δ
    · have hKnear : |K (x, ξ) - K (x, η)| < ε / 2 := by
        simpa [Real.dist_eq] using hδ (show dist (x, ξ) (x, η) < δ by simpa [Prod.dist_eq])
      have htail0 : 0 ≤ tail := mul_nonneg (by positivity)
        (div_nonneg (by nlinarith [hrIco.1, hrIco.2]) hden_pos.le)
      nlinarith
    · have hfar : δ ≤ ‖(η : EuclideanSpace ℝ (Fin d)) - (ξ : EuclideanSpace ℝ (Fin d))‖ := by
        rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at hnear; linarith
      have hden_ge : δ ^ 2 / 2 ≤ 1 - 2 * r *
        ⟪(η : EuclideanSpace ℝ (Fin d)), (ξ : EuclideanSpace ℝ (Fin d))⟫_ℝ + r ^ 2 := by
        rw [poisson_denom_eq_sq_add_norm_sub_sq]
        nlinarith [pow_le_pow_left₀ hδ_pos.le hfar 2, sq_nonneg (1 - r), hrIoo.1]
      have hPle : spherePoissonKernel d r η ξ ≤ (1 - r ^ 2) / (δ ^ 2 / 2) ^ ((d : ℝ) / 2) := by
        rw [spherePoissonKernel_def]
        exact div_le_div_of_nonneg_left (by nlinarith [hrIco.1, hrIco.2]) hden_pos
          (Real.rpow_le_rpow (by positivity) hden_ge (by positivity))
      have hK2M : |K (x, ξ) - K (x, η)| ≤ 2 * M :=
        (abs_sub _ _).trans ((add_le_add (hK_bound (x, ξ)) (hK_bound (x, η))).trans_eq (by ring))
      have hprod_le : spherePoissonKernel d r η ξ * |K (x, ξ) - K (x, η)| ≤ tail :=
        (mul_le_mul hPle hK2M (abs_nonneg _)
          (div_nonneg (by nlinarith [hrIco.1, hrIco.2]) hden_pos.le)).trans_eq
          (by dsimp [tail]; ring)
      linarith [mul_nonneg (half_pos hε).le hPpos.le]
  rw [Real.dist_eq, abs_sub_comm, hdiff_eq, ← Real.norm_eq_abs]
  refine ((norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_of_continuous_sphere
      (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖spherePoissonKernel d r η ξ * (K (x, ξ) - K (x, η))‖) (by fun_prop))
    ((hintP.const_mul (ε / 2)).add (integrable_const tail)) hpoint)).trans_lt ?_
  simp only [Pi.add_apply]
  rw [integral_add (hintP.const_mul (ε / 2)) (integrable_const tail), integral_const_mul,
    integral_spherePoissonKernel_right hd hrIco η, mul_one, integral_const, probReal_univ,
    one_smul]; linarith [hr_tail]

/-- **Uniform approximate identity** on `C(S^{d-1}, ℝ)` (`3 ≤ d`):
`η ↦ ∫ ξ, P_r(η, ξ) g(ξ) dσ(ξ)` converges uniformly to `g` as `r → 1⁻`. -/
theorem tendstoUniformly_integral_spherePoissonKernel {d : ℕ} (hd : 3 ≤ d) (g : C(sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    TendstoUniformly (fun (r : ℝ) (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      ∫ ξ, spherePoissonKernel d r η ξ * g ξ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
      g (𝓝[<] (1 : ℝ)) := by
  have : NeZero d := ⟨by omega⟩
  have hbi := tendstoUniformly_integral_spherePoissonKernel_mul hd (g.comp _root_.ContinuousMap.snd)
  rw [Metric.tendstoUniformly_iff] at hbi ⊢; intro ε hε
  filter_upwards [hbi ε hε] with r hr η; simpa using hr (sphereNorthPole d, η)

/-- Supremum-norm formulation of the **spherical Poisson approximate identity** (`3 ≤ d`):
`sup_{η ∈ S^{d-1}} |∫ ξ, P_r(η, ξ) g(ξ) dσ(ξ) - g(η)| → 0` as `r → 1⁻`. -/
theorem tendsto_sup_spherePoissonKernel_approx {d : ℕ} (hd : 3 ≤ d) (g : C(sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    Tendsto (fun r : ℝ ↦ sSup (Set.range fun η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      |(∫ ξ, spherePoissonKernel d r η ξ *
        g ξ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) - g η|))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := ⟨sphereNorthPole d⟩
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_integral_spherePoissonKernel hd g) (ε / 2) (half_pos hε)] with r hr
  set S : Set ℝ := Set.range fun η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
    |(∫ ξ, spherePoissonKernel d r η ξ *
      g ξ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) - g η|
  have hub : ∀ z ∈ S, z ≤ ε / 2 := by
    rintro _ ⟨η, rfl⟩; simpa [Real.dist_eq, abs_sub_comm] using (hr η).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (le_csSup_of_le ⟨ε / 2, hub⟩ ⟨sphereNorthPole d, rfl⟩ (abs_nonneg _))]
  exact (csSup_le (Set.range_nonempty _) hub).trans_lt (half_lt_self hε)

end PoissonKernel

/-! ### Spherical slice Funk–Hecke formula and three-dimensional benchmarks -/

section SliceFunkHecke

private lemma fin_univ_eq_insert_northPole {d : ℕ} [NeZero d] :
    (Finset.univ : Finset (Fin d)) =
      insert ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
        (Finset.univ.image (Fin.castLE (Nat.sub_le d 1))) ∧
      ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ ∉
        Finset.univ.image (Fin.castLE (Nat.sub_le d 1)) := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases hi : (i : ℕ) < d - 1
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inl (Fin.ext (by dsimp only; have := i.isLt; omega))
  · rcases Finset.mem_image.mp hmem with ⟨j, -, hj⟩
    exact (Nat.ne_of_lt j.isLt) (congrArg Fin.val hj)

private def slicePolyMap (d : ℕ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Fin (d - 1)) ℝ) :=
  aeval fun i : Fin d ↦ if h : (i : ℕ) < d - 1 then Polynomial.C (X ⟨i, h⟩) else Polynomial.X

private lemma slicePolyMap_C (d : ℕ) (a : ℝ) : slicePolyMap d (C a) = Polynomial.C (C a) := by
  rw [slicePolyMap, algHom_C, IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin (d - 1)) ℝ),
    algebraMap_eq, Polynomial.C_eq_algebraMap]

private lemma slicePolyMap_eval {d : ℕ} [NeZero d] (p : MvPolynomial (Fin d) ℝ) (a : ℝ)
    (w : EuclideanSpace ℝ (Fin (d - 1))) : eval (a • (sphereNorthPole d : EuclideanSpace ℝ (Fin d))
      + sphereEquatorialEmb d w).ofLp p =
      Polynomial.eval₂ (aeval w.ofLp).toRingHom a (slicePolyMap d p) := by
  induction p using _root_.MvPolynomial.induction_on with
  | C r => rw [eval_C, slicePolyMap_C, Polynomial.eval₂_C]; simp
  | add f g hf hg => rw [map_add, map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hf]; congr 1
    simp only [eval_X, slicePolyMap, aeval_X]
    by_cases hi : (i : ℕ) < d - 1
    · have hne : i ≠ ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ :=
        fun h ↦ (Nat.ne_of_lt hi) (congrArg Fin.val h)
      simp [hi, coe_sphereNorthPole, PiLp.add_apply, PiLp.smul_apply, hne, sphereEquatorialEmb_def]
    · have hi_eq : i = ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ :=
        Fin.ext (by dsimp only; have := i.isLt; omega)
      subst hi_eq; simp [coe_sphereNorthPole, PiLp.add_apply, PiLp.smul_apply]

private lemma slicePolyMap_monomial {d : ℕ} [NeZero d] (s : Fin d →₀ ℕ) (c : ℝ) :
    slicePolyMap d (monomial s c) =
      Polynomial.monomial (s ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩)
        (monomial (s.comapDomain (Fin.castLE (Nat.sub_le d 1))
          (Fin.castLE_injective (Nat.sub_le d 1)).injOn) c) := by
  classical
  let idxN : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  let emb : Fin (d - 1) → Fin d := Fin.castLE (Nat.sub_le d 1)
  obtain ⟨hsplit, hnotMem⟩ := fin_univ_eq_insert_northPole (d := d)
  rw [slicePolyMap, aeval_monomial, s.prod_fintype _ (fun _ ↦ pow_zero _),
    hsplit, Finset.prod_insert hnotMem, Finset.prod_image fun _ _ _ _ h ↦
      Fin.castLE_injective (Nat.sub_le d 1) h]
  have hN : (if h : (idxN : ℕ) < d - 1 then Polynomial.C (X ⟨idxN, h⟩) else Polynomial.X) =
      (Polynomial.X : Polynomial (MvPolynomial (Fin (d - 1)) ℝ)) := by simp [idxN]
  have hemb (j : Fin (d - 1)) :
      (if h : ((emb j : Fin d) : ℕ) < d - 1 then Polynomial.C (X ⟨emb j, h⟩) else Polynomial.X) =
        Polynomial.C (X j : MvPolynomial (Fin (d - 1)) ℝ) := by
    simp only [emb, Fin.val_castLE, j.isLt, ↓reduceDIte]
  have halg : (algebraMap ℝ (Polynomial (MvPolynomial (Fin (d - 1)) ℝ))) c =
      Polynomial.C (C c) := by
    rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin (d - 1)) ℝ), algebraMap_eq,
      Polynomial.C_eq_algebraMap]
  rw [halg, hN, show (∏ x : Fin (d - 1),
      (if h : ((emb x : Fin d) : ℕ) < d - 1 then Polynomial.C (X ⟨emb x, h⟩) else Polynomial.X) ^
        s (emb x)) =
      Polynomial.C (∏ x : Fin (d - 1), (X x : MvPolynomial (Fin (d - 1)) ℝ) ^ s (emb x)) by
    rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hemb j, Polynomial.C_pow]]
  let s' : Fin (d - 1) →₀ ℕ := s.comapDomain emb (Fin.castLE_injective (Nat.sub_le d 1)).injOn
  have hmon : C c * (∏ x : Fin (d - 1), (X x : MvPolynomial (Fin (d - 1)) ℝ) ^ s (emb x)) =
      monomial s' c := by rw [monomial_eq, s'.prod_fintype _ (fun _ ↦ pow_zero _)]; congr 1
  rw [mul_comm (Polynomial.X ^ s idxN), ← mul_assoc, ← map_mul, hmon,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma slicePolyMap_natDegree_le_and_isHomogeneous {d l : ℕ} [NeZero d]
    {p : MvPolynomial (Fin d) ℝ} (hp : p.IsHomogeneous l) :
    (slicePolyMap d p).natDegree ≤ l ∧
      ∀ k ≤ l, ((slicePolyMap d p).coeff (l - k)).IsHomogeneous k := by
  classical
  let idxN : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  let emb : Fin (d - 1) → Fin d := Fin.castLE (Nat.sub_le d 1)
  obtain ⟨hsplit, hnotMem⟩ := fin_univ_eq_insert_northPole (d := d)
  have hsum_idx (s : Fin d →₀ ℕ) : s idxN + ∑ j : Fin (d - 1), s (emb j) = ∑ i : Fin d, s i := by
    rw [hsplit, Finset.sum_insert hnotMem,
      Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective (Nat.sub_le d 1) h]
  have hmap : slicePolyMap d p = ∑ s ∈ p.support, slicePolyMap d (monomial s (p.coeff s)) := by
    conv_lhs => rw [p.as_sum]; exact map_sum (slicePolyMap d) _ _
  have htot {s : Fin d →₀ ℕ} (hs : s ∈ p.support) : ∑ i : Fin d, s i = l := by
    have := hp (mem_support_iff.mp hs); rw [Finsupp.weight_eq_sum] at this; simpa using this
  refine ⟨?_, fun k hkl ↦ ?_⟩
  · rw [hmap]; refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    dsimp only [Function.comp_apply]; rw [slicePolyMap_monomial]
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have := hsum_idx s; have := htot hs; dsimp only [idxN] at *; omega
  · rw [show (slicePolyMap d p).coeff (l - k) =
      ∑ s ∈ p.support, (slicePolyMap d (monomial s (p.coeff s))).coeff (l - k) by
        rw [hmap]; exact map_sum (Polynomial.lcoeff (MvPolynomial (Fin (d - 1)) ℝ) (l - k)) _ _]
    refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [slicePolyMap_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with hdeg
    · refine isHomogeneous_monomial _ ?_
      rw [Finsupp.degree_eq_sum]; simp only [Finsupp.comapDomain_apply]
      have hidx := hsum_idx s; have := htot hs; dsimp only [idxN, emb] at *; omega
    · exact isHomogeneous_zero _ _ _

private lemma coeff_slicePolyMap_pderiv_castLE {d : ℕ} (j : Fin (d - 1))
    (p : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    (slicePolyMap d (pderiv (Fin.castLE (Nat.sub_le d 1) j) p)).coeff n =
      pderiv j ((slicePolyMap d p).coeff n) := by
  classical
  induction p using _root_.MvPolynomial.induction_on generalizing n with
  | C a => rw [pderiv_C, map_zero, slicePolyMap_C, Polynomial.coeff_C]; split_ifs <;> simp
  | add p q hp hq => simp [map_add, hp n, hq n]
  | mul_X p r hp =>
    by_cases hr : (r : ℕ) < d - 1
    · let r' : Fin (d - 1) := ⟨r, hr⟩
      have hXr : slicePolyMap d (X r) = Polynomial.C (X r') := by simp [slicePolyMap, hr, r']
      have hpd : pderiv (Fin.castLE (Nat.sub_le d 1) j) (X r : MvPolynomial (Fin d) ℝ) =
          if r' = j then 1 else 0 := by
        rw [show r = Fin.castLE (Nat.sub_le d 1) r' from rfl, pderiv_X, Pi.single_apply]
        simp only [(Fin.castLE_injective (Nat.sub_le d 1)).eq_iff]
      rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, hXr, Polynomial.coeff_add,
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, hp n, pderiv_mul, hpd, pderiv_X,
        Pi.single_apply]
      by_cases hrj : r' = j <;> simp [hrj]
    · have hne : r ≠ Fin.castLE (Nat.sub_le d 1) j := fun h ↦ hr (by rw [h]; exact j.isLt)
      rw [pderiv_mul, pderiv_X, Pi.single_eq_of_ne hne, mul_zero, add_zero, map_mul, map_mul,
        show slicePolyMap d (X r) = Polynomial.X by simp [slicePolyMap, hr]]
      cases n with
      | zero => simp
      | succ m => rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, hp m]

private lemma slicePolyMap_pderiv_northPole {d : ℕ} [NeZero d] (p : MvPolynomial (Fin d) ℝ) :
    slicePolyMap d (pderiv ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩ p) =
      Polynomial.derivative (slicePolyMap d p) := by
  classical
  let idxN : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩
  induction p using _root_.MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, slicePolyMap_C, Polynomial.derivative_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p r hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, Polynomial.derivative_mul, hp]; congr 2
    by_cases hr : (r : ℕ) < d - 1
    · rw [pderiv_X, Pi.single_eq_of_ne (fun h ↦ (Nat.ne_of_lt hr) (congrArg Fin.val h)), map_zero]
      simp [slicePolyMap, hr]
    · have hreq : r = idxN := Fin.ext (by dsimp only [idxN]; have := r.isLt; omega)
      subst hreq; simp [slicePolyMap, idxN]

private lemma slicePolyMap_laplacian_recurrence {d l k : ℕ} [NeZero d]
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ harmonicSubmodule (Fin d) ℝ l) (hkl : k + 2 ≤ l) :
    laplacian ((slicePolyMap d p).coeff (l - (k + 2))) =
      -(((l : ℝ) - (k : ℝ)) * ((l : ℝ) - (k : ℝ) - 1)) • (slicePolyMap d p).coeff (l - k) := by
  classical
  let emb : Fin (d - 1) → Fin d := Fin.castLE (Nat.sub_le d 1)
  obtain ⟨hsplit, hnotMem⟩ := fin_univ_eq_insert_northPole (d := d)
  set n : ℕ := l - (k + 2)
  have hn2 : n + 2 = l - k := by omega
  have h0 : (slicePolyMap d (laplacian p)).coeff n = 0 := by
    rw [(mem_harmonicSubmodule_iff.mp hp).2, map_zero, Polynomial.coeff_zero]
  rw [laplacian_apply, hsplit, Finset.sum_insert hnotMem,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective (Nat.sub_le d 1) h),
    map_add, map_sum, Polynomial.coeff_add,
    show (∑ x : Fin (d - 1), slicePolyMap d (pderiv (emb x) (pderiv (emb x) p))).coeff n =
      ∑ x : Fin (d - 1), (slicePolyMap d (pderiv (emb x) (pderiv (emb x) p))).coeff n from
        map_sum (Polynomial.lcoeff (MvPolynomial (Fin (d - 1)) ℝ) n) _ _,
    slicePolyMap_pderiv_northPole, slicePolyMap_pderiv_northPole,
    Polynomial.coeff_derivative, Polynomial.coeff_derivative] at h0
  have hlap_eq : (∑ x : Fin (d - 1), (slicePolyMap d (pderiv (emb x) (pderiv (emb x) p))).coeff n) =
      laplacian ((slicePolyMap d p).coeff n) := by
    rw [laplacian_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [coeff_slicePolyMap_pderiv_castLE, coeff_slicePolyMap_pderiv_castLE]
  rw [hlap_eq, show n + 1 + 1 = l - k by omega, Nat.cast_add, Nat.cast_one] at h0
  have hn_real : (n : ℝ) + 2 = (l : ℝ) - (k : ℝ) := by
    have : ((n + 2 : ℕ) : ℝ) = ((l - k : ℕ) : ℝ) := by exact_mod_cast hn2
    rwa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub (by omega : k ≤ l)] at this
  have hC1 : ((n : MvPolynomial (Fin (d - 1)) ℝ) + 1) = C ((l : ℝ) - (k : ℝ) - 1) := by
    rw [show (l : ℝ) - (k : ℝ) - 1 = (n : ℝ) + 1 by linarith, map_add, map_natCast, map_one]
  have hcast :
      ((slicePolyMap d p).coeff (l - k) * ((n : MvPolynomial (Fin (d - 1)) ℝ) + 1 + 1) *
        ((n : MvPolynomial (Fin (d - 1)) ℝ) + 1)) =
      (((l : ℝ) - (k : ℝ)) * ((l : ℝ) - (k : ℝ) - 1)) • (slicePolyMap d p).coeff (l - k) := by
    rw [Algebra.smul_def, algebraMap_eq, hC1,
      show C ((l : ℝ) - (k : ℝ) - 1) + 1 = C ((l : ℝ) - (k : ℝ)) by
        rw [← map_one (C : ℝ →+* MvPolynomial (Fin (d - 1)) ℝ), ← map_add, sub_add_cancel],
      map_mul]; ring
  rw [hcast] at h0; rw [eq_neg_of_add_eq_zero_right h0, neg_smul]

private lemma contDiff_eval_euclidean_fin {m : ℕ} (R : MvPolynomial (Fin m) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin m) ↦ eval x.ofLp R) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap R).contDiff

private lemma differentiableAt_eval_mul_exp_half {m : ℕ} (R : MvPolynomial (Fin m) ℝ) (x :
  EuclideanSpace ℝ (Fin m)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦
      eval y.ofLp R * Real.exp (-‖y‖ ^ 2 / 2)) x :=
  ((contDiff_eval_euclidean_fin (k := 1) R).differentiable one_ne_zero x).mul
    (((contDiff_norm_sq ℝ (n := 1)).neg.div_const 2).exp.differentiable one_ne_zero x)

private lemma fderiv_eval_mul_exp_half_single {m : ℕ} (R : MvPolynomial (Fin m) ℝ) (x :
  EuclideanSpace ℝ (Fin m))
    (i : Fin m) : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) ↦
      eval y.ofLp R * Real.exp (-‖y‖ ^ 2 / 2)) x
      (EuclideanSpace.single i 1) =
      eval x.ofLp (pderiv i R - X i * R) * Real.exp (-‖x‖ ^ 2 / 2) := by
  have hR := ((contDiff_eval_euclidean_fin (k := 1) R).differentiable one_ne_zero x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦
    -‖y‖ ^ 2 / 2) (-(1 / 2 : ℝ) • (2 • innerSL ℝ x)) x := by
    simpa [neg_div, div_eq_inv_mul] using
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))
  rw [(hR.fun_mul h1.exp).fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    fderiv_eval_euclidean_single, innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial, smul_eq_mul, map_sub, map_mul, eval_X]; ring

private lemma integrable_eval_exp_neg_norm_sq {m : ℕ} (R : MvPolynomial (Fin m) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ eval x.ofLp R * Real.exp (-‖x‖ ^ 2)) volume :=
  (integrable_eval_mul_eval_mul_exp_neg_norm_sq R 1).congr (ae_of_all _ fun x ↦ by simp)

private lemma integral_sphereEval_laplacian_uniformSphereMeasure {m k : ℕ} (hm : 1 ≤ m)
    {Q : MvPolynomial (Fin m) ℝ} (hQ : Q.IsHomogeneous (k + 2)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      sphereEval (laplacian Q) u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) =
      ((k : ℝ) + 2) * ((k : ℝ) + (m : ℝ)) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          sphereEval Q u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hprod_exp (x : EuclideanSpace ℝ (Fin m)) :
      Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) = Real.exp (-‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hibp_coord (i : Fin m) :
      ∫ x : EuclideanSpace ℝ (Fin m), eval x.ofLp (pderiv i (pderiv i Q) - X i * pderiv i Q) *
        Real.exp (-‖x‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin m), eval x.ofLp (X i * pderiv i Q) * Real.exp (-‖x‖ ^ 2) := by
    set v : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun x ↦ eval x.ofLp (1 : MvPolynomial (Fin m) ℝ) * Real.exp (-‖x‖ ^ 2 / 2)
    set w : EuclideanSpace ℝ (Fin m) → ℝ :=
      fun x ↦ eval x.ofLp (pderiv i Q) * Real.exp (-‖x‖ ^ 2 / 2)
    have h1 : (fun x : EuclideanSpace ℝ (Fin m) ↦
        eval x.ofLp (pderiv i (pderiv i Q) - X i * pderiv i Q) * Real.exp (-‖x‖ ^ 2)) =
        fun x ↦ v x * fderiv ℝ w x (EuclideanSpace.single i 1) := by
      ext x; rw [fderiv_eval_mul_exp_half_single (pderiv i Q) x i]; dsimp only [v]; rw [map_one]
      linear_combination eval x.ofLp (pderiv i (pderiv i Q) - X i * pderiv i Q) * (hprod_exp x).symm
    have h2 : (fun x : EuclideanSpace ℝ (Fin m) ↦
      eval x.ofLp (-X i * pderiv i Q) * Real.exp (-‖x‖ ^ 2)) =
        fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) * w x := by
      ext x; rw [fderiv_eval_mul_exp_half_single 1 x i]; dsimp only [w]
      have hp1 : pderiv i (1 : MvPolynomial (Fin m) ℝ) = 0 := by simp
      rw [hp1, zero_sub, mul_one, map_mul]
      linear_combination eval x.ofLp (-X i) * eval x.ofLp (pderiv i Q) * (hprod_exp x).symm
    have hint_vw : Integrable (fun x ↦ v x * w x) volume :=
      (integrable_eval_exp_neg_norm_sq (pderiv i Q)).congr (ae_of_all _ fun x ↦ by
        dsimp only [v, w]; rw [map_one]
        linear_combination eval x.ofLp (pderiv i Q) * (hprod_exp x).symm)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (h2 ▸ integrable_eval_exp_neg_norm_sq (-X i * pderiv i Q))
      (h1 ▸ integrable_eval_exp_neg_norm_sq (pderiv i (pderiv i Q) - X i * pderiv i Q)) hint_vw
      (fun x _ ↦ differentiableAt_eval_mul_exp_half 1 x)
      (fun x _ ↦ differentiableAt_eval_mul_exp_half (pderiv i Q) x)
    rw [← h1, ← h2] at hibp
    exact hibp.trans ((integral_neg _).symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ by simp)))
  have hsum_ibp :
      ∫ x : EuclideanSpace ℝ (Fin m), eval x.ofLp (laplacian Q - ∑ i : Fin m, X i * pderiv i Q) *
        Real.exp (-‖x‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin m), eval x.ofLp (∑ i : Fin m, X i * pderiv i Q) *
          Real.exp (-‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin m) ↦
      eval x.ofLp (laplacian Q - ∑ i : Fin m, X i * pderiv i Q) *
        Real.exp (-‖x‖ ^ 2)) = fun x ↦ ∑ i : Fin m,
          eval x.ofLp (pderiv i (pderiv i Q) - X i * pderiv i Q) * Real.exp (-‖x‖ ^ 2) by
        ext x; rw [laplacian_apply, ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul],
      show (fun x : EuclideanSpace ℝ (Fin m) ↦
        eval x.ofLp (∑ i : Fin m, X i * pderiv i Q) * Real.exp (-‖x‖ ^ 2)) =
        fun x ↦ ∑ i : Fin m, eval x.ofLp (X i * pderiv i Q) * Real.exp (-‖x‖ ^ 2) by
          ext x; rw [map_sum, Finset.sum_mul],
      integral_finsetSum _ fun i _ ↦ integrable_eval_exp_neg_norm_sq _,
      integral_finsetSum _ fun i _ ↦ integrable_eval_exp_neg_norm_sq _]
    exact Finset.sum_congr rfl fun i _ ↦ hibp_coord i
  rw [hQ.sum_X_mul_pderiv] at hsum_ibp
  have hlap_gauss : ∫ x : EuclideanSpace ℝ (Fin m), eval x.ofLp (laplacian Q) *
    Real.exp (-‖x‖ ^ 2) =
      2 * ((k : ℝ) + 2) * ∫ x : EuclideanSpace ℝ (Fin m), eval x.ofLp Q * Real.exp (-‖x‖ ^ 2) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin m) ↦
      eval x.ofLp (laplacian Q - (k + 2) • Q) * Real.exp (-‖x‖ ^ 2)) =
        fun x ↦ eval x.ofLp (laplacian Q) * Real.exp (-‖x‖ ^ 2) -
          ((k : ℝ) + 2) * (eval x.ofLp Q * Real.exp (-‖x‖ ^ 2)) by
        ext x; rw [map_sub, map_nsmul, nsmul_eq_mul]; push_cast; ring,
      show (fun x : EuclideanSpace ℝ (Fin m) ↦ eval x.ofLp ((k + 2) • Q) * Real.exp (-‖x‖ ^ 2)) =
        fun x ↦ ((k : ℝ) + 2) * (eval x.ofLp Q * Real.exp (-‖x‖ ^ 2)) by
          ext x; rw [map_nsmul, nsmul_eq_mul]; push_cast; ring,
      integral_sub (integrable_eval_exp_neg_norm_sq _)
        ((integrable_eval_exp_neg_norm_sq Q).const_mul _), integral_const_mul] at hsum_ibp
    linarith
  have hP1 (R : MvPolynomial (Fin m) ℝ) {deg : ℕ} (hR : R.IsHomogeneous deg) :
      ∫ x : EuclideanSpace ℝ (Fin m), eval x.ofLp R * Real.exp (-‖x‖ ^ 2) =
        (1 / 2 : ℝ) * Real.Gamma (((m : ℝ) + (deg : ℝ)) / 2) *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
            sphereEval R u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
    simpa [Fintype.card_fin] using
      integral_eval_mul_eval_mul_exp_neg_norm_sq hR (isHomogeneous_one (Fin m) ℝ)
  have harg_pos : 0 < ((m : ℝ) + (k : ℝ)) / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hP1 (laplacian Q) (by simpa using hQ.laplacian), hP1 Q hQ, Nat.cast_add, Nat.cast_ofNat,
    show ((m : ℝ) + ((k : ℝ) + 2)) / 2 = ((m : ℝ) + (k : ℝ)) / 2 + 1 by ring,
    Real.Gamma_add_one harg_pos.ne'] at hlap_gauss
  have hG_ne : (1 / 2 : ℝ) * Real.Gamma (((m : ℝ) + (k : ℝ)) / 2) ≠ 0 :=
    (mul_pos (by norm_num) (Real.Gamma_pos_of_pos harg_pos)).ne'
  have htoSphere : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
    sphereEval (laplacian Q) u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere =
      ((k : ℝ) + 2) * ((k : ℝ) + (m : ℝ)) *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          sphereEval Q u ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere :=
    mul_left_cancel₀ hG_ne (by linear_combination hlap_gauss)
  rw [uniformSphereMeasure_def, integral_smul_measure, integral_smul_measure, smul_eq_mul,
    smul_eq_mul, htoSphere]; ring

private lemma integral_sphereEval_eq_zero_of_odd {m k : ℕ} {Q : MvPolynomial (Fin m) ℝ}
    (hQ : Q.IsHomogeneous k) (hk : Odd k) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      sphereEval Q u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) = 0 := by
  let f : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin m)) := LinearIsometryEquiv.neg ℝ
  set g : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) hg.aemeasurable
    (Continuous.aestronglyMeasurable (f :=
      (sphereEval Q : sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ)) (sphereEval Q).continuous)
  rw [f.map_uniformSphereMeasure] at hmap
  obtain ⟨r, rfl⟩ := hk
  have hneg : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin m)) 1, sphereEval Q (g u) =
    -sphereEval Q u := fun u ↦ by
    have hgu : (g u : EuclideanSpace ℝ (Fin m)) = -(u : EuclideanSpace ℝ (Fin m)) := by
      dsimp only [g]; rw [Subtype.map_coe]; simp [f]
    have hc : (g u : EuclideanSpace ℝ (Fin m)).ofLp =
        (-1 : ℝ) • (u : EuclideanSpace ℝ (Fin m)).ofLp := by ext i; simp [hgu]
    rw [sphereEval_apply, sphereEval_apply]
    change eval (g u : EuclideanSpace ℝ (Fin m)).ofLp Q =
      -eval (u : EuclideanSpace ℝ (Fin m)).ofLp Q
    rw [hc, hQ.eval_smul, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
  simp_rw [hneg, integral_neg] at hmap; linarith

private def sliceMomentCoeff (d l : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => -(((l : ℝ) - (k : ℝ)) * ((l : ℝ) - (k : ℝ) - 1)) /
      (((k : ℝ) + 2) * ((k : ℝ) + ((d - 1 : ℕ) : ℝ))) * sliceMomentCoeff d l k

private lemma integral_northPole_slice_eq_universal {d l : ℕ} [NeZero d] (hd : 3 ≤ d)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ harmonicSubmodule (Fin d) ℝ l) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      sphereEval p (sphericalSliceSphere (sphereNorthPole d) ht u)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) =
      (∑ k ∈ Finset.range (l + 1),
        t ^ (l - k) * (Real.sqrt (1 - t ^ 2)) ^ k * sliceMomentCoeff d l k) *
        sphereEval p (sphereNorthPole d) := by
  have hm1 : 1 ≤ d - 1 := by omega
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, hm1⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) := inferInstance
  obtain ⟨hdeg, hhom⟩ :=
    slicePolyMap_natDegree_le_and_isHomogeneous (mem_harmonicSubmodule_iff.mp hp).1
  have hmoment : ∀ k ≤ l, (∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
    sphereEval ((slicePolyMap d p).coeff (l - k)) u
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))) =
      sliceMomentCoeff d l k * sphereEval p (sphereNorthPole d) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkl; match k with
      | 0 =>
        rw [Nat.sub_zero]
        have hQ0 : ((slicePolyMap d p).coeff l).IsHomogeneous 0 := by simpa using hhom 0 hkl
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hQ0
        have hval0 : ((slicePolyMap d p).coeff l).coeff 0 = sphereEval p (sphereNorthPole d) := by
          have hev := slicePolyMap_eval p 1 0
          rw [one_smul, map_zero, add_zero, Polynomial.eval₂_eq_sum_range'
            (f := (aeval (0 : EuclideanSpace ℝ (Fin (d - 1))).ofLp).toRingHom) (x := (1 : ℝ))
            (Nat.lt_succ_of_le hdeg)] at hev
          have hterm0 : ∑ i ∈ Finset.range (l + 1),
              (aeval (0 : EuclideanSpace ℝ (Fin (d - 1))).ofLp).toRingHom
                ((slicePolyMap d p).coeff i) * (1 : ℝ) ^ i =
              eval 0 ((slicePolyMap d p).coeff l) := by
            rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ ?_, zero_add]; · simp
            have hi_lt : i < l := Finset.mem_range.mp hi
            have hQi : ((slicePolyMap d p).coeff i).IsHomogeneous (l - i) := by
              simpa [show l - (l - i) = i by omega] using hhom (l - i) (by omega)
            have h0i := hQi.eval_smul 0 (0 : Fin (d - 1) → ℝ)
            rw [smul_zero, zero_pow (by omega : l - i ≠ 0), zero_mul] at h0i
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_eval,
              show (0 : EuclideanSpace ℝ (Fin (d - 1))).ofLp = 0 from rfl, h0i, zero_mul]
          rw [hterm0] at hev; conv_rhs at hev => rw [hQ0, eval_C]
          rw [sphereEval_apply]; exact hev.symm
        conv_lhs => enter [2, u]; rw [hQ0, sphereEval_apply, eval_C, hval0]
        simp [sliceMomentCoeff]
      | 1 => rw [integral_sphereEval_eq_zero_of_odd (hhom 1 hkl) ⟨0, rfl⟩]; simp [sliceMomentCoeff]
      | k + 2 =>
        have hlap := integral_sphereEval_laplacian_uniformSphereMeasure hm1 (hhom (k + 2) hkl)
        rw [slicePolyMap_laplacian_recurrence hp hkl, neg_smul, map_neg, map_smul] at hlap
        have hsmul_int : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
            (-((((l : ℝ) - (k : ℝ)) * ((l : ℝ) - (k : ℝ) - 1)) •
              sphereEval ((slicePolyMap d p).coeff (l - k)))) u ∂uniformSphereMeasure
                (EuclideanSpace ℝ (Fin (d - 1))) =
            -(((l : ℝ) - (k : ℝ)) * ((l : ℝ) - (k : ℝ) - 1)) *
              ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
                sphereEval ((slicePolyMap d p).coeff (l - k)) u
                ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) := by
          simp only [neg_apply, smul_apply, smul_eq_mul,
            ← neg_mul, integral_const_mul]
        rw [hsmul_int, ih k (by omega) (by omega)] at hlap
        have hden : ((k : ℝ) + 2) * ((k : ℝ) + ((d - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        dsimp only [sliceMomentCoeff]
        exact mul_left_cancel₀ hden (hlap.symm.trans (by field_simp [hden]))
  let F : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 → ℝ := fun k u ↦
    (t ^ (l - k) * (Real.sqrt (1 - t ^ 2)) ^ k) * sphereEval ((slicePolyMap d p).coeff (l - k)) u
  have hexp_u : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
    sphereEval p (sphericalSliceSphere (sphereNorthPole d) ht u)) =
      fun u ↦ ∑ k ∈ Finset.range (l + 1), F k u := funext fun u ↦ by
    rw [sphereEval_apply]
    change eval (sphericalSliceSphere (sphereNorthPole d) ht u : EuclideanSpace ℝ (Fin d)).ofLp p =
      _
    simp only [coe_sphericalSliceSphere, sphereHouseholder_self, LinearIsometryEquiv.coe_refl,
      id_eq]
    rw [← (sphereEquatorialEmb d).map_smul, slicePolyMap_eval, Polynomial.eval₂_eq_sum_range'
      (f := (aeval (Real.sqrt (1 - t ^ 2) • (u : EuclideanSpace ℝ (Fin (d - 1)))).ofLp).toRingHom)
      (x := t) (Nat.lt_succ_of_le hdeg), ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkl : k ≤ l := by have := Finset.mem_range.mp hk; omega
    rw [show l + 1 - 1 - k = l - k by omega]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_eval, F]
    rw [show (Real.sqrt (1 - t ^ 2) • (u : EuclideanSpace ℝ (Fin (d - 1)))).ofLp =
      Real.sqrt (1 - t ^ 2) • (u : EuclideanSpace ℝ (Fin (d - 1))).ofLp from rfl,
      (hhom k hkl).eval_smul, sphereEval_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
  rw [hexp_u, integral_finsetSum (Finset.range (l + 1)) (f := F) fun k _ ↦
    integrable_of_continuous_sphere (continuous_const.mul (sphereEval _).continuous),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp only [F]; rw [integral_const_mul, hmoment k (by have := Finset.mem_range.mp hk; omega)]
  ring

private lemma linearSubst_orthogonal_householder {d l : ℕ} [NeZero d] (x : sphere (0 :
  EuclideanSpace ℝ (Fin d)) 1)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ harmonicSubmodule (Fin d) ℝ l) :
    ∃ q ∈ harmonicSubmodule (Fin d) ℝ l,
      ∀ z : EuclideanSpace ℝ (Fin d), eval (sphereHouseholder x z).ofLp p = eval z.ofLp q := by
  let U := sphereHouseholder x
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (U (EuclideanSpace.single j 1)) i
  have hMx (z : EuclideanSpace ℝ (Fin d)) : M *ᵥ z.ofLp = (U z).ofLp := by
    have hz : z = ∑ j : Fin d, z j • EuclideanSpace.single j 1 := by ext i; simp [Pi.single_apply]
    ext i
    have hrhs : (U z).ofLp i = ∑ j : Fin d, z j * (U (EuclideanSpace.single j 1)).ofLp i := by
      conv_lhs => rw [hz, map_sum]; simp
    rw [hrhs]; simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hMM : M * Mᵀ = 1 := by
    ext i k; simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
      Matrix.one_apply]
    have hc (r j : Fin d) : (U (EuclideanSpace.single j 1)).ofLp r =
        ⟪EuclideanSpace.single j 1, U.symm (EuclideanSpace.single r 1)⟫_ℝ := by
      rw [← U.inner_map_map _ (U.symm _), U.apply_symm_apply, EuclideanSpace.inner_single_right]
      simp
    simp_rw [hc i, hc k]
    have hp_orth := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner
      (U.symm (EuclideanSpace.single i 1)) (U.symm (EuclideanSpace.single k 1))
    simp only [EuclideanSpace.basisFun_apply] at hp_orth
    have hsum : ∑ r : Fin d, ⟪EuclideanSpace.single r 1, U.symm (EuclideanSpace.single i 1)⟫_ℝ *
          ⟪EuclideanSpace.single r 1, U.symm (EuclideanSpace.single k 1)⟫_ℝ =
        ∑ r : Fin d, ⟪U.symm (EuclideanSpace.single i 1), EuclideanSpace.single r 1⟫_ℝ *
          ⟪EuclideanSpace.single r 1, U.symm (EuclideanSpace.single k 1)⟫_ℝ :=
      Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_comm]
    rw [hsum, hp_orth, U.symm.inner_map_map, EuclideanSpace.inner_single_left]; simp
  exact ⟨linearSubst M p, linearSubst_mem_harmonicSubmodule hMM hp,
    fun z ↦ ((eval_linearSubst M z.ofLp p).trans (congrArg (eval · p) (hMx z))).symm⟩

/-- **Spherical slice Funk–Hecke formula** (`3 ≤ d`): for every spherical harmonic
`H ∈ sphericalHarmonicSubmodule (Fin d) l`, every `x ∈ S^{d-1}`, and every `t ∈ [-1, 1]`,
`∫ u : S^{d-2}, H(y(x, t, u)) dσ_{d-2}(u) = P_l^(d)(t) * H(x)`. -/
theorem integral_sphericalSliceSphere_harmonic {d : ℕ} [NeZero d] (hd : 3 ≤ d) (l : ℕ)
    (H : sphericalHarmonicSubmodule (Fin d) l) (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t :
      ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      (H : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) (sphericalSliceSphere x ht u)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) =
      (sphericalLegendrePoly d l).eval t * (H : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) x :=
        by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) := inferInstance
  set Φ : ℝ := ∑ k ∈ Finset.range (l + 1),
    t ^ (l - k) * (Real.sqrt (1 - t ^ 2)) ^ k * sliceMomentCoeff d l k
  have hΦ : Φ = (sphericalLegendrePoly d l).eval t := by
    rcases mem_sphericalHarmonicSubmodule_iff.mp (zonalHarmonic l (sphereNorthPole d)).property with
      ⟨p₀, hp₀, hp₀_eq⟩
    have huniv₀ := integral_northPole_slice_eq_universal hd hp₀ ht
    rw [hp₀_eq] at huniv₀
    have hconst : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      (zonalHarmonic l (sphereNorthPole d) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
        (sphericalSliceSphere (sphereNorthPole d) ht u) =
        (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ l) : ℝ) *
          (sphericalLegendrePoly d l).eval t := fun u ↦ by
      have hz := congrArg (fun K : C(_, ℝ) ↦
        K (sphereNorthPole d, sphericalSliceSphere (sphereNorthPole d) ht u))
        (zonalHarmonicKernel_eq_finrank_smul_sphericalLegendreKernel hd l)
      rwa [zonalHarmonicKernel_apply, smul_apply, smul_eq_mul,
        sphericalLegendreKernel_apply, inner_sphericalSliceSphere] at hz
    simp_rw [hconst] at huniv₀
    rw [integral_const, probReal_univ, one_smul, zonalHarmonic_apply_self] at huniv₀
    exact mul_right_cancel₀ (finrank_harmonicSubmodule_fin_pos hd l).ne'
      (by dsimp [Φ]; linarith [huniv₀])
  rcases mem_sphericalHarmonicSubmodule_iff.mp H.property with ⟨p, hp, hp_eq⟩
  obtain ⟨q, hq, hqp⟩ := linearSubst_orthogonal_householder x hp
  have hslice_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
    sphereEval p (sphericalSliceSphere x ht u) =
      sphereEval q (sphericalSliceSphere (sphereNorthPole d) ht u) := fun u ↦ by
    rw [sphereEval_apply, sphereEval_apply]
    change eval (sphericalSliceSphere x ht u : EuclideanSpace ℝ (Fin d)).ofLp p =
      eval (sphericalSliceSphere (sphereNorthPole d) ht u : EuclideanSpace ℝ (Fin d)).ofLp q
    simp only [coe_sphericalSliceSphere, sphereHouseholder_self, LinearIsometryEquiv.coe_refl,
      id_eq, hqp]
  have hx_eq : sphereEval p x = sphereEval q (sphereNorthPole d) := by
    rw [sphereEval_apply, sphereEval_apply]
    change eval (x : EuclideanSpace ℝ (Fin d)).ofLp p =
      eval (sphereNorthPole d : EuclideanSpace ℝ (Fin d)).ofLp q
    rw [← sphereHouseholder_sphereNorthPole x, hqp]
  rw [← hp_eq, ← hΦ]; simp_rw [hslice_eq, hx_eq]
  exact integral_northPole_slice_eq_universal hd hq ht

/-- **Zonal slice Funk–Hecke formula** (`3 ≤ d`): for all `x, ξ ∈ S^{d-1}`, `t ∈ [-1, 1]`, and
`l : ℕ`, `∫ u : S^{d-2}, Z_l(y(x, t, u), ξ) dσ_{d-2}(u) = P_l^(d)(t) * Z_l(x, ξ)`. -/
theorem integral_sphericalSliceSphere_zonalHarmonic {d : ℕ} [NeZero d] (hd : 3 ≤ d) (l : ℕ)
    (x ξ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      zonalHarmonicKernel d l (sphericalSliceSphere x ht u, ξ)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1))) =
      (sphericalLegendrePoly d l).eval t * zonalHarmonicKernel d l (x, ξ) := by
  have hsymm : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, zonalHarmonicKernel d l (y, ξ) =
    (zonalHarmonic l ξ : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) y :=
    fun y ↦ by rw [zonalHarmonicKernel_symm, zonalHarmonicKernel_apply]
  simp_rw [hsymm]; exact integral_sphericalSliceSphere_harmonic hd l (zonalHarmonic l ξ) x ht

/-- Positive harmonic witness in dimension `3`: `2 X_2^2 - X_0^2 - X_1^2` belongs to
`harmonicSubmodule (Fin 3) ℝ 2`. -/
theorem two_mul_sq_sub_mem_harmonicSubmodule_fin_three :
    (2 * X 2 ^ 2 - X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) ∈
      harmonicSubmodule (Fin 3) ℝ 2 := by
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm]
    exact (((isHomogeneous_C (Fin 3) (2 : ℝ)).mul ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2)).sub
      ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2)).sub ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
  · have h2 (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := by
      simpa using (pderiv i).map_natCast 2
    have hp_self (j : Fin 3) : pderiv j (X j ^ 2 : MvPolynomial (Fin 3) ℝ) = 2 * X j := by
      simp [sq]; ring
    have hp_ne {i j : Fin 3} (hij : j ≠ i) : pderiv i (X j ^ 2 : MvPolynomial (Fin 3) ℝ) = 0 := by
      simp [sq, pderiv_X_of_ne hij]
    rw [map_sub, map_sub, laplacian_apply, laplacian_apply, laplacian_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [pderiv_mul, h2, zero_mul, zero_add, hp_self, hp_ne (by decide : (2 : Fin 3) ≠ 0),
      hp_ne (by decide : (2 : Fin 3) ≠ 1), hp_ne (by decide : (0 : Fin 3) ≠ 1),
      hp_ne (by decide : (0 : Fin 3) ≠ 2), hp_ne (by decide : (1 : Fin 3) ≠ 0),
      hp_ne (by decide : (1 : Fin 3) ≠ 2), map_zero, mul_zero, add_zero, pderiv_X_self]; ring

/-- Concrete benchmark on `S² ⊂ ℝ³`: integrating `2 x_2^2 - x_0^2 - x_1^2` around the latitude
slice at height `t ∈ [-1, 1]` yields `3 t^2 - 1`. -/
theorem integral_sphericalSliceSphere_fin_three_quadrupole {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      sphereEval (2 * X 2 ^ 2 - X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℝ)
        (sphericalSliceSphere (sphereNorthPole 3) ht u)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      3 * t ^ 2 - 1 := by
  let H : sphericalHarmonicSubmodule (Fin 3) 2 := ⟨sphereEval (2 * X 2 ^ 2 - X 0 ^ 2 - X 1 ^ 2),
    sphereEval_mem_sphericalHarmonicSubmodule two_mul_sq_sub_mem_harmonicSubmodule_fin_three⟩
  have hfh := integral_sphericalSliceSphere_harmonic (by decide : 3 ≤ 3) 2 H (sphereNorthPole 3) ht
  change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (H : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ))
      (sphericalSliceSphere (sphereNorthPole 3) ht u)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 3 * t ^ 2 - 1
  rw [hfh]
  have hval : (H : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) (sphereNorthPole 3) = 2 := by
    change sphereEval (2 * X 2 ^ 2 - X 0 ^ 2 - X 1 ^ 2) (sphereNorthPole 3) = 2
    rw [sphereEval_apply]; simp [coe_sphereNorthPole]
  have hP2 : (sphericalLegendrePoly 3 2).eval t = (3 * t ^ 2 - 1) / 2 := by
    rw [eval_sphericalLegendrePoly_eq_div, Nat.cast_ofNat,
      show ((3 : ℝ) - 2) / 2 = (1 / 2 : ℝ) by norm_num, Polynomial.gegenbauerPoly_half_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]; ring
  rw [hval, hP2]; ring

end SliceFunkHecke

end MvPolynomial

end PaperLib
