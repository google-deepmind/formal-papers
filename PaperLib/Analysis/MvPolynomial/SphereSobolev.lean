module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic

import Mathlib.Analysis.PSeries
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Fractional Spherical Sobolev Spaces via Spherical Harmonic Projections

On `Metric.sphere (0 : EuclideanSpace ℝ σ) 1` (`[Fintype σ]`, `[Nonempty σ]`) with
`uniformSphereMeasure (EuclideanSpace ℝ σ)`, we develop harmonic orthogonal projections
`sphereHarmonicProj σ m` onto `sphericalHarmonicLpSubmodule σ m`, finite-degree polynomial
truncations `spherePolyProj σ M`, Parseval and Pythagorean tail identities, the fractional
spherical Sobolev predicate `HasSphereSobolev σ r f`, the Sobolev submodule
`sphereSobolevLpSubmodule σ r`, the Sobolev Hilbert norm `sphereSobolevNorm σ r f`, polynomial tail
approximation bounds of order `(M + 1) ^ (-r)`, harmonic and polynomial inclusions, and explicit
positive and negative witnesses on $S^1$.

## Main declarations

* Projections and Parseval: `MvPolynomial.sphereHarmonicProj`,
  `MvPolynomial.sphereHarmonicProj_def`, `MvPolynomial.sphereHarmonicProj_idem`,
  `MvPolynomial.inner_sphereHarmonicProj_left`, `MvPolynomial.inner_sphereHarmonicProj_of_ne`,
  `MvPolynomial.sphereHarmonicProj_eq_sum_repr`,
  `MvPolynomial.norm_sphereHarmonicProj_sq_eq_sum_repr`, `MvPolynomial.hasSum_sphereHarmonicProj`,
  `MvPolynomial.hasSum_norm_sq_sphereHarmonicProj`, `MvPolynomial.tsum_norm_sq_sphereHarmonicProj`,
  `MvPolynomial.eq_zero_of_forall_sphereHarmonicProj_eq_zero`.
* Polynomial truncation: `MvPolynomial.spherePolyProj`, `MvPolynomial.spherePolyProj_def`,
  `MvPolynomial.spherePolyProj_apply`, `MvPolynomial.spherePolyProj_mem`,
  `MvPolynomial.norm_sq_eq_norm_sub_spherePolyProj_sq_add`,
  `MvPolynomial.norm_spherePolyProj_sq_eq_sum`, `MvPolynomial.hasSum_norm_sq_sub_spherePolyProj`,
  `MvPolynomial.norm_sub_spherePolyProj_sq_eq_tsum`.
* Sobolev spaces and norms: `MvPolynomial.HasSphereSobolev`, `MvPolynomial.hasSphereSobolev_def`,
  `MvPolynomial.hasSphereSobolev_iff_add_one`, `MvPolynomial.HasSphereSobolev.zero`,
  `MvPolynomial.HasSphereSobolev.add`, `MvPolynomial.HasSphereSobolev.smul`,
  `MvPolynomial.HasSphereSobolev.neg`, `MvPolynomial.HasSphereSobolev.sub`,
  `MvPolynomial.hasSphereSobolev_mono`, `MvPolynomial.sphereSobolevLpSubmodule`,
  `MvPolynomial.mem_sphereSobolevLpSubmodule_iff`, `MvPolynomial.sphereSobolevLpSubmodule_le_of_le`,
  `MvPolynomial.sphereSobolevNormSq`, `MvPolynomial.sphereSobolevNormSq_def`,
  `MvPolynomial.sphereSobolevNorm`, `MvPolynomial.sphereSobolevNorm_def`,
  `MvPolynomial.sphereSobolevNormSq_eq_norm_sq_add_tsum`, `MvPolynomial.norm_le_sphereSobolevNorm`,
  `MvPolynomial.sphereSobolevNorm_nonneg`, `MvPolynomial.sphereSobolevNorm_smul`,
  `MvPolynomial.sphereSobolevNorm_add_le`, `MvPolynomial.sphereSobolevNorm_eq_zero_iff`,
  `MvPolynomial.sphereSobolevNorm_mono`.
* Tail bounds and witnesses: `MvPolynomial.norm_sub_spherePolyProj_le`,
  `MvPolynomial.norm_sub_spherePolyProj_le_of_pos`,
  `MvPolynomial.norm_sub_spherePolyProj_two_pow_sub_one_le`,
  `MvPolynomial.mem_sphereSobolevLpSubmodule_of_mem_harmonic`,
  `MvPolynomial.coe_sphericalHarmonicEquivLp_mem_sphereSobolevLpSubmodule`,
  `MvPolynomial.sphereSobolevNormSq_of_mem_harmonic`,
  `MvPolynomial.biSup_sphericalHarmonicLpSubmodule_le_sphereSobolevLpSubmodule`,
  `MvPolynomial.toLp_sphereEval_mem_sphereSobolevLpSubmodule`,
  `MvPolynomial.toLp_sphereEval_one_mem_sphereSobolevLpSubmodule`,
  `MvPolynomial.norm_toLp_sphereEval_one`,
  `MvPolynomial.sphereSobolevNorm_toLp_sphereEval_one_of_pos`,
  `MvPolynomial.exists_not_hasSphereSobolev_fin_two`.

## References

* Tong Mao, Jinchao Xu, *Configuration-Dependent Lower Bounds for Approximation by Shallow
  ReLU$^k$ Networks on the Sphere*, arXiv:2510.04060 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace MvPolynomial

/-! ### Section 1: Harmonic orthogonal projections and Parseval decomposition -/

section HarmonicProjections

variable (σ : Type*) [Fintype σ]

/-- Orthogonal projection onto the degree-`m` spherical harmonic subspace in
`Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))`. -/
def sphereHarmonicProj (m : ℕ) :
    Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) →L[ℝ]
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) :=
  (sphericalHarmonicLpSubmodule σ m).starProjection

/-- Definitional unfolding of `sphereHarmonicProj`. -/
theorem sphereHarmonicProj_def (m : ℕ) :
    sphereHarmonicProj σ m = (sphericalHarmonicLpSubmodule σ m).starProjection := rfl

variable {σ}

/-- The image of `sphereHarmonicProj σ m` lies in `sphericalHarmonicLpSubmodule σ m`. -/
theorem sphereHarmonicProj_apply_mem (m : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m f ∈ sphericalHarmonicLpSubmodule σ m :=
  Submodule.starProjection_apply_mem _ f

/-- A function equals its degree-`m` harmonic projection iff it lies in
`sphericalHarmonicLpSubmodule σ m`. -/
theorem sphereHarmonicProj_eq_self_iff {m : ℕ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} :
    sphereHarmonicProj σ m f = f ↔ f ∈ sphericalHarmonicLpSubmodule σ m :=
  Submodule.starProjection_eq_self_iff

/-- Elements of `sphericalHarmonicLpSubmodule σ m` are fixed by `sphereHarmonicProj σ m`. -/
theorem sphereHarmonicProj_of_mem {m : ℕ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : f ∈ sphericalHarmonicLpSubmodule σ m) : sphereHarmonicProj σ m f = f :=
  sphereHarmonicProj_eq_self_iff.mpr hf

/-- Idempotence of `sphereHarmonicProj σ m`. -/
@[simp]
theorem sphereHarmonicProj_idem (m : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m (sphereHarmonicProj σ m f) = sphereHarmonicProj σ m f :=
  sphereHarmonicProj_of_mem (sphereHarmonicProj_apply_mem m f)

/-- Operator-composition idempotence of `sphereHarmonicProj σ m`. -/
theorem sphereHarmonicProj_comp_self (m : ℕ) :
    sphereHarmonicProj σ m ∘L sphereHarmonicProj σ m = sphereHarmonicProj σ m :=
  ContinuousLinearMap.ext (sphereHarmonicProj_idem m)

/-- Self-adjointness of `sphereHarmonicProj σ m` in `L²(uniformSphereMeasure)`. -/
theorem inner_sphereHarmonicProj_left (m : ℕ)
    (f g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ⟪sphereHarmonicProj σ m f, g⟫ = ⟪f, sphereHarmonicProj σ m g⟫ :=
  Submodule.inner_starProjection_left_eq_right (sphericalHarmonicLpSubmodule σ m) f g

/-- Distinct-degree harmonic projections are orthogonal in `L²(uniformSphereMeasure)`. -/
theorem inner_sphereHarmonicProj_of_ne {m k : ℕ} (hmk : m ≠ k)
    (f g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ⟪sphereHarmonicProj σ m f, sphereHarmonicProj σ k g⟫ = 0 :=
  orthogonalFamily_sphericalHarmonicLpSubmodule hmk
    ⟨sphereHarmonicProj σ m f, sphereHarmonicProj_apply_mem m f⟩
    ⟨sphereHarmonicProj σ k g, sphereHarmonicProj_apply_mem k g⟩

/-- Harmonic projections of distinct degrees compose to zero. -/
theorem sphereHarmonicProj_sphereHarmonicProj_of_ne {m k : ℕ} (hmk : m ≠ k)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m (sphereHarmonicProj σ k f) = 0 := by
  have hortho : sphericalHarmonicLpSubmodule σ m ⟂ sphericalHarmonicLpSubmodule σ k :=
    orthogonalFamily_sphericalHarmonicLpSubmodule.isOrtho hmk
  exact DFunLike.congr_fun hortho.starProjection_comp_starProjection f

/-- `sphereHarmonicProj σ m` annihilates harmonics of any distinct degree `k ≠ m`. -/
theorem sphereHarmonicProj_of_mem_of_ne {m k : ℕ} (hmk : m ≠ k)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : f ∈ sphericalHarmonicLpSubmodule σ k) : sphereHarmonicProj σ m f = 0 := by
  rw [← sphereHarmonicProj_of_mem hf]
  exact sphereHarmonicProj_sphereHarmonicProj_of_ne hmk f

/-- `sphereHarmonicProj σ m` is norm-nonincreasing. -/
theorem norm_sphereHarmonicProj_le (m : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ‖sphereHarmonicProj σ m f‖ ≤ ‖f‖ :=
  Submodule.norm_starProjection_apply_le _ f

private lemma eq_zero_of_isEmpty_sphere (hσ : IsEmpty σ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) : f = 0 := by
  have : Subsingleton (EuclideanSpace ℝ σ) := inferInstance
  have hempty : IsEmpty (sphere (0 : EuclideanSpace ℝ σ) 1) := ⟨fun u ↦ by
    simpa [Subsingleton.elim u.val 0] using norm_eq_of_mem_sphere u⟩
  exact Lp.ext (ae_of_all _ fun u ↦ hempty.elim u)

private lemma norm_sum_smul_sq_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {v : ι → E} (hv : Orthonormal ℝ v) (c : ι → ℝ) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, c i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hterm (k : ι) : ⟪c i • v i, c k • v k⟫ = if k = i then c i ^ 2 else 0 := by
    by_cases hki : k = i
    · subst hki
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hv.1 k]
      simp [sq]
    · simp [hki, inner_smul_left, inner_smul_right, hv.2 (Ne.symm hki)]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']; simp

/-- Expansion of `sphereHarmonicProj σ m f` in the degree-`m` slice of
`sphericalHarmonicHilbertBasis`. -/
theorem sphereHarmonicProj_eq_sum_repr [Nonempty σ] (m : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m f =
      ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ m)),
        sphericalHarmonicHilbertBasis.repr f ⟨m, j⟩ • sphericalHarmonicHilbertBasis ⟨m, j⟩ := by
  have hproj : HasSum (fun p ↦
      sphericalHarmonicHilbertBasis.repr f p •
        sphereHarmonicProj σ m (sphericalHarmonicHilbertBasis p))
      (sphereHarmonicProj σ m f) :=
    ((sphereHarmonicProj σ m).hasSum (sphericalHarmonicHilbertBasis.hasSum_repr f)).congr_fun
      fun p ↦ (map_smul _ _ _).symm
  let g (d : ℕ) : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) :=
    ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ d)),
      sphericalHarmonicHilbertBasis.repr f ⟨d, j⟩ •
        sphereHarmonicProj σ m (sphericalHarmonicHilbertBasis ⟨d, j⟩)
  have hcol : HasSum g (sphereHarmonicProj σ m f) := hproj.sigma fun d ↦ hasSum_fintype _
  have hgm : g m = ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ m)),
      sphericalHarmonicHilbertBasis.repr f ⟨m, j⟩ • sphericalHarmonicHilbertBasis ⟨m, j⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg _
      (sphereHarmonicProj_of_mem (sphericalHarmonicHilbertBasis_mem ⟨m, j⟩))
  have hg0 (d : ℕ) (hdm : d ≠ m) : g d = 0 := Finset.sum_eq_zero fun j _ ↦
    smul_eq_zero_of_right _
      (sphereHarmonicProj_of_mem_of_ne hdm.symm (sphericalHarmonicHilbertBasis_mem ⟨d, j⟩))
  have hsum : HasSum g (g m) := (hasSum_ite_eq m (g m)).congr_fun fun d ↦ by
    by_cases hdm : d = m
    · simp [hdm]
    · simp [hdm, hg0 d hdm]
  exact (hcol.unique hsum).trans hgm

/-- Squared-norm Parseval formula for `sphereHarmonicProj σ m f` in terms of
`sphericalHarmonicHilbertBasis.repr`. -/
theorem norm_sphereHarmonicProj_sq_eq_sum_repr [Nonempty σ] (m : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ‖sphereHarmonicProj σ m f‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ m)),
        (sphericalHarmonicHilbertBasis.repr f ⟨m, j⟩) ^ 2 := by
  have hon : Orthonormal ℝ (fun j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ m)) ↦
      sphericalHarmonicHilbertBasis ⟨m, j⟩) :=
    ⟨fun j ↦ sphericalHarmonicHilbertBasis.orthonormal.1 ⟨m, j⟩, fun j k hjk ↦
      sphericalHarmonicHilbertBasis.orthonormal.2
        fun h ↦ hjk (eq_of_heq (Sigma.ext_iff.mp h).2)⟩
  calc ‖sphereHarmonicProj σ m f‖ ^ 2
      = ‖∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ m)),
          sphericalHarmonicHilbertBasis.repr f ⟨m, j⟩ •
            sphericalHarmonicHilbertBasis ⟨m, j⟩‖ ^ 2 :=
        congrArg (‖·‖ ^ 2) (sphereHarmonicProj_eq_sum_repr m f)
    _ = ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ m)),
          (sphericalHarmonicHilbertBasis.repr f ⟨m, j⟩) ^ 2 :=
        norm_sum_smul_sq_of_orthonormal hon _

/-- Degree-wise harmonic projection series converges unconditionally to `f` in `L²`. -/
theorem hasSum_sphereHarmonicProj [Nonempty σ]
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    HasSum (fun m : ℕ ↦ sphereHarmonicProj σ m f) f :=
  (sphericalHarmonicHilbertBasis.hasSum_repr f).sigma fun m ↦
    (sphereHarmonicProj_eq_sum_repr m f).symm ▸ hasSum_fintype _

/-- Unconditional `tsum` expansion `∑' m, sphereHarmonicProj σ m f = f`. -/
theorem tsum_sphereHarmonicProj [Nonempty σ]
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ∑' m : ℕ, sphereHarmonicProj σ m f = f :=
  (hasSum_sphereHarmonicProj f).tsum_eq

private lemma hasSum_norm_sq_sphereHarmonicProj_of_nonempty [Nonempty σ]
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    HasSum (fun m : ℕ ↦ ‖sphereHarmonicProj σ m f‖ ^ 2) (‖f‖ ^ 2) := by
  have h := (innerSL ℝ f).hasSum (hasSum_sphereHarmonicProj f)
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun m ↦ ?_
  rw [innerSL_apply_apply]
  nth_rw 2 [← sphereHarmonicProj_idem m f]
  rw [← inner_sphereHarmonicProj_left, real_inner_self_eq_norm_sq]

/-- **Parseval identity** (`HasSum` form) for spherical harmonic projections in
`L²(uniformSphereMeasure)`. -/
theorem hasSum_norm_sq_sphereHarmonicProj
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    HasSum (fun m : ℕ ↦ ‖sphereHarmonicProj σ m f‖ ^ 2) (‖f‖ ^ 2) := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hf0 : f = 0 := eq_zero_of_isEmpty_sphere hσ f; subst hf0; simp
  · exact hasSum_norm_sq_sphereHarmonicProj_of_nonempty f

/-- Summability of degree-wise squared harmonic norms `‖sphereHarmonicProj σ m f‖ ^ 2`. -/
theorem summable_norm_sq_sphereHarmonicProj
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    Summable fun m : ℕ ↦ ‖sphereHarmonicProj σ m f‖ ^ 2 :=
  (hasSum_norm_sq_sphereHarmonicProj f).summable

/-- **Parseval identity** (`tsum` form): `∑' m, ‖sphereHarmonicProj σ m f‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem tsum_norm_sq_sphereHarmonicProj
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ∑' m : ℕ, ‖sphereHarmonicProj σ m f‖ ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_norm_sq_sphereHarmonicProj f).tsum_eq

/-- Completeness of harmonic projections: if `sphereHarmonicProj σ m f = 0` for all `m`, then
`f = 0`. -/
theorem eq_zero_of_forall_sphereHarmonicProj_eq_zero [Nonempty σ]
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : ∀ m : ℕ, sphereHarmonicProj σ m f = 0) : f = 0 := by
  have hmem : f ∈ (⨆ m : ℕ, sphericalHarmonicLpSubmodule σ m)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact fun m ↦ (Submodule.starProjection_apply_eq_zero_iff
      (sphericalHarmonicLpSubmodule σ m)).mp (sphereHarmonicProj_def σ m ▸ hf m)
  rwa [orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot, Submodule.mem_bot] at hmem

end HarmonicProjections

/-! ### Section 2: Finite-degree polynomial truncation, Pythagoras, and tail Parseval -/

section PolyProj

variable (σ : Type*) [Fintype σ]

/-- Orthogonal projection onto the space of spherical polynomials of degree at most `M`. -/
def spherePolyProj (M : ℕ) :
    Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) →L[ℝ]
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) :=
  ∑ m ∈ Finset.range (M + 1), sphereHarmonicProj σ m

/-- Definitional unfolding of `spherePolyProj`. -/
theorem spherePolyProj_def (M : ℕ) :
    spherePolyProj σ M = ∑ m ∈ Finset.range (M + 1), sphereHarmonicProj σ m := rfl

variable {σ}

/-- Pointwise evaluation of `spherePolyProj σ M` as a finite sum of harmonic projections. -/
theorem spherePolyProj_apply (M : ℕ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    spherePolyProj σ M f = ∑ m ∈ Finset.range (M + 1), sphereHarmonicProj σ m f :=
  sum_apply _ _ _

/-- `spherePolyProj σ M f` lies in the finite supremum of harmonic subspaces up to degree `M`. -/
theorem spherePolyProj_mem (M : ℕ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    spherePolyProj σ M f ∈ ⨆ (m : ℕ) (_ : m ≤ M), sphericalHarmonicLpSubmodule σ m := by
  rw [spherePolyProj_apply]
  exact Submodule.sum_mem _ fun m hm ↦
    Submodule.mem_iSup_of_mem m
      (Submodule.mem_iSup_of_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        (sphereHarmonicProj_apply_mem m f))

/-- For `m ≤ M`, `sphereHarmonicProj σ m` acts as `sphereHarmonicProj σ m` on
`spherePolyProj σ M f`. -/
theorem sphereHarmonicProj_spherePolyProj_of_le {m M : ℕ} (hm : m ≤ M)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m (spherePolyProj σ M f) = sphereHarmonicProj σ m f := by
  classical
  rw [spherePolyProj_apply, map_sum]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      sphereHarmonicProj σ m (sphereHarmonicProj σ k f) =
        if k = m then sphereHarmonicProj σ m f else 0 := by
    intro k _
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, sphereHarmonicProj_sphereHarmonicProj_of_ne (Ne.symm hkm)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hm]

/-- For `M < m`, `sphereHarmonicProj σ m` annihilates `spherePolyProj σ M f`. -/
theorem sphereHarmonicProj_spherePolyProj_of_gt {m M : ℕ} (hm : M < m)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m (spherePolyProj σ M f) = 0 := by
  rw [spherePolyProj_apply, map_sum]
  exact Finset.sum_eq_zero fun k hk ↦ sphereHarmonicProj_sphereHarmonicProj_of_ne
    (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega) f

/-- For `m ≤ M`, `sphereHarmonicProj σ m` annihilates `f - spherePolyProj σ M f`. -/
@[simp]
theorem sphereHarmonicProj_sub_spherePolyProj_of_le {m M : ℕ} (hm : m ≤ M)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m (f - spherePolyProj σ M f) = 0 := by
  rw [map_sub, sphereHarmonicProj_spherePolyProj_of_le hm, sub_self]

/-- For `M < m`, `sphereHarmonicProj σ m` preserves `f - spherePolyProj σ M f`. -/
@[simp]
theorem sphereHarmonicProj_sub_spherePolyProj_of_gt {m M : ℕ} (hm : M < m)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereHarmonicProj σ m (f - spherePolyProj σ M f) = sphereHarmonicProj σ m f := by
  rw [map_sub, sphereHarmonicProj_spherePolyProj_of_gt hm, sub_zero]

/-- Idempotence of `spherePolyProj σ M`. -/
@[simp]
theorem spherePolyProj_idem (M : ℕ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    spherePolyProj σ M (spherePolyProj σ M f) = spherePolyProj σ M f := by
  rw [spherePolyProj_apply]
  nth_rw 2 [spherePolyProj_apply]
  exact Finset.sum_congr rfl fun m hm ↦
    sphereHarmonicProj_spherePolyProj_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) f

/-- The polynomial tail `f - spherePolyProj σ M f` is orthogonal to `spherePolyProj σ M f`. -/
theorem inner_sub_spherePolyProj_spherePolyProj (M : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ⟪f - spherePolyProj σ M f, spherePolyProj σ M f⟫ = 0 := by
  nth_rw 2 [spherePolyProj_apply]
  rw [inner_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← sphereHarmonicProj_idem m f, ← inner_sphereHarmonicProj_left,
    sphereHarmonicProj_sub_spherePolyProj_of_le hmM, inner_zero_left]

/-- **Pythagorean identity** for finite-degree spherical polynomial projection:
`‖f‖ ^ 2 = ‖f - spherePolyProj σ M f‖ ^ 2 + ‖spherePolyProj σ M f‖ ^ 2`. -/
theorem norm_sq_eq_norm_sub_spherePolyProj_sq_add (M : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ‖f‖ ^ 2 = ‖f - spherePolyProj σ M f‖ ^ 2 + ‖spherePolyProj σ M f‖ ^ 2 := by
  have hsplit : f = (f - spherePolyProj σ M f) + spherePolyProj σ M f := (sub_add_cancel f _).symm
  nth_rw 1 [hsplit]
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_sub_spherePolyProj_spherePolyProj M f)

/-- Squared norm of `spherePolyProj σ M f` as the finite sum of degree-wise squared norms. -/
theorem norm_spherePolyProj_sq_eq_sum (M : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ‖spherePolyProj σ M f‖ ^ 2 =
      ∑ m ∈ Finset.range (M + 1), ‖sphereHarmonicProj σ m f‖ ^ 2 := by
  classical
  rw [spherePolyProj_apply, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_sum]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      ⟪sphereHarmonicProj σ m f, sphereHarmonicProj σ k f⟫ =
        if k = m then ‖sphereHarmonicProj σ m f‖ ^ 2 else 0 := by
    intro k _
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, inner_sphereHarmonicProj_of_ne (Ne.symm hkm)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp_all

/-- **Tail Parseval identity** (`HasSum` form) for `‖f - spherePolyProj σ M f‖ ^ 2`. -/
theorem hasSum_norm_sq_sub_spherePolyProj (M : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    HasSum (fun k : ℕ ↦ ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2)
      (‖f - spherePolyProj σ M f‖ ^ 2) := by
  have hrem : ‖f - spherePolyProj σ M f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ m ∈ Finset.range (M + 1), ‖sphereHarmonicProj σ m f‖ ^ 2 := by
    linarith [norm_sq_eq_norm_sub_spherePolyProj_sq_add M f, norm_spherePolyProj_sq_eq_sum M f]
  rw [hrem]
  exact ((hasSum_nat_add_iff' (M + 1)).mpr (hasSum_norm_sq_sphereHarmonicProj f)).congr_fun
    fun k ↦ by rw [add_comm k (M + 1)]

/-- **Tail Parseval identity** (`tsum` form):
`‖f - spherePolyProj σ M f‖ ^ 2 = ∑' k : ℕ, ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2`. -/
theorem norm_sub_spherePolyProj_sq_eq_tsum (M : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ‖f - spherePolyProj σ M f‖ ^ 2 =
      ∑' k : ℕ, ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 :=
  (hasSum_norm_sq_sub_spherePolyProj M f).tsum_eq.symm

end PolyProj

/-! ### Section 3: Spherical Sobolev predicate `HasSphereSobolev` and submodule -/

section SobolevSpace

variable (σ : Type*) [Fintype σ]

/-- Spectral spherical Sobolev regularity of order `r : ℝ` on
`Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))`. -/
def HasSphereSobolev (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) : Prop :=
  Summable fun m : ℕ ↦ (m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m f‖ ^ 2

/-- Definitional unfolding of `HasSphereSobolev`. -/
theorem hasSphereSobolev_def (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    HasSphereSobolev σ r f ↔
      Summable fun m : ℕ ↦ (m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m f‖ ^ 2 := Iff.rfl

variable {σ}

/-- Equivalent Sobolev summability condition with weight `(m : ℝ) ^ (2 * r) + 1`. -/
theorem hasSphereSobolev_iff_add_one {r : ℝ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} :
    HasSphereSobolev σ r f ↔
      Summable fun m : ℕ ↦ ((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m f‖ ^ 2 := by
  refine ⟨fun hf ↦ (hf.add (summable_norm_sq_sphereHarmonicProj f)).congr fun m ↦ by ring,
    fun hf ↦ Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)
      (sq_nonneg _)) (fun m ↦ by nlinarith [sq_nonneg ‖sphereHarmonicProj σ m f‖]) hf⟩

/-- The zero function satisfies `HasSphereSobolev σ r 0` for every order `r`. -/
theorem HasSphereSobolev.zero (r : ℝ) :
    HasSphereSobolev σ r (0 : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) := by
  simp [hasSphereSobolev_def]

/-- Closure of `HasSphereSobolev σ r` under addition. -/
theorem HasSphereSobolev.add {r : ℝ} {f g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : HasSphereSobolev σ r f) (hg : HasSphereSobolev σ r g) :
    HasSphereSobolev σ r (f + g) := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) ((hf.mul_left 2).add (hg.mul_left 2))
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (sq_nonneg _)
  · have h1 : ‖sphereHarmonicProj σ m (f + g)‖ ≤
        ‖sphereHarmonicProj σ m f‖ + ‖sphereHarmonicProj σ m g‖ := by
      rw [map_add]; exact norm_add_le _ _
    have htri : ‖sphereHarmonicProj σ m (f + g)‖ ^ 2 ≤
        2 * ‖sphereHarmonicProj σ m f‖ ^ 2 + 2 * ‖sphereHarmonicProj σ m g‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (by nlinarith [sq_nonneg (‖sphereHarmonicProj σ m f‖ - ‖sphereHarmonicProj σ m g‖)])
    have hm : 0 ≤ (m : ℝ) ^ (2 * r) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    calc (m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m (f + g)‖ ^ 2
        ≤ (m : ℝ) ^ (2 * r) *
            (2 * ‖sphereHarmonicProj σ m f‖ ^ 2 + 2 * ‖sphereHarmonicProj σ m g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri hm
      _ = 2 * ((m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m f‖ ^ 2) +
            2 * ((m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m g‖ ^ 2) := by ring

/-- Closure of `HasSphereSobolev σ r` under scalar multiplication. -/
theorem HasSphereSobolev.smul {r : ℝ} (c : ℝ)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f) :
    HasSphereSobolev σ r (c • f) := by
  refine (hf.mul_left (c ^ 2)).congr fun m ↦ ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Closure of `HasSphereSobolev σ r` under negation. -/
theorem HasSphereSobolev.neg {r : ℝ} {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : HasSphereSobolev σ r f) : HasSphereSobolev σ r (-f) := by
  simpa [hasSphereSobolev_def, map_neg, norm_neg] using hf

/-- Closure of `HasSphereSobolev σ r` under subtraction. -/
theorem HasSphereSobolev.sub {r : ℝ} {f g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : HasSphereSobolev σ r f) (hg : HasSphereSobolev σ r g) :
    HasSphereSobolev σ r (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Monotonicity of spherical Sobolev regularity in the order `r`. -/
theorem hasSphereSobolev_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r₂ f) :
    HasSphereSobolev σ r₁ f := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) (hasSphereSobolev_iff_add_one.mp hf)
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (sq_nonneg _)
  · have hwt : (m : ℝ) ^ (2 * r₁) ≤ (m : ℝ) ^ (2 * r₂) + 1 := by
      rcases m with _ | m
      · have h0 : (0 : ℝ) ^ (2 * r₁) ≤ 1 := by
          by_cases hzero : 2 * r₁ = 0 <;> simp [hzero, Real.zero_rpow]
        simp only [Nat.cast_zero]
        linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) (2 * r₂)]
      · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith [Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : 2 * r₁ ≤ 2 * r₂)]
    exact mul_le_mul_of_nonneg_right hwt (sq_nonneg _)

variable (σ)

/-- Real linear subspace of `Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))` consisting of
functions of spherical Sobolev regularity `r`. -/
def sphereSobolevLpSubmodule (r : ℝ) :
    Submodule ℝ (Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) where
  carrier := {f | HasSphereSobolev σ r f}
  zero_mem' := HasSphereSobolev.zero r
  add_mem' := HasSphereSobolev.add
  smul_mem' c _ hf := hf.smul c

variable {σ}

/-- Membership characterization for `sphereSobolevLpSubmodule`. -/
@[simp, grind =]
theorem mem_sphereSobolevLpSubmodule_iff {r : ℝ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} :
    f ∈ sphereSobolevLpSubmodule σ r ↔ HasSphereSobolev σ r f := Iff.rfl

/-- Inclusion of `sphereSobolevLpSubmodule` under decreasing Sobolev order `r₁ ≤ r₂`. -/
theorem sphereSobolevLpSubmodule_le_of_le {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    sphereSobolevLpSubmodule σ r₂ ≤ sphereSobolevLpSubmodule σ r₁ :=
  fun _ hf ↦ hasSphereSobolev_mono hr hf

end SobolevSpace

/-! ### Section 4: Spherical Sobolev norm and Hilbert-Sobolev properties -/

section SobolevNorm

variable (σ : Type*) [Fintype σ]

/-- Squared spherical Sobolev norm of order `r : ℝ`:
`∑' m : ℕ, ((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m f‖ ^ 2`. -/
def sphereSobolevNormSq (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) : ℝ :=
  ∑' m : ℕ, ((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m f‖ ^ 2

/-- Definitional unfolding of `sphereSobolevNormSq`. -/
theorem sphereSobolevNormSq_def (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereSobolevNormSq σ r f =
      ∑' m : ℕ, ((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m f‖ ^ 2 := rfl

/-- Spherical Sobolev norm of order `r : ℝ`: `Real.sqrt (sphereSobolevNormSq σ r f)`. -/
def sphereSobolevNorm (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) : ℝ :=
  Real.sqrt (sphereSobolevNormSq σ r f)

/-- Definitional unfolding of `sphereSobolevNorm`. -/
theorem sphereSobolevNorm_def (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereSobolevNorm σ r f = Real.sqrt (sphereSobolevNormSq σ r f) := rfl

variable {σ}

/-- Nonnegativity of `sphereSobolevNormSq`. -/
theorem sphereSobolevNormSq_nonneg (r : ℝ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    0 ≤ sphereSobolevNormSq σ r f :=
  tsum_nonneg fun m ↦
    mul_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) zero_le_one) (sq_nonneg _)

/-- Nonnegativity of `sphereSobolevNorm`. -/
theorem sphereSobolevNorm_nonneg (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    0 ≤ sphereSobolevNorm σ r f :=
  Real.sqrt_nonneg _

/-- Exact splitting `sphereSobolevNormSq σ r f = ‖f‖ ^ 2 + ∑' m, (m : ℝ) ^ (2 * r) * ‖P_m f‖ ^ 2`
for every `f` satisfying `HasSphereSobolev σ r f`. -/
theorem sphereSobolevNormSq_eq_norm_sq_add_tsum {r : ℝ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f) :
    sphereSobolevNormSq σ r f =
      ‖f‖ ^ 2 + ∑' m : ℕ, (m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m f‖ ^ 2 := by
  have hsum : (fun m : ℕ ↦ ((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m f‖ ^ 2) =
      fun m : ℕ ↦ (m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m f‖ ^ 2 +
        ‖sphereHarmonicProj σ m f‖ ^ 2 := funext fun m ↦ by ring
  rw [sphereSobolevNormSq_def, hsum,
    Summable.tsum_add hf (summable_norm_sq_sphereHarmonicProj f),
    tsum_norm_sq_sphereHarmonicProj, add_comm]

/-- Squared `L²` norm is bounded by `sphereSobolevNormSq` when `HasSphereSobolev σ r f` holds. -/
theorem norm_sq_le_sphereSobolevNormSq {r : ℝ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f) :
    ‖f‖ ^ 2 ≤ sphereSobolevNormSq σ r f := by
  rw [sphereSobolevNormSq_eq_norm_sq_add_tsum hf]
  have hnn : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ (2 * r) * ‖sphereHarmonicProj σ m f‖ ^ 2 :=
    tsum_nonneg fun m ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (sq_nonneg _)
  linarith

/-- `L²` norm is bounded by `sphereSobolevNorm` when `HasSphereSobolev σ r f` holds. -/
theorem norm_le_sphereSobolevNorm {r : ℝ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f) :
    ‖f‖ ≤ sphereSobolevNorm σ r f :=
  Real.le_sqrt_of_sq_le (norm_sq_le_sphereSobolevNormSq hf)

/-- Vanishing of `sphereSobolevNormSq` at `0`. -/
@[simp]
theorem sphereSobolevNormSq_zero (r : ℝ) :
    sphereSobolevNormSq σ r (0 : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) = 0 := by
  simp [sphereSobolevNormSq_def]

/-- Vanishing of `sphereSobolevNorm` at `0`. -/
@[simp]
theorem sphereSobolevNorm_zero (r : ℝ) :
    sphereSobolevNorm σ r (0 : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) = 0 := by
  simp [sphereSobolevNorm_def]

/-- Positive homogeneity of `sphereSobolevNorm` under scalar multiplication. -/
theorem sphereSobolevNorm_smul (r c : ℝ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereSobolevNorm σ r (c • f) = |c| * sphereSobolevNorm σ r f := by
  rw [sphereSobolevNorm_def, sphereSobolevNormSq_def]
  have hterm : (fun m : ℕ ↦ ((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m (c • f)‖ ^ 2) =
      fun m : ℕ ↦ c ^ 2 * (((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m f‖ ^ 2) := by
    funext m; rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hterm, tsum_mul_left, ← sphereSobolevNormSq_def, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← sphereSobolevNorm_def]

/-- Negation invariance of `sphereSobolevNorm`. -/
theorem sphereSobolevNorm_neg (r : ℝ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    sphereSobolevNorm σ r (-f) = sphereSobolevNorm σ r f := by
  simpa using sphereSobolevNorm_smul r (-1) f

/-- Triangle inequality for `sphereSobolevNorm` on `sphereSobolevLpSubmodule σ r`. -/
theorem sphereSobolevNorm_add_le {r : ℝ} {f g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : HasSphereSobolev σ r f) (hg : HasSphereSobolev σ r g) :
    sphereSobolevNorm σ r (f + g) ≤ sphereSobolevNorm σ r f + sphereSobolevNorm σ r g := by
  let w : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (2 * r) + 1
  let a : ℕ → ℝ := fun m ↦ Real.sqrt (w m) * ‖sphereHarmonicProj σ m f‖
  let b : ℕ → ℝ := fun m ↦ Real.sqrt (w m) * ‖sphereHarmonicProj σ m g‖
  have hw_nn (m : ℕ) : 0 ≤ w m :=
    add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) zero_le_one
  have ha_sq (m : ℕ) : a m ^ 2 = w m * ‖sphereHarmonicProj σ m f‖ ^ 2 := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (hw_nn m)]
  have hb_sq (m : ℕ) : b m ^ 2 = w m * ‖sphereHarmonicProj σ m g‖ ^ 2 := by
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (hw_nn m)]
  have hf_sum := hasSphereSobolev_iff_add_one.mp hf
  have hg_sum := hasSphereSobolev_iff_add_one.mp hg
  have hrange (N : ℕ) :
      ∑ m ∈ Finset.range N, w m * ‖sphereHarmonicProj σ m (f + g)‖ ^ 2 ≤
        (sphereSobolevNorm σ r f + sphereSobolevNorm σ r g) ^ 2 := by
    have hpt (m : ℕ) : w m * ‖sphereHarmonicProj σ m (f + g)‖ ^ 2 ≤ (a m + b m) ^ 2 := by
      rw [← Real.sq_sqrt (hw_nn m), ← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_ 2
      rw [map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
    have ha_le : ∑ m ∈ Finset.range N, a m ^ 2 ≤ sphereSobolevNorm σ r f ^ 2 := by
      rw [sphereSobolevNorm_def, Real.sq_sqrt (sphereSobolevNormSq_nonneg r f)]; simp_rw [ha_sq]
      exact hf_sum.sum_le_tsum (Finset.range N) (fun m _ ↦ mul_nonneg (hw_nn m) (sq_nonneg _))
    have hb_le : ∑ m ∈ Finset.range N, b m ^ 2 ≤ sphereSobolevNorm σ r g ^ 2 := by
      rw [sphereSobolevNorm_def, Real.sq_sqrt (sphereSobolevNormSq_nonneg r g)]; simp_rw [hb_sq]
      exact hg_sum.sum_le_tsum (Finset.range N) (fun m _ ↦ mul_nonneg (hw_nn m) (sq_nonneg _))
    have hcs : ∑ m ∈ Finset.range N, a m * b m ≤
        sphereSobolevNorm σ r f * sphereSobolevNorm σ r g := by
      have hprod : (∑ m ∈ Finset.range N, a m * b m) ^ 2 ≤
          (sphereSobolevNorm σ r f * sphereSobolevNorm σ r g) ^ 2 := by
        rw [mul_pow]
        exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b).trans
          (mul_le_mul ha_le hb_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (sq_nonneg (sphereSobolevNorm σ r f)))
      exact (Real.le_sqrt_of_sq_le hprod).trans_eq
        (Real.sqrt_sq (mul_nonneg (sphereSobolevNorm_nonneg r f) (sphereSobolevNorm_nonneg r g)))
    calc ∑ m ∈ Finset.range N, w m * ‖sphereHarmonicProj σ m (f + g)‖ ^ 2
        ≤ ∑ m ∈ Finset.range N, (a m + b m) ^ 2 := Finset.sum_le_sum fun m _ ↦ hpt m
      _ = ∑ m ∈ Finset.range N, a m ^ 2 + 2 * ∑ m ∈ Finset.range N, a m * b m +
            ∑ m ∈ Finset.range N, b m ^ 2 := by
          simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (sphereSobolevNorm σ r f + sphereSobolevNorm σ r g) ^ 2 := by linarith
  have htsum : sphereSobolevNormSq σ r (f + g) ≤
      (sphereSobolevNorm σ r f + sphereSobolevNorm σ r g) ^ 2 :=
    Real.tsum_le_of_sum_range_le (fun m ↦ mul_nonneg (hw_nn m) (sq_nonneg _)) hrange
  rw [sphereSobolevNorm_def]
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (sphereSobolevNorm_nonneg r f) (sphereSobolevNorm_nonneg r g), htsum⟩

/-- Definiteness of `sphereSobolevNorm` on `sphereSobolevLpSubmodule σ r`. -/
theorem sphereSobolevNorm_eq_zero_iff {r : ℝ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f) :
    sphereSobolevNorm σ r f = 0 ↔ f = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (le_antisymm (h ▸ norm_le_sphereSobolevNorm hf) (norm_nonneg f)),
    fun h ↦ h ▸ sphereSobolevNorm_zero r⟩

/-- Monotonicity of `sphereSobolevNorm` under increasing positive Sobolev orders `0 < r₁ ≤ r₂`. -/
theorem sphereSobolevNorm_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r₂ f) :
    sphereSobolevNorm σ r₁ f ≤ sphereSobolevNorm σ r₂ f := by
  rw [sphereSobolevNorm_def, sphereSobolevNorm_def]
  refine Real.sqrt_le_sqrt ?_
  refine (hasSphereSobolev_iff_add_one.mp (hasSphereSobolev_mono hr hf)).tsum_le_tsum (fun m ↦ ?_)
    (hasSphereSobolev_iff_add_one.mp hf)
  have hwt : (m : ℝ) ^ (2 * r₁) ≤ (m : ℝ) ^ (2 * r₂) := by
    rcases m with _ | m
    · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end SobolevNorm

/-! ### Section 5: Polynomial tail approximation bounds -/

section TailBounds

variable {σ : Type*} [Fintype σ]

/-- **Polynomial tail approximation bound** in `L²(uniformSphereMeasure)`: for `0 ≤ r` and
`HasSphereSobolev σ r f`,
`‖f - spherePolyProj σ M f‖ ≤ ((M : ℝ) + 1) ^ (-r) * sphereSobolevNorm σ r f`. -/
theorem norm_sub_spherePolyProj_le {r : ℝ} (hr : 0 ≤ r)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f)
    (M : ℕ) :
    ‖f - spherePolyProj σ M f‖ ≤ ((M : ℝ) + 1) ^ (-r) * sphereSobolevNorm σ r f := by
  have hMpos : 0 < (M : ℝ) + 1 := by positivity
  have hw_sum := hasSphereSobolev_iff_add_one.mp hf
  have htail_sum : Summable fun k : ℕ ↦
      (((M + 1 + k : ℕ) : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 := by
    simpa [Nat.add_comm] using (summable_nat_add_iff (M + 1)).mpr hw_sum
  have hpt (k : ℕ) : ((M : ℝ) + 1) ^ (2 * r) * ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 ≤
      (((M + 1 + k : ℕ) : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 := by
    have hm_le : (M : ℝ) + 1 ≤ ((M + 1 + k : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.rpow_le_rpow hMpos.le hm_le (by linarith : 0 ≤ 2 * r)]) (sq_nonneg _)
  have htsum_tail : ∑' k : ℕ, (((M + 1 + k : ℕ) : ℝ) ^ (2 * r) + 1) *
      ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 ≤ sphereSobolevNormSq σ r f := by
    have hsplit := hw_sum.sum_add_tsum_nat_add (M + 1)
    have hnn : 0 ≤ ∑ m ∈ Finset.range (M + 1),
        ((m : ℝ) ^ (2 * r) + 1) * ‖sphereHarmonicProj σ m f‖ ^ 2 :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) zero_le_one) (sq_nonneg _)
    have hcomm : ∑' k : ℕ, (((M + 1 + k : ℕ) : ℝ) ^ (2 * r) + 1) *
          ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 =
        ∑' k : ℕ, (((k + (M + 1) : ℕ) : ℝ) ^ (2 * r) + 1) *
          ‖sphereHarmonicProj σ (k + (M + 1)) f‖ ^ 2 := tsum_congr fun k ↦ by simp [Nat.add_comm]
    rw [hcomm, sphereSobolevNormSq_def]; linarith
  have hmul_sq :
      ((M : ℝ) + 1) ^ (2 * r) * ‖f - spherePolyProj σ M f‖ ^ 2 ≤ sphereSobolevNormSq σ r f := by
    calc ((M : ℝ) + 1) ^ (2 * r) * ‖f - spherePolyProj σ M f‖ ^ 2
        = ((M : ℝ) + 1) ^ (2 * r) * ∑' k : ℕ, ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 := by
          rw [norm_sub_spherePolyProj_sq_eq_tsum M f]
      _ = ∑' k : ℕ, ((M : ℝ) + 1) ^ (2 * r) * ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 :=
          tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, (((M + 1 + k : ℕ) : ℝ) ^ (2 * r) + 1) *
            ‖sphereHarmonicProj σ (M + 1 + k) f‖ ^ 2 :=
          ((hasSum_norm_sq_sub_spherePolyProj M f).summable.mul_left _).tsum_le_tsum hpt htail_sum
      _ ≤ sphereSobolevNormSq σ r f := htsum_tail
  have hinv_sq : (((M : ℝ) + 1) ^ (-r)) ^ 2 = (((M : ℝ) + 1) ^ (2 * r))⁻¹ := by
    rw [sq, ← Real.rpow_add hMpos, show -r + -r = -(2 * r) by ring, Real.rpow_neg hMpos.le]
  have hpow_pos : 0 < ((M : ℝ) + 1) ^ (2 * r) := Real.rpow_pos_of_pos hMpos _
  have hsq_le :
      ‖f - spherePolyProj σ M f‖ ^ 2 ≤ (((M : ℝ) + 1) ^ (-r) * sphereSobolevNorm σ r f) ^ 2 := by
    rw [mul_pow, hinv_sq, sphereSobolevNorm_def, Real.sq_sqrt (sphereSobolevNormSq_nonneg r f)]
    calc ‖f - spherePolyProj σ M f‖ ^ 2
        = (((M : ℝ) + 1) ^ (2 * r))⁻¹ *
            (((M : ℝ) + 1) ^ (2 * r) * ‖f - spherePolyProj σ M f‖ ^ 2) := by
          field_simp [hpow_pos.ne']
      _ ≤ (((M : ℝ) + 1) ^ (2 * r))⁻¹ * sphereSobolevNormSq σ r f :=
          mul_le_mul_of_nonneg_left hmul_sq (inv_nonneg.mpr hpow_pos.le)
  exact (Real.le_sqrt_of_sq_le hsq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hMpos.le _) (sphereSobolevNorm_nonneg r f)))

/-- Polynomial tail bound for positive cutoff degrees `1 ≤ M`:
`‖f - spherePolyProj σ M f‖ ≤ (M : ℝ) ^ (-r) * sphereSobolevNorm σ r f`. -/
theorem norm_sub_spherePolyProj_le_of_pos {r : ℝ} (hr : 0 ≤ r)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f)
    {M : ℕ} (hM : 1 ≤ M) :
    ‖f - spherePolyProj σ M f‖ ≤ (M : ℝ) ^ (-r) * sphereSobolevNorm σ r f := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hrpow : ((M : ℝ) + 1) ^ (-r) ≤ (M : ℝ) ^ (-r) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hMpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hMpos r) (Real.rpow_le_rpow hMpos.le (by linarith) hr)
  exact (norm_sub_spherePolyProj_le hr hf M).trans
    (mul_le_mul_of_nonneg_right hrpow (sphereSobolevNorm_nonneg r f))

/-- Dyadic polynomial tail bound at degree `2 ^ k - 1`:
`‖f - spherePolyProj σ (2 ^ k - 1) f‖ ≤ ((2 : ℝ) ^ k) ^ (-r) * sphereSobolevNorm σ r f`. -/
theorem norm_sub_spherePolyProj_two_pow_sub_one_le {r : ℝ} (hr : 0 ≤ r)
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} (hf : HasSphereSobolev σ r f)
    (k : ℕ) :
    ‖f - spherePolyProj σ (2 ^ k - 1) f‖ ≤ ((2 : ℝ) ^ k) ^ (-r) * sphereSobolevNorm σ r f := by
  have hpow : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  simpa [hpow] using norm_sub_spherePolyProj_le hr hf (2 ^ k - 1)

end TailBounds

/-! ### Section 6: Harmonic/polynomial inclusions and concrete witnesses on $S^1$ -/

section InclusionsAndWitnesses

variable {σ : Type*} [Fintype σ]

/-- Every pure-degree spherical harmonic belongs to `sphereSobolevLpSubmodule σ r` for all
`r : ℝ`. -/
theorem mem_sphereSobolevLpSubmodule_of_mem_harmonic {r : ℝ} {m : ℕ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : f ∈ sphericalHarmonicLpSubmodule σ m) : f ∈ sphereSobolevLpSubmodule σ r := by
  rw [mem_sphereSobolevLpSubmodule_iff, hasSphereSobolev_def]
  refine summable_of_ne_finset_zero (s := {m}) fun k hk ↦ ?_
  have hkm : k ≠ m := Finset.mem_singleton.not.mp hk
  rw [sphereHarmonicProj_of_mem_of_ne hkm hf, norm_zero, sq, mul_zero, mul_zero]

/-- Exact squared Sobolev norm of a pure-degree spherical harmonic. -/
theorem sphereSobolevNormSq_of_mem_harmonic {r : ℝ} {m : ℕ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : f ∈ sphericalHarmonicLpSubmodule σ m) :
    sphereSobolevNormSq σ r f = ((m : ℝ) ^ (2 * r) + 1) * ‖f‖ ^ 2 := by
  rw [sphereSobolevNormSq_def, tsum_eq_single m]
  · rw [sphereHarmonicProj_of_mem hf]
  · intro k hkm; rw [sphereHarmonicProj_of_mem_of_ne hkm hf, norm_zero, sq, mul_zero, mul_zero]

/-- Every continuous spherical harmonic embedded via `sphericalHarmonicEquivLp` lies in
`sphereSobolevLpSubmodule σ r`. -/
theorem coe_sphericalHarmonicEquivLp_mem_sphereSobolevLpSubmodule (r : ℝ) {m : ℕ}
    (Y : sphericalHarmonicSubmodule σ m) :
    (sphericalHarmonicEquivLp m Y :
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) ∈ sphereSobolevLpSubmodule σ r :=
  mem_sphereSobolevLpSubmodule_of_mem_harmonic (sphericalHarmonicEquivLp m Y).property

/-- Every finite-degree spherical polynomial subspace lies inside `sphereSobolevLpSubmodule σ r`. -/
theorem biSup_sphericalHarmonicLpSubmodule_le_sphereSobolevLpSubmodule (r : ℝ) (M : ℕ) :
    (⨆ (m : ℕ) (_ : m ≤ M), sphericalHarmonicLpSubmodule σ m) ≤ sphereSobolevLpSubmodule σ r :=
  iSup_le fun _ ↦ iSup_le fun _ _ hf ↦ mem_sphereSobolevLpSubmodule_of_mem_harmonic hf

/-- Every polynomial restriction `sphereEval p` embeds into `sphereSobolevLpSubmodule σ r`. -/
theorem toLp_sphereEval_mem_sphereSobolevLpSubmodule [Nonempty σ] (r : ℝ) (p : MvPolynomial σ ℝ) :
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ (sphereEval p) ∈
      sphereSobolevLpSubmodule σ r := by
  have hp : sphereEval p ∈ ⨆ (d : ℕ) (_ : d ≤ p.totalDegree), sphericalHarmonicSubmodule σ d :=
    sphereEval_mem_biSup_sphericalHarmonicSubmodule le_rfl
  have hmap : ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ (sphereEval p) ∈
      (⨆ (d : ℕ) (_ : d ≤ p.totalDegree), sphericalHarmonicSubmodule σ d).map
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ).toLinearMap :=
    Submodule.mem_map_of_mem hp
  simp only [Submodule.map_iSup, ← sphericalHarmonicLpSubmodule_def] at hmap
  exact biSup_sphericalHarmonicLpSubmodule_le_sphereSobolevLpSubmodule r p.totalDegree hmap

/-- Positive non-vacuity witness on $S^1$: `sphereEval 1` lies in
`sphereSobolevLpSubmodule (Fin 2) r` for every `r : ℝ`. -/
theorem toLp_sphereEval_one_mem_sphereSobolevLpSubmodule (r : ℝ) :
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ
      (sphereEval (1 : MvPolynomial (Fin 2) ℝ)) ∈ sphereSobolevLpSubmodule (Fin 2) r :=
  mem_sphereSobolevLpSubmodule_of_mem_harmonic
    (mem_sphericalHarmonicLpSubmodule_iff.mpr
      ⟨sphereEval 1, sphereEval_one_mem_sphericalHarmonicSubmodule_zero, rfl⟩)

/-- Unit `L²(uniformSphereMeasure)` norm of `sphereEval 1` on any nonempty unit sphere. -/
theorem norm_toLp_sphereEval_one [Nonempty σ] :
    ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ
      (sphereEval (1 : MvPolynomial σ ℝ))‖ = 1 := by
  have : Nontrivial (EuclideanSpace ℝ σ) := inferInstance
  let μ := uniformSphereMeasure (EuclideanSpace ℝ σ)
  let e : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) := sphereEval (1 : MvPolynomial σ ℝ)
  have hsq : ‖ContinuousMap.toLp 2 μ ℝ e‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun u : sphere (0 : EuclideanSpace ℝ σ) 1 ↦
        ⟪(ContinuousMap.toLp 2 μ ℝ e) u, (ContinuousMap.toLp 2 μ ℝ e) u⟫) =ᵐ[μ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [e.coeFn_toAEEqFun μ] with u hu
      change ⟪(e.toAEEqFun μ) u, (e.toAEEqFun μ) u⟫ = 1
      rw [hu]; simp [e]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact (sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (ContinuousMap.toLp 2 μ ℝ e)])

/-- Exact positive-order Sobolev norm `1` for `sphereEval 1` on $S^1$. -/
theorem sphereSobolevNorm_toLp_sphereEval_one_of_pos {r : ℝ} (hr : 0 < r) :
    sphereSobolevNorm (Fin 2) r
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ
        (sphereEval (1 : MvPolynomial (Fin 2) ℝ))) = 1 := by
  have hmem : ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ℝ
      (sphereEval (1 : MvPolynomial (Fin 2) ℝ)) ∈ sphericalHarmonicLpSubmodule (Fin 2) 0 :=
    mem_sphericalHarmonicLpSubmodule_iff.mpr
      ⟨sphereEval 1, sphereEval_one_mem_sphericalHarmonicSubmodule_zero, rfl⟩
  rw [sphereSobolevNorm_def, sphereSobolevNormSq_of_mem_harmonic hmem,
    norm_toLp_sphereEval_one, Nat.cast_zero, Real.zero_rpow (by linarith)]
  norm_num

private lemma finrank_sphericalHarmonicLpSubmodule_fin_two_pos (m : ℕ) :
    0 < Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin 2) m) := by
  rw [finrank_sphericalHarmonicLpSubmodule]
  have hmult (k : ℕ) : (2 : ℕ).multichoose k = k + 1 := by
    rw [Nat.multichoose_eq, show 2 + k - 1 = k + 1 by omega, Nat.choose_succ_self_right]
  rcases m with _ | _ | e
  · simp [finrank_harmonicSubmodule_of_le_one]
  · simp [finrank_harmonicSubmodule_of_le_one]
  · rw [finrank_harmonicSubmodule_add_two, Fintype.card_fin, hmult (e + 2), hmult e]; omega

/-- Negative non-vacuity witness on $S^1$: explicit `L²` function with harmonic coefficients
`(m + 1)⁻¹` that fails `HasSphereSobolev (Fin 2) 1`. -/
theorem exists_not_hasSphereSobolev_fin_two :
    ∃ f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))),
      ¬ HasSphereSobolev (Fin 2) 1 f := by
  let b := sphericalHarmonicHilbertBasis (σ := Fin 2)
  let d (m : ℕ) : ℕ := Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin 2) m)
  let idx₀ (m : ℕ) : Fin (d m) := ⟨0, finrank_sphericalHarmonicLpSubmodule_fin_two_pos m⟩
  let c : (p : Σ m : ℕ, Fin (d m)) → ℝ :=
    fun p ↦ if p.2 = idx₀ p.1 then ((p.1 : ℝ) + 1)⁻¹ else 0
  have hc_mem : Memℓp c 2 := by
    refine memℓp_gen ?_
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    refine (summable_sigma_of_nonneg (fun p ↦ Real.rpow_nonneg (norm_nonneg _) 2)).mpr
      ⟨fun m ↦ (hasSum_fintype _).summable, ?_⟩
    have hrow (m : ℕ) :
        ∑' j : Fin (d m), ‖c ⟨m, j⟩‖ ^ (2 : ℝ) = (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [tsum_fintype]
      simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      have hterm (j : Fin (d m)) :
          (c ⟨m, j⟩) ^ 2 = if j = idx₀ m then (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 := by
        dsimp [c]; split_ifs with h
        · rw [inv_pow]; push_cast; rfl
        · simp
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']; simp
    simp_rw [hrow]
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  let f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := b.repr.symm ⟨c, hc_mem⟩
  refine ⟨f, fun hf ↦ ?_⟩
  have hrf : b.repr f = ⟨c, hc_mem⟩ := b.repr.apply_symm_apply ⟨c, hc_mem⟩
  have hrepr (m : ℕ) (j : Fin (d m)) : b.repr f ⟨m, j⟩ = c ⟨m, j⟩ :=
    congrArg (fun g : lp (fun _ : (k : ℕ) × Fin (d k) ↦ ℝ) 2 ↦ g ⟨m, j⟩) hrf
  have hproj (m : ℕ) : ‖sphereHarmonicProj (Fin 2) m f‖ ^ 2 = (((m : ℝ) + 1) ^ 2)⁻¹ := by
    rw [norm_sphereHarmonicProj_sq_eq_sum_repr m f]
    have hterm (j : Fin (d m)) :
        (b.repr f ⟨m, j⟩) ^ 2 = if j = idx₀ m then (((m : ℝ) + 1) ^ 2)⁻¹ else 0 := by
      rw [hrepr m j]; dsimp [c]; split_ifs with h
      · rw [inv_pow]
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']; simp
  have htend := hf.tendsto_atTop_zero
  have hge : ∀ m : ℕ, 1 ≤ m →
      (1 / 4 : ℝ) ≤ (m : ℝ) ^ (2 * (1 : ℝ)) * ‖sphereHarmonicProj (Fin 2) m f‖ ^ 2 := by
    intro m hm
    rw [hproj m, show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hden : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hden]; nlinarith
  have hlim : (1 / 4 : ℝ) ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hge⟩)
  norm_num at hlim

end InclusionsAndWitnesses

end MvPolynomial
