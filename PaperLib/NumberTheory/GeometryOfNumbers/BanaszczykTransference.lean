module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import TauCeti.Algebra.Module.ZLattice.Scaling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation

/-!
# Banaszczyk's Euclidean Transference Theorem and Lattice Gaussian Sums

This module proves Banaszczyk's linear-in-dimension transference theorem for full discrete lattices
in Euclidean space with respect to the Euclidean unit ball `ConvexBody.euclideanUnitBall`, via
lattice Gaussian sums, Poisson summation, and Banaszczyk's Gaussian tail inequality.

## Main declarations

- **Self-polarity of the Euclidean unit ball and lower transference**:
  `ConvexBody.polarBody_euclideanUnitBall`,
  `ZLattice.one_le_successiveMin_mul_successiveMin_dual_rev_euclideanUnitBall`.
- **Scalar dilation of lattices and Euclidean successive minima**:
  `ZLattice.discreteTopology_pointwise_smul`, `ZLattice.isZLattice_pointwise_smul`,
  `ZLattice.successiveMin_smul_lattice`.
- **Lattice Gaussian sums and Poisson summation**:
  `ZLattice.banaszczykGaussianSum`, `ZLattice.banaszczykGaussianSum_def`,
  `ZLattice.summable_banaszczykGaussianSum`, `ZLattice.summable_exp_neg_mul_norm_sq`,
  `ZLattice.banaszczykGaussianSum_nonneg`, `ZLattice.banaszczykGaussianSum_pos`,
  `ZLattice.banaszczykGaussianSum_eq_dual_cos`, `ZLattice.banaszczykGaussianSum_le_at_zero`,
  `ZLattice.tsum_exp_neg_pi_mul_le_at_zero`, `ZLattice.tsum_exp_neg_pi_mul_zero_le_of_lt_one`.
- **Banaszczyk's Gaussian tail bound**:
  `ZLattice.tsum_banaszczykGaussian_tail_le`.
- **Coset separation and dual cosine bound**:
  `ZLattice.exists_mem_orthogonal_forall_norm_add_ge`,
  `ZLattice.one_sub_two_mul_le_banaszczykGaussianSum`.
- **Banaszczyk's Euclidean transference theorem and integer-lattice sharpness**:
  `ZLattice.successiveMin_mul_successiveMin_dual_rev_euclideanUnitBall_le`,
  `ZLattice.banaszczyk_transference_euclideanUnitBall`,
  `ZLattice.successiveMin_stdEuclideanLattice_euclideanUnitBall`,
  `ZLattice.successiveMin_dual_stdEuclideanLattice_euclideanUnitBall`,
  `ZLattice.successiveMin_mul_successiveMin_dual_rev_stdEuclideanLattice_euclideanUnitBall`.

## Formalization notes

None.

## References

* Luca Notarnicola, Gabor Wiese, *The Hidden Lattice Problem*, arXiv:2111.05436 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex MeasureTheory Module Set Submodule
open scoped FourierTransform Pointwise Real RealInnerProductSpace SchwartzMap Topology

/-! ## Self-Polarity of the Euclidean Unit Ball and Lower Transference -/

namespace ConvexBody

/-- The closed Euclidean unit ball `ConvexBody.euclideanUnitBall m` in `EuclideanSpace ℝ (Fin m)`
is self-polar: `(euclideanUnitBall m)° = euclideanUnitBall m`. -/
@[simp, grind =]
theorem polarBody_euclideanUnitBall (m : ℕ) :
    (euclideanUnitBall m).polarBody (zero_mem_interior_euclideanUnitBall m) =
      euclideanUnitBall m := by
  apply ConvexBody.ext
  rw [coe_polarBody, coe_euclideanUnitBall, InnerProductSpace.oneSidedPolar_closedBall one_pos,
    inv_one]

end ConvexBody

namespace ZLattice

/-- **Mahler–Banaszczyk Lower Euclidean Transference**: for every full discrete `ℤ`-lattice `L` in
`EuclideanSpace ℝ (Fin m)` and index `j`, the product of complementary Euclidean successive minima
satisfies `1 ≤ λ_j(L, B_m) * λ_{m - 1 - j}(L^∨, B_m)`. -/
theorem one_le_successiveMin_mul_successiveMin_dual_rev_euclideanUnitBall {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    1 ≤ successiveMin L (ConvexBody.euclideanUnitBall m) j *
      successiveMin (dual L) (ConvexBody.euclideanUnitBall m) j.rev := by
  have h := one_le_successiveMin_mul_successiveMin_dual_rev L
    (ConvexBody.zero_mem_interior_euclideanUnitBall m)
    (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx) j
  rwa [ConvexBody.polarBody_euclideanUnitBall] at h

/-! ## Scalar Dilation of Lattices, Duals, and Successive Minima -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pointwise_smul_eq_comap_inv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ F) {s : ℝ} (hs : s ≠ 0) :
    s • L = ZLattice.comap ℝ L ((ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs)) :
      F ≃L[ℝ] F).toLinearMap) := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, mem_comap]
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0]
  exact ⟨fun ⟨y, hy, hsy⟩ ↦ hsy ▸ (inv_smul_smul₀ hs y).symm ▸ hy,
    fun hx ↦ ⟨s⁻¹ • x, hx, smul_inv_smul₀ hs x⟩⟩

private noncomputable def pointwiseSmulEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : Submodule ℤ F) {s : ℝ} (hs : s ≠ 0) : L ≃ (s • L : Submodule ℤ F) where
  toFun x := ⟨s • (x : F), Submodule.smul_mem_pointwise_smul (x : F) s L x.property⟩
  invFun y := ⟨s⁻¹ • (y : F), by
    obtain ⟨x, hx, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists (y : F) s L).mp y.property
    rwa [← hxy, inv_smul_smul₀ hs]⟩
  left_inv x := Subtype.ext (inv_smul_smul₀ hs (x : F))
  right_inv y := Subtype.ext (smul_inv_smul₀ hs (y : F))

/-- Scaling a discrete `ℤ`-submodule by a nonzero real scalar preserves `DiscreteTopology`. -/
theorem discreteTopology_pointwise_smul (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (hs : s ≠ 0) : DiscreteTopology (s • L : Submodule ℤ E) := by
  rw [pointwise_smul_eq_comap_inv L hs]
  infer_instance

/-- Scaling a full discrete `ℤ`-lattice by a nonzero real scalar yields a full `ℤ`-lattice. -/
theorem isZLattice_pointwise_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : s ≠ 0) :
    let _ : DiscreteTopology (s • L : Submodule ℤ E) := discreteTopology_pointwise_smul L hs
    IsZLattice ℝ (s • L : Submodule ℤ E) := by
  let _ : DiscreteTopology (s • L : Submodule ℤ E) := discreteTopology_pointwise_smul L hs
  refine ⟨?_⟩
  have h := (inferInstance : IsZLattice ℝ (ZLattice.comap ℝ L
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs)) :
      E ≃L[ℝ] E).toLinearMap))).span_top
  rwa [← pointwise_smul_eq_comap_inv L hs] at h

/-- Positive scalar dilation of a lattice scales all successive minima by the same factor:
for `0 < s`, `successiveMin (s • L) K j = s * successiveMin L K j`. -/
theorem successiveMin_smul_lattice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ F) (K : ConvexBody F) {s : ℝ} (hs : 0 < s) (j : Fin (finrank ℝ F)) :
    successiveMin (s • L) K j = s * successiveMin L K j := by
  let e : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs.ne'))
  have hesymm (v : F) : e.symm v = s • v :=
    e.injective (by rw [e.apply_symm_apply]; change v = s⁻¹ • (s • v); rw [inv_smul_smul₀ hs.ne'])
  have hmap : (s⁻¹ • K).map (e.symm : F →L[ℝ] F) = K := ConvexBody.ext <| by
    ext y; rw [ConvexBody.coe_map, ConvexBody.coe_smul, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change e.symm (s⁻¹ • x) ∈ K; rwa [hesymm, smul_inv_smul₀ hs.ne']
    · intro hy
      refine ⟨s⁻¹ • y, Set.smul_mem_smul_set hy, ?_⟩
      change e.symm (s⁻¹ • y) = y; rw [hesymm, smul_inv_smul₀ hs.ne']
  have htr := successiveMin_comap L (s⁻¹ • K) e (i := j) (j := j) rfl
  rw [hmap] at htr
  rw [pointwise_smul_eq_comap_inv L hs.ne', htr, successiveMin_smul L K (inv_nonneg.mpr hs.le) j,
    div_inv_eq_mul, mul_comm]

end Scaling

/-! ## Lattice Gaussian Sums and Poisson Summation -/

section GaussianSumDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Banaszczyk's lattice Gaussian sum `∑' x : L, Real.exp (-π * ‖(x : E) + u‖ ^ 2)` centered at a
coset shift `u : E`. -/
noncomputable def banaszczykGaussianSum (L : Submodule ℤ E) (u : E) : ℝ :=
  ∑' x : L, Real.exp (-Real.pi * ‖(x : E) + u‖ ^ 2)

/-- Definitional unfolding of `ZLattice.banaszczykGaussianSum`. -/
theorem banaszczykGaussianSum_def (L : Submodule ℤ E) (u : E) :
    banaszczykGaussianSum L u = ∑' x : L, Real.exp (-Real.pi * ‖(x : E) + u‖ ^ 2) := (rfl)

/-- Nonnegativity of `ZLattice.banaszczykGaussianSum`. -/
theorem banaszczykGaussianSum_nonneg (L : Submodule ℤ E) (u : E) :
    0 ≤ banaszczykGaussianSum L u :=
  tsum_nonneg fun _ ↦ Real.exp_nonneg _

private lemma cexp_neg_mul_norm_sq_eq (s : ℝ) (w : E) :
    cexp (-(s : ℂ) * (‖w‖ : ℂ) ^ 2) = ((Real.exp (-s * ‖w‖ ^ 2) : ℝ) : ℂ) := by
  have hexp : (-(s : ℂ) * (‖w‖ : ℂ) ^ 2) = ((-s * ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.ofReal_exp]

end GaussianSumDefs

section GaussianSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma fourier_gaussian_pi_innerProductSpace [MeasurableSpace E] [BorelSpace E] (w : E) :
    𝓕 ((SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos) : 𝓢(E, ℂ)) : E → ℂ) w =
      cexp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) := by
  have hb : (0 : ℝ) < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  rw [SchwartzMap.coe_gaussian hb, fourier_gaussian_innerProductSpace hb w]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  congr 1; field_simp [hpi]

/-- Summability of the scaled lattice Gaussian series `x ↦ Real.exp (-s * ‖(x : E) + u‖ ^ 2)` for
every `0 < s`. -/
theorem summable_exp_neg_mul_norm_sq (L : Submodule ℤ E) [DiscreteTopology L]
    {s : ℝ} (hs : 0 < s) (u : E) :
    Summable fun x : L ↦ Real.exp (-s * ‖(x : E) + u‖ ^ 2) := by
  have hb : (0 : ℝ) < (s : ℂ).re := by simpa using hs
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (s : ℂ)) hb
  refine (summable_norm_poisson_left L g u).congr fun x ↦ ?_
  rw [SchwartzMap.gaussian_apply, add_comm u (x : E), cexp_neg_mul_norm_sq_eq s,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- Summability of the lattice Gaussian series `x ↦ Real.exp (-π * ‖(x : E) + u‖ ^ 2)` over any
discrete `ℤ`-submodule `L` of a finite-dimensional real inner product space. -/
theorem summable_banaszczykGaussianSum (L : Submodule ℤ E) [DiscreteTopology L] (u : E) :
    Summable fun x : L ↦ Real.exp (-Real.pi * ‖(x : E) + u‖ ^ 2) :=
  summable_exp_neg_mul_norm_sq L Real.pi_pos u

/-- Strict positivity of `ZLattice.banaszczykGaussianSum` on a discrete `ℤ`-submodule. -/
theorem banaszczykGaussianSum_pos (L : Submodule ℤ E) [DiscreteTopology L] (u : E) :
    0 < banaszczykGaussianSum L u :=
  lt_of_lt_of_le (Real.exp_pos (-Real.pi * ‖((0 : L) : E) + u‖ ^ 2))
    ((summable_banaszczykGaussianSum L u).le_tsum (0 : L) fun _ _ ↦ Real.exp_nonneg _)

/-- **Real-valued Poisson Summation for the Lattice Gaussian**: for a full discrete `ℤ`-lattice `L`
in a finite-dimensional real inner product space `E` and `u : E`,
`∑_{x ∈ L} exp(-π ‖x + u‖²) = covol(L)⁻¹ * ∑_{y ∈ L^∨} exp(-π ‖y‖²) cos(2π ⟪u, y⟫)`. -/
theorem banaszczykGaussianSum_eq_dual_cos [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (u : E) :
    banaszczykGaussianSum L u = (covolume L volume)⁻¹ *
      ∑' y : dual L,
        Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪u, (y : E)⟫) := by
  have hb : (0 : ℝ) < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  let g : 𝓢(E, ℂ) := SchwartzMap.gaussian (V := E) (b := (Real.pi : ℂ)) hb
  have hps := congrArg Complex.re (SchwartzMap.tsum_eq_tsum_dual_fourier g L u)
  rw [Complex.re_tsum (summable_poisson_left L g u)] at hps
  have hlhs : (∑' x : L, (g (u + (x : E))).re) = banaszczykGaussianSum L u := by
    rw [banaszczykGaussianSum_def]; congr 1 with x
    rw [SchwartzMap.gaussian_apply, add_comm u (x : E), cexp_neg_mul_norm_sq_eq Real.pi,
      Complex.ofReal_re]
  have hcov : ((covolume L volume : ℂ)⁻¹ *
      ∑' y : dual L, 𝓕 (g : E → ℂ) (y : E) * cexp (2 * ↑Real.pi * I * ↑⟪u, (y : E)⟫)).re =
      (covolume L volume)⁻¹ *
        (∑' y : dual L, 𝓕 (g : E → ℂ) (y : E) * cexp (2 * ↑Real.pi * I * ↑⟪u, (y : E)⟫)).re := by
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hlhs, hcov, Complex.re_tsum (summable_poisson_right L g u)] at hps
  rw [hps]; congr 2 with y
  rw [fourier_gaussian_pi_innerProductSpace (y : E), cexp_neg_mul_norm_sq_eq Real.pi,
    Complex.re_ofReal_mul]
  congr 1; rw [Complex.exp_re]
  have hre : (2 * ↑Real.pi * I * (⟪u, (y : E)⟫ : ℂ)).re = 0 := by simp
  have him : (2 * ↑Real.pi * I * (⟪u, (y : E)⟫ : ℂ)).im = 2 * Real.pi * ⟪u, (y : E)⟫ := by
    simp [mul_comm, mul_left_comm]
  rw [hre, him, Real.exp_zero, one_mul]

/-- **Coset Maximality of the Lattice Gaussian at the Origin**: for every full discrete `ℤ`-lattice
`L` and every shift `u`, `banaszczykGaussianSum L u ≤ banaszczykGaussianSum L 0`. -/
theorem banaszczykGaussianSum_le_at_zero (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (u : E) : banaszczykGaussianSum L u ≤ banaszczykGaussianSum L 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  rw [banaszczykGaussianSum_eq_dual_cos L u, banaszczykGaussianSum_eq_dual_cos L 0]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (covolume_pos L volume).le)
  have hsum1 : Summable fun y : dual L ↦
      Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪u, (y : E)⟫) := by
    refine Summable.of_norm_bounded (summable_banaszczykGaussianSum (dual L) 0) fun y ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, add_zero]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hsum0 : Summable fun y : dual L ↦
      Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(0 : E), (y : E)⟫) :=
    (summable_banaszczykGaussianSum (dual L) 0).congr fun _ ↦ by simp
  exact hsum1.tsum_le_tsum (fun _ ↦ by
    simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)) hsum0

omit [FiniteDimensional ℝ E] in
private lemma tsum_exp_neg_pi_mul_eq_smul (L : Submodule ℤ E) {t : ℝ} (ht : 0 < t) (u : E) :
    (∑' x : L, Real.exp (-Real.pi * t * ‖(x : E) + u‖ ^ 2)) =
      banaszczykGaussianSum (Real.sqrt t • L) (Real.sqrt t • u) := by
  set s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  rw [banaszczykGaussianSum_def, ← (pointwiseSmulEquiv L hs.ne').tsum_eq]
  congr 1 with x
  have hnorm : ‖(pointwiseSmulEquiv L hs.ne' x : E) + s • u‖ ^ 2 = t * ‖(x : E) + u‖ ^ 2 := by
    change ‖s • (x : E) + s • u‖ ^ 2 = t * ‖(x : E) + u‖ ^ 2
    rw [← smul_add, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.sq_sqrt ht.le]
  rw [hnorm]; ring_nf

/-- Scaled coset maximality: for any full discrete `ℤ`-lattice `L`, scalar `0 < t`, and shift `u`,
`∑_{x ∈ L} exp(-π t ‖x + u‖²) ≤ ∑_{x ∈ L} exp(-π t ‖x‖²)`. -/
theorem tsum_exp_neg_pi_mul_le_at_zero (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {t : ℝ} (ht : 0 < t) (u : E) :
    (∑' x : L, Real.exp (-Real.pi * t * ‖(x : E) + u‖ ^ 2)) ≤
      ∑' x : L, Real.exp (-Real.pi * t * ‖(x : E)‖ ^ 2) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let _ : DiscreteTopology (Real.sqrt t • L : Submodule ℤ E) :=
    discreteTopology_pointwise_smul L hs.ne'
  have _ : IsZLattice ℝ (Real.sqrt t • L : Submodule ℤ E) := isZLattice_pointwise_smul L hs.ne'
  have hrhs := tsum_exp_neg_pi_mul_eq_smul L ht 0
  simp only [add_zero, smul_zero] at hrhs
  rw [tsum_exp_neg_pi_mul_eq_smul L ht u, hrhs]
  exact banaszczykGaussianSum_le_at_zero (Real.sqrt t • L) (Real.sqrt t • u)

/-- Scaled zero-shift Gaussian sum bound via Poisson summation: for `0 < t < 1`,
`∑_{x ∈ L} exp(-π t ‖x‖²) ≤ (t ^ (-1 / 2)) ^ (finrank ℝ E) * ∑_{x ∈ L} exp(-π ‖x‖²)`. -/
theorem tsum_exp_neg_pi_mul_zero_le_of_lt_one (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {t : ℝ} (ht_pos : 0 < t) (ht_lt_one : t < 1) :
    (∑' x : L, Real.exp (-Real.pi * t * ‖(x : E)‖ ^ 2)) ≤
      (t ^ (-(1 : ℝ) / 2)) ^ finrank ℝ E * banaszczykGaussianSum L 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set m := finrank ℝ E
  set s := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht_pos
  let _ : DiscreteTopology (s • L : Submodule ℤ E) := discreteTopology_pointwise_smul L hs.ne'
  have _ : IsZLattice ℝ (s • L : Submodule ℤ E) := isZLattice_pointwise_smul L hs.ne'
  have h1 := tsum_exp_neg_pi_mul_eq_smul L ht_pos 0
  simp only [add_zero, smul_zero] at h1
  rw [h1, banaszczykGaussianSum_eq_dual_cos (s • L) 0, banaszczykGaussianSum_eq_dual_cos L 0]
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs.ne'))
  have hcov : covolume (s • L) volume = s ^ m * covolume L volume := by
    have h := covolume_comap_continuousLinearEquiv L A (μ := volume)
    rw [← pointwise_smul_eq_comap_inv L hs.ne'] at h
    have hdet : |A.toLinearMap.det| = (s ^ m)⁻¹ := by
      have hlin : A.toLinearMap = s⁻¹ • LinearMap.id := by ext v; simp [A, Units.smul_def]
      rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow,
        abs_of_pos (inv_pos.mpr hs), inv_pow]
    rw [hdet, inv_inv] at h
    rw [h, mul_comm]
  rw [hcov, mul_inv]
  let eD : dual L ≃ dual (s • L) :=
    (pointwiseSmulEquiv (dual L) (inv_ne_zero hs.ne')).trans
      (Equiv.subtypeEquivRight fun x ↦ by rw [dual_smul L hs.ne'])
  have hs_lt_one : s < 1 := by dsimp only [s]; simpa using Real.sqrt_lt_sqrt ht_pos.le ht_lt_one
  have hs1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs_lt_one.le
  have hsum0_dual : Summable fun y : dual L ↦
      Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(0 : E), (y : E)⟫) :=
    (summable_banaszczykGaussianSum (dual L) 0).congr fun _ ↦ by simp
  have hdual_le :
      (∑' z : dual (s • L),
          Real.exp (-Real.pi * ‖(z : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(0 : E), (z : E)⟫)) ≤
        ∑' y : dual L,
          Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(0 : E), (y : E)⟫) := by
    rw [← eD.tsum_eq]
    have hle_term (y : dual L) :
        Real.exp (-Real.pi * ‖(eD y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(0 : E), (eD y : E)⟫) ≤
          Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪(0 : E), (y : E)⟫) := by
      simp only [inner_zero_left, mul_zero, Real.cos_zero, mul_one]
      apply Real.exp_le_exp.mpr
      have hnorm : ‖(y : E)‖ ^ 2 ≤ ‖(eD y : E)‖ ^ 2 := by
        change ‖(y : E)‖ ^ 2 ≤ ‖s⁻¹ • (y : E)‖ ^ 2
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow]
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hs1)
      linarith [mul_le_mul_of_nonneg_left hnorm Real.pi_pos.le]
    have hsumL' := Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (Real.exp_nonneg _) (by simp)) hle_term hsum0_dual
    exact hsumL'.tsum_le_tsum hle_term hsum0_dual
  have hspow : (s ^ m)⁻¹ = (t ^ (-(1 : ℝ) / 2)) ^ m := by
    rw [← inv_pow]; congr 1
    rw [show s = t ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow t, ← Real.rpow_neg ht_pos.le, neg_div]
  rw [hspow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdual_le (inv_nonneg.mpr (covolume_pos L volume).le))
    (by positivity)

/-- **Banaszczyk's Gaussian Tail Bound**: for a full discrete `ℤ`-lattice `L` in an `m`-dimensional
real inner product space `E`, a parameter `c > 1 / √(2 * π)`, and any shift `u : E`, the sum of
`exp(-π ‖x + u‖²)` over lattice points with `‖x + u‖ ≥ c √m` is at most
`(c √(2 π e) exp(-π c²)) ^ m * ∑_{x ∈ L} exp(-π ‖x‖²)`. -/
theorem tsum_banaszczykGaussian_tail_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : 1 / Real.sqrt (2 * Real.pi) < c) (u : E) :
    (∑' x : {x : L // c * Real.sqrt (finrank ℝ E) ≤ ‖(x : E) + u‖},
        Real.exp (-Real.pi * ‖((x : L) : E) + u‖ ^ 2)) ≤
      (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^ finrank ℝ E *
        banaszczykGaussianSum L 0 := by
  set m := finrank ℝ E
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · have hsum := summable_banaszczykGaussianSum L u
    calc (∑' x : {x : L // c * Real.sqrt m ≤ ‖(x : E) + u‖},
            Real.exp (-Real.pi * ‖((x : L) : E) + u‖ ^ 2))
        ≤ banaszczykGaussianSum L u :=
          Summable.tsum_subtype_le _ {x : L | c * Real.sqrt m ≤ ‖(x : E) + u‖}
            (fun _ ↦ Real.exp_nonneg _) hsum
      _ ≤ banaszczykGaussianSum L 0 := banaszczykGaussianSum_le_at_zero L u
      _ = (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^ m *
            banaszczykGaussianSum L 0 := by rw [hm0, pow_zero, one_mul]
  · have hc_pos : 0 < c := lt_trans (by positivity) hc
    have h2pic2 : 1 < 2 * Real.pi * c ^ 2 := by
      have hsq : (1 / Real.sqrt (2 * Real.pi)) ^ 2 < c ^ 2 :=
        pow_lt_pow_left₀ hc (by positivity) two_ne_zero
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
      rwa [div_lt_iff₀' (by positivity)] at hsq
    set t : ℝ := 1 / (2 * Real.pi * c ^ 2)
    have ht_pos : 0 < t := div_pos one_pos (lt_trans zero_lt_one h2pic2)
    have ht_lt_one : t < 1 := (div_lt_one (lt_trans zero_lt_one h2pic2)).mpr h2pic2
    set Kconst : ℝ := Real.exp (-Real.pi * (1 - t) * c ^ 2 * m)
    have hterm_bound (x : {x : L // c * Real.sqrt m ≤ ‖((x : L) : E) + u‖}) :
        Real.exp (-Real.pi * ‖((x : L) : E) + u‖ ^ 2) ≤
          Kconst * Real.exp (-Real.pi * t * ‖((x : L) : E) + u‖ ^ 2) := by
      change Real.exp (-Real.pi * ‖((x : L) : E) + u‖ ^ 2) ≤
        Real.exp (-Real.pi * (1 - t) * c ^ 2 * m) *
          Real.exp (-Real.pi * t * ‖((x : L) : E) + u‖ ^ 2)
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hx : c ^ 2 * m ≤ ‖((x : L) : E) + u‖ ^ 2 := by
        simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] using
          pow_le_pow_left₀ (by positivity) x.property 2
      have hpi1mt : 0 ≤ Real.pi * (1 - t) := mul_nonneg Real.pi_pos.le (sub_pos.mpr ht_lt_one).le
      linarith [mul_le_mul_of_nonneg_left hx hpi1mt]
    have hsum_t : Summable fun x : L ↦ Real.exp (-Real.pi * t * ‖(x : E) + u‖ ^ 2) := by
      simpa [neg_mul] using summable_exp_neg_mul_norm_sq L (mul_pos Real.pi_pos ht_pos) u
    have htail_le1 :
        (∑' x : {x : L // c * Real.sqrt m ≤ ‖((x : L) : E) + u‖},
            Real.exp (-Real.pi * ‖((x : L) : E) + u‖ ^ 2)) ≤
          Kconst * ∑' x : L, Real.exp (-Real.pi * t * ‖(x : E)‖ ^ 2) := by
      calc (∑' x : {x : L // c * Real.sqrt m ≤ ‖((x : L) : E) + u‖},
              Real.exp (-Real.pi * ‖((x : L) : E) + u‖ ^ 2))
          ≤ ∑' x : {x : L // c * Real.sqrt m ≤ ‖((x : L) : E) + u‖},
              Kconst * Real.exp (-Real.pi * t * ‖((x : L) : E) + u‖ ^ 2) :=
            ((summable_banaszczykGaussianSum L u).subtype _).tsum_le_tsum hterm_bound
              ((hsum_t.subtype _).mul_left Kconst)
        _ = Kconst * ∑' x : {x : L // c * Real.sqrt m ≤ ‖((x : L) : E) + u‖},
              Real.exp (-Real.pi * t * ‖((x : L) : E) + u‖ ^ 2) := tsum_mul_left
        _ ≤ Kconst * ∑' x : L, Real.exp (-Real.pi * t * ‖(x : E) + u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Summable.tsum_subtype_le _ {x : L | c * Real.sqrt m ≤ ‖(x : E) + u‖}
                (fun _ ↦ Real.exp_nonneg _) hsum_t)
              (Real.exp_nonneg _)
        _ ≤ Kconst * ∑' x : L, Real.exp (-Real.pi * t * ‖(x : E)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (tsum_exp_neg_pi_mul_le_at_zero L ht_pos u)
              (Real.exp_nonneg _)
    have hconst_eq :
        Kconst * (t ^ (-(1 : ℝ) / 2)) ^ m =
          (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^ m := by
      have hK : Kconst = (Real.exp (-Real.pi * (1 - t) * c ^ 2)) ^ m := by
        dsimp only [Kconst]; rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hK, ← mul_pow]; congr 1
      have ht_half : t ^ (-(1 : ℝ) / 2) = c * Real.sqrt (2 * Real.pi) := by
        have ht_inv : t⁻¹ = 2 * Real.pi * c ^ 2 := by dsimp only [t]; rw [one_div, inv_inv]
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht_pos.le,
          ← Real.inv_rpow ht_pos.le, ht_inv, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hc_pos.le, mul_comm]
      have hexp_eq : Real.exp (-Real.pi * (1 - t) * c ^ 2) =
          Real.exp ((1 : ℝ) / 2) * Real.exp (-Real.pi * c ^ 2) := by
        rw [← Real.exp_add]; congr 1
        have htc : Real.pi * t * c ^ 2 = (1 : ℝ) / 2 := by
          dsimp only [t]; field_simp [Real.pi_ne_zero, hc_pos.ne']
        linarith
      have hsqrt_split : Real.sqrt (2 * Real.pi * Real.exp 1) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (Real.exp 1) :=
        Real.sqrt_mul (by positivity) _
      rw [ht_half, hexp_eq, show Real.exp ((1 : ℝ) / 2) = Real.sqrt (Real.exp 1) by
        rw [Real.sqrt_eq_rpow, Real.exp_one_rpow], hsqrt_split]
      ring
    calc (∑' x : {x : L // c * Real.sqrt m ≤ ‖((x : L) : E) + u‖},
            Real.exp (-Real.pi * ‖((x : L) : E) + u‖ ^ 2))
        ≤ Kconst * ((t ^ (-(1 : ℝ) / 2)) ^ m * banaszczykGaussianSum L 0) :=
          htail_le1.trans (mul_le_mul_of_nonneg_left
            (tsum_exp_neg_pi_mul_zero_le_of_lt_one L ht_pos ht_lt_one) (Real.exp_nonneg _))
      _ = (Kconst * (t ^ (-(1 : ℝ) / 2)) ^ m) * banaszczykGaussianSum L 0 := (mul_assoc _ _ _).symm
      _ = (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^ m *
            banaszczykGaussianSum L 0 := by rw [hconst_eq]

end GaussianSum

/-! ## Banaszczyk's Euclidean Transference Theorem -/

section BanaszczykTransference

/-- Numerical bound `(√(π * e) * exp(-π / 2)) < 13 / 20`, so its cube is `< 1 / 3`. -/
private lemma banaszczyk_base_lt :
    Real.sqrt (Real.pi * Real.exp 1) * Real.exp (-Real.pi / 2) < 13 / 20 := by
  have hpi_lo : (314 : ℝ) / 100 < Real.pi := by
    have h := Real.pi_gt_d2; norm_num at h ⊢; exact h
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by
    have h := Real.pi_lt_d2; norm_num at h ⊢; exact h
  have he_hi : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp1_lo : (271 : ℝ) / 100 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_pi : ((271 : ℝ) / 100) ^ 3 * (114 / 100) ≤ Real.exp Real.pi := by
    have h3 : ((271 : ℝ) / 100) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp1_lo.le 3
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at h3
    have h014 : (114 : ℝ) / 100 ≤ Real.exp ((14 : ℝ) / 100) := by
      linarith [Real.add_one_le_exp ((14 : ℝ) / 100)]
    calc ((271 : ℝ) / 100) ^ 3 * (114 / 100)
        ≤ Real.exp 3 * Real.exp ((14 : ℝ) / 100) :=
          mul_le_mul h3 h014 (by norm_num) (Real.exp_pos 3).le
      _ = Real.exp (3 + (14 : ℝ) / 100) := (Real.exp_add _ _).symm
      _ ≤ Real.exp Real.pi := Real.exp_le_exp.mpr (by linarith)
  have hsq :
      (Real.sqrt (Real.pi * Real.exp 1) * Real.exp (-Real.pi / 2)) ^ 2 < (13 / 20 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    have hexp_neg : Real.exp ((2 : ℕ) * (-Real.pi / 2)) = (Real.exp Real.pi)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [hexp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos Real.pi)]
    have hpie : Real.pi * Real.exp 1 < ((315 : ℝ) / 100) * ((272 : ℝ) / 100) :=
      mul_lt_mul'' hpi_hi he_hi Real.pi_pos.le (Real.exp_pos 1).le
    have hnum : ((315 : ℝ) / 100) * ((272 : ℝ) / 100) <
        (13 / 20 : ℝ) ^ 2 * (((271 : ℝ) / 100) ^ 3 * (114 / 100)) := by norm_num
    exact hpie.trans (lt_of_lt_of_le hnum (mul_le_mul_of_nonneg_left hexp_pi (by norm_num)))
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

/-- Topological coset separation lemma: if `V, W` are subspaces of a finite-dimensional real inner
product space `E` with `¬ (Wᗮ ≤ V)`, and every lattice vector in `L` of norm `< 2 * r` (`r > 0`)
belongs to `V`, then there exists `u ∈ Wᗮ` at distance `≥ r` from `L` (i.e. `∀ x ∈ L, r ≤ ‖x + u‖`).
-/
theorem exists_mem_orthogonal_forall_norm_add_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    {V W : Submodule ℝ E} (hWV : ¬ Wᗮ ≤ V) {r : ℝ} (hr : 0 < r)
    (hLV : ∀ x ∈ L, ‖x‖ < 2 * r → x ∈ V) :
    ∃ u ∈ Wᗮ, ∀ x ∈ L, r ≤ ‖x + u‖ := by
  by_contra! hcov
  set S₀ : Set E := {x : E | x ∈ L ∧ x ∈ V}
  set S₁ : Set E := {x : E | x ∈ L ∧ x ∉ V}
  set U₀ : Set E := ⋃ x ∈ S₀, Metric.ball (-x) r
  set U₁ : Set E := ⋃ x ∈ S₁, Metric.ball (-x) r
  have hU₀_open : IsOpen U₀ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hsub : (Wᗮ : Set E) ⊆ U₀ ∪ U₁ := fun u hu ↦ by
    obtain ⟨x, hxL, hlt⟩ := hcov u hu
    have hball : u ∈ Metric.ball (-x) r := by
      rwa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm]
    by_cases hxV : x ∈ V
    · exact Or.inl (mem_biUnion (show x ∈ S₀ from ⟨hxL, hxV⟩) hball)
    · exact Or.inr (mem_biUnion (show x ∈ S₁ from ⟨hxL, hxV⟩) hball)
  have hdisj : Disjoint U₀ U₁ := Set.disjoint_left.mpr fun u hu0 hu1 ↦ by
    obtain ⟨x₁, ⟨hx₁L, hx₁V⟩, hb₁⟩ := mem_iUnion₂.mp hu0
    obtain ⟨x₂, ⟨hx₂L, hx₂nV⟩, hb₂⟩ := mem_iUnion₂.mp hu1
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hb₁ hb₂
    have hdiff_norm : ‖x₁ - x₂‖ < 2 * r := by
      calc ‖x₁ - x₂‖ = ‖(u + x₁) - (u + x₂)‖ := by congr 1; abel
        _ ≤ ‖u + x₁‖ + ‖u + x₂‖ := norm_sub_le _ _
        _ < r + r := add_lt_add hb₁ hb₂
        _ = 2 * r := (two_mul r).symm
    exact hx₂nV (by simpa using V.sub_mem hx₁V (hLV (x₁ - x₂) (L.sub_mem hx₁L hx₂L) hdiff_norm))
  have h0_U₀ : (0 : E) ∈ U₀ := mem_biUnion ⟨L.zero_mem, V.zero_mem⟩ (by simp [hr])
  have hW_U₀ : (Wᗮ : Set E) ⊆ U₀ := fun u hu ↦
    (hsub hu).elim id fun hu1 ↦ False.elim <| by
      obtain ⟨_, _, hz0, hz1⟩ := Wᗮ.convex.isPreconnected U₀ U₁ hU₀_open hU₁_open hsub
        ⟨0, Wᗮ.zero_mem, h0_U₀⟩ ⟨u, hu, hu1⟩
      exact Set.disjoint_left.mp hdisj hz0 hz1
  obtain ⟨w, hwW, hwnV⟩ : ∃ w ∈ Wᗮ, w ∉ V := by by_contra! hall; exact hWV hall
  have hproj_pos : 0 < ‖Vᗮ.starProjection w‖ := norm_pos_iff.mpr <| by
    rwa [Ne, Submodule.starProjection_apply_eq_zero_iff, V.orthogonal_orthogonal]
  set s : ℝ := r / ‖Vᗮ.starProjection w‖
  obtain ⟨x, ⟨_, hxV⟩, hball⟩ := mem_iUnion₂.mp (hW_U₀ (Wᗮ.smul_mem s hwW))
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hball
  have hproj_le := Vᗮ.norm_starProjection_apply_le (s • w + x)
  rw [map_add, map_smul, Submodule.starProjection_orthogonal_apply_eq_zero hxV, add_zero,
    norm_smul, Real.norm_of_nonneg (div_pos hr hproj_pos).le,
    div_mul_cancel₀ _ hproj_pos.ne'] at hproj_le
  exact hball.not_ge hproj_le

/-- Dimension `1` case of Banaszczyk's upper bound: `λ_0(L, B_1) * λ_0(L^∨, B_1) ≤ 1`. -/
private lemma successiveMin_mul_dual_le_dim_one
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    successiveMin L (ConvexBody.euclideanUnitBall 1) j *
      successiveMin (dual L) (ConvexBody.euclideanUnitBall 1) j.rev ≤ (1 : ℝ) := by
  have hvol :
      volume.real (ConvexBody.euclideanUnitBall 1 : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
    rw [ConvexBody.volume_real_euclideanUnitBall 1]; push_cast
    have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [hgamma, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hM1 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume
    (K := ConvexBody.euclideanUnitBall 1) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  have hM2 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume (dual L) volume
    (K := ConvexBody.euclideanUnitBall 1) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hpow : (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 2 := by rw [hfin, pow_one]
  have hsub : Subsingleton (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :=
    (finCongr hfin).subsingleton
  have hprod1 : (∏ i, successiveMin L (ConvexBody.euclideanUnitBall 1) i) =
      successiveMin L (ConvexBody.euclideanUnitBall 1) j :=
    Finset.prod_eq_single j (fun b _ hb ↦ absurd (Subsingleton.elim b j) hb)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  have hprod2 : (∏ i, successiveMin (dual L) (ConvexBody.euclideanUnitBall 1) i) =
      successiveMin (dual L) (ConvexBody.euclideanUnitBall 1) j.rev :=
    Finset.prod_eq_single j.rev (fun b _ hb ↦ absurd (Subsingleton.elim b j.rev) hb)
      (fun hj ↦ absurd (Finset.mem_univ j.rev) hj)
  rw [hprod1, hvol, hpow] at hM1
  rw [hprod2, hvol, hpow, covolume_dual] at hM2
  have hcov_pos : 0 < covolume L volume := covolume_pos L volume
  calc successiveMin L (ConvexBody.euclideanUnitBall 1) j *
          successiveMin (dual L) (ConvexBody.euclideanUnitBall 1) j.rev
      ≤ covolume L volume * (covolume L volume)⁻¹ :=
        mul_le_mul (by linarith) (by linarith) (successiveMin_nonneg _ _ _) hcov_pos.le
    _ = 1 := mul_inv_cancel₀ hcov_pos.ne'

/-- Dimension `2` case of Banaszczyk's upper bound: `λ_j(L, B_2) * λ_{1-j}(L^∨, B_2) ≤ 2`
(in fact `≤ 16 / π²`). -/
private lemma successiveMin_mul_dual_le_dim_two
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
    successiveMin L (ConvexBody.euclideanUnitBall 2) j *
      successiveMin (dual L) (ConvexBody.euclideanUnitBall 2) j.rev ≤ (2 : ℝ) := by
  have hvol : volume.real (ConvexBody.euclideanUnitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) =
      Real.pi := by
    rw [ConvexBody.volume_real_euclideanUnitBall 2]; push_cast
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one, div_one]
  have hM1 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume
    (K := ConvexBody.euclideanUnitBall 2) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  have hM2 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume (dual L) volume
    (K := ConvexBody.euclideanUnitBall 2) (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  have hpow : (2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hvol, hpow] at hM1
  rw [hvol, hpow, covolume_dual] at hM2
  have hcov_pos : 0 < covolume L volume := covolume_pos L volume
  let p : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ := fun r ↦
    successiveMin L (ConvexBody.euclideanUnitBall 2) r *
      successiveMin (dual L) (ConvexBody.euclideanUnitBall 2) r.rev
  have hp_ge : ∀ r, 1 ≤ p r :=
    one_le_successiveMin_mul_successiveMin_dual_rev_euclideanUnitBall L
  have hprod_eq : (∏ r, p r) =
      (∏ r, successiveMin L (ConvexBody.euclideanUnitBall 2) r) *
        (∏ r, successiveMin (dual L) (ConvexBody.euclideanUnitBall 2) r) := by
    have hrev : (∏ r : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        successiveMin (dual L) (ConvexBody.euclideanUnitBall 2) r) =
        ∏ r : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))),
          successiveMin (dual L) (ConvexBody.euclideanUnitBall 2) r.rev :=
      (Equiv.prod_comp Fin.revPerm _).symm
    rw [hrev, Finset.prod_mul_distrib]
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hmul : (∏ r, p r) * Real.pi ^ 2 ≤ 16 := by
    calc (∏ r, p r) * Real.pi ^ 2
        = ((∏ r, successiveMin L (ConvexBody.euclideanUnitBall 2) r) * Real.pi) *
            ((∏ r, successiveMin (dual L) (ConvexBody.euclideanUnitBall 2) r) * Real.pi) := by
          rw [hprod_eq]; ring
      _ ≤ (4 * covolume L volume) * (4 * (covolume L volume)⁻¹) :=
          mul_le_mul hM1 hM2
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ successiveMin_nonneg _ _ _) Real.pi_pos.le)
            (by positivity)
      _ = 16 := by field_simp [hcov_pos.ne']; norm_num
  have hp_le_prod : p j ≤ ∏ r, p r := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ j)]
    exact le_mul_of_one_le_right (zero_le_one.trans (hp_ge j))
      (Finset.one_le_prod₀ fun r _ ↦ hp_ge r)
  have h16_lt : (16 : ℝ) ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_right hp_le_prod hpi2_pos.le).trans (hmul.trans h16_lt)) hpi2_pos

/-- Dual cosine lower bound for `banaszczykGaussianSum`: for `1 / √(2π) < c`, if every dual vector
`y ∈ dual M` with `‖y‖ < c * √(finrank ℝ E)` satisfies `⟪u, y⟫ = 0`, then
`(1 - 2 * α) * banaszczykGaussianSum M 0 ≤ banaszczykGaussianSum M u` with
`α = (c * √(2π * exp 1) * exp (-π * c²)) ^ finrank ℝ E`. -/
theorem one_sub_two_mul_le_banaszczykGaussianSum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (M : Submodule ℤ E) [DiscreteTopology M]
    [IsZLattice ℝ M] {c : ℝ} (hc_gt : 1 / Real.sqrt (2 * Real.pi) < c) {u : E}
    (horth : ∀ y ∈ dual M, ‖y‖ < c * Real.sqrt (finrank ℝ E) → ⟪u, y⟫ = 0) :
    (1 - 2 * (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^
        finrank ℝ E) * banaszczykGaussianSum M 0 ≤
      banaszczykGaussianSum M u := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  set α := (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^ finrank ℝ E
  have hcov_pos : 0 < covolume M volume := covolume_pos M volume
  have hsum0 : Summable fun y : dual M ↦ Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) := by
    simpa using summable_banaszczykGaussianSum (dual M) 0
  have hsum_cos : Summable fun y : dual M ↦
      Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * Real.cos (2 * Real.pi * ⟪u, (y : E)⟫) := by
    refine Summable.of_norm_bounded hsum0 fun y ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  let S : Set (dual M) := {y : dual M | c * Real.sqrt (finrank ℝ E) ≤ ‖(y : E) + 0‖}
  have hle2 (y : dual M) : 1 - Real.cos (2 * Real.pi * ⟪u, (y : E)⟫) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * ⟪u, (y : E)⟫)]
  have hsum_diff : Summable fun y : dual M ↦
      Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) * (1 - Real.cos (2 * Real.pi * ⟪u, (y : E)⟫)) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _)))
      (fun y ↦ mul_le_mul_of_nonneg_left (hle2 y) (Real.exp_nonneg _))
      (hsum0.mul_right 2)
  have hdiff_le :
      (∑' y : dual M, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * ⟪u, (y : E)⟫))) ≤
        2 * ∑' y : {y : dual M // c * Real.sqrt (finrank ℝ E) ≤ ‖(y : E) + 0‖},
          Real.exp (-Real.pi * ‖((y : dual M) : E) + 0‖ ^ 2) := by
    rw [← hsum_diff.tsum_subtype_add_tsum_subtype_compl S]
    have hfn0 : (fun y : ↑Sᶜ ↦ Real.exp (-Real.pi * ‖((y : dual M) : E)‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * ⟪u, ((y : dual M) : E)⟫))) = fun _ ↦ 0 := by
      ext y
      have hyS : ¬ (c * Real.sqrt (finrank ℝ E) ≤ ‖((y : dual M) : E) + 0‖) := y.property
      rw [add_zero, not_le] at hyS
      simp [horth _ (y : dual M).property hyS]
    rw [hfn0, tsum_zero, add_zero, ← tsum_mul_left]
    exact (hsum_diff.subtype (· ∈ S)).tsum_le_tsum (fun y ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hle2 y.val)
        (Real.exp_nonneg (-Real.pi * ‖(y.val : E)‖ ^ 2))
      exact h1.trans_eq (by rw [add_zero, mul_comm]))
      (((summable_banaszczykGaussianSum (dual M) 0).subtype (· ∈ S)).mul_left 2)
  have hdual_sum0 : banaszczykGaussianSum (dual M) 0 =
      covolume M volume * banaszczykGaussianSum M 0 := by
    rw [banaszczykGaussianSum_eq_dual_cos M 0]
    have hd0 : (∑' y : dual M, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
        Real.cos (2 * Real.pi * ⟪(0 : E), (y : E)⟫)) = banaszczykGaussianSum (dual M) 0 := by
      rw [banaszczykGaussianSum_def]; congr 1 with y; simp
    rw [hd0, mul_inv_cancel_left₀ hcov_pos.ne']
  have hsub_eq :
      (∑' y : dual M, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
          Real.cos (2 * Real.pi * ⟪(0 : E), (y : E)⟫)) -
        (∑' y : dual M, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
          Real.cos (2 * Real.pi * ⟪u, (y : E)⟫)) =
        ∑' y : dual M, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * ⟪u, (y : E)⟫)) := by
    have h0_eq : (fun y : dual M ↦ Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
        Real.cos (2 * Real.pi * ⟪(0 : E), (y : E)⟫)) =
        fun y : dual M ↦ Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) := by ext y; simp
    rw [h0_eq, ← hsum0.tsum_sub hsum_cos]; congr 1 with y; ring
  have hcomb : banaszczykGaussianSum M 0 - banaszczykGaussianSum M u ≤
      2 * α * banaszczykGaussianSum M 0 := by
    have hstep1 : banaszczykGaussianSum M 0 - banaszczykGaussianSum M u =
        (covolume M volume)⁻¹ * ∑' y : dual M, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * ⟪u, (y : E)⟫)) := by
      rw [banaszczykGaussianSum_eq_dual_cos M 0, banaszczykGaussianSum_eq_dual_cos M u,
        ← mul_sub, hsub_eq]
    rw [hstep1]
    calc (covolume M volume)⁻¹ * ∑' y : dual M, Real.exp (-Real.pi * ‖(y : E)‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * ⟪u, (y : E)⟫))
        ≤ (covolume M volume)⁻¹ * (2 * (α * banaszczykGaussianSum (dual M) 0)) :=
          mul_le_mul_of_nonneg_left
            (hdiff_le.trans (mul_le_mul_of_nonneg_left
              (tsum_banaszczykGaussian_tail_le (dual M) hc_gt 0) zero_le_two))
            (inv_nonneg.mpr hcov_pos.le)
      _ = 2 * α * ((covolume M volume)⁻¹ * (covolume M volume * banaszczykGaussianSum M 0)) := by
          rw [hdual_sum0]; ring
      _ = 2 * α * banaszczykGaussianSum M 0 := by rw [inv_mul_cancel_left₀ hcov_pos.ne']
  linarith

/-- Dimension `m ≥ 3` case of Banaszczyk's upper bound via Poisson summation and Gaussian tails. -/
private lemma successiveMin_mul_dual_le_of_three_le {m : ℕ} (hm : 3 ≤ m)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    successiveMin L (ConvexBody.euclideanUnitBall m) j *
      successiveMin (dual L) (ConvexBody.euclideanUnitBall m) j.rev ≤ (m : ℝ) := by
  by_contra! hgt
  set B := ConvexBody.euclideanUnitBall m
  have hB0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior (B : Set (EuclideanSpace ℝ (Fin m))) :=
    ConvexBody.zero_mem_interior_euclideanUnitBall m
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hm)
  set lam1 := successiveMin L B j
  set lam2 := successiveMin (dual L) B j.rev
  have hlam1_pos : 0 < lam1 := successiveMin_pos L hB0 j
  have hlam2_pos : 0 < lam2 := successiveMin_pos (dual L) hB0 j.rev
  set s : ℝ := Real.sqrt ((Real.sqrt (2 * m) / lam1) * (lam2 / Real.sqrt (m / 2)))
  have hs_pos : 0 < s := by positivity
  have hs_lam1 : Real.sqrt (2 * m) < s * lam1 := by
    have hsq : (Real.sqrt (2 * m)) ^ 2 < (s * lam1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hdiv : (Real.sqrt (2 * m) / lam1) * (lam2 / Real.sqrt (m / 2)) * lam1 ^ 2 =
          (Real.sqrt (2 * m) / Real.sqrt (m / 2)) * (lam1 * lam2) := by field_simp [hlam1_pos.ne']
      have hrat : Real.sqrt (2 * m) / Real.sqrt (m / 2) = 2 := by
        rw [← Real.sqrt_div (by positivity),
          show (2 * (m : ℝ)) / ((m : ℝ) / 2) = 4 by field_simp [hm_pos.ne']; ring,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [hdiv, hrat]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hs_pos.le hlam1_pos.le) hsq
  have hs_lam2 : Real.sqrt (m / 2) < s⁻¹ * lam2 := by
    have hsq : (Real.sqrt (m / 2)) ^ 2 < (s⁻¹ * lam2) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hden_pos : 0 < (Real.sqrt (2 * m) / lam1) * (lam2 / Real.sqrt (m / 2)) := by positivity
      rw [inv_mul_eq_div, lt_div_iff₀ hden_pos]
      have hsq1 : Real.sqrt (2 * m) * Real.sqrt (m / 2) = m := by
        rw [← Real.sqrt_mul (by positivity),
          show (2 * (m : ℝ)) * ((m : ℝ) / 2) = (m : ℝ) ^ 2 by ring, Real.sqrt_sq hm_pos.le]
      have hlhs : (m : ℝ) / 2 * ((Real.sqrt (2 * m) / lam1) * (lam2 / Real.sqrt (m / 2))) =
          ((m : ℝ) / lam1) * lam2 := by
        have hsm2 : Real.sqrt (m / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        calc (m : ℝ) / 2 * ((Real.sqrt (2 * m) / lam1) * (lam2 / Real.sqrt (m / 2)))
            = (Real.sqrt (2 * m) * Real.sqrt (m / 2)) / 2 *
                ((Real.sqrt (2 * m) / lam1) * (lam2 / Real.sqrt (m / 2))) := by rw [hsq1]
          _ = ((Real.sqrt (2 * m)) ^ 2 / 2) * (lam2 / lam1) := by field_simp [hsm2, hlam1_pos.ne']
          _ = ((m : ℝ) / lam1) * lam2 := by rw [Real.sq_sqrt (by positivity)]; ring
      rw [hlhs, div_mul_eq_mul_div, div_lt_iff₀ hlam1_pos]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (inv_nonneg.mpr hs_pos.le) hlam2_pos.le) hsq
  set M : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := s • L
  let _ : DiscreteTopology M := discreteTopology_pointwise_smul L hs_pos.ne'
  have _ : IsZLattice ℝ M := isZLattice_pointwise_smul L hs_pos.ne'
  have hM_min : Real.sqrt (2 * m) < successiveMin M B j := by
    rwa [successiveMin_smul_lattice L B hs_pos j]
  have hM_dual_min : Real.sqrt (m / 2) < successiveMin (dual M) B j.rev := by
    rwa [dual_smul L hs_pos.ne', successiveMin_smul_lattice (dual L) B (inv_pos.mpr hs_pos) j.rev]
  obtain ⟨a, ha, haM⟩ := exists_linearIndependent_gauge_eq_successiveMin M hB0
  obtain ⟨b, hb, hbM⟩ := exists_linearIndependent_gauge_eq_successiveMin (dual M) hB0
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := span ℝ (a '' Set.Iio j)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := span ℝ (b '' Set.Iio j.rev)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hV_dim : finrank ℝ V ≤ (j : ℕ) :=
    (Submodule.finrank_mono (span_mono (s := a '' Set.Iio j)
      (t := Set.range fun i : Fin (j : ℕ) ↦ a (Fin.castLE j.isLt.le i))
      fun _ ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hk⟩, hkx⟩)).trans
      ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have hW_dim : finrank ℝ W ≤ (j.rev : ℕ) :=
    (Submodule.finrank_mono (span_mono (s := b '' Set.Iio j.rev)
      (t := Set.range fun i : Fin (j.rev : ℕ) ↦ b (Fin.castLE j.rev.isLt.le i))
      fun _ ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hk⟩, hkx⟩)).trans
      ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have hWV : ¬ Wᗮ ≤ V := fun hle ↦ by
    have := Submodule.finrank_mono hle
    have := Submodule.finrank_add_finrank_orthogonal W
    have := j.isLt; have := Fin.val_rev j; omega
  set r : ℝ := Real.sqrt (m / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h2r : 2 * r = Real.sqrt (2 * m) := (pow_left_inj₀ (by positivity) (by positivity)
    two_ne_zero).mp <| by
      dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hMV : ∀ x ∈ M, ‖x‖ < 2 * r → x ∈ V := fun x hxM hxnorm ↦
    mem_span_image_Iio_of_gauge_lt_successiveMin hB0 ha (fun i ↦ (haM i).1) (fun i ↦ (haM i).2.le)
      hxM (by rw [ConvexBody.gauge_euclideanUnitBall]; exact (h2r ▸ hxnorm).trans hM_min)
  have hMW : ∀ y ∈ dual M, ‖y‖ < r → y ∈ W := fun y hyM hynorm ↦
    mem_span_image_Iio_of_gauge_lt_successiveMin hB0 hb (fun i ↦ (hbM i).1) (fun i ↦ (hbM i).2.le)
      hyM (by rw [ConvexBody.gauge_euclideanUnitBall]; exact hynorm.trans hM_dual_min)
  obtain ⟨u, huW, hu_dist⟩ := exists_mem_orthogonal_forall_norm_add_ge M hWV hr_pos hMV
  set c : ℝ := 1 / Real.sqrt 2
  have hc_gt : 1 / Real.sqrt (2 * Real.pi) < c :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr zero_lt_two)
      (Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three]))
  have hcr : c * Real.sqrt (finrank ℝ (EuclideanSpace ℝ (Fin m))) = r := by
    dsimp only [c, r]; rw [hfin, one_div_mul_eq_div, ← Real.sqrt_div (Nat.cast_nonneg m)]
  set α : ℝ := (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^
    finrank ℝ (EuclideanSpace ℝ (Fin m))
  have hα_eq : α = (Real.sqrt (Real.pi * Real.exp 1) * Real.exp (-Real.pi / 2)) ^ m := by
    dsimp only [α, c]; rw [hfin]; congr 1
    have h1 : 1 / Real.sqrt 2 * Real.sqrt (2 * Real.pi * Real.exp 1) =
        Real.sqrt (Real.pi * Real.exp 1) := by
      rw [show 2 * Real.pi * Real.exp 1 = 2 * (Real.pi * Real.exp 1) by ring,
        Real.sqrt_mul zero_le_two, ← mul_assoc,
        one_div_mul_cancel (Real.sqrt_pos.mpr zero_lt_two).ne', one_mul]
    have h2 : -Real.pi * (1 / Real.sqrt 2) ^ 2 = -Real.pi / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; ring
    rw [h1, h2]
  have hall_tail : banaszczykGaussianSum M u =
      ∑' x : {x : M // c * Real.sqrt (finrank ℝ (EuclideanSpace ℝ (Fin m))) ≤ ‖(x : _) + u‖},
        Real.exp (-Real.pi * ‖((x : M) : EuclideanSpace ℝ (Fin m)) + u‖ ^ 2) := by
    rw [banaszczykGaussianSum_def]
    let eT : {x : M // c * Real.sqrt (finrank ℝ (EuclideanSpace ℝ (Fin m))) ≤ ‖(x : _) + u‖} ≃ M :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, by rw [hcr]; exact hu_dist (x : _) x.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }
    exact (eT.tsum_eq fun x ↦ Real.exp (-Real.pi * ‖(x : EuclideanSpace ℝ (Fin m)) + u‖ ^ 2)).symm
  have hub : banaszczykGaussianSum M u ≤ α * banaszczykGaussianSum M 0 :=
    hall_tail.le.trans (tsum_banaszczykGaussian_tail_le M hc_gt u)
  have hlb : (1 - 2 * α) * banaszczykGaussianSum M 0 ≤ banaszczykGaussianSum M u :=
    one_sub_two_mul_le_banaszczykGaussianSum M hc_gt fun y hyM hynorm ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W u).mp huW _ (hMW y hyM (hcr ▸ hynorm))
  have h1_le_3a : 1 ≤ 3 * α := by
    have h := le_of_mul_le_mul_right (hlb.trans hub) (banaszczykGaussianSum_pos M 0)
    linarith
  have h3a_lt_1 : 3 * α < 1 := by
    rw [hα_eq]
    set base := Real.sqrt (Real.pi * Real.exp 1) * Real.exp (-Real.pi / 2)
    have hpow_le : base ^ m ≤ (13 / 20 : ℝ) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) banaszczyk_base_lt.le m).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
    linarith [show 3 * (13 / 20 : ℝ) ^ 3 < 1 by norm_num]
  exact h3a_lt_1.not_ge h1_le_3a

/-- **Banaszczyk's Upper Euclidean Transference Theorem**: for every full discrete `ℤ`-lattice `L`
in `EuclideanSpace ℝ (Fin m)` and index `j`, the product of complementary Euclidean successive
minima is bounded above by the dimension `m`:
`λ_j(L, B_m) * λ_{m - 1 - j}(L^∨, B_m) ≤ m`. -/
theorem successiveMin_mul_successiveMin_dual_rev_euclideanUnitBall_le {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    successiveMin L (ConvexBody.euclideanUnitBall m) j *
      successiveMin (dual L) (ConvexBody.euclideanUnitBall m) j.rev ≤ (m : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
    exact Fin.elim0 (finCongr hfin j)
  · by_cases hm1 : m = 1
    · subst hm1; simpa using successiveMin_mul_dual_le_dim_one L j
    · by_cases hm2 : m = 2
      · subst hm2; simpa using successiveMin_mul_dual_le_dim_two L j
      · exact successiveMin_mul_dual_le_of_three_le (by omega) L j

/-- **Banaszczyk's Two-Sided Euclidean Transference Theorem**: for every full discrete `ℤ`-lattice
`L` in `EuclideanSpace ℝ (Fin m)` and index `j`,
`1 ≤ λ_j(L, B_m) * λ_{m - 1 - j}(L^∨, B_m) ≤ m`. -/
theorem banaszczyk_transference_euclideanUnitBall {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    1 ≤ successiveMin L (ConvexBody.euclideanUnitBall m) j *
        successiveMin (dual L) (ConvexBody.euclideanUnitBall m) j.rev ∧
      successiveMin L (ConvexBody.euclideanUnitBall m) j *
        successiveMin (dual L) (ConvexBody.euclideanUnitBall m) j.rev ≤ (m : ℝ) :=
  ⟨one_le_successiveMin_mul_successiveMin_dual_rev_euclideanUnitBall L j,
    successiveMin_mul_successiveMin_dual_rev_euclideanUnitBall_le L j⟩

/-! ## Sharpness Witness on the Standard Integer Lattice `ℤ^m` -/

/-- Every Euclidean successive minimum of the standard integer lattice `stdEuclideanLattice m`
equals `1`. -/
@[simp, grind =]
theorem successiveMin_stdEuclideanLattice_euclideanUnitBall (m : ℕ)
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    successiveMin (stdEuclideanLattice m) (ConvexBody.euclideanUnitBall m) j = 1 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hm : 0 < m := hfin ▸ j.pos
  let o := EuclideanSpace.basisFun (Fin m) ℝ
  have hB0 : (0 : EuclideanSpace ℝ (Fin m)) ∈
      interior (ConvexBody.euclideanUnitBall m : Set (EuclideanSpace ℝ (Fin m))) :=
    ConvexBody.zero_mem_interior_euclideanUnitBall m
  refine le_antisymm ?_ ?_
  · have hj_lt : (j : ℕ) < m := j.isLt.trans_eq hfin
    let v : Fin ((j : ℕ) + 1) → EuclideanSpace ℝ (Fin m) :=
      fun k ↦ o ⟨k.val, Nat.lt_of_lt_of_le k.isLt hj_lt⟩
    have hv_ind : LinearIndependent ℝ v :=
      o.toBasis.linearIndependent.comp _ (fun _ _ hab ↦ Fin.ext (by simpa using Fin.ext_iff.mp hab))
    refine successiveMin_le zero_le_one hv_ind (fun _ ↦ ?_) (fun _ ↦ ?_)
    · rw [stdEuclideanLattice_def]; exact Submodule.subset_span ⟨_, rfl⟩
    · rw [one_smul, ConvexBody.coe_euclideanUnitBall, Metric.mem_closedBall, dist_zero_right,
        o.norm_eq_one]
  · refine le_trans ?_ (monotone_successiveMin (stdEuclideanLattice m) hB0
      (a := ⟨0, j.pos⟩) (b := j) (Fin.mk_le_of_le_val (Nat.zero_le _)))
    obtain ⟨v, hvL, hv0, hnorm⟩ :=
      exists_norm_eq_successiveMin_zero_euclideanUnitBall (stdEuclideanLattice m) hm
    rw [← hnorm]
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, v i ≠ 0 := by
      by_contra! hall; exact hv0 (by ext i; exact hall i)
    obtain ⟨z, hz⟩ := (mem_stdEuclideanLattice_iff.mp hvL) i₀
    have hz0 : z ≠ 0 := fun h ↦ hi₀ (by simp [hz, h])
    have hz_sq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hz0, sq_abs z] : (1 : ℤ) ≤ z ^ 2)
    have hv_sq : 1 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine hz_sq.trans ?_
      have hterm : (z : ℝ) ^ 2 = ‖v i₀‖ ^ 2 := by simp [hz, Real.norm_eq_abs, sq_abs]
      rw [hterm]
      exact Finset.single_le_sum (f := fun i : Fin m ↦ ‖v i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    nlinarith [norm_nonneg v]

/-- Every Euclidean successive minimum of `dual (stdEuclideanLattice m)` equals `1`. -/
@[simp, grind =]
theorem successiveMin_dual_stdEuclideanLattice_euclideanUnitBall (m : ℕ)
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    successiveMin (dual (stdEuclideanLattice m)) (ConvexBody.euclideanUnitBall m) j = 1 := by
  rw [stdEuclideanLattice_def, dual_span_orthonormalBasis, ← stdEuclideanLattice_def,
    successiveMin_stdEuclideanLattice_euclideanUnitBall]

/-- **Sharpness of Banaszczyk's Lower Euclidean Transference Bound**: for the standard integer
lattice `ℤ^m` (`stdEuclideanLattice m`), every index `j` attains exact product `1` (which also
witnesses sharpness of the upper bound `m` in dimension `m = 1`). -/
theorem successiveMin_mul_successiveMin_dual_rev_stdEuclideanLattice_euclideanUnitBall (m : ℕ)
    (j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) :
    successiveMin (stdEuclideanLattice m) (ConvexBody.euclideanUnitBall m) j *
      successiveMin (dual (stdEuclideanLattice m)) (ConvexBody.euclideanUnitBall m) j.rev = 1 := by
  rw [successiveMin_stdEuclideanLattice_euclideanUnitBall,
    successiveMin_dual_stdEuclideanLattice_euclideanUnitBall, mul_one]

end BanaszczykTransference

end ZLattice
