module

public import PaperLib.Geometry.SpherePacking.BlichfeldtCounting
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Real-Part Lattice Poisson Summation and the Cohn–Elkies Linear Programming Bound

Real-valued Schwartz functions embedded into complex Schwartz space, real-part Poisson summation
over full Euclidean lattices, the Cohn–Elkies linear programming upper bound on inverse lattice
covolume, the minimal-norm `1` lattice predicate `ZLattice.IsUnitMinNorm`, and the exact density
bridge to `EuclideanGeometry.latticePackingDensity` with an explicit Gaussian difference witness in
every positive dimension.

## Main declarations

- **Real-to-complex Schwartz embedding and real Gaussians (`SchwartzMap`)**:
  `SchwartzMap.ofRealSchwartz`, `SchwartzMap.ofRealSchwartz_def`,
  `SchwartzMap.ofRealSchwartz_apply`, `SchwartzMap.fourier_ofRealSchwartz_zero`,
  `SchwartzMap.fourier_ofRealSchwartz_zero_re`, `SchwartzMap.fourier_ofRealSchwartz_zero_im`,
  `SchwartzMap.realGaussian`, `SchwartzMap.realGaussian_def`, `SchwartzMap.realGaussian_apply`,
  `SchwartzMap.ofRealSchwartz_realGaussian`, `SchwartzMap.fourier_ofRealSchwartz_realGaussian`,
  `SchwartzMap.fourier_ofRealSchwartz_realGaussian_re`.
- **Real-part lattice Poisson summation & Cohn–Elkies covolume bound (`ZLattice`)**:
  `ZLattice.summable_real_schwartz`, `ZLattice.summable_abs_real_schwartz`,
  `ZLattice.summable_dual_re_fourier`, `ZLattice.tsum_real_schwartz_eq_covolume_inv_mul_tsum_dual`,
  `ZLattice.covolume_inv_mul_fourier_zero_le_tsum`,
  `ZLattice.covolume_inv_mul_fourier_zero_le_tsum_of_complexOrder`,
  `ZLattice.tsum_real_schwartz_eq_add_tsum_ne_zero`, `ZLattice.covolume_inv_le_of_cohnElkies`.
- **Unit minimal-norm lattices (`ZLattice`)**:
  `ZLattice.IsUnitMinNorm`, `ZLattice.isUnitMinNorm_def`, `ZLattice.isUnitMinNorm_iff`,
  `ZLattice.IsUnitMinNorm.exists_norm_eq_one`, `ZLattice.IsUnitMinNorm.norm_ge_one`,
  `ZLattice.IsUnitMinNorm.isLeast_norm`, `ZLattice.isUnitMinNorm_span_orthonormalBasis`.
- **Unit-ball volume, packing density bridge, and Cohn–Elkies witness (`EuclideanGeometry`)**:
  `EuclideanGeometry.unitBallVolume`, `EuclideanGeometry.unitBallVolume_def`,
  `EuclideanGeometry.unitBallVolume_pos`,
  `EuclideanGeometry.volume_real_unitBall_eq_unitBallVolume`,
  `EuclideanGeometry.latticePackingDensity_eq_unitBallVolume_div_two_pow_mul_sSup`,
  `EuclideanGeometry.latticePackingDensity_le_of_cohnElkies`,
  `EuclideanGeometry.cohnElkiesGaussianWitness`,
  `EuclideanGeometry.cohnElkiesGaussianWitness_def`,
  `EuclideanGeometry.cohnElkiesGaussianWitness_apply`,
  `EuclideanGeometry.exists_cohnElkies_schwartz_witness`.

## References

* Nina Zubrilina, *Improved lattice-packing bounds in small dimensions*, arXiv:2610.35830 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Module
open scoped FourierTransform RealInnerProductSpace SchwartzMap

/-! ### 1. Real-to-complex Schwartz embedding and zero-frequency real integral -/

namespace SchwartzMap

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embed a real-valued Schwartz function `h : 𝓢(E, ℝ)` into `𝓢(E, ℂ)` via `Complex.ofRealCLM`. -/
noncomputable def ofRealSchwartz (h : 𝓢(E, ℝ)) : 𝓢(E, ℂ) :=
  h.postcompCLM Complex.ofRealCLM

/-- Definitional unfolding of `SchwartzMap.ofRealSchwartz`. -/
theorem ofRealSchwartz_def (h : 𝓢(E, ℝ)) :
    h.ofRealSchwartz = h.postcompCLM Complex.ofRealCLM := rfl

@[simp, grind =]
theorem ofRealSchwartz_apply (h : 𝓢(E, ℝ)) (x : E) :
    h.ofRealSchwartz x = (h x : ℂ) := rfl

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real-valued Schwartz Gaussian `x ↦ exp (-b * ‖x‖ ^ 2)` on a real inner product space, for
`0 < b`. -/
noncomputable def realGaussian {b : ℝ} (hb : 0 < b) : 𝓢(E, ℝ) :=
  (SchwartzMap.gaussian (V := E) (b := (b : ℂ)) (by simpa using hb)).postcompCLM Complex.reCLM

/-- Definitional unfolding of `SchwartzMap.realGaussian`. -/
theorem realGaussian_def {b : ℝ} (hb : 0 < b) :
    realGaussian (E := E) hb =
      (SchwartzMap.gaussian (V := E) (b := (b : ℂ)) (by simpa using hb)).postcompCLM
        Complex.reCLM := rfl

@[simp, grind =]
theorem realGaussian_apply {b : ℝ} (hb : 0 < b) (x : E) :
    realGaussian hb x = Real.exp (-b * ‖x‖ ^ 2) := by
  simp only [realGaussian_def, postcompCLM_apply, Complex.reCLM_apply, gaussian_apply]
  have hexp : (-((b : ℂ)) * (‖x‖ : ℂ) ^ 2) = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Complexifying `SchwartzMap.realGaussian hb` recovers `SchwartzMap.gaussian`. -/
theorem ofRealSchwartz_realGaussian {b : ℝ} (hb : 0 < b) :
    (realGaussian (E := E) hb).ofRealSchwartz =
      SchwartzMap.gaussian (V := E) (b := (b : ℂ)) (by simpa using hb) := by
  ext x
  simp only [ofRealSchwartz_apply, realGaussian_apply, gaussian_apply, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At frequency `0`, the Fourier transform of `h.ofRealSchwartz` equals the real Bochner integral
of `h` coerced to `ℂ`. -/
theorem fourier_ofRealSchwartz_zero (h : 𝓢(E, ℝ)) :
    𝓕 (h.ofRealSchwartz : E → ℂ) 0 = ((∫ x : E, h x : ℝ) : ℂ) := by
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, ofRealSchwartz_apply,
    integral_complex_ofReal]

/-- The real part of `𝓕 h.ofRealSchwartz 0` equals `∫ x, h x`. -/
@[simp]
theorem fourier_ofRealSchwartz_zero_re (h : 𝓢(E, ℝ)) :
    (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re = ∫ x : E, h x := by
  rw [fourier_ofRealSchwartz_zero, Complex.ofReal_re]

/-- The imaginary part of `𝓕 h.ofRealSchwartz 0` vanishes. -/
@[simp]
theorem fourier_ofRealSchwartz_zero_im (h : 𝓢(E, ℝ)) :
    (𝓕 (h.ofRealSchwartz : E → ℂ) 0).im = 0 := by
  rw [fourier_ofRealSchwartz_zero, Complex.ofReal_im]

/-- Exact Fourier transform of `realGaussian hb`: it is purely real and equals
`(π / b) ^ (finrank ℝ E / 2) * exp (-π ^ 2 * ‖y‖ ^ 2 / b)`. -/
theorem fourier_ofRealSchwartz_realGaussian {b : ℝ} (hb : 0 < b) (y : E) :
    𝓕 ((realGaussian (E := E) hb).ofRealSchwartz : E → ℂ) y =
      (((Real.pi / b) ^ ((finrank ℝ E : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / b) : ℝ) : ℂ) := by
  have hb' : 0 < ((b : ℂ)).re := by simpa using hb
  rw [ofRealSchwartz_realGaussian, coe_gaussian hb', fourier_gaussian_innerProductSpace hb' y]
  have hdiv : (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) := by push_cast; rfl
  have hexp1 : ((finrank ℝ E : ℂ) / 2 : ℂ) = (((finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hexp2 : (-(Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 / (b : ℂ)) =
      ((-Real.pi ^ 2 * ‖y‖ ^ 2 / b : ℝ) : ℂ) := by push_cast; ring
  rw [hdiv, hexp1, ← Complex.ofReal_cpow (div_pos Real.pi_pos hb).le, hexp2,
    ← Complex.ofReal_exp, Complex.ofReal_mul]

/-- Real part of the Fourier transform of `realGaussian hb` at frequency `y`. -/
theorem fourier_ofRealSchwartz_realGaussian_re {b : ℝ} (hb : 0 < b) (y : E) :
    (𝓕 ((realGaussian (E := E) hb).ofRealSchwartz : E → ℂ) y).re =
      (Real.pi / b) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / b) := by
  rw [fourier_ofRealSchwartz_realGaussian hb y, Complex.ofReal_re]

end InnerProductSpace

end SchwartzMap

/-! ### 2. Real-part lattice Poisson summation and Cohn–Elkies covolume bound -/

namespace ZLattice

section SummableLeft

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A real-valued Schwartz function is absolutely summable over any discrete `ℤ`-submodule `L` of a
finite-dimensional real normed space. -/
theorem summable_abs_real_schwartz (L : Submodule ℤ E) [DiscreteTopology L] (h : 𝓢(E, ℝ)) :
    Summable (fun ℓ : L ↦ |h (ℓ : E)|) := by
  simpa [zero_add, Real.norm_eq_abs] using ZLattice.summable_norm_poisson_left L h 0

/-- A real-valued Schwartz function is summable over any discrete `ℤ`-submodule `L` of a
finite-dimensional real normed space. -/
theorem summable_real_schwartz (L : Submodule ℤ E) [DiscreteTopology L] (h : 𝓢(E, ℝ)) :
    Summable (fun ℓ : L ↦ h (ℓ : E)) :=
  (summable_abs_real_schwartz L h).of_abs

/-- Splitting off the zero vector from the lattice sum of a real-valued Schwartz function. -/
theorem tsum_real_schwartz_eq_add_tsum_ne_zero (L : Submodule ℤ E) [DiscreteTopology L]
    (h : 𝓢(E, ℝ)) :
    (∑' ℓ : L, h (ℓ : E)) = h 0 + ∑' ℓ : {x : L // x ≠ 0}, h ((ℓ : L) : E) := by
  classical
  rw [(summable_real_schwartz L h).tsum_eq_add_tsum_ite (0 : L), Submodule.coe_zero]
  congr 1
  have hsub := tsum_subtype {x : L | x ≠ 0} (fun ℓ : L ↦ h (ℓ : E))
  refine Eq.trans ?_ hsub.symm
  refine tsum_congr fun ℓ ↦ ?_
  by_cases hℓ : ℓ = 0 <;> simp [Set.indicator, hℓ]

end SummableLeft

section PoissonAndCohnElkies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The real parts of the Fourier transform of `h.ofRealSchwartz` are summable over the dual
lattice `ZLattice.dual L` of a full lattice `L`. -/
theorem summable_dual_re_fourier (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : 𝓢(E, ℝ)) :
    Summable (fun m : ZLattice.dual L ↦ (𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)).re) := by
  have hsum : Summable (fun m : ZLattice.dual L ↦ 𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)) := by
    simpa [inner_zero_left] using ZLattice.summable_poisson_right L h.ofRealSchwartz 0
  exact Complex.reCLM.summable hsum

/-- **Real-Part Lattice Poisson Summation Formula**: for a full lattice `L` in a finite-dimensional
real inner product space `E` and a real-valued Schwartz function `h : 𝓢(E, ℝ)`,
`∑' ℓ : L, h ℓ = (covolume L)⁻¹ * ∑' m : dual L, (𝓕 h.ofRealSchwartz m).re`. -/
theorem tsum_real_schwartz_eq_covolume_inv_mul_tsum_dual (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h : 𝓢(E, ℝ)) :
    (∑' ℓ : L, h (ℓ : E)) =
      (ZLattice.covolume L)⁻¹ *
        ∑' m : ZLattice.dual L, (𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)).re := by
  have hleft : Summable (fun ℓ : L ↦ h.ofRealSchwartz (ℓ : E)) := by
    simpa [zero_add] using ZLattice.summable_poisson_left L h.ofRealSchwartz 0
  have hright : Summable (fun m : ZLattice.dual L ↦ 𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)) := by
    simpa [inner_zero_left] using ZLattice.summable_poisson_right L h.ofRealSchwartz 0
  have hpoisson := SchwartzMap.tsum_eq_tsum_dual_fourier h.ofRealSchwartz L 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hpoisson
  have hre := congrArg Complex.reCLM hpoisson
  rw [Complex.reCLM.map_tsum hleft] at hre
  have hcov : (ZLattice.covolume L : ℂ)⁻¹ *
      (∑' m : ZLattice.dual L, 𝓕 (h.ofRealSchwartz : E → ℂ) (m : E)) =
      (ZLattice.covolume L)⁻¹ •
        ∑' m : ZLattice.dual L, 𝓕 (h.ofRealSchwartz : E → ℂ) (m : E) := by
    rw [Complex.real_smul, Complex.ofReal_inv]
  rw [hcov, ContinuousLinearMap.map_smul, smul_eq_mul, Complex.reCLM.map_tsum hright] at hre
  simpa only [Complex.reCLM_apply, SchwartzMap.ofRealSchwartz_apply, Complex.ofReal_re] using hre

/-- If the real part of `𝓕 h.ofRealSchwartz` is nonnegative everywhere, dropping all nonzero dual
lattice vectors yields `(covolume L)⁻¹ * (𝓕 h.ofRealSchwartz 0).re ≤ ∑' ℓ : L, h ℓ`. -/
theorem covolume_inv_mul_fourier_zero_le_tsum (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {h : 𝓢(E, ℝ)}
    (h_nonneg : ∀ y : E, 0 ≤ (𝓕 (h.ofRealSchwartz : E → ℂ) y).re) :
    (ZLattice.covolume L)⁻¹ * (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re ≤ ∑' ℓ : L, h (ℓ : E) := by
  rw [tsum_real_schwartz_eq_covolume_inv_mul_tsum_dual L h]
  have hcov_nonneg : 0 ≤ (ZLattice.covolume L)⁻¹ :=
    inv_nonneg.mpr (ZLattice.covolume_pos L volume).le
  refine mul_le_mul_of_nonneg_left ?_ hcov_nonneg
  have h0 := (summable_dual_re_fourier L h).le_tsum (0 : ZLattice.dual L)
    (fun m _ ↦ h_nonneg (m : E))
  simpa only [Submodule.coe_zero] using h0

open scoped ComplexOrder in
/-- Complex-order variant of `ZLattice.covolume_inv_mul_fourier_zero_le_tsum` assuming
`(0 : ℂ) ≤ 𝓕 h.ofRealSchwartz y` for every `y : E`. -/
theorem covolume_inv_mul_fourier_zero_le_tsum_of_complexOrder (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {h : 𝓢(E, ℝ)}
    (h_nonneg : ∀ y : E, (0 : ℂ) ≤ 𝓕 (h.ofRealSchwartz : E → ℂ) y) :
    (ZLattice.covolume L)⁻¹ * (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re ≤ ∑' ℓ : L, h (ℓ : E) :=
  covolume_inv_mul_fourier_zero_le_tsum L fun y ↦ by
    have hy := (Complex.le_def.mp (h_nonneg y)).1
    simpa only [Complex.zero_re] using hy

/-- **Cohn–Elkies Lattice Covolume Bound**: if every nonzero vector of a full lattice `L` in `E`
has norm at least `r`, and `h : 𝓢(E, ℝ)` satisfies `0 ≤ (𝓕 h.ofRealSchwartz y).re` for all `y`,
`0 < (𝓕 h.ofRealSchwartz 0).re`, and `h x ≤ 0` whenever `r ≤ ‖x‖`, then
`(covolume L)⁻¹ ≤ h 0 / (𝓕 h.ofRealSchwartz 0).re`. -/
theorem covolume_inv_le_of_cohnElkies (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℝ} (hL : ∀ v ∈ L, v ≠ 0 → r ≤ ‖v‖) {h : 𝓢(E, ℝ)}
    (h_nonneg : ∀ y : E, 0 ≤ (𝓕 (h.ofRealSchwartz : E → ℂ) y).re)
    (h_pos : 0 < (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re)
    (h_nonpos : ∀ x : E, r ≤ ‖x‖ → h x ≤ 0) :
    (ZLattice.covolume L)⁻¹ ≤ h 0 / (𝓕 (h.ofRealSchwartz : E → ℂ) 0).re := by
  rw [le_div_iff₀ h_pos]
  have hlower := covolume_inv_mul_fourier_zero_le_tsum L h_nonneg
  rw [tsum_real_schwartz_eq_add_tsum_ne_zero L h] at hlower
  have htail : (∑' ℓ : {x : L // x ≠ 0}, h ((ℓ : L) : E)) ≤ 0 :=
    tsum_nonpos fun ℓ ↦ h_nonpos ((ℓ : L) : E) <|
      hL ((ℓ : L) : E) ℓ.val.property (Submodule.coe_eq_zero.not.mpr ℓ.property)
  linarith

end PoissonAndCohnElkies

/-! ### 3. Lattices of minimal nonzero norm `1` -/

section IsUnitMinNorm

/-- A `ℤ`-submodule `L` of a seminormed group `E` has minimal nonzero norm `1` if `L` contains a
vector of norm `1` and every nonzero vector of `L` has norm at least `1`. -/
def IsUnitMinNorm {E : Type*} [SeminormedAddCommGroup E] (L : Submodule ℤ E) : Prop :=
  (∃ v ∈ L, ‖v‖ = 1) ∧ ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖

/-- Definitional unfolding of `ZLattice.IsUnitMinNorm`. -/
theorem isUnitMinNorm_def {E : Type*} [SeminormedAddCommGroup E] (L : Submodule ℤ E) :
    IsUnitMinNorm L = ((∃ v ∈ L, ‖v‖ = 1) ∧ ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖) := rfl

@[simp, grind =]
theorem isUnitMinNorm_iff {E : Type*} [SeminormedAddCommGroup E] {L : Submodule ℤ E} :
    IsUnitMinNorm L ↔ (∃ v ∈ L, ‖v‖ = 1) ∧ ∀ v ∈ L, v ≠ 0 → 1 ≤ ‖v‖ := Iff.rfl

/-- A lattice satisfying `IsUnitMinNorm` contains a vector of norm `1`. -/
theorem IsUnitMinNorm.exists_norm_eq_one {E : Type*} [SeminormedAddCommGroup E]
    {L : Submodule ℤ E} (h : IsUnitMinNorm L) : ∃ v ∈ L, ‖v‖ = 1 :=
  h.1

/-- Every nonzero vector in a lattice satisfying `IsUnitMinNorm` has norm at least `1`. -/
theorem IsUnitMinNorm.norm_ge_one {E : Type*} [SeminormedAddCommGroup E]
    {L : Submodule ℤ E} (h : IsUnitMinNorm L) {v : E} (hv : v ∈ L) (hv0 : v ≠ 0) : 1 ≤ ‖v‖ :=
  h.2 v hv hv0

/-- If `IsUnitMinNorm L`, then `1` is the least norm among all nonzero vectors of `L`. -/
theorem IsUnitMinNorm.isLeast_norm {E : Type*} [SeminormedAddCommGroup E]
    {L : Submodule ℤ E} (h : IsUnitMinNorm L) :
    IsLeast {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ = r} 1 := by
  obtain ⟨v₀, hv₀L, hv₀1⟩ := h.exists_norm_eq_one
  have hv₀_ne : v₀ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hv₀1
    norm_num at hv₀1
  refine ⟨⟨v₀, hv₀L, hv₀_ne, hv₀1⟩, ?_⟩
  rintro r ⟨v, hvL, hv0, rfl⟩
  exact h.norm_ge_one hvL hv0

/-- The `ℤ`-span of any nonempty finite orthonormal basis `b` of `E` satisfies `IsUnitMinNorm`. -/
theorem isUnitMinNorm_span_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι] (b : OrthonormalBasis ι ℝ E) :
    IsUnitMinNorm (Submodule.span ℤ (Set.range b)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨b i₀, Submodule.subset_span ⟨i₀, rfl⟩, b.orthonormal.1 i₀⟩, fun v hv hv0 ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  obtain ⟨j, hj⟩ : ∃ j : ι, z j ≠ 0 := by
    by_contra! hall
    exact hv0 (by simp [hall])
  classical
  have hrepr : b.repr (∑ i : ι, z i • b i) j = (z j : ℝ) := by
    rw [b.repr_apply_apply, inner_sum]
    have hterm : ∀ i : ι, ⟪b j, z i • b i⟫ = if i = j then (z j : ℝ) else 0 := by
      intro i
      rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      · rw [ite_eq_right hij, b.orthonormal.2 (Ne.symm hij), mul_zero]
    simp [hterm]
  have hone : (1 : ℝ) ≤ |(z j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hj
  have hcoord := PiLp.norm_apply_le (b.repr (∑ i : ι, z i • b i)) j
  rw [hrepr, Real.norm_eq_abs, b.repr.norm_map] at hcoord
  exact hone.trans hcoord

end IsUnitMinNorm

end ZLattice

/-! ### 4. Unit-ball volume, packing density bridge, and Cohn–Elkies witness -/

namespace EuclideanGeometry

open scoped Pointwise

/-- Volume of the unit Euclidean ball in `ℝ^n`: `π ^ (n / 2) / Γ(n / 2 + 1)`. -/
noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Definitional unfolding of `EuclideanGeometry.unitBallVolume`. -/
theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := rfl

/-- For every `n : ℕ`, `unitBallVolume n` is strictly positive. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n :=
  div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- The real Lebesgue volume of the open unit ball in `EuclideanSpace ℝ (Fin n)` equals
`unitBallVolume n`. -/
theorem volume_real_unitBall_eq_unitBallVolume (n : ℕ) :
    MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      unitBallVolume n := by
  cases n with
  | zero =>
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]
    have hvol : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet]
      simp [MeasureTheory.volume_pi]
    rw [hball, MeasureTheory.measureReal_def, hvol, ENNReal.toReal_one, unitBallVolume_def]
    simp
  | succ m =>
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
      unitBallVolume_def]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    ring_nf

private theorem unitMinNorm_covolume_inv_nonempty {n : ℕ} (hn : 1 ≤ n) :
    {ρ : ℝ |
      ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
        (_ : IsZLattice ℝ L),
        ZLattice.IsUnitMinNorm L ∧ ρ = (ZLattice.covolume L)⁻¹}.Nonempty := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let L := Submodule.span ℤ (Set.range o.toBasis)
  have hL : ZLattice.IsUnitMinNorm L := by
    dsimp only [L]
    rw [o.coe_toBasis]
    exact ZLattice.isUnitMinNorm_span_orthonormalBasis o
  exact ⟨(ZLattice.covolume L)⁻¹, L, inferInstance, inferInstance, hL, rfl⟩

private theorem mul_covolume_inv_mem_packingDensity_set {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : ZLattice.IsUnitMinNorm L) :
    unitBallVolume n / (2 : ℝ) ^ n * (ZLattice.covolume L)⁻¹ ∈
      {ρ : ℝ | ∃ v : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        IsSpherePacking 1 (Submodule.span ℤ (Set.range v) : Set (EuclideanSpace ℝ (Fin n))) ∧
          ρ = MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) /
            MeasureTheory.volume.real (ZSpan.fundamentalDomain v)} := by
  let b₀ := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  let b : Module.Basis (Fin n) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let B : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b.ofZLatticeBasis ℝ L
  have hB_span : Submodule.span ℤ (Set.range B) = L := b.ofZLatticeBasis_span ℝ L
  have hB_cov : ZLattice.covolume L = MeasureTheory.volume.real (ZSpan.fundamentalDomain B) :=
    ZLattice.covolume_eq_measure_fundamentalDomain L MeasureTheory.volume
      (ZLattice.isAddFundamentalDomain b MeasureTheory.volume)
  let v := B.unitsSMul fun _ ↦ Units.mk0 (2 : ℝ) two_ne_zero
  refine ⟨v, ?_, ?_⟩
  · rw [isSpherePacking_iff]
    refine ⟨zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
    have hmem : ∀ w ∈ Submodule.span ℤ (Set.range v), ∃ u ∈ L, w = (2 : ℝ) • u := by
      intro w hw
      rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hw with ⟨z, rfl⟩
      refine ⟨∑ i, z i • B i, ?_, ?_⟩
      · rw [← hB_span]
        exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z, rfl⟩
      · simp only [v, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
          Finset.smul_sum, smul_comm (2 : ℝ)]
    obtain ⟨u₁, hu₁, rfl⟩ := hmem x hx
    obtain ⟨u₂, hu₂, rfl⟩ := hmem y hy
    have hne : u₁ - u₂ ≠ 0 := fun h0 ↦ hxy (by rw [sub_eq_zero.mp h0])
    have hge : 1 ≤ ‖u₁ - u₂‖ := hL.norm_ge_one (L.sub_mem hu₁ hu₂) hne
    dsimp only
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  · rw [volume_real_unitBall_eq_unitBallVolume,
      volume_real_zspan_fundamentalDomain_smul B zero_lt_two, ← hB_cov]
    ring

/-- **Exact Lattice Sphere-Packing Density Bridge**: in dimension `n ≥ 1`,
`EuclideanGeometry.latticePackingDensity n` equals `unitBallVolume n / 2 ^ n` times the supremum
of `(ZLattice.covolume L)⁻¹` over all full discrete lattices `L` in `ℝ^n` of minimal nonzero norm
`1`. -/
theorem latticePackingDensity_eq_unitBallVolume_div_two_pow_mul_sSup {n : ℕ} (hn : 1 ≤ n) :
    latticePackingDensity n =
      unitBallVolume n / (2 : ℝ) ^ n *
        sSup {ρ : ℝ |
          ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
            (_ : IsZLattice ℝ L),
            ZLattice.IsUnitMinNorm L ∧ ρ = (ZLattice.covolume L)⁻¹} := by
  set c : ℝ := unitBallVolume n / (2 : ℝ) ^ n
  have hc_pos : 0 < c := div_pos (unitBallVolume_pos n) (by positivity)
  set S₂ : Set ℝ := {ρ : ℝ |
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L),
      ZLattice.IsUnitMinNorm L ∧ ρ = (ZLattice.covolume L)⁻¹}
  have hS₂_ne : S₂.Nonempty := unitMinNorm_covolume_inv_nonempty hn
  have hS₂_le : ∀ ρ ∈ S₂, c * ρ ≤ latticePackingDensity n := by
    rintro _ ⟨L, hd, hz, hL, rfl⟩
    obtain ⟨v, hv, heq⟩ := mul_covolume_inv_mem_packingDensity_set L hL
    rw [heq]
    exact unitBall_div_fundamentalDomain_le_latticePackingDensity v hv
  have hS₂_bdd : BddAbove S₂ := ⟨latticePackingDensity n / c, fun ρ hρ ↦
    (le_div_iff₀' hc_pos).mpr (hS₂_le ρ hρ)⟩
  refine le_antisymm ?_ ?_
  · rw [latticePackingDensity_def]
    refine Real.sSup_le (fun d hd ↦ ?_) (mul_nonneg hc_pos.le
      (Real.sSup_nonneg fun _ ⟨L, hd, hz, _, hρ⟩ ↦
        hρ ▸ inv_nonneg.mpr (ZLattice.covolume_pos L MeasureTheory.volume).le))
    rcases hd with ⟨v, hv, rfl⟩
    let Λ := Submodule.span ℤ (Set.range v)
    have hΛ_ne_bot : Λ ≠ ⊥ := by
      intro hbot
      have hmem : v ⟨0, hn⟩ ∈ Λ := Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact v.ne_zero ⟨0, hn⟩ hmem
    obtain ⟨u₀, hu₀Λ, hu₀0, hu₀_min⟩ := Submodule.exists_norm_le_of_ne_bot Λ hΛ_ne_bot
    set μ₁ : ℝ := ‖u₀‖
    have hμ₁_ge_two : 2 ≤ μ₁ := by
      have hd0 := hv.dist_le hu₀Λ (Submodule.zero_mem Λ) hu₀0
      simpa [μ₁, dist_zero_right] using hd0
    have hμ₁_pos : 0 < μ₁ := by linarith
    have hμ₁_inv_ne : μ₁⁻¹ ≠ 0 := inv_ne_zero hμ₁_pos.ne'
    have : NeZero μ₁⁻¹ := ⟨hμ₁_inv_ne⟩
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := μ₁⁻¹ • Λ
    have hL_unit : ZLattice.IsUnitMinNorm L := by
      refine ⟨⟨μ₁⁻¹ • u₀, Submodule.smul_mem_pointwise_smul u₀ μ₁⁻¹ Λ hu₀Λ, ?_⟩,
        fun y hy hy0 ↦ ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₁_pos.le),
          inv_mul_cancel₀ hμ₁_pos.ne']
      · obtain ⟨w, hwΛ, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y μ₁⁻¹ Λ).mp hy
        have hw0 : w ≠ 0 := fun h ↦ hy0 (by simp [h])
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₁_pos.le),
          ← div_eq_inv_mul, one_le_div hμ₁_pos]
        exact hu₀_min w hwΛ hw0
    have hL_mem : (ZLattice.covolume L)⁻¹ ∈ S₂ := ⟨L, inferInstance, inferInstance, hL_unit, rfl⟩
    have hΛ_cov : ZLattice.covolume Λ = MeasureTheory.volume.real (ZSpan.fundamentalDomain v) :=
      ZLattice.covolume_eq_measure_fundamentalDomain Λ MeasureTheory.volume
        (ZSpan.isAddFundamentalDomain v MeasureTheory.volume)
    have hL_cov : ZLattice.covolume L =
        (μ₁⁻¹) ^ n * MeasureTheory.volume.real (ZSpan.fundamentalDomain v) := by
      rw [ZLattice.covolume_smul Λ MeasureTheory.volume, finrank_euclideanSpace_fin,
        abs_of_nonneg (inv_nonneg.mpr hμ₁_pos.le), hΛ_cov]
    have hdom_pos : 0 < MeasureTheory.volume.real (ZSpan.fundamentalDomain v) :=
      ENNReal.toReal_pos (volume_pos_zspan_fundamentalDomain v).ne'
        (volume_lt_top_zspan_fundamentalDomain v).ne
    have hpow_le : (2 : ℝ) ^ n ≤ μ₁ ^ n := pow_le_pow_left₀ zero_le_two hμ₁_ge_two n
    calc MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) /
          MeasureTheory.volume.real (ZSpan.fundamentalDomain v)
        = unitBallVolume n * (MeasureTheory.volume.real (ZSpan.fundamentalDomain v))⁻¹ := by
          rw [volume_real_unitBall_eq_unitBallVolume, div_eq_mul_inv]
      _ ≤ c * (μ₁ ^ n * (MeasureTheory.volume.real (ZSpan.fundamentalDomain v))⁻¹) := by
          dsimp only [c]
          rw [div_mul_eq_mul_div, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (unitBallVolume_pos n).le
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hdom_pos.le)
      _ = c * (ZLattice.covolume L)⁻¹ := by
          rw [hL_cov, mul_inv, inv_pow, inv_inv]
      _ ≤ c * sSup S₂ := mul_le_mul_of_nonneg_left (le_csSup hS₂_bdd hL_mem) hc_pos.le
  · rw [← le_div_iff₀' hc_pos]
    exact csSup_le hS₂_ne fun ρ hρ ↦ (le_div_iff₀' hc_pos).mpr (hS₂_le ρ hρ)

/-- **Cohn–Elkies Lattice Packing Density Bound**: in dimension `n ≥ 1`, if a real-valued Schwartz
function `h : 𝓢(ℝ^n, ℝ)` satisfies `0 ≤ (𝓕 h.ofRealSchwartz y).re` for all `y`,
`0 < (𝓕 h.ofRealSchwartz 0).re`, and `h x ≤ 0` for `1 ≤ ‖x‖`, then
`latticePackingDensity n ≤ unitBallVolume n / 2 ^ n * (h 0 / (𝓕 h.ofRealSchwartz 0).re)`. -/
theorem latticePackingDensity_le_of_cohnElkies {n : ℕ} (hn : 1 ≤ n)
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (h_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      0 ≤ (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y).re)
    (h_pos : 0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re)
    (h_nonpos : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → h x ≤ 0) :
    latticePackingDensity n ≤
      unitBallVolume n / (2 : ℝ) ^ n *
        (h 0 / (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) := by
  rw [latticePackingDensity_eq_unitBallVolume_div_two_pow_mul_sSup hn]
  have hc_nonneg : 0 ≤ unitBallVolume n / (2 : ℝ) ^ n :=
    div_nonneg (unitBallVolume_pos n).le (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
  refine csSup_le (unitMinNorm_covolume_inv_nonempty hn) ?_
  rintro _ ⟨L, hd, hz, hL, rfl⟩
  exact ZLattice.covolume_inv_le_of_cohnElkies L (fun v hv hv0 ↦ hL.norm_ge_one hv hv0)
    h_nonneg h_pos h_nonpos

/-- Explicit difference-of-Gaussians Cohn–Elkies Schwartz test function in dimension `n ≥ 1`:
`h(x) = exp(n) * exp(-2 n ‖x‖^2) - exp(-n ‖x‖^2)`. -/
noncomputable def cohnElkiesGaussianWitness {n : ℕ} (hn : 1 ≤ n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  Real.exp (n : ℝ) •
      SchwartzMap.realGaussian (E := EuclideanSpace ℝ (Fin n)) (b := 2 * (n : ℝ))
        (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity) -
    SchwartzMap.realGaussian (E := EuclideanSpace ℝ (Fin n)) (b := (n : ℝ))
      (Nat.cast_pos.mpr hn)

/-- Definitional unfolding of `EuclideanGeometry.cohnElkiesGaussianWitness`. -/
theorem cohnElkiesGaussianWitness_def {n : ℕ} (hn : 1 ≤ n) :
    cohnElkiesGaussianWitness hn =
      Real.exp (n : ℝ) •
          SchwartzMap.realGaussian (E := EuclideanSpace ℝ (Fin n)) (b := 2 * (n : ℝ))
            (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity) -
        SchwartzMap.realGaussian (E := EuclideanSpace ℝ (Fin n)) (b := (n : ℝ))
          (Nat.cast_pos.mpr hn) := rfl

@[simp, grind =]
theorem cohnElkiesGaussianWitness_apply {n : ℕ} (hn : 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    cohnElkiesGaussianWitness hn x =
      Real.exp (n : ℝ) * Real.exp (-(2 * (n : ℝ)) * ‖x‖ ^ 2) -
        Real.exp (-(n : ℝ) * ‖x‖ ^ 2) := by
  simp [cohnElkiesGaussianWitness_def]

private theorem two_rpow_half_lt_exp_nat {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) / 2) < Real.exp (n : ℝ) := by
  have h1 : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 : ℝ) ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h3 : (2 : ℝ) ^ n < (Real.exp 1) ^ n :=
    pow_lt_pow_left₀ h2 zero_le_two (Nat.pos_iff_ne_zero.mp hn)
  rw [Real.rpow_natCast] at h1
  rw [← Real.exp_natCast_mul, mul_one] at h3
  exact h1.trans_lt h3

private theorem fourier_cohnElkiesGaussianWitness_eq {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((cohnElkiesGaussianWitness hn).ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((Real.pi / (2 * (n : ℝ))) ^ ((n : ℝ) / 2) *
        (Real.exp (n : ℝ) * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / (2 * (n : ℝ))) -
          (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / (n : ℝ))) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  let g₁ := SchwartzMap.realGaussian (E := EuclideanSpace ℝ (Fin n)) (b := 2 * (n : ℝ)) h2n_pos
  let g₂ := SchwartzMap.realGaussian (E := EuclideanSpace ℝ (Fin n)) (b := (n : ℝ)) hn_pos
  have hlin : (cohnElkiesGaussianWitness hn).ofRealSchwartz =
      (Real.exp (n : ℝ) : ℂ) • g₁.ofRealSchwartz - g₂.ofRealSchwartz := by
    ext x
    simp [cohnElkiesGaussianWitness_apply, g₁, g₂]
  rw [hlin, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub,
    map_smul, sub_apply, smul_apply,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourierTransformCLM_apply,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    SchwartzMap.fourier_ofRealSchwartz_realGaussian h2n_pos y,
    SchwartzMap.fourier_ofRealSchwartz_realGaussian hn_pos y, finrank_euclideanSpace_fin]
  have hsplit : (Real.pi / (n : ℝ)) ^ ((n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (Real.pi / (2 * (n : ℝ))) ^ ((n : ℝ) / 2) := by
    have hmul : Real.pi / (n : ℝ) = 2 * (Real.pi / (2 * (n : ℝ))) := by field_simp
    rw [hmul, Real.mul_rpow zero_le_two (div_pos Real.pi_pos h2n_pos).le]
  rw [hsplit]
  push_cast
  ring

open scoped ComplexOrder in
/-- **Joint Cohn–Elkies Non-Vacuity Witness**: in every dimension `n ≥ 1`, the explicit Schwartz
function `cohnElkiesGaussianWitness hn` satisfies all Cohn–Elkies hypotheses (including in
`ComplexOrder`) and yields an explicit upper bound on `latticePackingDensity n`. -/
theorem exists_cohnElkies_schwartz_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      (∀ y : EuclideanSpace ℝ (Fin n),
        (0 : ℂ) ≤ 𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y) ∧
      (∀ y : EuclideanSpace ℝ (Fin n),
        0 ≤ (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y).re) ∧
      0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re ∧
      (∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → h x ≤ 0) ∧
      latticePackingDensity n ≤
        unitBallVolume n / (2 : ℝ) ^ n *
          (h 0 / (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re) := by
  let h := cohnElkiesGaussianWitness hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * n := by positivity
  have hlt := two_rpow_half_lt_exp_nat hn
  have h_cpx_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      (0 : ℂ) ≤ 𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y := by
    intro y
    rw [fourier_cohnElkiesGaussianWitness_eq hn y, Complex.zero_le_real]
    refine mul_nonneg (Real.rpow_nonneg (div_pos Real.pi_pos h2n_pos).le _) (sub_nonneg.mpr ?_)
    have hexp_le : Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / (n : ℝ)) ≤
        Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2 / (2 * (n : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have hnum : 0 ≤ Real.pi ^ 2 * ‖y‖ ^ 2 := by positivity
      have hdiv : Real.pi ^ 2 * ‖y‖ ^ 2 / (2 * (n : ℝ)) ≤ Real.pi ^ 2 * ‖y‖ ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_left hnum hn_pos (by linarith)
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact hdiv
    exact mul_le_mul hlt.le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
  have h_re_nonneg : ∀ y : EuclideanSpace ℝ (Fin n),
      0 ≤ (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y).re := fun y ↦ by
    simpa only [Complex.zero_re] using (Complex.le_def.mp (h_cpx_nonneg y)).1
  have h_pos : 0 < (𝓕 (h.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) 0).re := by
    rw [fourier_cohnElkiesGaussianWitness_eq hn 0, Complex.ofReal_re]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos h2n_pos) _) (sub_pos.mpr hlt)
  have h_nonpos : ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ → h x ≤ 0 := by
    intro x hx
    rw [cohnElkiesGaussianWitness_apply, ← Real.exp_add, sub_nonpos, Real.exp_le_exp]
    have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    nlinarith
  exact ⟨h, h_cpx_nonneg, h_re_nonneg, h_pos, h_nonpos,
    latticePackingDensity_le_of_cohnElkies hn h_re_nonneg h_pos h_nonpos⟩

end EuclideanGeometry
