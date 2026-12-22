module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import TauCeti.Analysis.InnerProductSpace.HilbertSum

import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.GapInverse
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Approximate Eigenpairs and Spectra of Hilbert Direct Sums

This file develops two spectral tools for bounded operators on Hilbert and Banach direct sums:

1. **Approximate eigenpairs and spectral distance for self-adjoint operators**: for a bounded
   self-adjoint operator `T : H →L[ℂ] H` on a complex Hilbert space `H`, every `v ≠ 0` and `l : ℝ`
   admit a real spectral value `μ` with `|μ - l| * ‖v‖ ≤ ‖(T - (l : ℂ) • 1) v‖`
   (`IsSelfAdjoint.exists_mem_spectrum_real_mul_norm_le`). Combining this estimate with Weyl's
   discrete-spectrum theorem (`nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum`) turns any
   approximate eigenpair whose spectral neighborhood avoids `essentialSpectrum ℂ T` (e.g. outside
   `[-r, r]`) into an actual eigenvalue and nonzero eigenvector
   (`IsSelfAdjoint.exists_eigenvalue_of_approx_eigenpair`).

2. **Eigenvalues, spectrum, Fredholmness, and essential spectrum of `lp` direct sums**: for a
   uniformly bounded family `T : ∀ i, E i →L[𝕜] E i` acting via `lp.mapCLM p T hK hTK`, we record
   the coordinate-inclusion identities and Hilbert adjoint for `lp.singleContinuousLinearMap`,
   prove that invertibility and Fredholmness descend to every summand (`lp.isUnit_of_isUnit_mapCLM`,
   `lp.isFredholm_of_isFredholm_mapCLM`), deduce the spectral and essential-spectral union
   inclusions, and prove a cofinite-invertibility criterion
   (`lp.isFredholm_mapCLM_of_cofinite_isUnit`), norm-tail exclusion, and self-adjoint interval
   localization (`lp.essentialSpectrum_mapCLM_subset_Icc_of_cofinite_norm_le`).

3. **Nontriviality and sharpness witnesses**: on `ℓ²(ℕ, ℂ)`, `⊕ ((n + 1 : ℂ)⁻¹ • 1)` shows that
   `0` can lie in the essential spectrum of a direct sum of invertible summands, proving sharpness
   of the uniform inverse bound; a rank-one self-adjoint direct sum with a non-exact approximate
   eigenvector witnesses `IsSelfAdjoint.exists_eigenvalue_of_essentialSpectrum_subset_Icc`.

## Main declarations

* `IsSelfAdjoint.exists_mem_spectrum_real_mul_norm_le`,
  `IsSelfAdjoint.exists_real_mem_spectrum_dist_lt`,
  `IsSelfAdjoint.exists_real_mem_spectrum_dist_le`
* `IsSelfAdjoint.exists_nontrivial_ker_of_approx_eigenpair`,
  `IsSelfAdjoint.exists_eigenvalue_of_approx_eigenpair`,
  `IsSelfAdjoint.exists_nontrivial_ker_of_approx_eigenpair_le`,
  `IsSelfAdjoint.exists_eigenvalue_of_approx_eigenpair_le`,
  `IsSelfAdjoint.exists_eigenvalue_of_essentialSpectrum_subset_Icc`,
  `IsSelfAdjoint.exists_eigenvalue_le_of_essentialSpectrum_subset_Icc`
* `lp.norm_singleContinuousLinearMap_le`,
  `lp.adjoint_singleContinuousLinearMap`, `lp.adjoint_evalCLM`, `lp.inner_single_eq_zero_of_ne`
* `lp.hasEigenvalue_mapCLM_of_hasEigenvalue`, `lp.isUnit_of_isUnit_mapCLM`,
  `lp.spectrum_subset_spectrum_mapCLM`, `lp.iUnion_spectrum_subset_spectrum_mapCLM`
* `lp.isFredholm_of_isFredholm_mapCLM`,
  `lp.essentialSpectrum_subset_essentialSpectrum_mapCLM`,
  `lp.iUnion_essentialSpectrum_subset_essentialSpectrum_mapCLM`,
  `lp.isFredholm_mapCLM_of_cofinite_isUnit`,
  `lp.notMem_essentialSpectrum_mapCLM_of_cofinite_norm_lt`,
  `lp.essentialSpectrum_mapCLM_subset_Icc_of_cofinite_norm_le`
* `lp.exists_zero_mem_essentialSpectrum_mapCLM_of_forall_isUnit`,
  `lp.exists_approx_eigenpair_non_eigenvector_yielding_eigenvalue`
-/

public section

open scoped ENNReal InnerProduct InnerProductSpace lp

/-! ### Approximate eigenpairs and spectral distance for self-adjoint operators -/

namespace IsSelfAdjoint

section ApproxEigenpair

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H}

private lemma isSelfAdjoint_sub_ofReal_smul (hT : IsSelfAdjoint T) (l : ℝ) :
    IsSelfAdjoint (T - (l : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [isSelfAdjoint_iff, star_sub, hT.star_eq, star_smul, star_one, Complex.star_def,
    Complex.conj_ofReal]

private lemma add_mem_spectrum_real_of_mem_spectrum_sub (hT : IsSelfAdjoint T) (l x : ℝ)
    (hx : x ∈ spectrum ℝ (T - (l : ℂ) • (1 : H →L[ℂ] H))) :
    x + l ∈ spectrum ℝ T := by
  have hxC : (x : ℂ) ∈ spectrum ℂ (T - (l : ℂ) • (1 : H →L[ℂ] H)) :=
    (isSelfAdjoint_sub_ofReal_smul hT l).coe_mem_spectrum_complex.mpr hx
  have hmemC : ((x + l : ℝ) : ℂ) ∈ spectrum ℂ T := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hxC ⊢
    convert hxC using 1
    push_cast
    rw [add_smul]
    abel_nf
  exact hT.coe_mem_spectrum_complex.mp hmemC

/-- **Spectral distance attainment for a self-adjoint operator**: for any nonzero vector `v` and
real shift `l`, there is a real spectral value `μ` of `T` satisfying
`|μ - l| * ‖v‖ ≤ ‖(T - (l : ℂ) • 1) v‖`. -/
theorem exists_mem_spectrum_real_mul_norm_le (hT : IsSelfAdjoint T) (l : ℝ) {v : H} (hv : v ≠ 0) :
    ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ T ∧ |μ - l| * ‖v‖ ≤ ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ := by
  have : Nontrivial H := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨z, hz⟩ := spectrum.nonempty T
  have hneR : (spectrum ℝ T).Nonempty :=
    ⟨z.re, hT.coe_mem_spectrum_complex.mp (by rwa [← hT.mem_spectrum_eq_re hz])⟩
  obtain ⟨μ, hμ, hmin⟩ := (spectrum.isCompact ℝ T).exists_isMinOn hneR
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ |t - l|) _)
  refine ⟨μ, hT.coe_mem_spectrum_complex.mpr hμ, ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg (μ - l)) with hd0 | hdpos
  · rw [← hd0, zero_mul]
    exact norm_nonneg _
  · set A : H →L[ℂ] H := T - (l : ℂ) • (1 : H →L[ℂ] H)
    have hgap : ∀ x ∈ spectrum ℝ A, |μ - l| ≤ ‖x‖ := fun x hx ↦ by
      rw [Real.norm_eq_abs]
      simpa [add_sub_cancel_right] using hmin (add_mem_spectrum_real_of_mem_spectrum_sub hT l x hx)
    obtain ⟨hunit, hinv_le⟩ :=
      IsometricContinuousFunctionalCalculus.isUnit_and_norm_ringInverse_le (𝕜 := ℝ)
        (isSelfAdjoint_sub_ofReal_smul hT l) hdpos hgap
    have hmul : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hunit
    have hv_eq : v = Ring.inverse A (A v) := by
      simpa [mul_apply_eq_comp, one_apply_eq_self] using (DFunLike.congr_fun hmul v).symm
    have hv_le : ‖v‖ ≤ |μ - l|⁻¹ * ‖A v‖ :=
      (congrArg norm hv_eq).trans_le (((Ring.inverse A).le_opNorm (A v)).trans
        (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)))
    calc |μ - l| * ‖v‖ ≤ |μ - l| * (|μ - l|⁻¹ * ‖A v‖) :=
          mul_le_mul_of_nonneg_left hv_le hdpos.le
      _ = ‖A v‖ := by rw [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul]

/-- **Approximate eigenpair spectral localization (strict)**: if `v ≠ 0` satisfies
`‖(T - (l : ℂ) • 1) v‖ < ε * ‖v‖` for self-adjoint `T`, then `T` has a real spectral value `μ`
with `|μ - l| < ε`. -/
theorem exists_real_mem_spectrum_dist_lt (hT : IsSelfAdjoint T) {l ε : ℝ} {v : H} (hv : v ≠ 0)
    (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ < ε * ‖v‖) :
    ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ T ∧ |μ - l| < ε := by
  obtain ⟨μ, hμ, hle⟩ := hT.exists_mem_spectrum_real_mul_norm_le l hv
  exact ⟨μ, hμ, (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp (hle.trans_lt happrox)⟩

/-- **Approximate eigenpair spectral localization (non-strict)**: if `v ≠ 0` satisfies
`‖(T - (l : ℂ) • 1) v‖ ≤ ε * ‖v‖` for self-adjoint `T`, then `T` has a real spectral value `μ`
with `|μ - l| ≤ ε`. -/
theorem exists_real_mem_spectrum_dist_le (hT : IsSelfAdjoint T) {l ε : ℝ} {v : H} (hv : v ≠ 0)
    (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ ≤ ε * ‖v‖) :
    ∃ μ : ℝ, (μ : ℂ) ∈ spectrum ℂ T ∧ |μ - l| ≤ ε := by
  obtain ⟨μ, hμ, hle⟩ := hT.exists_mem_spectrum_real_mul_norm_le l hv
  exact ⟨μ, hμ, (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp (hle.trans happrox)⟩

/-- If an approximate eigenpair `(l, v)` of a self-adjoint operator `T` has residual `< ε * ‖v‖`
and no point of `(l - ε, l + ε)` lies in `essentialSpectrum ℂ T`, then `T` has a real eigenvalue
`μ` with `|μ - l| < ε` and nontrivial eigenspace `(T - (μ : ℂ) • 1).ker`. -/
theorem exists_nontrivial_ker_of_approx_eigenpair (hT : IsSelfAdjoint T) {l ε : ℝ} {v : H}
    (hv : v ≠ 0) (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ < ε * ‖v‖)
    (hdisj : ∀ μ : ℝ, |μ - l| < ε → (μ : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ T) :
    ∃ μ : ℝ, |μ - l| < ε ∧ Nontrivial (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  obtain ⟨μ, hμ_spec, hμ_dist⟩ := hT.exists_real_mem_spectrum_dist_lt hv happrox
  exact ⟨μ, hμ_dist,
    ContinuousLinearMap.nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hT
      ⟨hμ_spec, hdisj μ hμ_dist⟩⟩

/-- **Eigenvalue existence from an approximate eigenpair (strict)**: if `v ≠ 0` satisfies
`‖(T - (l : ℂ) • 1) v‖ < ε * ‖v‖` for self-adjoint `T` and `(l - ε, l + ε)` avoids
`essentialSpectrum ℂ T`, then `T` admits a real eigenvalue `μ` with `|μ - l| < ε` and a nonzero
eigenvector `u` with `T u = (μ : ℂ) • u`. -/
theorem exists_eigenvalue_of_approx_eigenpair (hT : IsSelfAdjoint T) {l ε : ℝ} {v : H} (hv : v ≠ 0)
    (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ < ε * ‖v‖)
    (hdisj : ∀ μ : ℝ, |μ - l| < ε → (μ : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ T) :
    ∃ μ : ℝ, |μ - l| < ε ∧ ∃ u : H, u ≠ 0 ∧ T u = (μ : ℂ) • u := by
  obtain ⟨μ, hμ_dist, hnt⟩ := hT.exists_nontrivial_ker_of_approx_eigenpair hv happrox hdisj
  obtain ⟨⟨u, hu_mem⟩, hu_ne⟩ := exists_ne (0 : (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker)
  exact ⟨μ, hμ_dist, u, fun hu0 ↦ hu_ne (Subtype.ext hu0),
    sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hu_mem)⟩

/-- Non-strict version of `IsSelfAdjoint.exists_nontrivial_ker_of_approx_eigenpair`: residual
`≤ ε * ‖v‖` with `[l - ε, l + ε]` disjoint from `essentialSpectrum ℂ T` produces a real
eigenvalue `μ` with `|μ - l| ≤ ε` and nontrivial eigenspace `(T - (μ : ℂ) • 1).ker`. -/
theorem exists_nontrivial_ker_of_approx_eigenpair_le (hT : IsSelfAdjoint T) {l ε : ℝ} {v : H}
    (hv : v ≠ 0) (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ ≤ ε * ‖v‖)
    (hdisj : ∀ μ : ℝ, |μ - l| ≤ ε → (μ : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ T) :
    ∃ μ : ℝ, |μ - l| ≤ ε ∧ Nontrivial (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker := by
  obtain ⟨μ, hμ_spec, hμ_dist⟩ := hT.exists_real_mem_spectrum_dist_le hv happrox
  exact ⟨μ, hμ_dist,
    ContinuousLinearMap.nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hT
      ⟨hμ_spec, hdisj μ hμ_dist⟩⟩

/-- **Eigenvalue existence from an approximate eigenpair (non-strict)**: if `v ≠ 0` satisfies
`‖(T - (l : ℂ) • 1) v‖ ≤ ε * ‖v‖` for self-adjoint `T` and `[l - ε, l + ε]` avoids
`essentialSpectrum ℂ T`, then `T` admits a real eigenvalue `μ` with `|μ - l| ≤ ε` and a nonzero
eigenvector `u` with `T u = (μ : ℂ) • u`. -/
theorem exists_eigenvalue_of_approx_eigenpair_le (hT : IsSelfAdjoint T) {l ε : ℝ} {v : H}
    (hv : v ≠ 0) (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ ≤ ε * ‖v‖)
    (hdisj : ∀ μ : ℝ, |μ - l| ≤ ε → (μ : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ T) :
    ∃ μ : ℝ, |μ - l| ≤ ε ∧ ∃ u : H, u ≠ 0 ∧ T u = (μ : ℂ) • u := by
  obtain ⟨μ, hμ_dist, hnt⟩ := hT.exists_nontrivial_ker_of_approx_eigenpair_le hv happrox hdisj
  obtain ⟨⟨u, hu_mem⟩, hu_ne⟩ := exists_ne (0 : (T - (μ : ℂ) • (1 : H →L[ℂ] H)).ker)
  exact ⟨μ, hμ_dist, u, fun hu0 ↦ hu_ne (Subtype.ext hu0),
    sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hu_mem)⟩

/-- **Interval-bound corollary (strict)**: if `essentialSpectrum ℂ T ⊆ ((↑) '' Set.Icc (-r) r)`
and `v ≠ 0` satisfies `‖(T - (l : ℂ) • 1) v‖ < ε * ‖v‖` with `r + ε ≤ |l|`, then `T` has a real
eigenvalue `μ` with `|μ - l| < ε` and a nonzero eigenvector `u`. -/
theorem exists_eigenvalue_of_essentialSpectrum_subset_Icc (hT : IsSelfAdjoint T) {r l ε : ℝ}
    {v : H} (hv : v ≠ 0)
    (hess : ContinuousLinearMap.essentialSpectrum ℂ T ⊆ ((↑) : ℝ → ℂ) '' Set.Icc (-r) r)
    (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ < ε * ‖v‖) (hgap : r + ε ≤ |l|) :
    ∃ μ : ℝ, |μ - l| < ε ∧ ∃ u : H, u ≠ 0 ∧ T u = (μ : ℂ) • u := by
  refine hT.exists_eigenvalue_of_approx_eigenpair hv happrox fun μ hμ hmem ↦ ?_
  obtain ⟨t, ht, hteq⟩ := hess hmem
  rw [Complex.ofReal_injective hteq, Set.mem_Icc, ← abs_le] at ht
  linarith [show |l| - |μ| ≤ |μ - l| by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub l μ]

/-- **Interval-bound corollary (non-strict)**: if `essentialSpectrum ℂ T ⊆ ((↑) '' Set.Icc (-r) r)`
and `v ≠ 0` satisfies `‖(T - (l : ℂ) • 1) v‖ ≤ ε * ‖v‖` with `r + ε < |l|`, then `T` has a real
eigenvalue `μ` with `|μ - l| ≤ ε` and a nonzero eigenvector `u`. -/
theorem exists_eigenvalue_le_of_essentialSpectrum_subset_Icc (hT : IsSelfAdjoint T) {r l ε : ℝ}
    {v : H} (hv : v ≠ 0)
    (hess : ContinuousLinearMap.essentialSpectrum ℂ T ⊆ ((↑) : ℝ → ℂ) '' Set.Icc (-r) r)
    (happrox : ‖(T - (l : ℂ) • (1 : H →L[ℂ] H)) v‖ ≤ ε * ‖v‖) (hgap : r + ε < |l|) :
    ∃ μ : ℝ, |μ - l| ≤ ε ∧ ∃ u : H, u ≠ 0 ∧ T u = (μ : ℂ) • u := by
  refine hT.exists_eigenvalue_of_approx_eigenpair_le hv happrox fun μ hμ hmem ↦ ?_
  obtain ⟨t, ht, hteq⟩ := hess hmem
  rw [Complex.ofReal_injective hteq, Set.mem_Icc, ← abs_le] at ht
  linarith [show |l| - |μ| ≤ |μ - l| by simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub l μ]

end ApproxEigenpair

end IsSelfAdjoint

/-! ### Coordinate inclusions, spectrum, and Fredholmness of `lp` direct sums -/

namespace lp

section SingleEval

variable {ι 𝕜 : Type*} {E F : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Evaluating a different coordinate `j ≠ i` after embedding into the `i`-th summand vanishes. -/
theorem evalCLM_comp_singleContinuousLinearMap_of_ne [DecidableEq ι] {i j : ι} (hji : j ≠ i) :
    evalCLM 𝕜 E p j ∘L singleContinuousLinearMap 𝕜 E p i = 0 := by
  ext x
  simp [Pi.single_eq_of_ne hji]

/-- The coordinate inclusion `lp.singleContinuousLinearMap` is a contraction. -/
theorem norm_singleContinuousLinearMap_le [DecidableEq ι] (i : ι) :
    ‖singleContinuousLinearMap 𝕜 E p i‖ ≤ 1 := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp [lp.norm_single hp]

/-- Coordinate evaluation `lp.evalCLM` is a contraction. -/
theorem norm_evalCLM_le (i : ι) : ‖evalCLM 𝕜 E p i‖ ≤ 1 := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa using lp.norm_apply_le_norm hp x i

/-- The direct sum `lp.mapCLM` intertwines coordinate inclusions with the `i`-th summand. -/
@[simp]
theorem mapCLM_comp_singleContinuousLinearMap [DecidableEq ι] (T : ∀ i, E i →L[𝕜] F i) {K : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) :
    mapCLM p T hK hTK ∘L singleContinuousLinearMap 𝕜 E p i =
      singleContinuousLinearMap 𝕜 F p i ∘L T i := by
  ext x j
  simp

/-- Compressing `lp.mapCLM` to the `i`-th summand recovers `T i`. -/
theorem evalCLM_comp_mapCLM_comp_singleContinuousLinearMap [DecidableEq ι]
    (T : ∀ i, E i →L[𝕜] F i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) :
    evalCLM 𝕜 F p i ∘L mapCLM p T hK hTK ∘L singleContinuousLinearMap 𝕜 E p i = T i := by
  ext x
  simp

end SingleEval

section HilbertSingle

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]

/-- Single-coordinate vectors supported in distinct summands of a Hilbert direct sum are
orthogonal. -/
theorem inner_single_eq_zero_of_ne [DecidableEq ι] {i j : ι} (hij : i ≠ j) (u : E i) (v : E j) :
    ⟪lp.single 2 i u, lp.single 2 j v⟫_𝕜 = 0 := by
  rw [lp.inner_single_left, lp.single_apply_ne 2 j v hij, inner_zero_right]

variable [∀ i, CompleteSpace (E i)]

/-- The Hilbert-space adjoint of the coordinate inclusion `lp.singleContinuousLinearMap` is the
coordinate evaluation `lp.evalCLM`. -/
@[simp]
theorem adjoint_singleContinuousLinearMap [DecidableEq ι] (i : ι) :
    (singleContinuousLinearMap 𝕜 E 2 i)† = evalCLM 𝕜 E 2 i := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp [lp.inner_single_right]

/-- The Hilbert-space adjoint of the coordinate evaluation `lp.evalCLM` is the coordinate inclusion
`lp.singleContinuousLinearMap`. -/
@[simp]
theorem adjoint_evalCLM [DecidableEq ι] (i : ι) :
    (evalCLM 𝕜 E 2 i)† = singleContinuousLinearMap 𝕜 E 2 i := by
  rw [← adjoint_singleContinuousLinearMap (𝕜 := 𝕜) (E := E) i,
    ContinuousLinearMap.adjoint_adjoint]

end HilbertSingle

section DirectSumSpectrum

variable {ι 𝕜 : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

private lemma mapCLM_sub_smul_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, E i →L[𝕜] E i) {K : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (μ : 𝕜) {L : ℝ} (hL : 0 ≤ L)
    (hTL : ∀ j, ‖T j - μ • (1 : E j →L[𝕜] E j)‖ ≤ L) :
    mapCLM p T hK hTK - μ • (1 : lp E p →L[𝕜] lp E p) =
      mapCLM p (fun j ↦ T j - μ • (1 : E j →L[𝕜] E j)) hL hTL := by
  have hsmulK : ∀ j, ‖μ • (1 : E j →L[𝕜] E j)‖ ≤ ‖μ‖ := fun j ↦ by
    calc ‖μ • (1 : E j →L[𝕜] E j)‖ ≤ ‖μ‖ * ‖(1 : E j →L[𝕜] E j)‖ := norm_smul_le _ _
      _ ≤ ‖μ‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = ‖μ‖ := mul_one _
  have hidK : ∀ j, ‖ContinuousLinearMap.id 𝕜 (E j)‖ ≤ 1 := fun _ ↦ ContinuousLinearMap.norm_id_le
  rw [mapCLM_sub _ _ hK hTK (norm_nonneg μ) hsmulK hL hTL,
    mapCLM_smul μ (fun j ↦ (1 : E j →L[𝕜] E j)) zero_le_one hidK (norm_nonneg μ) hsmulK]
  simp only [ContinuousLinearMap.one_def, mapCLM_id]

private lemma norm_sub_smul_one_le (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hTK : ∀ i, ‖T i‖ ≤ K)
    (μ : 𝕜) (j : ι) : ‖T j - μ • (1 : E j →L[𝕜] E j)‖ ≤ K + ‖μ‖ := by
  calc ‖T j - μ • (1 : E j →L[𝕜] E j)‖
      ≤ ‖T j‖ + ‖μ • (1 : E j →L[𝕜] E j)‖ := norm_sub_le _ _
    _ ≤ K + ‖μ‖ * ‖(1 : E j →L[𝕜] E j)‖ := by
        gcongr
        · exact hTK j
        · exact norm_smul_le _ _
    _ ≤ K + ‖μ‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
    _ = K + ‖μ‖ := by rw [mul_one]

/-- An eigenvector of a single summand `T i` embeds via `lp.single` as an eigenvector of the
direct sum `lp.mapCLM` with the same eigenvalue. -/
theorem hasEigenvalue_mapCLM_of_hasEigenvalue (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq ι]
    (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K)
    {i : ι} {u : E i} {μ : 𝕜} (hu : u ≠ 0) (hTu : T i u = μ • u) :
    lp.single p i u ≠ 0 ∧ mapCLM p T hK hTK (lp.single p i u) = μ • lp.single p i u := by
  refine ⟨fun h0 ↦ hu ?_, ?_⟩
  · simpa using congrArg (fun x : lp E p ↦ x i) h0
  · rw [mapCLM_single, hTu, lp.single_smul]

/-- Invertibility of a direct sum `lp.mapCLM` descends to every summand. -/
theorem isUnit_of_isUnit_mapCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ∀ i, E i →L[𝕜] E i} {K : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (hU : IsUnit (mapCLM p T hK hTK)) (i : ι) :
    IsUnit (T i) := by
  classical
  obtain ⟨u, hu⟩ := hU
  let A : lp E p →L[𝕜] lp E p := mapCLM p T hK hTK
  let S : lp E p →L[𝕜] lp E p := u.inv
  have hSA : S * A = 1 := by simp [S, A, ← hu]
  have hAS : A * S = 1 := by simp [S, A, ← hu]
  let Si : E i →L[𝕜] E i := evalCLM 𝕜 E p i ∘L S ∘L singleContinuousLinearMap 𝕜 E p i
  refine isUnit_iff_exists.mpr ⟨Si, ?_, ?_⟩
  · ext x
    have h1 : (A * S) (lp.single p i x) = lp.single p i x := by
      simpa using DFunLike.congr_fun hAS (lp.single p i x)
    have h2 : T i (S (lp.single p i x) i) = (A (S (lp.single p i x))) i := by simp [A]
    simpa [Si, h2] using congrArg (fun f : lp E p ↦ f i) h1
  · ext x
    have h1 : (S * A) (lp.single p i x) = lp.single p i x := by
      simpa using DFunLike.congr_fun hSA (lp.single p i x)
    have h2 : A (lp.single p i x) = lp.single p i (T i x) := mapCLM_single T hK hTK i x
    simpa [Si, mul_apply_eq_comp, h2] using congrArg (fun f : lp E p ↦ f i) h1

/-- The spectrum of every summand `T i` is contained in the spectrum of the direct sum
`lp.mapCLM p T`. -/
theorem spectrum_subset_spectrum_mapCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i, E i →L[𝕜] E i) {K : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) :
    spectrum 𝕜 (T i) ⊆ spectrum 𝕜 (mapCLM p T hK hTK) := by
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
  intro hU
  have hU' : IsUnit (mapCLM p T hK hTK - μ • (1 : lp E p →L[𝕜] lp E p)) := by
    simpa [neg_sub] using hU.neg
  rw [mapCLM_sub_smul_one p T hK hTK μ (add_nonneg hK (norm_nonneg μ))
    (norm_sub_smul_one_le T hTK μ)] at hU'
  exact hμ (by simpa [neg_sub] using (isUnit_of_isUnit_mapCLM _ _ hU' i).neg)

/-- The union of the spectra of all summands is contained in the spectrum of `lp.mapCLM p T`. -/
theorem iUnion_spectrum_subset_spectrum_mapCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    (⋃ i, spectrum 𝕜 (T i)) ⊆ spectrum 𝕜 (mapCLM p T hK hTK) :=
  Set.iUnion_subset fun i ↦ spectrum_subset_spectrum_mapCLM p T hK hTK i

end DirectSumSpectrum

section DirectSumFredholm

variable {ι 𝕜 : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [CompleteSpace 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, CompleteSpace (E i)]

/-- Fredholmness of a direct sum `lp.mapCLM` on Banach spaces over `ℝ` or `ℂ` descends to every
summand. -/
theorem isFredholm_of_isFredholm_mapCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ∀ i, E i →L[𝕜] E i} {K : ℝ}
    (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (hF : (mapCLM p T hK hTK).IsFredholm) (i : ι) :
    (T i).IsFredholm := by
  classical
  obtain ⟨S, hSA, hAS⟩ := hF.exists_isCompactOperator_comp_sub_one
  let ιi : E i →L[𝕜] lp E p := singleContinuousLinearMap 𝕜 E p i
  let πi : lp E p →L[𝕜] E i := evalCLM 𝕜 E p i
  let Si : E i →L[𝕜] E i := πi ∘L S ∘L ιi
  refine ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one (S := Si) ?_ ?_
  · have hcomp : Si.comp (T i) - 1 = πi.comp ((S.comp (mapCLM p T hK hTK) - 1).comp ιi) := by
      ext x; simp [Si, ιi, πi]
    exact hcomp ▸ (hSA.comp_clm ιi).clm_comp πi
  · have hcomp : (T i).comp Si - 1 = πi.comp (((mapCLM p T hK hTK).comp S - 1).comp ιi) := by
      ext x; simp [Si, ιi, πi]
    exact hcomp ▸ (hAS.comp_clm ιi).clm_comp πi

/-- The Fredholm essential spectrum of every summand `T i` is contained in the essential spectrum
of the direct sum `lp.mapCLM p T`. -/
theorem essentialSpectrum_subset_essentialSpectrum_mapCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) (i : ι) :
    ContinuousLinearMap.essentialSpectrum 𝕜 (T i) ⊆
      ContinuousLinearMap.essentialSpectrum 𝕜 (mapCLM p T hK hTK) := by
  intro μ hμ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff] at hμ ⊢
  intro hF
  rw [mapCLM_sub_smul_one p T hK hTK μ (add_nonneg hK (norm_nonneg μ))
    (norm_sub_smul_one_le T hTK μ)] at hF
  exact hμ (isFredholm_of_isFredholm_mapCLM _ _ hF i)

/-- The union of the essential spectra of all summands is contained in the essential spectrum of
`lp.mapCLM p T`. -/
theorem iUnion_essentialSpectrum_subset_essentialSpectrum_mapCLM (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K) :
    (⋃ i, ContinuousLinearMap.essentialSpectrum 𝕜 (T i)) ⊆
      ContinuousLinearMap.essentialSpectrum 𝕜 (mapCLM p T hK hTK) :=
  Set.iUnion_subset fun i ↦ essentialSpectrum_subset_essentialSpectrum_mapCLM p T hK hTK i

/-- **Cofinite invertibility criterion for Fredholmness of a direct sum**: if `T i` is Fredholm
for every `i ∈ s` (with `s : Finset ι`), and outside `s` every `T i` is invertible with uniformly
bounded inverse `‖Ring.inverse (T i)‖ ≤ M`, then `lp.mapCLM p T hK hTK` is Fredholm. -/
theorem isFredholm_mapCLM_of_cofinite_isUnit (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K)
    (s : Finset ι) (hF : ∀ i ∈ s, (T i).IsFredholm) (hU : ∀ i ∉ s, IsUnit (T i))
    {M : ℝ} (hinv : ∀ i ∉ s, ‖Ring.inverse (T i)‖ ≤ M) :
    (mapCLM p T hK hTK).IsFredholm := by
  classical
  have hparam : ∀ i : ι, ∃ S : E i →L[𝕜] E i,
      IsCompactOperator (S.comp (T i) - 1 : E i →L[𝕜] E i) ∧
      IsCompactOperator ((T i).comp S - 1 : E i →L[𝕜] E i) ∧
      (i ∉ s → S = Ring.inverse (T i)) := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨S, h1, h2⟩ := (hF i hi).exists_isCompactOperator_comp_sub_one
      exact ⟨S, h1, h2, fun hni ↦ (hni hi).elim⟩
    · refine ⟨Ring.inverse (T i), ?_, ?_, fun _ ↦ rfl⟩
      · have h1 : (Ring.inverse (T i)).comp (T i) - 1 = 0 := by
          change Ring.inverse (T i) * T i - 1 = 0
          rw [Ring.inverse_mul_cancel (T i) (hU i hi), sub_self]
        exact h1 ▸ isCompactOperator_zero
      · have h2 : (T i).comp (Ring.inverse (T i)) - 1 = 0 := by
          change T i * Ring.inverse (T i) - 1 = 0
          rw [Ring.mul_inverse_cancel (T i) (hU i hi), sub_self]
        exact h2 ▸ isCompactOperator_zero
  choose Sfam hSleft hSright hSout using hparam
  let L : ℝ := max (max M 0) (∑ i ∈ s, ‖Sfam i‖)
  have hL : 0 ≤ L := le_trans (le_max_right M 0) (le_max_left _ _)
  have hSL : ∀ i, ‖Sfam i‖ ≤ L := fun i ↦ by
    by_cases hi : i ∈ s
    · exact (Finset.single_le_sum (f := fun j ↦ ‖Sfam j‖) (fun _ _ ↦ norm_nonneg _) hi).trans
        (le_max_right _ _)
    · rw [hSout i hi]
      exact (hinv i hi).trans ((le_max_left M 0).trans (le_max_left _ _))
  let S : lp E p →L[𝕜] lp E p := mapCLM p Sfam hL hSL
  refine ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one (S := S) ?_ ?_
  · have hsum_eq : S.comp (mapCLM p T hK hTK) - 1 =
        ∑ i ∈ s, (singleContinuousLinearMap 𝕜 E p i).comp
          (((Sfam i).comp (T i) - 1).comp (evalCLM 𝕜 E p i)) := by
      ext x j
      have hcoord : (S.comp (mapCLM p T hK hTK) - 1) x j = Sfam j (T j (x j)) - x j := by simp [S]
      rw [hcoord]
      simp only [sum_apply, ContinuousLinearMap.comp_apply, singleContinuousLinearMap_apply,
        lp.coeFn_single, evalCLM_apply, Finset.sum_pi_single]
      by_cases hj : j ∈ s
      · simp [hj]
      · simp only [hj, ↓reduceIte, hSout j hj]
        have h1 : Ring.inverse (T j) * T j = 1 := Ring.inverse_mul_cancel (T j) (hU j hj)
        have h1x : Ring.inverse (T j) (T j (x j)) = x j := by
          simpa [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun h1 (x j)
        rw [h1x, sub_self]
    rw [hsum_eq]
    exact Submodule.sum_mem (compactOperator (RingHom.id 𝕜) (lp E p) (lp E p)) fun i _ ↦
      ((hSleft i).comp_clm (evalCLM 𝕜 E p i)).clm_comp (singleContinuousLinearMap 𝕜 E p i)
  · have hsum_eq : (mapCLM p T hK hTK).comp S - 1 =
        ∑ i ∈ s, (singleContinuousLinearMap 𝕜 E p i).comp
          (((T i).comp (Sfam i) - 1).comp (evalCLM 𝕜 E p i)) := by
      ext x j
      have hcoord : ((mapCLM p T hK hTK).comp S - 1) x j = T j (Sfam j (x j)) - x j := by simp [S]
      rw [hcoord]
      simp only [sum_apply, ContinuousLinearMap.comp_apply, singleContinuousLinearMap_apply,
        lp.coeFn_single, evalCLM_apply, Finset.sum_pi_single]
      by_cases hj : j ∈ s
      · simp [hj]
      · simp only [hj, ↓reduceIte, hSout j hj]
        have h1 : T j * Ring.inverse (T j) = 1 := Ring.mul_inverse_cancel (T j) (hU j hj)
        have h1x : T j (Ring.inverse (T j) (x j)) = x j := by
          simpa [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun h1 (x j)
        rw [h1x, sub_self]
    rw [hsum_eq]
    exact Submodule.sum_mem (compactOperator (RingHom.id 𝕜) (lp E p) (lp E p)) fun i _ ↦
      ((hSright i).comp_clm (evalCLM 𝕜 E p i)).clm_comp (singleContinuousLinearMap 𝕜 E p i)

end DirectSumFredholm

private lemma isUnit_and_norm_ringInverse_sub_smul_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {A : X →L[𝕜] X} {μ : 𝕜} {c : ℝ}
    (hc : c < ‖μ‖) (hA : ‖A‖ ≤ c) :
    IsUnit (A - μ • (1 : X →L[𝕜] X)) ∧
      ‖Ring.inverse (A - μ • (1 : X →L[𝕜] X))‖ ≤ (‖μ‖ - c)⁻¹ := by
  have hμpos : 0 < ‖μ‖ := (norm_nonneg A).trans hA |>.trans_lt hc
  have hμne : μ ≠ 0 := norm_pos_iff.mp hμpos
  have hnegμ : -μ ≠ 0 := neg_ne_zero.mpr hμne
  set B : X →L[𝕜] X := μ⁻¹ • A
  have hBnorm : ‖B‖ ≤ c / ‖μ‖ := by
    rw [norm_smul, norm_inv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hμpos.le)
  have hBlt : ‖B‖ < 1 := hBnorm.trans_lt ((div_lt_one hμpos).mpr hc)
  have hfac : A - μ • (1 : X →L[𝕜] X) = (-μ) • (1 - B) := by
    simp [B, smul_sub, smul_smul, mul_inv_cancel₀ hμne]
    abel
  let u1 : (X →L[𝕜] X)ˣ := Units.oneSub B hBlt
  have hu1_val : u1.val = 1 - B := Units.val_oneSub B hBlt
  let u : (X →L[𝕜] X)ˣ :=
    { val := (-μ) • (1 - B)
      inv := (-μ)⁻¹ • u1.inv
      val_inv := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hnegμ, one_smul, ← hu1_val, u1.val_inv]
      inv_val := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hnegμ, one_smul, ← hu1_val, u1.inv_val] }
  refine ⟨hfac ▸ u.isUnit, ?_⟩
  rw [hfac, show (-μ) • (1 - B) = (u : X →L[𝕜] X) from rfl, Ring.inverse_unit u]
  have htsum : ‖u1.inv‖ ≤ (1 - ‖B‖)⁻¹ := by
    have h1 := tsum_geometric_le_of_norm_lt_one B hBlt
    have hnorm1 : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    change ‖∑' n : ℕ, B ^ n‖ ≤ (1 - ‖B‖)⁻¹
    linarith
  have h1sub : (1 - ‖B‖)⁻¹ ≤ (1 - c / ‖μ‖)⁻¹ :=
    inv_anti₀ (by rw [sub_pos, div_lt_one hμpos]; exact hc) (sub_le_sub_left hBnorm 1)
  calc ‖u.inv‖ = ‖(-μ)⁻¹‖ * ‖u1.inv‖ := norm_smul (-μ)⁻¹ u1.inv
    _ ≤ ‖μ‖⁻¹ * (1 - c / ‖μ‖)⁻¹ := by
        rw [norm_inv, _root_.norm_neg]
        exact mul_le_mul_of_nonneg_left (htsum.trans h1sub) (inv_nonneg.mpr hμpos.le)
    _ = (‖μ‖ - c)⁻¹ := by
        rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ c hμpos.ne']

section DirectSumNormTail

variable {ι 𝕜 : Type*} {E : ι → Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [CompleteSpace 𝕜] [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, CompleteSpace (E i)]

/-- **Cofinite norm-tail exclusion from the essential spectrum**: if `‖T i‖ ≤ c < ‖μ‖` outside a
finite set `s : Finset ι` and `μ ∉ essentialSpectrum 𝕜 (T i)` for every `i ∈ s`, then
`μ ∉ essentialSpectrum 𝕜 (lp.mapCLM p T hK hTK)`. -/
theorem notMem_essentialSpectrum_mapCLM_of_cofinite_norm_lt (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i, E i →L[𝕜] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K)
    (s : Finset ι) {μ : 𝕜} {c : ℝ} (hc : c < ‖μ‖)
    (hnorm : ∀ i ∉ s, ‖T i‖ ≤ c)
    (hess : ∀ i ∈ s, μ ∉ ContinuousLinearMap.essentialSpectrum 𝕜 (T i)) :
    μ ∉ ContinuousLinearMap.essentialSpectrum 𝕜 (mapCLM p T hK hTK) := by
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, not_not,
    mapCLM_sub_smul_one p T hK hTK μ (add_nonneg hK (norm_nonneg μ))
      (norm_sub_smul_one_le T hTK μ)]
  exact isFredholm_mapCLM_of_cofinite_isUnit p _ _ _ s
    (fun i hi ↦ not_not.mp ((ContinuousLinearMap.mem_essentialSpectrum_iff).not.mp (hess i hi)))
    (fun i hi ↦ (isUnit_and_norm_ringInverse_sub_smul_le hc (hnorm i hi)).1)
    (M := (‖μ‖ - c)⁻¹)
    (fun i hi ↦ (isUnit_and_norm_ringInverse_sub_smul_le hc (hnorm i hi)).2)

end DirectSumNormTail

section SelfAdjointDirectSum

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- **Interval localization of the essential spectrum of a self-adjoint Hilbert direct sum**: if
each summand `T i` is self-adjoint, `‖T i‖ ≤ r` outside a finite set `s : Finset ι`, and
`essentialSpectrum ℂ (T i) ⊆ ((↑) '' Set.Icc (-r) r)` for `i ∈ s`, then the essential spectrum of
the Hilbert direct sum `lp.mapCLM 2 T hK hTK` is contained in `((↑) '' Set.Icc (-r) r)`. -/
theorem essentialSpectrum_mapCLM_subset_Icc_of_cofinite_norm_le
    (T : ∀ i, E i →L[ℂ] E i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K)
    (hT : ∀ i, IsSelfAdjoint (T i)) (s : Finset ι) {r : ℝ}
    (hnorm : ∀ i ∉ s, ‖T i‖ ≤ r)
    (hess : ∀ i ∈ s,
      ContinuousLinearMap.essentialSpectrum ℂ (T i) ⊆ ((↑) : ℝ → ℂ) '' Set.Icc (-r) r) :
    ContinuousLinearMap.essentialSpectrum ℂ (mapCLM 2 T hK hTK) ⊆
      ((↑) : ℝ → ℂ) '' Set.Icc (-r) r := by
  intro μ hμ
  have hSA : IsSelfAdjoint (mapCLM 2 T hK hTK) := (isSelfAdjoint_mapCLM_iff T hK hTK).mpr hT
  have hspec : μ ∈ spectrum ℂ (mapCLM 2 T hK hTK) :=
    ContinuousLinearMap.essentialSpectrum_subset_spectrum _ hμ
  have hre : (μ.re : ℂ) = μ := (hSA.mem_spectrum_eq_re hspec).symm
  refine ⟨μ.re, ?_, hre⟩
  rw [Set.mem_Icc, ← abs_le]
  by_contra hgt
  push Not at hgt
  have hlt : r < ‖μ‖ := by rwa [← hre, Complex.norm_real, Real.norm_eq_abs]
  have hnot_s : ∀ i ∈ s, μ ∉ ContinuousLinearMap.essentialSpectrum ℂ (T i) := fun i hi hmem ↦ by
    obtain ⟨t, ht, hteq⟩ := hess i hi hmem
    rw [Complex.ofReal_injective (hteq.trans hre.symm), Set.mem_Icc, ← abs_le] at ht
    linarith
  exact notMem_essentialSpectrum_mapCLM_of_cofinite_norm_lt 2 T hK hTK s hlt hnorm hnot_s hμ

end SelfAdjointDirectSum

/-! ### Nontriviality and sharpness witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private noncomputable def invSuccFamily : ∀ _ : ℕ, ℂ →L[ℂ] ℂ :=
  fun n ↦ (((n : ℂ) + 1)⁻¹) • (1 : ℂ →L[ℂ] ℂ)

private lemma norm_invSuccFamily_le (n : ℕ) : ‖invSuccFamily n‖ ≤ 1 := by
  rw [invSuccFamily, norm_smul, norm_inv]
  have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 : ‖(1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖(n : ℂ) + 1‖⁻¹ * ‖(1 : ℂ →L[ℂ] ℂ)‖
      ≤ ‖(n : ℂ) + 1‖⁻¹ * 1 := by gcongr
    _ = ((n : ℝ) + 1)⁻¹ := by rw [mul_one, hnorm]
    _ ≤ 1 := inv_le_one_of_one_le₀ hpos

private lemma isUnit_invSuccFamily (n : ℕ) : IsUnit (invSuccFamily n) := by
  have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine isUnit_iff_exists.mpr ⟨((n : ℂ) + 1) • (1 : ℂ →L[ℂ] ℂ), ?_, ?_⟩
  · rw [invSuccFamily, smul_mul_smul_comm, inv_mul_cancel₀ hne, one_mul, one_smul]
  · rw [invSuccFamily, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_mul, one_smul]

/-- **Sharpness witness for direct-sum essential spectra and uniform inverse bounds**: on
`lp (fun _ : ℕ ↦ ℂ) 2`, the bounded self-adjoint diagonal direct sum
`T n = ((n + 1 : ℂ)⁻¹) • 1` has every summand invertible (so `0 ∉ essentialSpectrum ℂ (T n)` for
every `n`), yet `0 ∈ essentialSpectrum ℂ (lp.mapCLM 2 T ...)`. In particular,
`⋃ n, essentialSpectrum ℂ (T n) ⊂ essentialSpectrum ℂ (lp.mapCLM 2 T ...)`, and the uniform
inverse bound hypothesis in `lp.isFredholm_mapCLM_of_cofinite_isUnit` cannot be dropped. -/
theorem exists_zero_mem_essentialSpectrum_mapCLM_of_forall_isUnit :
    ∃ (T : ∀ _ : ℕ, ℂ →L[ℂ] ℂ) (hTK : ∀ n, ‖T n‖ ≤ 1),
      (∀ n, IsUnit (T n)) ∧
      (∀ n, (0 : ℂ) ∉ ContinuousLinearMap.essentialSpectrum ℂ (T n)) ∧
      (0 : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ
        (mapCLM 2 T zero_le_one hTK) := by
  refine ⟨invSuccFamily, norm_invSuccFamily_le, isUnit_invSuccFamily, ?_, ?_⟩
  · intro n
    rw [ContinuousLinearMap.zero_mem_essentialSpectrum_iff, not_not]
    exact (isUnit_invSuccFamily n).isWeyl.isFredholm
  · rw [ContinuousLinearMap.zero_mem_essentialSpectrum_iff]
    intro hF
    let A := mapCLM 2 invSuccFamily zero_le_one norm_invSuccFamily_le
    have hSA : IsSelfAdjoint A := (isSelfAdjoint_mapCLM_iff _ _ _).mpr fun n ↦ by
      rw [isSelfAdjoint_iff, invSuccFamily, star_smul, star_one]
      have hconj : star (((n : ℂ) + 1)⁻¹) = ((n : ℂ) + 1)⁻¹ := by
        rw [Complex.star_def, map_inv₀, map_add, map_natCast, map_one]
      rw [hconj]
    have hinj : Function.Injective A := fun x y hxy ↦ by
      ext n
      have hn : ((n : ℂ) + 1)⁻¹ * x n = ((n : ℂ) + 1)⁻¹ * y n := by
        simpa [A, invSuccFamily] using congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) hxy
      exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)) hn
    obtain ⟨e, he⟩ := hF.isInvertible_of_injective_of_index_eq_zero hinj
      (ContinuousLinearMap.index_eq_zero_of_isSelfAdjoint hF hSA)
    let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := e.symm.toContinuousLinearMap
    have hSA_id : ∀ x, S (A x) = x := fun x ↦ by
      have hAe : A x = e x := by simpa [A] using (DFunLike.congr_fun he x).symm
      simp [S, hAe]
    obtain ⟨N, hN⟩ := exists_nat_gt ‖S‖
    have h1 : (1 : ℝ) ≤ ‖S‖ * ((N : ℝ) + 1)⁻¹ := by
      have hle := S.le_opNorm (A (lp.single 2 N (1 : ℂ)))
      have hAe : A (lp.single 2 N (1 : ℂ)) = lp.single 2 N (((N : ℂ) + 1)⁻¹) := by
        rw [mapCLM_single]; simp [invSuccFamily]
      rw [hSA_id, hAe, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
        lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, norm_inv] at hle
      have hnormN : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
        rw [show (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rwa [hnormN] at hle
    have hlt : ‖S‖ * ((N : ℝ) + 1)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity), one_mul]; linarith
    linarith

private noncomputable def rankOneWitnessFamily : ∀ _ : ℕ, ℂ →L[ℂ] ℂ :=
  fun n ↦ if n = 0 then (2 : ℂ) • (1 : ℂ →L[ℂ] ℂ) else 0

private lemma norm_rankOneWitnessFamily_le (n : ℕ) : ‖rankOneWitnessFamily n‖ ≤ 2 := by
  by_cases h0 : n = 0
  · subst h0; simp [rankOneWitnessFamily, norm_smul]
  · simp [rankOneWitnessFamily, h0]

/-- **Positive approximate-eigenpair witness**: on the infinite-dimensional Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`, there exist a bounded self-adjoint operator `T` with
`essentialSpectrum ℂ T ⊆ ((↑) '' Set.Icc (-0) 0)` and a nonzero vector `v` which is *not* an
eigenvector for `2` (`T v ≠ (2 : ℂ) • v`), yet satisfies `‖(T - (2 : ℂ) • 1) v‖ < 1 * ‖v‖`,
yielding a genuine real eigenvalue `μ` with `|μ - 2| < 1` and nonzero eigenvector `u`. -/
theorem exists_approx_eigenpair_non_eigenvector_yielding_eigenvalue :
    ∃ (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (v : lp (fun _ : ℕ ↦ ℂ) 2),
      IsSelfAdjoint T ∧
      ContinuousLinearMap.essentialSpectrum ℂ T ⊆ ((↑) : ℝ → ℂ) '' Set.Icc (-(0 : ℝ)) 0 ∧
      v ≠ 0 ∧ T v ≠ (2 : ℂ) • v ∧
      ‖(T - (2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) v‖ < 1 * ‖v‖ ∧
      ∃ μ : ℝ, |μ - 2| < 1 ∧ ∃ u : lp (fun _ : ℕ ↦ ℂ) 2, u ≠ 0 ∧ T u = (μ : ℂ) • u := by
  let T := mapCLM 2 rankOneWitnessFamily (by norm_num : (0 : ℝ) ≤ 2) norm_rankOneWitnessFamily_le
  have hTsa : IsSelfAdjoint T := (isSelfAdjoint_mapCLM_iff _ _ _).mpr fun n ↦ by
    by_cases h0 : n = 0
    · subst h0
      rw [isSelfAdjoint_iff, rankOneWitnessFamily, ite_eq_left rfl, star_smul, star_one]
      have hconj : star (2 : ℂ) = 2 := by simp
      rw [hconj]
    · simp [rankOneWitnessFamily, h0]
  have hess : ContinuousLinearMap.essentialSpectrum ℂ T ⊆ ((↑) : ℝ → ℂ) '' Set.Icc (-(0 : ℝ)) 0 :=
    essentialSpectrum_mapCLM_subset_Icc_of_cofinite_norm_le rankOneWitnessFamily
      (by norm_num) norm_rankOneWitnessFamily_le
      (fun n ↦ (isSelfAdjoint_mapCLM_iff _ _ _).mp hTsa n) ({0} : Finset ℕ)
      (fun n hn ↦ by simp [rankOneWitnessFamily, show n ≠ 0 by simpa using hn])
      (fun n hn μ hμ ↦ by
        obtain rfl : n = 0 := Finset.mem_singleton.mp hn
        rw [ContinuousLinearMap.mem_essentialSpectrum_iff] at hμ
        exact (hμ (ContinuousLinearMap.IsFredholm.of_finite_ker_coker _
          inferInstance inferInstance)).elim)
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ) + lp.single 2 1 (1 / 4 : ℂ)
  have hv0 : evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 v = 1 := by simp [v, map_add, lp.single_apply]
  have hvne : v ≠ 0 := fun h0 ↦ by
    have := congrArg (evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0) h0; simp [hv0] at this
  have hTv : T v = lp.single 2 0 (2 : ℂ) := by
    simp [v, T, map_add, mapCLM_single, rankOneWitnessFamily]
  have h2v : (2 : ℂ) • v = lp.single 2 0 (2 : ℂ) + lp.single 2 1 (1 / 2 : ℂ) := by
    rw [smul_add, ← lp.single_smul, ← lp.single_smul]; norm_num
  have hres : (T - (2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) v =
      lp.single 2 1 (-(1 / 2 : ℂ)) := by
    have hsub : (T - (2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) v =
        T v - (2 : ℂ) • v := by simp
    rw [hsub, hTv, h2v, sub_add_cancel_left, ← lp.single_neg]
  have hnot_eig : T v ≠ (2 : ℂ) • v := fun hEq ↦ by
    have h0 : lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (-(1 / 2 : ℂ)) = 0 := by rw [← hres]; simp [hEq]
    have h1 := congrArg (evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1) h0
    simp [lp.single_apply] at h1
  have hvnorm : (1 : ℝ) ≤ ‖v‖ := by
    have h0 := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v 0
    have hv0' : v 0 = 1 := hv0
    simpa [hv0'] using h0
  have happrox :
      ‖(T - (2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) v‖ < 1 * ‖v‖ := by
    rw [hres, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), _root_.norm_neg, one_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  exact ⟨T, v, hTsa, hess, hvne, hnot_eig, happrox,
    hTsa.exists_eigenvalue_of_essentialSpectrum_subset_Icc hvne hess happrox (by norm_num)⟩

end Witnesses

end lp

end
