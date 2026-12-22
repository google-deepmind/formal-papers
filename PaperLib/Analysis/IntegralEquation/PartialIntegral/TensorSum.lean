module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.DerivedSet
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Tensor Sum Operators, Product Hilbert Bases, and Essential Spectra

Spectral and essential-spectral theory for completed tensor operators `mapL A B` and tensor sums
`tensorSumCLM K₁ K₂ = K₁ ⊗ id + id ⊗ K₂` on `HilbertTensor 𝕜 H₁ H₂`, diagonal operator essential
spectra on `ℓ^p(ι, 𝕜)`, and compact single-operator spectral helpers.

## Main declarations

* Conjugation invariance: `ContinuousLinearMap.spectrum_conj_continuousLinearEquiv`,
  `ContinuousLinearMap.essentialSpectrum_conj_continuousLinearEquiv`, and `_linearIsometryEquiv`.
* Single-operator helpers:
  `ContinuousLinearMap.essentialSpectrum_eq_singleton_zero_of_isCompactOperator`,
  `ContinuousLinearMap.mem_spectrum_diff_essentialSpectrum_of_isCompactOperator_iff`,
  `ContinuousLinearMap.spectrum_diff_essentialSpectrum_eq_empty_iff_eq_zero`.
* Diagonal essential spectrum: `lp.mem_essentialSpectrum_diagonalCLM_iff`,
  `lp.mem_essentialSpectrum_diagonalCLM_iff_accPt_or_infinite`.
* Finite-dimensionality & compactness: `HilbertTensor.finiteDimensional_of_finiteDimensional`,
  `HilbertTensor.hasFiniteRange_mapL`, `HilbertTensor.isCompactOperator_mapL`.
* Tensor sum API & positivity: `HilbertTensor.tensorSumCLM`,
  `HilbertTensor.isPositive_tensorSumCLM`, `HilbertTensor.tensorSumCLM_conj_diagonal`.
* Exact spectrum & all 4 essential-spectrum regimes: `HilbertTensor.spectrum_tensorSumCLM`,
  `HilbertTensor.essentialSpectrum_tensorSumCLM_of_not_finiteDimensional`, `_of_finiteDimensional`,
  `_of_finiteDimensional_left`, `_of_finiteDimensional_right`, `countable_spectrum_tensorSumCLM`.
* Discrete spectrum, cardinality (`encard`), finiteness/infiniteness biconditionals, positivity
  threshold separation, and non-vacuity/sharpness witnesses on `ℓ²(ℕ, ℂ)` and
  `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open Filter Set Submodule
open scoped Topology ENNReal InnerProductSpace lp TensorProduct

/-! ### Conjugation invariance and single-operator compact helpers -/

namespace ContinuousLinearMap

section ConjInvariance
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F] [IsTopologicalAddGroup F]
private lemma isUnit_conj_imp (e : E ≃L[𝕜] F) {A : E →L[𝕜] E} (hA : IsUnit A) :
    IsUnit ((e : E →L[𝕜] F) ∘L A ∘L (e.symm : F →L[𝕜] E)) := by
  obtain ⟨u, hu⟩ := hA
  refine ⟨⟨(e : E →L[𝕜] F) ∘L A ∘L (e.symm : F →L[𝕜] E),
    (e : E →L[𝕜] F) ∘L u.inv ∘L (e.symm : F →L[𝕜] E), ?_, ?_⟩, rfl⟩
  · ext y; have h := DFunLike.congr_fun u.val_inv (e.symm y); rw [hu] at h; simpa using congrArg e h
  · ext y; have h := DFunLike.congr_fun u.inv_val (e.symm y); rw [hu] at h; simpa using congrArg e h
variable [ContinuousConstSMul 𝕜 E] [ContinuousConstSMul 𝕜 F]
/-- Conjugating a bounded endomorphism by a continuous linear equivalence preserves its spectrum. -/
theorem spectrum_conj_continuousLinearEquiv (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    spectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) = spectrum 𝕜 T := by
  have hsub (μ : 𝕜) : algebraMap 𝕜 (F →L[𝕜] F) μ -
      ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) =
      (e : E →L[𝕜] F) ∘L (algebraMap 𝕜 (E →L[𝕜] E) μ - T) ∘L (e.symm : F →L[𝕜] E) := by
    ext y; simp [Algebra.algebraMap_eq_smul_one]
  ext μ; rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, hsub μ]
  refine ⟨fun h ↦ ?_, isUnit_conj_imp e⟩
  have hback : algebraMap 𝕜 (E →L[𝕜] E) μ - T = (e.symm : F →L[𝕜] E) ∘L
      ((e : E →L[𝕜] F) ∘L (algebraMap 𝕜 (E →L[𝕜] E) μ - T) ∘L (e.symm : F →L[𝕜] E)) ∘L
      (e : E →L[𝕜] F) := by ext x; simp
  exact hback ▸ isUnit_conj_imp e.symm h

/-- Conjugating a bounded endomorphism by a continuous linear equivalence preserves its Fredholm
essential spectrum. -/
theorem essentialSpectrum_conj_continuousLinearEquiv (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) =
      essentialSpectrum 𝕜 T := by
  have hsub (μ : 𝕜) : ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) - μ • (1 : F →L[𝕜] F) =
      (e : E →L[𝕜] F) ∘L (T - μ • (1 : E →L[𝕜] E)) ∘L (e.symm : F →L[𝕜] E) := by ext y; simp
  ext μ; rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff, not_iff_not, hsub μ]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_equiv e.symm).equiv_comp e⟩
  have hT : T - μ • (1 : E →L[𝕜] E) = (e.symm : F →L[𝕜] E) ∘L
      ((e : E →L[𝕜] F) ∘L (T - μ • (1 : E →L[𝕜] E)) ∘L (e.symm : F →L[𝕜] E)) ∘L
      (e : E →L[𝕜] F) := by ext x; simp
  exact hT ▸ (h.comp_equiv e).equiv_comp e.symm
end ConjInvariance

section IsoConj
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- Conjugating a bounded endomorphism by a linear isometry equivalence preserves its spectrum. -/
theorem spectrum_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    spectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) = spectrum 𝕜 T :=
  spectrum_conj_continuousLinearEquiv e.toContinuousLinearEquiv T

/-- Conjugating a bounded endomorphism by a linear isometry equivalence preserves its essential
spectrum. -/
theorem essentialSpectrum_conj_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) =
      essentialSpectrum 𝕜 T :=
  essentialSpectrum_conj_continuousLinearEquiv e.toContinuousLinearEquiv T
end IsoConj

section SingleOperator
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
private theorem essentialSpectrum_eq_empty_of_finiteDimensional [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) : essentialSpectrum 𝕜 T = ∅ := by
  ext μ; simp only [mem_essentialSpectrum_iff, mem_empty_iff_false, iff_false, not_not]
  exact isFredholm_of_finiteDimensional _

/-- On an infinite-dimensional real or complex Banach space, every compact operator has Fredholm
essential spectrum equal to `{0}`. -/
theorem essentialSpectrum_eq_singleton_zero_of_isCompactOperator [IsRCLikeNormedField 𝕜]
    [CompleteSpace E] (hE : ¬ FiniteDimensional 𝕜 E) {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) : essentialSpectrum 𝕜 K = {0} := by
  have hadd := essentialSpectrum_add_of_isCompactOperator (0 : E →L[𝕜] E) hK
  rw [zero_add] at hadd; rw [hadd]; ext μ; rw [mem_essentialSpectrum_iff, mem_singleton_iff]
  by_cases hμ : μ = 0
  · subst hμ; simp only [zero_smul, sub_zero, iff_true]; intro hF
    have hker : LinearMap.ker ((0 : E →L[𝕜] E) : E →ₗ[𝕜] E) = ⊤ := LinearMap.ker_zero
    have : FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 E) := hker ▸ hF.finite_ker
    exact hE (Module.Finite.equiv Submodule.topEquiv)
  · simp only [zero_sub, hμ, iff_false, not_not]
    have hu : IsUnit (-(μ • (1 : E →L[𝕜] E))) :=
      ⟨⟨-(μ • 1), -(μ⁻¹ • 1),
        by ext x; change -((μ : 𝕜) • (-(μ⁻¹ • x))) = x; simp [smul_smul, mul_inv_cancel₀ hμ],
        by ext x; change -((μ⁻¹ : 𝕜) • (-(μ • x))) = x; simp [smul_smul, inv_mul_cancel₀ hμ]⟩, rfl⟩
    exact hu.isWeyl.isFredholm

/-- For a compact operator on an infinite-dimensional real or complex Banach space,
`spectrum 𝕜 K \ essentialSpectrum 𝕜 K` consists precisely of the nonzero eigenvalues of `K`. -/
theorem mem_spectrum_diff_essentialSpectrum_of_isCompactOperator_iff [IsRCLikeNormedField 𝕜]
    [CompleteSpace E] (hE : ¬ FiniteDimensional 𝕜 E) {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) {μ : 𝕜} :
    μ ∈ spectrum 𝕜 K \ essentialSpectrum 𝕜 K ↔ μ ≠ 0 ∧ ∃ x : E, x ≠ 0 ∧ K x = μ • x := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [Set.mem_sdiff, essentialSpectrum_eq_singleton_zero_of_isCompactOperator hE hK,
    mem_singleton_iff]
  refine ⟨fun ⟨hspec, hne⟩ ↦ ?_, fun ⟨hne, x, hx0, hKx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := ((hK.hasEigenvalue_iff_mem_spectrum hne).mpr hspec).exists_hasEigenvector
    exact ⟨hne, x, hx.2, hx.apply_eq_smul⟩
  · exact ⟨(hK.hasEigenvalue_iff_mem_spectrum hne).mp (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hKx, hx0⟩), hne⟩
end SingleOperator

section SingleOperatorHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Every nonzero compact self-adjoint operator on a complex Hilbert space has a nonzero spectral
value. -/
theorem exists_ne_zero_mem_spectrum_of_ne_zero {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) (hsa : IsSelfAdjoint K) (hne : K ≠ 0) :
    ∃ μ ∈ spectrum ℂ K, μ ≠ 0 := by
  obtain ⟨s, b, ν, hb, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hK (isSelfAdjoint_iff_isSymmetric.mp hsa)
  by_contra! hall; apply hne
  have hzero (i : s) : K (b i) = 0 := by
    have hbi : K (b i) = ν i • b i := by simpa [hb] using (hev i).apply_eq_smul
    have hspec : ν i ∈ spectrum ℂ K := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hu
      have h0 : (ν i • (1 : H →L[ℂ] H) - K) (b i) = (ν i • (1 : H →L[ℂ] H) - K) 0 := by simp [hbi]
      exact (hev i).2 (by simpa [hb] using (isUnit_iff_bijective.mp hu).1 h0)
    rw [hbi, hall (ν i) hspec, zero_smul]
  ext x
  have hker : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker (K : H →ₗ[ℂ] H) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr (hzero i)
  have hcl := Submodule.topologicalClosure_minimal _ hker K.isClosed_ker
  rw [b.dense_span] at hcl; exact hcl (Submodule.mem_top (x := x))

/-- For a compact self-adjoint operator `K` on an infinite-dimensional complex Hilbert space,
`spectrum ℂ K \ essentialSpectrum ℂ K` is empty if and only if `K = 0`. -/
theorem spectrum_diff_essentialSpectrum_eq_empty_iff_eq_zero
    (hH : ¬ FiniteDimensional ℂ H) {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) (hsa : IsSelfAdjoint K) :
    spectrum ℂ K \ essentialSpectrum ℂ K = ∅ ↔ K = 0 := by
  rw [essentialSpectrum_eq_singleton_zero_of_isCompactOperator hH hK]
  refine ⟨fun hempty ↦ by_contra fun hne ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨μ, hμ, hμ0⟩ := exists_ne_zero_mem_spectrum_of_ne_zero hK hsa hne
    have hmem : μ ∈ spectrum ℂ K \ {0} := ⟨hμ, hμ0⟩; rw [hempty] at hmem; exact hmem
  · subst h0
    have : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦ hH inferInstance
    simp [spectrum.zero_eq]

/-- For a compact self-adjoint operator `K` on an infinite-dimensional complex Hilbert space,
`spectrum ℂ K \ essentialSpectrum ℂ K` is nonempty if and only if `K ≠ 0`. -/
theorem spectrum_diff_essentialSpectrum_nonempty_iff_ne_zero
    (hH : ¬ FiniteDimensional ℂ H) {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) (hsa : IsSelfAdjoint K) :
    (spectrum ℂ K \ essentialSpectrum ℂ K).Nonempty ↔ K ≠ 0 := by
  rw [← ne_empty_iff_nonempty, not_iff_not]
  exact spectrum_diff_essentialSpectrum_eq_empty_iff_eq_zero hH hK hsa

/-- Every spectral value of a positive compact operator on a complex Hilbert space has nonnegative
real part. -/
theorem re_nonneg_of_mem_spectrum_of_isPositive {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) (hpos : K.IsPositive) {μ : ℂ} (hμ : μ ∈ spectrum ℂ K) :
    0 ≤ μ.re := by
  by_cases hμ0 : μ = 0; · simp [hμ0]
  obtain ⟨x, hx⟩ := ((hK.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ).exists_hasEigenvector
  have hKx : K x = μ • x := hx.apply_eq_smul
  have hnn : 0 ≤ (⟪K x, x⟫_ℂ).re := hpos.re_inner_nonneg_left x
  have hcalc : (⟪K x, x⟫_ℂ).re = μ.re * ‖x‖ ^ 2 := by
    rw [hKx, inner_smul_left, inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
  rw [hcalc] at hnn; exact nonneg_of_mul_nonneg_left hnn (pow_pos (norm_pos_iff.mpr hx.2) 2)
end SingleOperatorHilbert

end ContinuousLinearMap

/-! ### Essential spectrum of bounded diagonal operators on `ℓ^p` -/

namespace lp

section EssentialSpectrum
variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
/-- A scalar `μ` lies in `essentialSpectrum 𝕜 (lp.diagonalCLM d)` on `ℓ^p(ι, 𝕜)` (`1 ≤ p ≤ ∞`)
if and only if every `ε`-ball around `μ` contains `d i` for infinitely many indices `i : ι`. -/
theorem mem_essentialSpectrum_diagonalCLM_iff (d : ℓ^∞(ι, 𝕜)) (μ : 𝕜) :
    μ ∈ ContinuousLinearMap.essentialSpectrum 𝕜 (diagonalCLM (p := p) d) ↔
      ∀ ε > 0, {i : ι | ‖d i - μ‖ < ε}.Infinite := by
  classical
  let _ := IsRCLikeNormedField.rclike 𝕜
  have hp_pos : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp0 : p ≠ 0 := hp_pos.ne'
  let T : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) := diagonalCLM (p := p) d - μ • 1
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff]
  constructor
  · intro hnotF ε hε; by_contra hfin; rw [Set.not_infinite] at hfin
    let s : Finset ι := hfin.toFinset
    have hge : ∀ i ∉ s, ε ≤ ‖d i - μ‖ := fun i hi ↦
      not_lt.mp fun hlt ↦ hi (hfin.mem_toFinset.mpr hlt)
    let gfun : ι → 𝕜 := fun i ↦ if i ∈ s then 0 else (d i - μ)⁻¹
    have hgmem : Memℓp gfun ∞ := memℓp_infty ⟨ε⁻¹, by
      rintro _ ⟨i, rfl⟩; by_cases hi : i ∈ s
      · simp [gfun, hi, inv_nonneg.mpr hε.le]
      · simp only [gfun, hi, ↓reduceIte, norm_inv]; exact inv_anti₀ hε (hge i hi)⟩
    let B : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) := diagonalCLM (p := p) ⟨gfun, hgmem⟩
    let P : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) := diagonalTruncation (p := p) (1 : ℓ^∞(ι, 𝕜)) s
    have hPfin : LinearMap.HasFiniteRange (P : ℓ^p(ι, 𝕜) →ₗ[𝕜] ℓ^p(ι, 𝕜)) :=
      Module.Finite.iff_fg.mp <| Module.rank_lt_aleph0_iff.mp <|
        (rank_diagonalTruncation_le (p := p) (1 : ℓ^∞(ι, 𝕜)) s).trans_lt Cardinal.natCast_lt_aleph0
    have hnegP : IsCompactOperator (-P : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜)) := by
      simpa only [FunLike.coe_neg] using hPfin.isCompactOperator.neg
    have hBT : B.comp T - (1 : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜)) = -P := by
      ext x i
      simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, neg_apply,
        B, T, P, diagonalCLM_apply, diagonalTruncation_apply, smul_apply, smul_eq_mul, coe_mk]
      by_cases hi : i ∈ s; · simp [gfun, hi]
      have hne : d i - μ ≠ 0 := norm_pos_iff.mp (hε.trans_le (hge i hi))
      simp only [gfun, hi, ↓reduceIte, neg_zero]
      rw [show d i * x i - μ * x i = (d i - μ) * x i by ring, ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul, sub_self]
    have hcomm : T.comp B = B.comp T := by
      ext x i
      simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, B, T, diagonalCLM_apply]
      ring
    exact hnotF (ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one
      (S := B) (hBT ▸ hnegP) (hcomm ▸ hBT ▸ hnegP))
  · intro hinf hF
    obtain ⟨v, hv⟩ := (ContinuousLinearMap.isUnit_calkinMk_iff_isFredholm.mpr hF).exists_left_inv
    obtain ⟨B, hB⟩ := ContinuousLinearMap.calkinMk_surjective (𝕜 := 𝕜) (E := ℓ^p(ι, 𝕜)) v
    let K : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜) := B.comp T - 1
    have hK : IsCompactOperator K := by
      rw [← ContinuousLinearMap.calkinMk_eq_zero_iff (𝕜 := 𝕜)]
      change ContinuousLinearMap.calkinMk 𝕜 ℓ^p(ι, 𝕜) (B * T - 1) = 0
      rw [map_sub, map_mul, map_one, hB, hv, sub_self]
    let ε : ℝ := 1 / (4 * (‖B‖ + 1)); have hε : 0 < ε := by positivity
    let emb := (hinf ε hε).natEmbedding
    let u : ℕ → ℓ^p(ι, 𝕜) := fun n ↦ lp.single p (emb n).val (1 : 𝕜)
    have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := by rw [lp.norm_single hp_pos, norm_one]
    obtain ⟨m, n, hmn, hlt⟩ := hK.exists_dist_lt_of_norm_le hu_norm (by norm_num : (0 : ℝ) < 1 / 2)
    have himne : (emb m).val ≠ (emb n).val := fun heq ↦ hmn.ne (emb.injective (Subtype.ext heq))
    have hsep_u : (1 : ℝ) ≤ ‖u m - u n‖ := by
      have hcoord : (u m - u n) (emb m).val = 1 := by simp [u, lp.single_apply, himne]
      simpa [hcoord] using lp.norm_apply_le_norm hp0 (u m - u n) (emb m).val
    have hTu (k : ℕ) : ‖T (u k)‖ < ε := by
      have hval : T (u k) = lp.single p (emb k).val (d (emb k).val - μ) := by
        ext j
        simp only [T, sub_apply, smul_apply, one_apply_eq_self, smul_eq_mul, diagonalCLM_apply]
        by_cases hj : j = (emb k).val <;> simp [u, lp.single_apply, hj]
      rw [hval, lp.norm_single hp_pos]; exact (emb k).property
    have hBT_bound (k : ℕ) : ‖B (T (u k))‖ ≤ 1 / 4 := by
      have hpos : (0 : ℝ) < ‖B‖ + 1 := by positivity
      calc ‖B (T (u k))‖ ≤ ‖B‖ * ‖T (u k)‖ := B.le_opNorm _
        _ ≤ (‖B‖ + 1) * ε := mul_le_mul (le_add_of_nonneg_right zero_le_one) (hTu k).le
            (norm_nonneg _) hpos.le
        _ = 1 / 4 := by dsimp [ε]; field_simp
    have hdist : 1 / 2 ≤ ‖K (u m) - K (u n)‖ := by
      have heq : K (u m) - K (u n) = (B (T (u m)) - B (T (u n))) - (u m - u n) := by
        simp only [K, sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]; abel
      rw [heq]
      have h1 := norm_sub_norm_le (u m - u n) (B (T (u m)) - B (T (u n)))
      rw [norm_sub_rev (u m - u n)] at h1
      have h2 := (norm_sub_le _ _).trans (add_le_add (hBT_bound m) (hBT_bound n)); linarith
    rw [dist_eq_norm] at hlt; change ‖K (u m) - K (u n)‖ < 1 / 2 at hlt; linarith

/-- Characterization of `essentialSpectrum 𝕜 (lp.diagonalCLM d)` as accumulation points of
`Set.range d` together with eigenvalues of infinite multiplicity. -/
theorem mem_essentialSpectrum_diagonalCLM_iff_accPt_or_infinite (d : ℓ^∞(ι, 𝕜)) (μ : 𝕜) :
    μ ∈ ContinuousLinearMap.essentialSpectrum 𝕜 (diagonalCLM (p := p) d) ↔
      AccPt μ (𝓟 (Set.range d)) ∨ {i : ι | d i = μ}.Infinite := by
  rw [mem_essentialSpectrum_diagonalCLM_iff]
  constructor
  · intro hinf
    by_cases hmult : {i : ι | d i = μ}.Infinite; · exact Or.inr hmult
    refine Or.inl (accPt_iff_nhds.mpr fun U hU ↦ ?_)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU; rw [Set.not_infinite] at hmult
    obtain ⟨i, hi_lt, hi_ne⟩ := ((hinf ε hε).sdiff hmult).nonempty
    exact ⟨d i, ⟨hball (by simpa [Metric.mem_ball, dist_eq_norm] using hi_lt), ⟨i, rfl⟩⟩, hi_ne⟩
  · rintro (hacc | hmult) ε hε
    · by_contra hfin; rw [Set.not_infinite] at hfin
      have hmem : ((d '' {i : ι | ‖d i - μ‖ < ε}) \ {μ})ᶜ ∈ 𝓝 μ :=
        ((hfin.image d).sdiff).isClosed.compl_mem_nhds (by simp)
      obtain ⟨y, ⟨⟨hyball, hynot⟩, ⟨i, rfl⟩⟩, hne⟩ :=
        accPt_iff_nhds.mp hacc _ (Filter.inter_mem (Metric.ball_mem_nhds μ hε) hmem)
      exact hynot ⟨⟨i, by simpa [Metric.mem_ball, dist_eq_norm] using hyball, rfl⟩, hne⟩
    · exact hmult.mono fun i hi ↦ by
        simp only [Set.mem_ofPred_eq] at hi ⊢; simpa [hi] using hε
end EssentialSpectrum

end lp

/-! ### Finite-dimensionality and compactness of `HilbertTensor.mapL` -/

namespace HilbertTensor

section FiniteDimHilbertTensor
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
private theorem finite_iff_finiteDimensional_of_hilbertBasis {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (b : HilbertBasis ι 𝕜 H) :
    Finite ι ↔ FiniteDimensional 𝕜 H := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ b.orthonormal.linearIndependent.finite⟩
  have : Fintype ι := Fintype.ofFinite ι; exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis

/-- The completed Hilbert tensor product of two finite-dimensional Hilbert spaces is
finite-dimensional. -/
theorem finiteDimensional_of_finiteDimensional [FiniteDimensional 𝕜 H₁]
    [FiniteDimensional 𝕜 H₂] : FiniteDimensional 𝕜 (HilbertTensor 𝕜 H₁ H₂) := by
  obtain ⟨s₁, b₁, _⟩ := exists_hilbertBasis 𝕜 H₁; obtain ⟨s₂, b₂, _⟩ := exists_hilbertBasis 𝕜 H₂
  have : Finite s₁ := (finite_iff_finiteDimensional_of_hilbertBasis b₁).mpr inferInstance
  have : Finite s₂ := (finite_iff_finiteDimensional_of_hilbertBasis b₂).mpr inferInstance
  exact (finite_iff_finiteDimensional_of_hilbertBasis (b₁.tensorProduct b₂)).mp inferInstance
end FiniteDimHilbertTensor

section CompactMapL
variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
private lemma exists_hasFiniteRange_norm_sub_le_of_isCompactOperator {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    {A : X →L[𝕜] Y} (hA : IsCompactOperator A) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : X →L[𝕜] Y, LinearMap.HasFiniteRange (R : X →ₗ[𝕜] Y) ∧ ‖A - R‖ ≤ ε := by
  obtain ⟨W, _, hWnorm⟩ := A.exists_finiteDimensional_quotient_norm_le hA hε
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let R : X →L[𝕜] Y := W.starProjection.comp A
  have : FiniteDimensional 𝕜 (LinearMap.range (R : X →ₗ[𝕜] Y)) :=
    Submodule.finiteDimensional_of_le (by rintro _ ⟨x, rfl⟩; exact W.starProjection_apply_mem (A x))
  refine ⟨R, Module.Finite.iff_fg.mp inferInstance,
    ContinuousLinearMap.opNorm_le_bound _ hε.le fun x ↦ ?_⟩
  have hle_mk : ‖(A - R) x‖ ≤ ‖W.mkQL (A x)‖ := le_of_forall_pos_le_add fun δ hδ ↦ by
    obtain ⟨m, hm, hmnorm⟩ := Submodule.Quotient.norm_mk_lt (S := W) (W.mkQ (A x)) hδ
    let w : Y := W.starProjection (A x) - (A x - m)
    have hw : w ∈ W := W.sub_mem (W.starProjection_apply_mem (A x))
      ((Submodule.Quotient.eq W).mp hm.symm)
    have hpyth := norm_add_sq (𝕜 := 𝕜) (A x - W.starProjection (A x)) w
    rw [show (A x - W.starProjection (A x)) + w = m by dsimp [w]; abel,
      W.starProjection_inner_eq_zero (A x) w hw, map_zero, mul_zero, add_zero] at hpyth
    exact (show ‖A x - W.starProjection (A x)‖ ≤ ‖m‖ by
      nlinarith [sq_nonneg ‖w‖, norm_nonneg (A x - W.starProjection (A x)), norm_nonneg m]).trans
      hmnorm.le
  exact hle_mk.trans (((W.mkQL.comp A).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hWnorm (norm_nonneg x)))

/-- The completed tensor product of two finite-rank bounded operators has finite range. -/
theorem hasFiniteRange_mapL {A : E₁ →L[𝕜] F₁} {B : E₂ →L[𝕜] F₂}
    (hA : LinearMap.HasFiniteRange (A : E₁ →ₗ[𝕜] F₁))
    (hB : LinearMap.HasFiniteRange (B : E₂ →ₗ[𝕜] F₂)) :
    LinearMap.HasFiniteRange (mapL A B : HilbertTensor 𝕜 E₁ E₂ →ₗ[𝕜] HilbertTensor 𝕜 F₁ F₂) := by
  classical
  obtain ⟨s₁, hs₁⟩ := hA; obtain ⟨s₂, hs₂⟩ := hB
  let U : Submodule 𝕜 (HilbertTensor 𝕜 F₁ F₂) :=
    Submodule.span 𝕜 ((fun p : F₁ × F₂ ↦ tmul 𝕜 p.1 p.2) '' ((s₁ ×ˢ s₂ : Finset _) : Set _))
  have : FiniteDimensional 𝕜 U :=
    FiniteDimensional.span_of_finite 𝕜 (((s₁ ×ˢ s₂).finite_toSet).image _)
  have htmul (x : E₁) (y : E₂) : mapL A B (tmul 𝕜 x y) ∈ U := by
    rw [mapL_tmul]
    have hx : A x ∈ Submodule.span 𝕜 (s₁ : Set F₁) := by
      rw [hs₁]; exact LinearMap.mem_range_self _ x
    have hy : B y ∈ Submodule.span 𝕜 (s₂ : Set F₂) := by
      rw [hs₂]; exact LinearMap.mem_range_self _ y
    refine Submodule.span_induction (p := fun u _ ↦ tmul 𝕜 u (B y) ∈ U)
      (fun u hu ↦ Submodule.span_induction (p := fun v _ ↦ tmul 𝕜 u v ∈ U)
        (fun v hv ↦ Submodule.subset_span ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
        (by simp) (fun _ _ _ _ hv₁ hv₂ ↦ by rw [tmul_add]; exact U.add_mem hv₁ hv₂)
        (fun c _ _ hv ↦ by rw [tmul_smul]; exact U.smul_mem c hv) hy)
      (by simp) (fun _ _ _ _ hu₁ hu₂ ↦ by rw [add_tmul]; exact U.add_mem hu₁ hu₂)
      (fun c _ _ hu ↦ by rw [smul_tmul']; exact U.smul_mem c hu) hx
  have hle : LinearMap.range
      (mapL A B : HilbertTensor 𝕜 E₁ E₂ →ₗ[𝕜] HilbertTensor 𝕜 F₁ F₂) ≤ U := by
    rintro _ ⟨w, rfl⟩
    refine UniformSpace.Completion.induction_on w
      (U.isClosed_of_finiteDimensional.preimage (mapL A B).continuous) fun t ↦ ?_
    refine TensorProduct.inductionOn t (fun x y ↦ by rw [← tmul_def]; exact htmul x y)
      fun a b ha hb ↦ by
        change mapL A B (((a + b : E₁ ⊗[𝕜] E₂) : HilbertTensor 𝕜 E₁ E₂)) ∈ U
        rw [UniformSpace.Completion.coe_add, map_add]; exact U.add_mem ha hb
  have : FiniteDimensional 𝕜
      (LinearMap.range (mapL A B : HilbertTensor 𝕜 E₁ E₂ →ₗ[𝕜] HilbertTensor 𝕜 F₁ F₂)) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

/-- The completed tensor product `mapL A B` of two compact operators between inner product spaces
over `ℝ` or `ℂ` is compact. -/
theorem isCompactOperator_mapL {A : E₁ →L[𝕜] F₁} {B : E₂ →L[𝕜] F₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) : IsCompactOperator (mapL A B) := by
  have hstep (n : ℕ) : ∃ (R₁ : E₁ →L[𝕜] F₁) (R₂ : E₂ →L[𝕜] F₂),
      LinearMap.HasFiniteRange (R₁ : E₁ →ₗ[𝕜] F₁) ∧ LinearMap.HasFiniteRange (R₂ : E₂ →ₗ[𝕜] F₂) ∧
      ‖A - R₁‖ ≤ 1 / ((n : ℝ) + 1) ∧ ‖B - R₂‖ ≤ 1 / ((n : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨R₁, hR₁, hR₁n⟩ := exists_hasFiniteRange_norm_sub_le_of_isCompactOperator hA hpos
    obtain ⟨R₂, hR₂, hR₂n⟩ := exists_hasFiniteRange_norm_sub_le_of_isCompactOperator hB hpos
    exact ⟨R₁, R₂, hR₁, hR₂, hR₁n, hR₂n⟩
  choose R₁ R₂ hR₁ hR₂ hR₁n hR₂n using hstep
  have htend : Tendsto (fun n ↦ mapL (R₁ n) (R₂ n)) atTop (𝓝 (mapL A B)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (‖B‖ + (‖A‖ + 1)) * (1 / ((n : ℝ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hdecomp : mapL (R₁ n) (R₂ n) - mapL A B = mapL (R₁ n - A) B + mapL (R₁ n) (R₂ n - B) :=
        hom_ext fun x y ↦ by simp [sub_eq_add_neg, add_tmul, tmul_add]; abel
      have h1 : ‖R₁ n - A‖ ≤ 1 / ((n : ℝ) + 1) := by rw [norm_sub_rev]; exact hR₁n n
      have h2 : ‖R₂ n - B‖ ≤ 1 / ((n : ℝ) + 1) := by rw [norm_sub_rev]; exact hR₂n n
      have hR₁_bound : ‖R₁ n‖ ≤ ‖A‖ + 1 := by
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have ht : ‖R₁ n‖ ≤ ‖R₁ n - A‖ + ‖A‖ := by
          simpa [sub_add_cancel] using norm_add_le (R₁ n - A) A
        linarith
      calc ‖mapL (R₁ n) (R₂ n) - mapL A B‖
          = ‖mapL (R₁ n - A) B + mapL (R₁ n) (R₂ n - B)‖ := by rw [hdecomp]
        _ ≤ ‖mapL (R₁ n - A) B‖ + ‖mapL (R₁ n) (R₂ n - B)‖ := norm_add_le _ _
        _ ≤ ‖R₁ n - A‖ * ‖B‖ + ‖R₁ n‖ * ‖R₂ n - B‖ :=
            add_le_add (norm_mapL_le _ _) (norm_mapL_le _ _)
        _ ≤ (1 / ((n : ℝ) + 1)) * ‖B‖ + (‖A‖ + 1) * (1 / ((n : ℝ) + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg B))
              (mul_le_mul hR₁_bound h2 (norm_nonneg _) (by positivity))
        _ = (‖B‖ + (‖A‖ + 1)) * (1 / ((n : ℝ) + 1)) := by ring
    · simpa using (tendsto_const_nhds (x := ‖B‖ + (‖A‖ + 1))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun n ↦
    (hasFiniteRange_mapL (hR₁ n) (hR₂ n)).isCompactOperator)

/-- If `A` is compact and `F₂` is finite-dimensional, then `mapL A B` is compact. -/
theorem isCompactOperator_mapL_of_isCompactOperator_left_finiteDimensional
    [FiniteDimensional 𝕜 F₂] {A : E₁ →L[𝕜] F₁} (hA : IsCompactOperator A) (B : E₂ →L[𝕜] F₂) :
    IsCompactOperator (mapL A B) :=
  isCompactOperator_mapL hA (LinearMap.HasFiniteRange.isCompactOperator
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite 𝕜 (LinearMap.range (B : E₂ →ₗ[𝕜] F₂)))))

/-- If `B` is compact and `F₁` is finite-dimensional, then `mapL A B` is compact. -/
theorem isCompactOperator_mapL_of_isCompactOperator_right_finiteDimensional
    [FiniteDimensional 𝕜 F₁] (A : E₁ →L[𝕜] F₁) {B : E₂ →L[𝕜] F₂} (hB : IsCompactOperator B) :
    IsCompactOperator (mapL A B) :=
  isCompactOperator_mapL (LinearMap.HasFiniteRange.isCompactOperator
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite 𝕜 (LinearMap.range (A : E₁ →ₗ[𝕜] F₁)))))
    hB
end CompactMapL

/-! ### The tensor sum operator `tensorSumCLM` -/

section TensorSumDef
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
/-- The bounded tensor sum operator $K_1 \mathbin{\widehat{\otimes}} \mathrm{id}_{H_2} +
\mathrm{id}_{H_1} \mathbin{\widehat{\otimes}} K_2$ on `HilbertTensor 𝕜 H₁ H₂`. -/
noncomputable def tensorSumCLM (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    HilbertTensor 𝕜 H₁ H₂ →L[𝕜] HilbertTensor 𝕜 H₁ H₂ :=
  mapL K₁ (.id 𝕜 H₂) + mapL (.id 𝕜 H₁) K₂

/-- Definitional unfolding of `tensorSumCLM`. -/
theorem tensorSumCLM_def (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    tensorSumCLM K₁ K₂ = mapL K₁ (.id 𝕜 H₂) + mapL (.id 𝕜 H₁) K₂ := by rfl

/-- Action of `tensorSumCLM K₁ K₂` on completed pure tensors. -/
@[simp, grind =] theorem tensorSumCLM_tmul (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) (x : H₁)
    (y : H₂) : tensorSumCLM K₁ K₂ (tmul 𝕜 x y) = tmul 𝕜 (K₁ x) y + tmul 𝕜 x (K₂ y) := by
  simp [tensorSumCLM_def]

/-- `tensorSumCLM 0 K₂` equals `mapL (.id 𝕜 H₁) K₂`. -/
@[simp, grind =] theorem tensorSumCLM_zero_left (K₂ : H₂ →L[𝕜] H₂) :
    tensorSumCLM (0 : H₁ →L[𝕜] H₁) K₂ = mapL (.id 𝕜 H₁) K₂ := by simp [tensorSumCLM_def]

/-- `tensorSumCLM K₁ 0` equals `mapL K₁ (.id 𝕜 H₂)`. -/
@[simp, grind =] theorem tensorSumCLM_zero_right (K₁ : H₁ →L[𝕜] H₁) :
    tensorSumCLM K₁ (0 : H₂ →L[𝕜] H₂) = mapL K₁ (.id 𝕜 H₂) := by simp [tensorSumCLM_def]

/-- `tensorSumCLM 0 0` is the zero operator. -/
@[grind =] theorem tensorSumCLM_zero_zero :
    tensorSumCLM (0 : H₁ →L[𝕜] H₁) (0 : H₂ →L[𝕜] H₂) = 0 := by simp [tensorSumCLM_def]

/-- Additivity of `tensorSumCLM` in both arguments simultaneously. -/
theorem tensorSumCLM_add (A₁ B₁ : H₁ →L[𝕜] H₁) (A₂ B₂ : H₂ →L[𝕜] H₂) :
    tensorSumCLM (A₁ + B₁) (A₂ + B₂) = tensorSumCLM A₁ A₂ + tensorSumCLM B₁ B₂ :=
  hom_ext fun x y ↦ by simp [add_tmul, tmul_add]; abel

/-- Scalar homogeneity of `tensorSumCLM`. -/
theorem tensorSumCLM_smul (c : 𝕜) (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    tensorSumCLM (c • K₁) (c • K₂) = c • tensorSumCLM K₁ K₂ :=
  hom_ext fun x y ↦ by simp [smul_add]

/-- Operator-norm triangle bound `‖tensorSumCLM K₁ K₂‖ ≤ ‖K₁‖ + ‖K₂‖`. -/
theorem norm_tensorSumCLM_le (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    ‖tensorSumCLM K₁ K₂‖ ≤ ‖K₁‖ + ‖K₂‖ := by
  rw [tensorSumCLM_def]
  exact (norm_add_le _ _).trans <| add_le_add
    ((norm_mapL_le K₁ _).trans (mul_le_of_le_one_right (norm_nonneg K₁)
      ContinuousLinearMap.norm_id_le))
    ((norm_mapL_le _ K₂).trans (mul_le_of_le_one_left (norm_nonneg K₂)
      ContinuousLinearMap.norm_id_le))

/-- The two summands `mapL K₁ (.id 𝕜 H₂)` and `mapL (.id 𝕜 H₁) K₂` commute. -/
theorem commute_mapL_left_right (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    Commute (mapL K₁ (.id 𝕜 H₂)) (mapL (.id 𝕜 H₁) K₂) :=
  hom_ext fun x y ↦ by simp [ContinuousLinearMap.mul_def]

/-- Inner product of `tensorSumCLM K₁ K₂` on completed pure tensors. -/
theorem inner_tensorSumCLM_tmul (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) (x₁ x₂ : H₁) (y₁ y₂ : H₂) :
    ⟪tensorSumCLM K₁ K₂ (tmul 𝕜 x₁ y₁), tmul 𝕜 x₂ y₂⟫_𝕜 =
      ⟪K₁ x₁, x₂⟫_𝕜 * ⟪y₁, y₂⟫_𝕜 + ⟪x₁, x₂⟫_𝕜 * ⟪K₂ y₁, y₂⟫_𝕜 := by
  rw [tensorSumCLM_tmul, inner_add_left, inner_tmul, inner_tmul]

/-- Flipping factors via `commIsometry` intertwines `tensorSumCLM K₁ K₂` and
`tensorSumCLM K₂ K₁`. -/
theorem commIsometry_comp_tensorSumCLM (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    (commIsometry 𝕜 H₁ H₂ : HilbertTensor 𝕜 H₁ H₂ →L[𝕜] HilbertTensor 𝕜 H₂ H₁) ∘L
        tensorSumCLM K₁ K₂ =
      tensorSumCLM K₂ K₁ ∘L
        (commIsometry 𝕜 H₁ H₂ : HilbertTensor 𝕜 H₁ H₂ →L[𝕜] HilbertTensor 𝕜 H₂ H₁) :=
  hom_ext fun x y ↦ by simp [add_comm]

/-- Conjugating `tensorSumCLM K₁ K₂` by `commIsometry 𝕜 H₁ H₂` yields `tensorSumCLM K₂ K₁`. -/
theorem commIsometry_conj_tensorSumCLM (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    (commIsometry 𝕜 H₁ H₂ : HilbertTensor 𝕜 H₁ H₂ →L[𝕜] HilbertTensor 𝕜 H₂ H₁) ∘L
        tensorSumCLM K₁ K₂ ∘L
        ((commIsometry 𝕜 H₁ H₂).symm : HilbertTensor 𝕜 H₂ H₁ →L[𝕜] HilbertTensor 𝕜 H₁ H₂) =
      tensorSumCLM K₂ K₁ :=
  hom_ext fun y x ↦ by simp [add_comm]

private lemma re_inner_mapL_id_right_nonneg {K₁ : H₁ →L[𝕜] H₁} (hK₁ : K₁.IsPositive)
    (u : HilbertTensor 𝕜 H₁ H₂) : 0 ≤ RCLike.re ⟪mapL K₁ (.id 𝕜 H₂) u, u⟫_𝕜 := by
  have hclosed : IsClosed {w : HilbertTensor 𝕜 H₁ H₂ |
      0 ≤ RCLike.re ⟪mapL K₁ (.id 𝕜 H₂) w, w⟫_𝕜} := isClosed_le continuous_const
    (RCLike.continuous_re.comp ((mapL K₁ (.id 𝕜 H₂)).continuous.inner continuous_id))
  refine UniformSpace.Completion.induction_on u hclosed fun t ↦ ?_
  have hmem_span : ∃ (n : ℕ) (x : Fin n → H₁) (y : Fin n → H₂),
      t = ∑ i : Fin n, x i ⊗ₜ[𝕜] y i := by
    refine TensorProduct.inductionOn t (fun a b ↦ ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩) ?_
    rintro _ _ ⟨n₁, x₁, y₁, rfl⟩ ⟨n₂, x₂, y₂, rfl⟩
    exact ⟨n₁ + n₂, Fin.append x₁ x₂, Fin.append y₁ y₂, by rw [Fin.sum_univ_add]; simp⟩
  obtain ⟨n, x, y, rfl⟩ := hmem_span
  let W : Submodule 𝕜 H₂ := Submodule.span 𝕜 (Set.range y)
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
  let e : OrthonormalBasis (Fin (Module.finrank 𝕜 W)) 𝕜 W := stdOrthonormalBasis 𝕜 W
  let c (i : Fin n) (j : Fin (Module.finrank 𝕜 W)) : 𝕜 :=
    e.repr ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  let v (j : Fin (Module.finrank 𝕜 W)) : H₁ := ∑ i : Fin n, c i j • x i
  have ht_eq : ((∑ i : Fin n, x i ⊗ₜ[𝕜] y i : H₁ ⊗[𝕜] H₂) : HilbertTensor 𝕜 H₁ H₂) =
      ∑ j : Fin (Module.finrank 𝕜 W), tmul 𝕜 (v j) (e j : H₂) := by
    have hy_sum (i : Fin n) : y i = ∑ j : Fin (Module.finrank 𝕜 W), c i j • (e j : H₂) := by
      simpa [c] using (congrArg Subtype.val (e.sum_repr ⟨y i, Submodule.subset_span ⟨i, rfl⟩⟩)).symm
    have h1 : ((∑ i : Fin n, x i ⊗ₜ[𝕜] y i : H₁ ⊗[𝕜] H₂) : HilbertTensor 𝕜 H₁ H₂) =
        ∑ i : Fin n, tmul 𝕜 (x i) (y i) :=
      (map_sum (UniformSpace.Completion.toComplL : H₁ ⊗[𝕜] H₂ →L[𝕜] HilbertTensor 𝕜 H₁ H₂)
        (fun i ↦ x i ⊗ₜ[𝕜] y i) Finset.univ).trans
        (Finset.sum_congr rfl fun i _ ↦ (tmul_def (x i) (y i)).symm)
    rw [h1]
    calc ∑ i : Fin n, tmul 𝕜 (x i) (y i)
        = ∑ i : Fin n, ∑ j : Fin (Module.finrank 𝕜 W), c i j • tmul 𝕜 (x i) (e j : H₂) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have := map_sum (tmulRight 𝕜 (x i)) (fun j ↦ c i j • (e j : H₂)) Finset.univ
            rw [← hy_sum i, tmulRight_apply] at this; simpa using this
      _ = ∑ j : Fin (Module.finrank 𝕜 W), ∑ i : Fin n, tmul 𝕜 (c i j • x i) (e j : H₂) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [smul_tmul']
      _ = ∑ j : Fin (Module.finrank 𝕜 W), tmul 𝕜 (v j) (e j : H₂) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← tmulLeft_apply, map_sum]; simp_rw [tmulLeft_apply]
  change 0 ≤ RCLike.re ⟪mapL K₁ (.id 𝕜 H₂)
      ((∑ i : Fin n, x i ⊗ₜ[𝕜] y i : H₁ ⊗[𝕜] H₂) : HilbertTensor 𝕜 H₁ H₂),
      ((∑ i : Fin n, x i ⊗ₜ[𝕜] y i : H₁ ⊗[𝕜] H₂) : HilbertTensor 𝕜 H₁ H₂)⟫_𝕜
  rw [ht_eq, map_sum, sum_inner]
  have hterm (j : Fin (Module.finrank 𝕜 W)) :
      ⟪mapL K₁ (.id 𝕜 H₂) (tmul 𝕜 (v j) (e j : H₂)),
        ∑ l : Fin (Module.finrank 𝕜 W), tmul 𝕜 (v l) (e l : H₂)⟫_𝕜 = ⟪K₁ (v j), v j⟫_𝕜 := by
    rw [mapL_tmul, ContinuousLinearMap.id_apply, inner_sum, Finset.sum_eq_single j]
    · have hnorm : ⟪(e j : H₂), (e j : H₂)⟫_𝕜 = 1 := by
        change ⟪e j, e j⟫_𝕜 = 1; rw [orthonormal_iff_ite.mp e.orthonormal j j]; simp
      rw [inner_tmul, hnorm, mul_one]
    · intro l _ hlj
      have horth : ⟪(e j : H₂), (e l : H₂)⟫_𝕜 = 0 := by
        change ⟪e j, e l⟫_𝕜 = 0; rw [orthonormal_iff_ite.mp e.orthonormal j l]; simp [Ne.symm hlj]
      rw [inner_tmul, horth, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hterm, map_sum]; exact Finset.sum_nonneg fun j _ ↦ hK₁.re_inner_nonneg_left (v j)

/-- Tensoring a positive operator on the right with the identity yields a positive operator. -/
theorem isPositive_mapL_id_right [CompleteSpace H₁] {K₁ : H₁ →L[𝕜] H₁} (hK₁ : K₁.IsPositive) :
    (mapL K₁ (.id 𝕜 H₂)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨by rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_mapL_id_right,
      hK₁.isSelfAdjoint.adjoint_eq],
    fun u ↦ by rw [ContinuousLinearMap.reApplyInnerSelf_apply]
               exact re_inner_mapL_id_right_nonneg hK₁ u⟩

/-- Tensoring a positive operator on the left with the identity yields a positive operator. -/
theorem isPositive_mapL_id_left [CompleteSpace H₂] {K₂ : H₂ →L[𝕜] H₂} (hK₂ : K₂.IsPositive) :
    (mapL (.id 𝕜 H₁) K₂).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨by rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_mapL_id_left,
      hK₂.isSelfAdjoint.adjoint_eq], fun u ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  have hmap : commIsometry 𝕜 H₁ H₂ (mapL (.id 𝕜 H₁) K₂ u) =
      mapL K₂ (.id 𝕜 H₁) (commIsometry 𝕜 H₁ H₂ u) :=
    DFunLike.congr_fun (commIsometry_comp_mapL (.id 𝕜 H₁) K₂) u
  rw [show ⟪mapL (.id 𝕜 H₁) K₂ u, u⟫_𝕜 =
      ⟪mapL K₂ (.id 𝕜 H₁) (commIsometry 𝕜 H₁ H₂ u), commIsometry 𝕜 H₁ H₂ u⟫_𝕜 by
    rw [← hmap, (commIsometry 𝕜 H₁ H₂).inner_map_map]]
  exact re_inner_mapL_id_right_nonneg hK₂ (commIsometry 𝕜 H₁ H₂ u)

section AdjointPositive
variable [CompleteSpace H₁] [CompleteSpace H₂]
/-- Hilbert-space adjoint of `tensorSumCLM K₁ K₂`. -/
@[simp, grind =] theorem adjoint_tensorSumCLM (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    (tensorSumCLM K₁ K₂).adjoint = tensorSumCLM K₁.adjoint K₂.adjoint := by
  rw [tensorSumCLM_def, map_add, adjoint_mapL_id_right, adjoint_mapL_id_left, tensorSumCLM_def]

/-- `star` compatibility of `tensorSumCLM K₁ K₂`. -/
@[simp, grind =] theorem star_tensorSumCLM (K₁ : H₁ →L[𝕜] H₁) (K₂ : H₂ →L[𝕜] H₂) :
    star (tensorSumCLM K₁ K₂) = tensorSumCLM (star K₁) (star K₂) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_tensorSumCLM]

/-- `tensorSumCLM K₁ K₂` is self-adjoint whenever `K₁` and `K₂` are self-adjoint. -/
theorem isSelfAdjoint_tensorSumCLM {K₁ : H₁ →L[𝕜] H₁} {K₂ : H₂ →L[𝕜] H₂}
    (h₁ : IsSelfAdjoint K₁) (h₂ : IsSelfAdjoint K₂) : IsSelfAdjoint (tensorSumCLM K₁ K₂) := by
  rw [isSelfAdjoint_iff, star_tensorSumCLM, h₁.star_eq, h₂.star_eq]

/-- The tensor sum `tensorSumCLM K₁ K₂` of two positive bounded operators is positive. -/
theorem isPositive_tensorSumCLM {K₁ : H₁ →L[𝕜] H₁} {K₂ : H₂ →L[𝕜] H₂}
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) : (tensorSumCLM K₁ K₂).IsPositive := by
  rw [tensorSumCLM_def]; exact (isPositive_mapL_id_right hK₁).add (isPositive_mapL_id_left hK₂)

/-- Nonnegativity of `RCLike.re ⟪tensorSumCLM K₁ K₂ u, u⟫_𝕜` for positive `K₁` and `K₂`. -/
theorem re_inner_tensorSumCLM_nonneg {K₁ : H₁ →L[𝕜] H₁} {K₂ : H₂ →L[𝕜] H₂}
    (hK₁ : K₁.IsPositive) (hK₂ : K₂.IsPositive) (u : HilbertTensor 𝕜 H₁ H₂) :
    0 ≤ RCLike.re ⟪tensorSumCLM K₁ K₂ u, u⟫_𝕜 :=
  (isPositive_tensorSumCLM hK₁ hK₂).re_inner_nonneg_left u
end AdjointPositive
end TensorSumDef

/-! ### Diagonalization, exact spectrum, and all four essential-spectrum regimes -/

private lemma exists_pos_norm_sub_ge_of_notMem_closure {ι : Type*} {f : ι → ℂ} {μ : ℂ}
    (h : μ ∉ closure (Set.range f)) : ∃ δ > 0, ∀ i : ι, δ ≤ ‖f i - μ‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl μ h
  exact ⟨δ, hδ, fun i ↦ not_lt.mp fun hlt ↦
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) (subset_closure ⟨i, rfl⟩)⟩

private lemma exists_diagonal_data_of_compact_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) (hsa : IsSelfAdjoint K) :
    ∃ (ι : Set H) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (d : ℓ^∞(ι, ℂ)),
      (∀ i, d i = (lam i : ℂ)) ∧ (∀ i, K (b i) = (lam i : ℂ) • b i) ∧
      ((b.repr : H →L[ℂ] ℓ²(ι, ℂ)) ∘L K ∘L (b.repr.symm : ℓ²(ι, ℂ) →L[ℂ] H) =
        lp.diagonalCLM (p := 2) d) ∧ (∀ ε > 0, {i : ι | ε ≤ ‖d i‖}.Finite) := by
  obtain ⟨ι, b, ν, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hK
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa)
  have hreal (i : ι) : ν i = ((ν i).re : ℂ) := by
    have him := congrArg Complex.im <|
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa).conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
    rw [Complex.conj_im] at him; exact Complex.ext rfl (by simp; linarith)
  let lam : ι → ℝ := fun i ↦ (ν i).re
  have hKbi (i : ι) : K (b i) = (lam i : ℂ) • b i := by
    have h1 : K (i : H) = ν i • (i : H) := (hev i).apply_eq_smul
    rw [congrFun hb i, h1, hreal i]
  have hbound (i : ι) : ‖(lam i : ℂ)‖ ≤ ‖K‖ := by
    simpa [hKbi i, norm_smul, b.orthonormal.1 i] using K.le_opNorm (b i)
  let d : ℓ^∞(ι, ℂ) :=
    ⟨fun i ↦ (lam i : ℂ), memℓp_infty ⟨‖K‖, by rintro _ ⟨i, rfl⟩; exact hbound i⟩⟩
  refine ⟨ι, b, lam, d, fun _ ↦ rfl, hKbi, ?_, ?_⟩
  · ext x i
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lp.diagonalCLM_apply]
    change b.repr (K (b.repr.symm x)) i = (lam i : ℂ) * x i
    rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq,
      hKbi i, inner_smul_left]; simp only [Complex.conj_ofReal]; congr 1
    rw [← HilbertBasis.repr_apply_apply]
    exact congrArg (fun f : ℓ²(ι, ℂ) ↦ f i) (b.repr.apply_symm_apply x)
  · intro ε hε; by_contra hinf
    let emb := (Set.not_finite.mp hinf).natEmbedding
    let u : ℕ → H := fun n ↦ b (emb n).val
    have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := by simp [u, b.orthonormal.1]
    obtain ⟨m, n, hmn, hlt⟩ := hK.exists_dist_lt_of_norm_le hu_norm hε
    have himne : (emb m).val ≠ (emb n).val := fun heq ↦ hmn.ne (emb.injective (Subtype.ext heq))
    have horth : ⟪K (u m), K (u n)⟫_ℂ = 0 := by
      dsimp only [u]
      rw [hKbi, hKbi, inner_smul_left, inner_smul_right, b.orthonormal.2 himne, mul_zero, mul_zero]
    have hsq := norm_sub_sq (𝕜 := ℂ) (K (u m)) (K (u n)); rw [horth, RCLike.zero_re] at hsq
    have hKm : ‖K (u m)‖ = ‖d (emb m).val‖ := by simp [u, hKbi, norm_smul, b.orthonormal.1, d]
    have hm : ε ≤ ‖d (emb m).val‖ := (emb m).property
    rw [dist_eq_norm] at hlt; change ‖K (u m) - K (u n)‖ < ε at hlt
    nlinarith [sq_nonneg ‖K (u n)‖, norm_nonneg (K (u m) - K (u n))]

private lemma exists_max_re_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H} (hsa : IsSelfAdjoint K)
    (hp : ∃ μ ∈ spectrum ℂ K, 0 < μ.re) :
    ∃ M : ℝ, 0 < M ∧ (M : ℂ) ∈ spectrum ℂ K ∧ ∀ μ ∈ spectrum ℂ K, μ.re ≤ M := by
  obtain ⟨μ₀, hμ₀, hpos⟩ := hp
  obtain ⟨_, ⟨ν, hν, rfl⟩, hmax⟩ := ((spectrum.isCompact ℂ K).image
    Complex.continuous_re).exists_isMaxOn ⟨μ₀.re, μ₀, hμ₀, rfl⟩ continuousOn_id
  have him : ν.im = 0 := by simpa using congrArg Complex.im (hsa.mem_spectrum_eq_re hν)
  have hνeq : (ν.re : ℂ) = ν := Complex.ext rfl (by simp [him])
  exact ⟨ν.re, hpos.trans_le (hmax ⟨μ₀, hμ₀, rfl⟩), hνeq.symm ▸ hν, fun μ hμ ↦ hmax ⟨μ, hμ, rfl⟩⟩

private lemma exists_pos_re_mem_spectrum_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : H →L[ℂ] H} (hK : IsCompactOperator K)
    (hpos : K.IsPositive) (hne : K ≠ 0) : ∃ μ ∈ spectrum ℂ K, 0 < μ.re := by
  obtain ⟨μ, hμ, hμ0⟩ :=
    ContinuousLinearMap.exists_ne_zero_mem_spectrum_of_ne_zero hK hpos.isSelfAdjoint hne
  have hnn := ContinuousLinearMap.re_nonneg_of_mem_spectrum_of_isPositive hK hpos hμ
  have him : μ.im = 0 := by
    simpa using congrArg Complex.im (hpos.isSelfAdjoint.mem_spectrum_eq_re hμ)
  exact ⟨μ, hμ, lt_of_le_of_ne hnn fun hre ↦ hμ0 (Complex.ext hre.symm him)⟩

section SwapHelper
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
private lemma essentialSpectrum_tensorSumCLM_swap (K₁ : H₁ →L[ℂ] H₁) (K₂ : H₂ →L[ℂ] H₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₂ K₁) =
      ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) := by
  rw [← commIsometry_conj_tensorSumCLM K₁ K₂,
    ContinuousLinearMap.essentialSpectrum_conj_linearIsometryEquiv]
end SwapHelper

section SpectralTheory
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
private lemma exists_tensorSum_diag_data {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ∃ (ι₁ : Set H₁) (ι₂ : Set H₂) (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
      (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (d₁ : ℓ^∞(ι₁, ℂ)) (d₂ : ℓ^∞(ι₂, ℂ))
      (d : ℓ^∞(ι₁ × ι₂, ℂ)),
      (∀ i, d₁ i = (lam₁ i : ℂ)) ∧ (∀ j, d₂ j = (lam₂ j : ℂ)) ∧
      (∀ i, K₁ (b₁ i) = (lam₁ i : ℂ) • b₁ i) ∧ (∀ j, K₂ (b₂ j) = (lam₂ j : ℂ) • b₂ j) ∧
      (∀ p, d p = d₁ p.1 + d₂ p.2) ∧
      (spectrum ℂ K₁ = closure (Set.range d₁)) ∧ (spectrum ℂ K₂ = closure (Set.range d₂)) ∧
      (∀ ε > 0, {i : ι₁ | ε ≤ ‖d₁ i‖}.Finite) ∧ (∀ ε > 0, {j : ι₂ | ε ≤ ‖d₂ j‖}.Finite) ∧
      (((b₁.tensorProduct b₂).repr : HilbertTensor ℂ H₁ H₂ →L[ℂ] ℓ²(ι₁ × ι₂, ℂ)) ∘L
        tensorSumCLM K₁ K₂ ∘L
        ((b₁.tensorProduct b₂).repr.symm : ℓ²(ι₁ × ι₂, ℂ) →L[ℂ] HilbertTensor ℂ H₁ H₂) =
        lp.diagonalCLM (p := 2) d) := by
  obtain ⟨ι₁, b₁, lam₁, d₁, hd₁, hK₁b, hconj₁, hfin₁⟩ :=
    exists_diagonal_data_of_compact_selfAdjoint hK₁ hsa₁
  obtain ⟨ι₂, b₂, lam₂, d₂, hd₂, hK₂b, hconj₂, hfin₂⟩ :=
    exists_diagonal_data_of_compact_selfAdjoint hK₂ hsa₂
  let d : ℓ^∞(ι₁ × ι₂, ℂ) := ⟨fun p ↦ d₁ p.1 + d₂ p.2, memℓp_infty ⟨‖d₁‖ + ‖d₂‖, by
    rintro _ ⟨p, rfl⟩; exact (norm_add_le _ _).trans (add_le_add
      (lp.norm_apply_le_norm ENNReal.top_ne_zero d₁ p.1)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero d₂ p.2))⟩⟩
  let b := b₁.tensorProduct b₂
  refine ⟨ι₁, ι₂, b₁, b₂, lam₁, lam₂, d₁, d₂, d, hd₁, hd₂, hK₁b, hK₂b, fun _ ↦ rfl,
    by rw [← ContinuousLinearMap.spectrum_conj_linearIsometryEquiv b₁.repr K₁, hconj₁,
      lp.spectrum_diagonalCLM],
    by rw [← ContinuousLinearMap.spectrum_conj_linearIsometryEquiv b₂.repr K₂, hconj₂,
      lp.spectrum_diagonalCLM], hfin₁, hfin₂, ?_⟩
  ext x p
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lp.diagonalCLM_apply]
  change b.repr (tensorSumCLM K₁ K₂ (b.repr.symm x)) p = (d₁ p.1 + d₂ p.2) * x p
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
    (isSelfAdjoint_tensorSumCLM hsa₁ hsa₂).adjoint_eq]
  have hTb : tensorSumCLM K₁ K₂ (b p) = (d₁ p.1 + d₂ p.2) • b p := by
    dsimp only [b]
    rw [HilbertBasis.tensorProduct_apply', ← tmul_def, tensorSumCLM_tmul, hK₁b, hK₂b, hd₁, hd₂,
      smul_tmul', tmul_smul, ← add_smul]
  rw [hTb, inner_smul_left,
    show starRingEnd ℂ (d₁ p.1 + d₂ p.2) = d₁ p.1 + d₂ p.2 by
      rw [hd₁ p.1, hd₂ p.2, map_add, Complex.conj_ofReal, Complex.conj_ofReal]]
  congr 1; rw [← HilbertBasis.repr_apply_apply]
  exact congrArg (fun f : ℓ²(ι₁ × ι₂, ℂ) ↦ f p) (b.repr.apply_symm_apply x)

/-- Joint diagonalization of `tensorSumCLM K₁ K₂` for compact self-adjoint `K₁` and `K₂`. -/
theorem tensorSumCLM_conj_diagonal {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ∃ (ι₁ : Set H₁) (ι₂ : Set H₂) (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
      (lam₁ : ι₁ → ℝ) (lam₂ : ι₂ → ℝ) (d : ℓ^∞(ι₁ × ι₂, ℂ)),
      (∀ i, K₁ (b₁ i) = (lam₁ i : ℂ) • b₁ i) ∧ (∀ j, K₂ (b₂ j) = (lam₂ j : ℂ) • b₂ j) ∧
      (∀ p, d p = (lam₁ p.1 : ℂ) + (lam₂ p.2 : ℂ)) ∧
      ((b₁.tensorProduct b₂).repr : HilbertTensor ℂ H₁ H₂ →L[ℂ] ℓ²(ι₁ × ι₂, ℂ)) ∘L
        tensorSumCLM K₁ K₂ ∘L
        ((b₁.tensorProduct b₂).repr.symm : ℓ²(ι₁ × ι₂, ℂ) →L[ℂ] HilbertTensor ℂ H₁ H₂) =
        lp.diagonalCLM (p := 2) d := by
  obtain ⟨ι₁, ι₂, b₁, b₂, lam₁, lam₂, d₁, d₂, d, hd₁, hd₂, hK₁b, hK₂b, hd, _, _, _, _, hconj⟩ :=
    exists_tensorSum_diag_data hK₁ hsa₁ hK₂ hsa₂
  exact ⟨ι₁, ι₂, b₁, b₂, lam₁, lam₂, d, hK₁b, hK₂b,
    fun p ↦ by rw [hd p, hd₁ p.1, hd₂ p.2], hconj⟩

/-- Exact spectrum of `tensorSumCLM K₁ K₂` for compact self-adjoint `K₁, K₂`:
`σ(K₁ ⊗ id + id ⊗ K₂) = σ(K₁) + σ(K₂)`. -/
theorem spectrum_tensorSumCLM {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    spectrum ℂ (tensorSumCLM K₁ K₂) = Set.image2 (· + ·) (spectrum ℂ K₁) (spectrum ℂ K₂) := by
  obtain ⟨ι₁, ι₂, b₁, b₂, _, _, d₁, d₂, d, _, _, _, _, hd, hspec₁, hspec₂, _, _, hconj⟩ :=
    exists_tensorSum_diag_data hK₁ hsa₁ hK₂ hsa₂
  have hspec : spectrum ℂ (tensorSumCLM K₁ K₂) = closure (Set.range d) := by
    rw [← ContinuousLinearMap.spectrum_conj_linearIsometryEquiv (b₁.tensorProduct b₂).repr,
      hconj, lp.spectrum_diagonalCLM]
  have hrange : Set.range d = Set.image2 (· + ·) (Set.range d₁) (Set.range d₂) := by
    ext z; exact ⟨fun ⟨⟨i, j⟩, h⟩ ↦ ⟨d₁ i, ⟨i, rfl⟩, d₂ j, ⟨j, rfl⟩, by simpa [hd] using h⟩,
      fun ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ ↦ ⟨(i, j), by simpa [hd] using h⟩⟩
  rw [hspec, hspec₁, hspec₂, hrange]
  refine Subset.antisymm ?_ ?_
  · have hclosed : IsClosed (Set.image2 (· + ·) (closure (Set.range d₁))
        (closure (Set.range d₂))) := by
      rw [← Set.image_prod]
      exact (((hspec₁ ▸ spectrum.isCompact ℂ K₁).prod
        (hspec₂ ▸ spectrum.isCompact ℂ K₂)).image continuous_add).isClosed
    exact closure_minimal (Set.image2_subset subset_closure subset_closure) hclosed
  · rw [← Set.image_prod, ← closure_prod_eq]
    exact (image_closure_subset_closure_image continuous_add).trans_eq (by rw [Set.image_prod])

private lemma essentialSpectrum_tensorSumCLM_subset_union {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) ⊆
      spectrum ℂ K₁ ∪ spectrum ℂ K₂ := by
  obtain ⟨ι₁, ι₂, b₁, b₂, _, _, d₁, d₂, d, _, _, _, _, hd, hspec₁, hspec₂, hfin₁, hfin₂, hconj⟩ :=
    exists_tensorSum_diag_data hK₁ hsa₁ hK₂ hsa₂
  intro μ hμ
  rw [← ContinuousLinearMap.essentialSpectrum_conj_linearIsometryEquiv
    (b₁.tensorProduct b₂).repr, hconj, lp.mem_essentialSpectrum_diagonalCLM_iff] at hμ
  by_contra hnot; rw [mem_union, not_or, hspec₁, hspec₂] at hnot
  obtain ⟨δ₁, hδ₁, hge₁⟩ := exists_pos_norm_sub_ge_of_notMem_closure hnot.1
  obtain ⟨δ₂, hδ₂, hge₂⟩ := exists_pos_norm_sub_ge_of_notMem_closure hnot.2
  let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub : {p : ι₁ × ι₂ | ‖d p - μ‖ < δ / 2} ⊆
      {i : ι₁ | δ / 2 ≤ ‖d₁ i‖} ×ˢ {j : ι₂ | δ / 2 ≤ ‖d₂ j‖} := by
    intro ⟨i, j⟩ hp; simp only [Set.mem_ofPred_eq, hd] at hp
    have ht1 : ‖d₁ i - μ‖ ≤ ‖d₁ i + d₂ j - μ‖ + ‖d₂ j‖ := by
      rw [show d₁ i - μ = (d₁ i + d₂ j - μ) - d₂ j by ring]; exact norm_sub_le _ _
    have ht2 : ‖d₂ j - μ‖ ≤ ‖d₁ i + d₂ j - μ‖ + ‖d₁ i‖ := by
      rw [show d₂ j - μ = (d₁ i + d₂ j - μ) - d₁ i by ring]; exact norm_sub_le _ _
    exact ⟨by change δ / 2 ≤ ‖d₁ i‖; linarith [hge₂ j, min_le_right δ₁ δ₂],
      by change δ / 2 ≤ ‖d₂ j‖; linarith [hge₁ i, min_le_left δ₁ δ₂]⟩
  exact hμ (δ / 2) (half_pos hδ)
    (((hfin₁ (δ / 2) (half_pos hδ)).prod (hfin₂ (δ / 2) (half_pos hδ))).subset hsub)

private lemma spectrum_left_subset_essentialSpectrum_tensorSumCLM
    (hH₂ : ¬ FiniteDimensional ℂ H₂) {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    spectrum ℂ K₁ ⊆ ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) := by
  obtain ⟨ι₁, ι₂, b₁, b₂, _, _, d₁, d₂, d, _, _, _, _, hd, hspec₁, _, _, hfin₂, hconj⟩ :=
    exists_tensorSum_diag_data hK₁ hsa₁ hK₂ hsa₂
  have : Infinite ι₂ := not_finite_iff_infinite.mp fun hfin ↦
    hH₂ ((finite_iff_finiteDimensional_of_hilbertBasis b₂).mp hfin)
  intro μ hμ
  rw [← ContinuousLinearMap.essentialSpectrum_conj_linearIsometryEquiv
    (b₁.tensorProduct b₂).repr, hconj, lp.mem_essentialSpectrum_diagonalCLM_iff]
  intro ε hε; rw [hspec₁] at hμ
  obtain ⟨_, ⟨i₀, rfl⟩, hi₀⟩ := Metric.mem_closure_iff.mp hμ (ε / 2) (half_pos hε)
  rw [dist_eq_norm, norm_sub_rev] at hi₀
  have hsmall : {j : ι₂ | ‖d₂ j‖ < ε / 2}.Infinite := by
    rw [show {j : ι₂ | ‖d₂ j‖ < ε / 2} = Set.univ \ {j : ι₂ | ε / 2 ≤ ‖d₂ j‖} by
      ext j; simp [not_le]]
    exact Set.infinite_univ.sdiff (hfin₂ (ε / 2) (half_pos hε))
  refine (hsmall.image (f := fun j : ι₂ ↦ (i₀, j)) fun _ _ _ _ h ↦ congrArg Prod.snd h).mono ?_
  rintro _ ⟨j, hj, rfl⟩; simp only [Set.mem_ofPred_eq, hd] at hj ⊢
  rw [show d₁ i₀ + d₂ j - μ = (d₁ i₀ - μ) + d₂ j by ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Essential spectrum in the infinite-infinite regime: `σ_e(T) = σ(K₁) ∪ σ(K₂)`. -/
theorem essentialSpectrum_tensorSumCLM_of_not_finiteDimensional
    (hH₁ : ¬ FiniteDimensional ℂ H₁) (hH₂ : ¬ FiniteDimensional ℂ H₂)
    {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) =
      spectrum ℂ K₁ ∪ spectrum ℂ K₂ :=
  Subset.antisymm (essentialSpectrum_tensorSumCLM_subset_union hK₁ hsa₁ hK₂ hsa₂) <|
    union_subset (spectrum_left_subset_essentialSpectrum_tensorSumCLM hH₂ hK₁ hsa₁ hK₂ hsa₂) <|
      essentialSpectrum_tensorSumCLM_swap K₁ K₂ ▸
        spectrum_left_subset_essentialSpectrum_tensorSumCLM hH₁ hK₂ hsa₂ hK₁ hsa₁

/-- Essential spectrum of `tensorSumCLM K₁ K₂` in the finite-finite regime is empty. -/
theorem essentialSpectrum_tensorSumCLM_of_finiteDimensional
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (K₁ : H₁ →L[ℂ] H₁) (K₂ : H₂ →L[ℂ] H₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) = ∅ := by
  have : FiniteDimensional ℂ (HilbertTensor ℂ H₁ H₂) := finiteDimensional_of_finiteDimensional
  exact ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional _

/-- Essential spectrum when `H₁` is finite-dimensional and `H₂` is infinite-dimensional:
`σ_e(tensorSumCLM K₁ K₂) = σ(K₁)`. -/
theorem essentialSpectrum_tensorSumCLM_of_finiteDimensional_left
    [FiniteDimensional ℂ H₁] (hH₂ : ¬ FiniteDimensional ℂ H₂)
    {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hsa₁ : IsSelfAdjoint K₁) (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) = spectrum ℂ K₁ := by
  have hK₁ : IsCompactOperator K₁ := LinearMap.HasFiniteRange.isCompactOperator
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (LinearMap.range (K₁ : H₁ →ₗ[ℂ] H₁))))
  refine Subset.antisymm ?_
    (spectrum_left_subset_essentialSpectrum_tensorSumCLM hH₂ hK₁ hsa₁ hK₂ hsa₂)
  obtain ⟨ι₁, ι₂, b₁, b₂, _, _, d₁, d₂, d, _, _, _, _, hd, hspec₁, _, _, hfin₂, hconj⟩ :=
    exists_tensorSum_diag_data hK₁ hsa₁ hK₂ hsa₂
  have : Finite ι₁ := (finite_iff_finiteDimensional_of_hilbertBasis b₁).mpr inferInstance
  intro μ hμ
  rw [← ContinuousLinearMap.essentialSpectrum_conj_linearIsometryEquiv
    (b₁.tensorProduct b₂).repr, hconj, lp.mem_essentialSpectrum_diagonalCLM_iff] at hμ
  by_contra hnot; rw [hspec₁] at hnot
  obtain ⟨δ, hδ, hge⟩ := exists_pos_norm_sub_ge_of_notMem_closure hnot
  have hsub : {p : ι₁ × ι₂ | ‖d p - μ‖ < δ / 2} ⊆ Set.univ ×ˢ {j : ι₂ | δ / 2 ≤ ‖d₂ j‖} := by
    intro ⟨i, j⟩ hp; simp only [Set.mem_ofPred_eq, hd] at hp
    have ht : ‖d₁ i - μ‖ ≤ ‖d₁ i + d₂ j - μ‖ + ‖d₂ j‖ :=
      by rw [show d₁ i - μ = (d₁ i + d₂ j - μ) - d₂ j by ring]; exact norm_sub_le _ _
    exact ⟨trivial, by change δ / 2 ≤ ‖d₂ j‖; linarith [hge i]⟩
  exact hμ (δ / 2) (half_pos hδ) ((Set.finite_univ.prod (hfin₂ (δ / 2) (half_pos hδ))).subset hsub)

/-- Essential spectrum when `H₁` is infinite-dimensional and `H₂` is finite-dimensional:
`σ_e(tensorSumCLM K₁ K₂) = σ(K₂)`. -/
theorem essentialSpectrum_tensorSumCLM_of_finiteDimensional_right
    (hH₁ : ¬ FiniteDimensional ℂ H₁) [FiniteDimensional ℂ H₂]
    {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁) (hsa₂ : IsSelfAdjoint K₂) :
    ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) = spectrum ℂ K₂ := by
  rw [← essentialSpectrum_tensorSumCLM_swap K₁ K₂]
  exact essentialSpectrum_tensorSumCLM_of_finiteDimensional_left hH₁ hsa₂ hK₁ hsa₁

/-- The spectrum of `tensorSumCLM K₁ K₂` is countable for compact self-adjoint `K₁` and `K₂`. -/
theorem countable_spectrum_tensorSumCLM {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    (spectrum ℂ (tensorSumCLM K₁ K₂)).Countable := by
  rw [spectrum_tensorSumCLM hK₁ hsa₁ hK₂ hsa₂, ← Set.image_prod]
  exact (hK₁.countable_spectrum.prod hK₂.countable_spectrum).image _

/-- `essentialSpectrum ℂ (tensorSumCLM K₁ K₂)` is countable for compact self-adjoint `K₁, K₂`. -/
theorem countable_essentialSpectrum_tensorSumCLM {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    (ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Countable :=
  (countable_spectrum_tensorSumCLM hK₁ hsa₁ hK₂ hsa₂).mono
    (ContinuousLinearMap.essentialSpectrum_subset_spectrum _)

/-! ### Discrete spectrum, cardinality bounds, finiteness, and threshold separation -/

section InfInf
variable (hH₁ : ¬ FiniteDimensional ℂ H₁) (hH₂ : ¬ FiniteDimensional ℂ H₂)
include hH₁ hH₂
/-- When `K₁ = 0` on infinite-dimensional `H₁, H₂`, `tensorSumCLM 0 K₂` has empty discrete
spectrum. -/
theorem spectrum_diff_essentialSpectrum_tensorSumCLM_eq_empty_of_zero_left
    {K₂ : H₂ →L[ℂ] H₂} (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂) :
    spectrum ℂ (tensorSumCLM (0 : H₁ →L[ℂ] H₁) K₂) \
      ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM (0 : H₁ →L[ℂ] H₁) K₂) = ∅ := by
  rw [spectrum_tensorSumCLM isCompactOperator_zero (IsSelfAdjoint.zero _) hK₂ hsa₂,
    essentialSpectrum_tensorSumCLM_of_not_finiteDimensional hH₁ hH₂
      isCompactOperator_zero (IsSelfAdjoint.zero _) hK₂ hsa₂]
  have : Nontrivial H₁ := not_subsingleton_iff_nontrivial.mp fun _ ↦ hH₁ inferInstance
  rw [spectrum.zero_eq, image2_singleton_left,
    show (0 + · : ℂ → ℂ) = id from funext zero_add, image_id, Set.sdiff_eq_empty]
  exact subset_union_right

/-- When `K₂ = 0` on infinite-dimensional `H₁, H₂`, `tensorSumCLM K₁ 0` has empty discrete
spectrum. -/
theorem spectrum_diff_essentialSpectrum_tensorSumCLM_eq_empty_of_zero_right
    {K₁ : H₁ →L[ℂ] H₁} (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁) :
    spectrum ℂ (tensorSumCLM K₁ (0 : H₂ →L[ℂ] H₂)) \
      ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ (0 : H₂ →L[ℂ] H₂)) = ∅ := by
  rw [← commIsometry_conj_tensorSumCLM (0 : H₂ →L[ℂ] H₂) K₁,
    ContinuousLinearMap.spectrum_conj_linearIsometryEquiv,
    ContinuousLinearMap.essentialSpectrum_conj_linearIsometryEquiv]
  exact spectrum_diff_essentialSpectrum_tensorSumCLM_eq_empty_of_zero_left hH₂ hH₁ hK₁ hsa₁
variable {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
  (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
  (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂)
include hK₁ hsa₁ hK₂ hsa₂
/-- Characterization of `σ(T) \ σ_e(T)` for `T = tensorSumCLM K₁ K₂` in the infinite-infinite
regime. -/
theorem mem_spectrum_diff_essentialSpectrum_tensorSumCLM_iff {μ : ℂ} :
    μ ∈ spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) ↔
      μ ∉ spectrum ℂ K₁ ∪ spectrum ℂ K₂ ∧
      ∃ μ₁ ∈ spectrum ℂ K₁ \ ({0} : Set ℂ), ∃ μ₂ ∈ spectrum ℂ K₂ \ ({0} : Set ℂ),
        μ = μ₁ + μ₂ := by
  rw [Set.mem_sdiff, spectrum_tensorSumCLM hK₁ hsa₁ hK₂ hsa₂,
    essentialSpectrum_tensorSumCLM_of_not_finiteDimensional hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂]
  refine ⟨fun ⟨⟨μ₁, hμ₁, μ₂, hμ₂, hsum⟩, hnot⟩ ↦ ?_,
    fun ⟨hnot, μ₁, hμ₁, μ₂, hμ₂, hsum⟩ ↦ ⟨⟨μ₁, hμ₁.1, μ₂, hμ₂.1, hsum.symm⟩, hnot⟩⟩
  dsimp only at hsum
  refine ⟨hnot, μ₁, ⟨hμ₁, fun h0 ↦ hnot (Or.inr ?_)⟩, μ₂, ⟨hμ₂, fun h0 ↦ hnot (Or.inl ?_)⟩,
    hsum.symm⟩
  · rw [mem_singleton_iff] at h0; rw [← hsum, h0, zero_add]; exact hμ₂
  · rw [mem_singleton_iff] at h0; rw [← hsum, h0, add_zero]; exact hμ₁

/-- In the infinite-infinite regime, `(σ(K₁) \ {0}).encard + 1 ≤ (σ_e(tensorSumCLM K₁ K₂)).encard`
for compact self-adjoint `K₁, K₂`. -/
theorem encard_left_add_one_le_essentialSpectrum_tensorSumCLM :
    (spectrum ℂ K₁ \ ({0} : Set ℂ)).encard + 1 ≤
      (ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).encard := by
  rw [essentialSpectrum_tensorSumCLM_of_not_finiteDimensional hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂]
  have h0 := hK₁.zero_mem_spectrum hH₁
  calc (spectrum ℂ K₁ \ ({0} : Set ℂ)).encard + 1
      = (insert (0 : ℂ) (spectrum ℂ K₁ \ ({0} : Set ℂ))).encard :=
        (Set.encard_insert_of_notMem (by simp)).symm
    _ = (spectrum ℂ K₁).encard := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0]
    _ ≤ (spectrum ℂ K₁ ∪ spectrum ℂ K₂).encard := Set.encard_mono subset_union_left

/-- In the infinite-infinite regime, `(σ(K₂) \ {0}).encard + 1 ≤ (σ_e(tensorSumCLM K₁ K₂)).encard`
for compact self-adjoint `K₁, K₂`. -/
theorem encard_right_add_one_le_essentialSpectrum_tensorSumCLM :
    (spectrum ℂ K₂ \ ({0} : Set ℂ)).encard + 1 ≤
      (ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).encard := by
  rw [← essentialSpectrum_tensorSumCLM_swap K₁ K₂]
  exact encard_left_add_one_le_essentialSpectrum_tensorSumCLM hH₂ hH₁ hK₂ hsa₂ hK₁ hsa₁

/-- In the infinite-infinite regime for compact self-adjoint `K₁, K₂`,
`(σ_e(tensorSumCLM K₁ K₂)).encard ≤ (σ(K₁) \ {0}).encard + (σ(K₂) \ {0}).encard + 1`. -/
theorem encard_essentialSpectrum_tensorSumCLM_le :
    (ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).encard ≤
      (spectrum ℂ K₁ \ ({0} : Set ℂ)).encard + (spectrum ℂ K₂ \ ({0} : Set ℂ)).encard + 1 := by
  rw [essentialSpectrum_tensorSumCLM_of_not_finiteDimensional hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂]
  have hsub : spectrum ℂ K₁ ∪ spectrum ℂ K₂ ⊆
      insert (0 : ℂ) ((spectrum ℂ K₁ \ {0}) ∪ (spectrum ℂ K₂ \ {0})) := by
    intro μ hμ; by_cases h0 : μ = 0
    · rw [h0]; exact mem_insert 0 _
    · exact mem_insert_of_mem 0 (hμ.elim (fun h ↦ Or.inl ⟨h, h0⟩) (fun h ↦ Or.inr ⟨h, h0⟩))
  exact (Set.encard_mono hsub).trans ((Set.encard_insert_le _ _).trans
    (add_le_add_left (Set.encard_union_le _ _) 1))

/-- In the infinite-infinite regime for compact self-adjoint `K₁, K₂`,
`(σ(T) \ σ_e(T)).encard ≤ (σ(K₁) \ {0}).encard * (σ(K₂) \ {0}).encard`. -/
theorem encard_discrete_tensorSumCLM_le :
    (spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).encard ≤
      (spectrum ℂ K₁ \ ({0} : Set ℂ)).encard * (spectrum ℂ K₂ \ ({0} : Set ℂ)).encard := by
  have hsub : spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) ⊆
      (fun p : ℂ × ℂ ↦ p.1 + p.2) '' ((spectrum ℂ K₁ \ {0}) ×ˢ (spectrum ℂ K₂ \ {0})) := by
    intro μ hμ
    rw [mem_spectrum_diff_essentialSpectrum_tensorSumCLM_iff hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂] at hμ
    rcases hμ with ⟨_, μ₁, hμ₁, μ₂, hμ₂, rfl⟩; exact ⟨(μ₁, μ₂), ⟨hμ₁, hμ₂⟩, rfl⟩
  exact (Set.encard_mono hsub).trans ((Set.encard_image_le _ _).trans_eq Set.encard_prod)

/-- In the infinite-infinite regime for compact self-adjoint `K₁, K₂`, `σ_e(tensorSumCLM K₁ K₂)`
is finite iff both `σ(K₁) \ {0}` and `σ(K₂) \ {0}` are finite. -/
theorem finite_essentialSpectrum_tensorSumCLM_iff :
    (ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Finite ↔
      (spectrum ℂ K₁ \ ({0} : Set ℂ)).Finite ∧ (spectrum ℂ K₂ \ ({0} : Set ℂ)).Finite := by
  rw [essentialSpectrum_tensorSumCLM_of_not_finiteDimensional hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂,
    Set.finite_union]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.subset sdiff_subset, h2.subset sdiff_subset⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · exact (h1.union (Set.finite_singleton 0)).subset fun x hx ↦
      if h0 : x = 0 then Or.inr h0 else Or.inl ⟨hx, h0⟩
  · exact (h2.union (Set.finite_singleton 0)).subset fun x hx ↦
      if h0 : x = 0 then Or.inr h0 else Or.inl ⟨hx, h0⟩

/-- In the infinite-infinite regime for compact self-adjoint `K₁, K₂`, `σ_e(tensorSumCLM K₁ K₂)`
is infinite iff `σ(K₁) \ {0}` or `σ(K₂) \ {0}` is infinite. -/
theorem infinite_essentialSpectrum_tensorSumCLM_iff :
    (ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Infinite ↔
      (spectrum ℂ K₁ \ ({0} : Set ℂ)).Infinite ∨ (spectrum ℂ K₂ \ ({0} : Set ℂ)).Infinite := by
  rw [Set.Infinite, Set.Infinite, Set.Infinite, ← not_and_or, not_iff_not]
  exact finite_essentialSpectrum_tensorSumCLM_iff hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂

private lemma infinite_discrete_of_infinite_left_ne_zero
    (hinf₁ : (spectrum ℂ K₁ \ ({0} : Set ℂ)).Infinite) (hK₂ne : K₂ ≠ 0) :
    (spectrum ℂ (tensorSumCLM K₁ K₂) \
      ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Infinite := by
  obtain ⟨β, hβ_spec, hβ0⟩ :=
    ContinuousLinearMap.exists_ne_zero_mem_spectrum_of_ne_zero hK₂ hsa₂ hK₂ne
  have hβ_pos : 0 < ‖β‖ / 2 := half_pos (norm_pos_iff.mpr hβ0)
  let S : Set ℂ := {α ∈ spectrum ℂ K₁ \ ({0} : Set ℂ) | ‖α‖ < ‖β‖ / 2}
  have hbig : {α ∈ spectrum ℂ K₁ | ‖β‖ / 2 ≤ ‖α‖}.Finite := hK₁.finite_spectrum_norm_ge hβ_pos
  have hS_inf : S.Infinite := (hinf₁.sdiff hbig).mono
    (show (spectrum ℂ K₁ \ ({0} : Set ℂ)) \ {α ∈ spectrum ℂ K₁ | ‖β‖ / 2 ≤ ‖α‖} ⊆ S from
      fun α ⟨h1, h2⟩ ↦ ⟨h1, lt_of_not_ge fun hge ↦ h2 ⟨h1.1, hge⟩⟩)
  have himg : ((fun α : ℂ ↦ α + β) '' S).Infinite :=
    hS_inf.image fun _ _ _ _ h ↦ add_right_cancel h
  refine (himg.sdiff (hbig.union (hK₂.finite_spectrum_norm_ge hβ_pos))).mono ?_
  rintro μ ⟨⟨α, ⟨⟨hα1, hα0⟩, hαlt⟩, rfl⟩, hnotF⟩
  rw [mem_spectrum_diff_essentialSpectrum_tensorSumCLM_iff hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂]
  have hnorm_ge : ‖β‖ / 2 ≤ ‖α + β‖ := by
    have ht : ‖β‖ ≤ ‖α + β‖ + ‖α‖ := by simpa [add_sub_cancel_left] using norm_sub_le (α + β) α
    linarith
  exact ⟨fun hmem ↦ hnotF (hmem.elim (fun h ↦ Or.inl ⟨h, hnorm_ge⟩) (fun h ↦ Or.inr ⟨h, hnorm_ge⟩)),
    α, ⟨hα1, hα0⟩, β, ⟨hβ_spec, hβ0⟩, rfl⟩

/-- Exact finiteness characterization of `σ(T) \ σ_e(T)` for `T = tensorSumCLM K₁ K₂` in the
infinite-infinite regime, explicitly tracking the `K₁ = 0 ∨ K₂ = 0` degeneracy. -/
theorem finite_spectrum_diff_essentialSpectrum_tensorSumCLM_iff :
    (spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Finite ↔
      K₁ = 0 ∨ K₂ = 0 ∨
        ((spectrum ℂ K₁ \ ({0} : Set ℂ)).Finite ∧ (spectrum ℂ K₂ \ ({0} : Set ℂ)).Finite) := by
  constructor
  · intro hfin
    by_cases h1 : K₁ = 0; · exact Or.inl h1
    by_cases h2 : K₂ = 0; · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ⟨by_contra fun hinf₁ ↦
      infinite_discrete_of_infinite_left_ne_zero hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂ hinf₁ h2 hfin,
      by_contra fun hinf₂ ↦ ?_⟩)
    have hswap : spectrum ℂ (tensorSumCLM K₂ K₁) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₂ K₁) =
        spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) := by
      rw [← commIsometry_conj_tensorSumCLM K₁ K₂,
        ContinuousLinearMap.spectrum_conj_linearIsometryEquiv,
        ContinuousLinearMap.essentialSpectrum_conj_linearIsometryEquiv]
    exact infinite_discrete_of_infinite_left_ne_zero hH₂ hH₁ hK₂ hsa₂ hK₁ hsa₁ hinf₂ h1
      (hswap.symm ▸ hfin)
  · rintro (rfl | rfl | ⟨h1, h2⟩)
    · rw [spectrum_diff_essentialSpectrum_tensorSumCLM_eq_empty_of_zero_left hH₁ hH₂ hK₂ hsa₂]
      exact finite_empty
    · rw [spectrum_diff_essentialSpectrum_tensorSumCLM_eq_empty_of_zero_right hH₁ hH₂ hK₁ hsa₁]
      exact finite_empty
    · exact ((h1.prod h2).image (fun p : ℂ × ℂ ↦ p.1 + p.2)).subset fun μ hμ ↦ by
        rw [mem_spectrum_diff_essentialSpectrum_tensorSumCLM_iff hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂] at hμ
        rcases hμ with ⟨_, μ₁, hμ₁, μ₂, hμ₂, rfl⟩; exact ⟨(μ₁, μ₂), ⟨hμ₁, hμ₂⟩, rfl⟩

/-- In the infinite-infinite regime for nonzero compact self-adjoint `K₁, K₂`,
`σ(T) \ σ_e(T)` is finite iff both `σ(K₁) \ {0}` and `σ(K₂) \ {0}` are finite. -/
theorem finite_spectrum_diff_essentialSpectrum_tensorSumCLM_iff_of_ne_zero
    (h1 : K₁ ≠ 0) (h2 : K₂ ≠ 0) :
    (spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Finite ↔
      (spectrum ℂ K₁ \ ({0} : Set ℂ)).Finite ∧ (spectrum ℂ K₂ \ ({0} : Set ℂ)).Finite := by
  rw [finite_spectrum_diff_essentialSpectrum_tensorSumCLM_iff hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂]
  simp [h1, h2]

/-- In the infinite-infinite regime for nonzero compact self-adjoint `K₁, K₂`,
`σ(T) \ σ_e(T)` is infinite iff `σ(K₁) \ {0}` or `σ(K₂) \ {0}` is infinite. -/
theorem infinite_spectrum_diff_essentialSpectrum_tensorSumCLM_iff_of_ne_zero
    (h1 : K₁ ≠ 0) (h2 : K₂ ≠ 0) :
    (spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Infinite ↔
      (spectrum ℂ K₁ \ ({0} : Set ℂ)).Infinite ∨ (spectrum ℂ K₂ \ ({0} : Set ℂ)).Infinite := by
  rw [Set.Infinite, Set.Infinite, Set.Infinite, ← not_and_or, not_iff_not]
  exact finite_spectrum_diff_essentialSpectrum_tensorSumCLM_iff_of_ne_zero
    hH₁ hH₂ hK₁ hsa₁ hK₂ hsa₂ h1 h2
end InfInf

/-- If compact self-adjoint `K₁, K₂` each have a strictly positive spectral value, the sum `M₁ + M₂`
of their maximal real spectral values lies in `σ(tensorSumCLM K₁ K₂) \ σ_e(tensorSumCLM K₁ K₂)`. -/
theorem exists_gt_mem_spectrum_diff_essentialSpectrum_tensorSumCLM
    {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hsa₁ : IsSelfAdjoint K₁)
    (hK₂ : IsCompactOperator K₂) (hsa₂ : IsSelfAdjoint K₂)
    (hp₁ : ∃ μ₁ ∈ spectrum ℂ K₁, 0 < μ₁.re) (hp₂ : ∃ μ₂ ∈ spectrum ℂ K₂, 0 < μ₂.re) :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧
      (M₁ : ℂ) ∈ spectrum ℂ K₁ ∧ (M₂ : ℂ) ∈ spectrum ℂ K₂ ∧
      (∀ μ ∈ spectrum ℂ K₁, μ.re ≤ M₁) ∧ (∀ μ ∈ spectrum ℂ K₂, μ.re ≤ M₂) ∧
      ((M₁ + M₂ : ℝ) : ℂ) ∈ spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) := by
  obtain ⟨M₁, hM₁pos, hM₁mem, hM₁max⟩ := exists_max_re_spectrum hsa₁ hp₁
  obtain ⟨M₂, hM₂pos, hM₂mem, hM₂max⟩ := exists_max_re_spectrum hsa₂ hp₂
  refine ⟨M₁, M₂, hM₁pos, hM₂pos, hM₁mem, hM₂mem, hM₁max, hM₂max,
    by rw [spectrum_tensorSumCLM hK₁ hsa₁ hK₂ hsa₂]
       exact ⟨(M₁ : ℂ), hM₁mem, (M₂ : ℂ), hM₂mem, by push_cast; rfl⟩,
    fun hess ↦ by
      rcases essentialSpectrum_tensorSumCLM_subset_union hK₁ hsa₁ hK₂ hsa₂ hess with h1 | h2
      · have := hM₁max _ h1; simp only [Complex.ofReal_re] at this; linarith
      · have := hM₂max _ h2; simp only [Complex.ofReal_re] at this; linarith⟩

/-- For nonzero positive compact `K₁, K₂`, `σ(tensorSumCLM K₁ K₂) \ σ_e(tensorSumCLM K₁ K₂)` is
nonempty. -/
theorem nonempty_spectrum_diff_essentialSpectrum_tensorSumCLM_of_isPositive
    {K₁ : H₁ →L[ℂ] H₁} {K₂ : H₂ →L[ℂ] H₂}
    (hK₁ : IsCompactOperator K₁) (hpos₁ : K₁.IsPositive) (h1 : K₁ ≠ 0)
    (hK₂ : IsCompactOperator K₂) (hpos₂ : K₂.IsPositive) (h2 : K₂ ≠ 0) :
    (spectrum ℂ (tensorSumCLM K₁ K₂) \
      ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂)).Nonempty := by
  obtain ⟨M₁, M₂, _, _, _, _, _, _, hmem⟩ :=
    exists_gt_mem_spectrum_diff_essentialSpectrum_tensorSumCLM hK₁ hpos₁.isSelfAdjoint
      hK₂ hpos₂.isSelfAdjoint (exists_pos_re_mem_spectrum_of_isPositive hK₁ hpos₁ h1)
      (exists_pos_re_mem_spectrum_of_isPositive hK₂ hpos₂ h2)
  exact ⟨((M₁ + M₂ : ℝ) : ℂ), hmem⟩
end SpectralTheory

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- The Hilbert sequence space `ℓ²(ℕ, ℂ)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_nat_complex : ¬ FiniteDimensional ℂ ℓ²(ℕ, ℂ) := by
  intro hfin
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
    refine (orthonormal_iff_ite.mpr fun m n ↦ ?_).linearIndependent
    by_cases hmn : m = n
    · subst hmn
      rw [inner_self_eq_norm_sq_to_K, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; simp
    · simp only [hmn, ↓reduceIte]; rw [lp.inner_eq_tsum]
      have h0 (k : ℕ) : inner ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ) k)
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) k) = 0 := by
        by_cases hkm : k = m
        · subst hkm; simp [lp.single_apply, Ne.symm hmn]
        · simp [lp.single_apply, hkm]
      simp_rw [h0]; exact tsum_zero
  have := hli.finite; exact _root_.not_finite ℕ

private noncomputable def diagProjZero : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  lp.diagonalCLM (p := 2) (lp.single (E := fun _ : ℕ ↦ ℂ) ∞ 0 (1 : ℂ))

private lemma isCompact_diagProjZero : IsCompactOperator diagProjZero := by
  refine lp.isCompactOperator_diagonalCLM _ ?_; rw [Nat.cofinite_eq_atTop]
  exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
    simp [lp.single_apply, show n ≠ 0 by omega]

private lemma isPositive_diagProjZero : diagProjZero.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  have hsym : (diagProjZero : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ)).IsSymmetric := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
    simp only [diagProjZero, ContinuousLinearMap.coe_coe, lp.diagonalCLM_apply]
    by_cases hn : n = 0 <;> simp [lp.single_apply, hn]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, lp.inner_eq_tsum]
  have hterm (n : ℕ) : inner ℂ (diagProjZero x n) (x n) =
      if n = 0 then ((‖x 0‖ ^ 2 : ℝ) : ℂ) else 0 := by
    by_cases hn : n = 0
    · subst hn; simp [diagProjZero, lp.single_apply, inner_self_eq_norm_sq_to_K]
    · simp [diagProjZero, lp.single_apply, hn]
  simp_rw [hterm, tsum_ite_eq]
  rw [show RCLike.re ((‖x 0‖ ^ 2 : ℝ) : ℂ) = ‖x 0‖ ^ 2 from Complex.ofReal_re _]; exact sq_nonneg _

private lemma diagProjZero_ne_zero : diagProjZero ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun f : ℓ²(ℕ, ℂ) ↦ f 0) (DFunLike.congr_fun h (lp.single 2 0 (1 : ℂ)))
  simp [diagProjZero, lp.single_apply] at h1

private lemma spectrum_diagProjZero : spectrum ℂ diagProjZero = {0, 1} := by
  rw [diagProjZero, lp.spectrum_diagonalCLM]
  have hrange : Set.range (lp.single (E := fun _ : ℕ ↦ ℂ) ∞ 0 (1 : ℂ) : ℕ → ℂ) = {0, 1} := by
    ext z; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ h.elim (fun hz ↦ ⟨1, by simp [lp.single_apply, hz]⟩)
      (fun hz ↦ ⟨0, by simp [lp.single_apply, hz]⟩)⟩
    by_cases h0 : n = 0
    · subst h0; exact Or.inr (by simpa [lp.single_apply] using hn.symm)
    · exact Or.inl (by simpa [lp.single_apply, h0] using hn.symm)
  rw [hrange, (Set.toFinite _).isClosed.closure_eq]

/-- Non-vacuity witness: on `ℓ²(ℕ, ℂ)`, a nonzero positive compact `K` with `2 ∈ σ(T) \ σ_e(T)`
for `T = tensorSumCLM K K`. -/
theorem exists_tensorSumCLM_nonempty_discreteSpectrum_witness :
    ∃ K : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), IsCompactOperator K ∧ K.IsPositive ∧ K ≠ 0 ∧
      (2 : ℂ) ∈ spectrum ℂ (tensorSumCLM K K) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K K) := by
  have hsa := isPositive_diagProjZero.isSelfAdjoint
  refine ⟨diagProjZero, isCompact_diagProjZero, isPositive_diagProjZero, diagProjZero_ne_zero, ?_⟩
  rw [Set.mem_sdiff, spectrum_tensorSumCLM isCompact_diagProjZero hsa isCompact_diagProjZero hsa,
    essentialSpectrum_tensorSumCLM_of_not_finiteDimensional not_finiteDimensional_lp_nat_complex
      not_finiteDimensional_lp_nat_complex isCompact_diagProjZero hsa isCompact_diagProjZero hsa,
    spectrum_diagProjZero]
  exact ⟨⟨1, by simp, 1, by simp, by norm_num⟩, by simp⟩

/-- Sharpness witness for `K₁ = 0`: compact self-adjoint `K₂` on `ℓ²(ℕ, ℂ)` with infinite
`σ(K₂) \ {0}` yet `σ(tensorSumCLM 0 K₂) \ σ_e(tensorSumCLM 0 K₂) = ∅`. -/
theorem exists_tensorSumCLM_zero_left_infinite_witness :
    ∃ K₂ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), IsCompactOperator K₂ ∧ IsSelfAdjoint K₂ ∧
      (spectrum ℂ K₂ \ ({0} : Set ℂ)).Infinite ∧
      spectrum ℂ (tensorSumCLM (0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ
          (tensorSumCLM (0 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) K₂) = ∅ := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hrpos (n : ℕ) : 0 < r n := by positivity
  have hnr (n : ℕ) : ‖(r n : ℂ)‖ = r n := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrpos n).le]
  let f : ℕ → ℂ := fun n ↦ (r n : ℂ)
  let d : ℓ^∞(ℕ, ℂ) := ⟨f, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; exact (hnr n).trans_le (div_le_one_of_le₀ (by linarith) (by positivity))⟩⟩
  let K₂ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  have hK₂ : IsCompactOperator K₂ := by
    refine lp.isCompactOperator_diagonalCLM d ?_
    rw [Nat.cofinite_eq_atTop, show (fun n : ℕ ↦ ‖d n‖) = r from funext hnr]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsa₂ : IsSelfAdjoint K₂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
    simp only [K₂, ContinuousLinearMap.coe_coe, lp.diagonalCLM_apply]
    change inner ℂ ((r n : ℂ) * x n) (y n) = inner ℂ (x n) ((r n : ℂ) * y n); simp; ring
  have hinf : (spectrum ℂ K₂ \ ({0} : Set ℂ)).Infinite :=
    Set.infinite_of_injective_forall_mem (f := f) (fun m n hmn ↦ by
      have hrec : (m : ℝ) + 1 = (n : ℝ) + 1 :=
        inv_injective (by simpa [r, one_div] using Complex.ofReal_injective hmn)
      exact Nat.cast_injective (by linarith : (m : ℝ) = n)) fun n ↦
      ⟨(lp.mem_spectrum_diagonalCLM_iff d (f n)).mpr (subset_closure ⟨n, rfl⟩),
        fun h0 ↦ (hrpos n).ne' (by simpa [f] using h0)⟩
  exact ⟨K₂, hK₂, hsa₂, hinf,
    spectrum_diff_essentialSpectrum_tensorSumCLM_eq_empty_of_zero_left
      not_finiteDimensional_lp_nat_complex not_finiteDimensional_lp_nat_complex hK₂ hsa₂⟩

/-- Sharpness witness for positivity: nonzero compact self-adjoint `K₁ = P₀`, `K₂ = -P₀` on
`ℓ²(ℕ, ℂ)` have `σ(tensorSumCLM K₁ K₂) \ σ_e(tensorSumCLM K₁ K₂) = ∅`. -/
theorem exists_tensorSumCLM_opposite_sign_empty_witness :
    ∃ K₁ K₂ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
      IsCompactOperator K₁ ∧ IsSelfAdjoint K₁ ∧ K₁ ≠ 0 ∧
      IsCompactOperator K₂ ∧ IsSelfAdjoint K₂ ∧ K₂ ≠ 0 ∧
      spectrum ℂ (tensorSumCLM K₁ K₂) \
        ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) = ∅ := by
  have hsa := isPositive_diagProjZero.isSelfAdjoint
  have hnegK : IsCompactOperator (-diagProjZero) := by
    simpa only [FunLike.coe_neg] using isCompact_diagProjZero.neg
  have hspec_neg : spectrum ℂ (-diagProjZero) = {0, -1} := by
    ext μ
    have hmem : μ ∈ spectrum ℂ (-diagProjZero) ↔ -μ ∈ spectrum ℂ diagProjZero := by
      rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not,
        show algebraMap ℂ _ (-μ) - diagProjZero = -(algebraMap ℂ _ μ - (-diagProjZero)) by
          rw [map_neg]; abel, IsUnit.neg_iff]
    rw [hmem, spectrum_diagProjZero]; simp only [mem_insert_iff, mem_singleton_iff, neg_eq_zero]
    exact or_congr_right ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  refine ⟨diagProjZero, -diagProjZero, isCompact_diagProjZero, hsa, diagProjZero_ne_zero,
    hnegK, hsa.neg, neg_ne_zero.mpr diagProjZero_ne_zero, ?_⟩
  ext μ
  rw [Set.mem_sdiff, spectrum_tensorSumCLM isCompact_diagProjZero hsa hnegK hsa.neg,
    essentialSpectrum_tensorSumCLM_of_not_finiteDimensional not_finiteDimensional_lp_nat_complex
      not_finiteDimensional_lp_nat_complex isCompact_diagProjZero hsa hnegK hsa.neg,
    spectrum_diagProjZero, hspec_neg]
  simp only [mem_empty_iff_false, iff_false, not_and, not_not, mem_image2, mem_insert_iff,
    mem_singleton_iff, mem_union]
  rintro ⟨a, (rfl | rfl), b, (rfl | rfl), rfl⟩ <;> simp

/-- Finite-dimensional non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`. -/
theorem essentialSpectrum_tensorSumCLM_euclidean_fin_two
    (K₁ K₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ContinuousLinearMap.essentialSpectrum ℂ (tensorSumCLM K₁ K₂) = ∅ :=
  essentialSpectrum_tensorSumCLM_of_finiteDimensional K₁ K₂
end Witnesses

end HilbertTensor

end
