module

public import PaperLib.Analysis.NormaloidOperator.Hyponormal

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Tactic.Module
import Mathlib.Topology.DerivedSet
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.SelfAdjoint
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Weyl's Theorem for Bounded Normal Operators on Hilbert Spaces

Weyl's theorem for bounded normal operators (`IsStarNormal T`) on Hilbert spaces over `ℝ` or `ℂ`,
extending `PaperLib.Analysis.Fredholm.EssentialSpectrum` and
`PaperLib.Analysis.NormaloidOperator.Hyponormal`:

1. Over any `RCLike 𝕜` (`ℝ` or `ℂ`), every normal Fredholm operator has ascent at most `1`, index
   `0`, and descent at most `1`, hence is Browder (`IsFredholm.isBrowder_of_isStarNormal`),
   and all three essential spectra coincide:
   `essentialSpectrum 𝕜 T = weylSpectrum 𝕜 T = browderSpectrum 𝕜 T`.
2. Over `ℂ`, via the normal continuous functional calculus (`cfc`) on the C⋆-algebra `H →L[ℂ] H`,
   `spectrum ℂ T \ weylSpectrum ℂ T` consists precisely of the isolated points of `spectrum ℂ T`
   whose eigenspace is finite-dimensional (equivalently `isolatedFiniteEigenvalues ℂ T`, `π₀₀(T)`),
   so `weylSpectrum ℂ T = spectrum ℂ T \ isolatedFiniteEigenvalues ℂ T` (with identical formulas
   for `essentialSpectrum ℂ T` and `browderSpectrum ℂ T`).
3. Concrete non-vacuity and sharpness witnesses on `WithLp 2 (ℂ × ℂ)` (`proj01Op`) and
   `HardySpace` (`toeplitz (fourierLp 1 ∞ 1)` and its product with its adjoint) show isolated
   eigenvalues in `π₀₀ \ σ_W` and confirm that normality cannot be dropped for `σ_ess = σ_W`,
   `σ_W = σ_B`, or `σ_W = σ \ π₀₀`.

## Main declarations

* `ContinuousLinearMap.isStarNormal_sub_smul_iff`,
  `ContinuousLinearMap.IsFredholm.isBrowder_of_isStarNormal`,
  `ContinuousLinearMap.essentialSpectrum_eq_browderSpectrum_of_isStarNormal`,
  `ContinuousLinearMap.essentialSpectrum_eq_weylSpectrum_of_isStarNormal`,
  `ContinuousLinearMap.weylSpectrum_eq_browderSpectrum_of_isStarNormal`
* `ContinuousLinearMap.mem_spectrum_diff_weylSpectrum_iff_of_isStarNormal`,
  `ContinuousLinearMap.nontrivial_ker_of_mem_spectrum_diff_weylSpectrum_of_isStarNormal`,
  `ContinuousLinearMap.isolatedFiniteEigenvalues_eq_spectrum_diff_weylSpectrum_of_isStarNormal`,
  `ContinuousLinearMap.weylSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal`
* `ContinuousLinearMap.proj01Op`, `ContinuousLinearMap.zero_mem_isolatedFiniteEigenvalues_proj01Op`,
  `ContinuousLinearMap.essentialSpectrum_ne_weylSpectrum_toeplitz_one`,
  `ContinuousLinearMap.weylSpectrum_ne_browderSpectrum_toeplitz_prodMap_adjoint`

## References

* A. R. Mirotin, *On the spectra of multidimensional normal discrete Hausdorff operators*,
  arXiv:2307.03271 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Submodule Topology Module.End
open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

/-! ### Normal Fredholm Operators and Coincidence of Essential Spectra -/

section NormalEssentialSpectra

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma isStarNormal_sub_smul {T : H →L[𝕜] H} (hT : IsStarNormal T) (μ : 𝕜) :
    IsStarNormal (T - μ • (1 : H →L[𝕜] H)) := ⟨by
  rw [star_sub, star_smul, star_one]
  exact (hT.star_comm_self.sub_right ((Commute.one_right _).smul_right μ)).sub_left
    (((Commute.one_left T).sub_right
      ((Commute.one_right _).smul_right μ)).smul_left (star μ))⟩

/-- Shifting a bounded Hilbert-space operator by a scalar multiple of the identity preserves
normality. -/
theorem isStarNormal_sub_smul_iff (T : H →L[𝕜] H) (μ : 𝕜) :
    IsStarNormal (T - μ • (1 : H →L[𝕜] H)) ↔ IsStarNormal T := by
  refine ⟨fun h ↦ ?_, fun hT ↦ isStarNormal_sub_smul hT μ⟩
  have heq : T = (T - μ • (1 : H →L[𝕜] H)) - (-μ) • (1 : H →L[𝕜] H) := by
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  exact heq ▸ isStarNormal_sub_smul h (-μ)

private lemma ker_adjoint_eq_ker_of_isStarNormal {A : H →L[𝕜] H} (hA : IsStarNormal A) :
    (adjoint A).ker = A.ker := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe, ← norm_eq_zero (a := adjoint A x),
    ← norm_eq_zero (a := A x), (isStarNormal_iff_norm_eq_adjoint.mp hA x).symm]

private lemma hasAscentAt_one_of_isStarNormal {A : H →L[𝕜] H} (hA : IsStarNormal A) :
    HasAscentAt (A : Module.End 𝕜 H) 1 := by
  rw [hasAscentAt_iff]
  refine le_antisymm ((A : Module.End 𝕜 H).iterateKer.monotone (Nat.le_succ 1)) fun x hx ↦ ?_
  rw [pow_one]
  rw [LinearMap.mem_ker] at hx ⊢
  change (A ^ 2) x = 0 at hx
  have hAx : A (A x) = 0 := by simpa [sq, _root_.mul_apply_eq_comp] using hx
  have hAdjAx : adjoint A (A x) = 0 :=
    norm_eq_zero.mp ((isStarNormal_iff_norm_eq_adjoint.mp hA (A x)).symm.trans
      (by rw [hAx, norm_zero]))
  refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ?_
  calc ⟪A x, A x⟫_𝕜 = ⟪x, adjoint A (A x)⟫_𝕜 := (adjoint_inner_right A x (A x)).symm
    _ = 0 := by rw [hAdjAx, inner_zero_right]

/-- Every normal Fredholm operator on a Hilbert space is a Browder operator. -/
theorem IsFredholm.isBrowder_of_isStarNormal {A : H →L[𝕜] H} (hF : A.IsFredholm)
    (hA : IsStarNormal A) : A.IsBrowder := by
  have hasc : HasFiniteAscent (A : Module.End 𝕜 H) := ⟨1, hasAscentAt_one_of_isStarNormal hA⟩
  have hAF : LinearMap.IsFredholmLinearMap (A : Module.End 𝕜 H) := ⟨hF.finite_ker, hF.finite_coker⟩
  have hind : A.index = 0 :=
    index_eq_zero_of_ker_adjoint_eq hF (ker_adjoint_eq_ker_of_isStarNormal hA)
  have hdsc_le := hAF.descent_le_ascent_of_index_nonneg (by rw [← index_def, hind])
  exact isBrowder_iff.mpr
    ⟨hF, hasc, (descent_lt_top_iff _).mp (hdsc_le.trans_lt ((ascent_lt_top_iff _).mpr hasc))⟩

/-- For `IsStarNormal T` on a Hilbert space, `essentialSpectrum 𝕜 T = browderSpectrum 𝕜 T`. -/
theorem essentialSpectrum_eq_browderSpectrum_of_isStarNormal {T : H →L[𝕜] H}
    (hT : IsStarNormal T) : essentialSpectrum 𝕜 T = browderSpectrum 𝕜 T := by
  refine Subset.antisymm (essentialSpectrum_subset_browderSpectrum T) fun μ hμ ↦ ?_
  rw [mem_essentialSpectrum_iff]; intro hF
  exact mem_browderSpectrum_iff.mp hμ (hF.isBrowder_of_isStarNormal (isStarNormal_sub_smul hT μ))

/-- For `IsStarNormal T` on a Hilbert space, `essentialSpectrum 𝕜 T = weylSpectrum 𝕜 T`. -/
theorem essentialSpectrum_eq_weylSpectrum_of_isStarNormal {T : H →L[𝕜] H}
    (hT : IsStarNormal T) : essentialSpectrum 𝕜 T = weylSpectrum 𝕜 T :=
  Subset.antisymm (essentialSpectrum_subset_weylSpectrum T)
    ((weylSpectrum_subset_browderSpectrum T).trans_eq
      (essentialSpectrum_eq_browderSpectrum_of_isStarNormal hT).symm)

/-- For `IsStarNormal T` on a Hilbert space, `weylSpectrum 𝕜 T = browderSpectrum 𝕜 T`. -/
theorem weylSpectrum_eq_browderSpectrum_of_isStarNormal {T : H →L[𝕜] H}
    (hT : IsStarNormal T) : weylSpectrum 𝕜 T = browderSpectrum 𝕜 T :=
  (essentialSpectrum_eq_weylSpectrum_of_isStarNormal hT).symm.trans
    (essentialSpectrum_eq_browderSpectrum_of_isStarNormal hT)

end NormalEssentialSpectra

/-! ### Weyl's Theorem for Complex Normal Operators via Continuous Functional Calculus -/

section NormalWeylComplex

private lemma not_accPt_spectrum_zero_of_isFredholm_isStarNormal {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H}
    (hA : IsStarNormal A) (hF : A.IsFredholm) : ¬ AccPt (0 : 𝕜) (𝓟 (spectrum 𝕜 A)) := by
  have ha1 : HasAscentAt (A : Module.End 𝕜 H) 1 := hasAscentAt_one_of_isStarNormal hA
  have hAF : LinearMap.IsFredholmLinearMap (A : Module.End 𝕜 H) := ⟨hF.finite_ker, hF.finite_coker⟩
  have hind : A.index = 0 :=
    index_eq_zero_of_ker_adjoint_eq hF (ker_adjoint_eq_ker_of_isStarNormal hA)
  have hd1 : HasDescentAt (A : Module.End 𝕜 H) 1 := (descent_le_natCast_iff _ 1).mp <|
    (hAF.descent_le_ascent_of_index_nonneg (by rw [← index_def, hind])).trans
      ((ascent_le_natCast_iff _ 1).mpr ha1)
  have hc : (LinearMap.ker ((A : Module.End 𝕜 H) ^ 1)).IsTopCompl
      (LinearMap.range ((A : Module.End 𝕜 H) ^ 1)) :=
    IsCompl.isTopCompl_of_isClosed
      (isCompl_ker_pow_range_pow_of_hasAscentAt_of_hasDescentAt ha1 hd1)
      (by simpa only [pow_one] using A.isClosed_ker)
      (by simpa only [pow_one] using hF.isClosed_range)
  let P : H →L[𝕜] H := (LinearMap.ker ((A : Module.End 𝕜 H) ^ 1)).projectionL _ hc
  have hP : P * P = P := Submodule.isIdempotentElem_projectionL hc
  have hPN : P.ker = LinearMap.range ((A : Module.End 𝕜 H) ^ 1) := Submodule.ker_projectionL hc
  have hAP : A * P = 0 := ContinuousLinearMap.ext fun x ↦ by
    have hx : P x ∈ LinearMap.ker ((A : Module.End 𝕜 H) ^ 1) :=
      Submodule.range_projectionL hc ▸ ⟨x, rfl⟩
    rw [pow_one, LinearMap.mem_ker] at hx; exact hx
  have hU : IsUnit (A + P) := by
    refine isUnit_iff_bijective.mpr ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
    · set z := x - y
      have h0 : A z + P z = 0 := by
        have hz : (A + P) z = 0 := by rw [map_sub, hxy, sub_self]
        simpa [add_apply] using hz
      have hPz_mem : P z ∈ LinearMap.ker ((A : Module.End 𝕜 H) ^ 1) :=
        Submodule.range_projectionL hc ▸ ⟨z, rfl⟩
      have hPz_rng : P z ∈ LinearMap.range ((A : Module.End 𝕜 H) ^ 1) := by
        rw [pow_one]
        exact ⟨-z, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right h0).symm⟩
      have hPz0 : P z = 0 := Submodule.disjoint_def.mp hc.isCompl.disjoint _ hPz_mem hPz_rng
      have hAz0 : A z = 0 := by rwa [hPz0, add_zero] at h0
      have hz_ker : z ∈ LinearMap.ker ((A : Module.End 𝕜 H) ^ 1) := by
        rw [pow_one, LinearMap.mem_ker]; exact hAz0
      have hz_rng : z ∈ LinearMap.range ((A : Module.End 𝕜 H) ^ 1) := by
        rw [← hPN, LinearMap.mem_ker]; exact hPz0
      exact sub_eq_zero.mp (Submodule.disjoint_def.mp hc.isCompl.disjoint _ hz_ker hz_rng)
    · have hPPw : P (P w) = P w := DFunLike.congr_fun hP w
      have hw_ker : w - P w ∈ P.ker := by
        rw [LinearMap.mem_ker]
        change P (w - P w) = 0
        rw [map_sub, hPPw, sub_self]
      have hw_rng : w - P w ∈ LinearMap.range ((A : Module.End 𝕜 H) ^ 2) := by
        rw [← hd1, ← hPN]; exact hw_ker
      obtain ⟨u, hu⟩ := hw_rng
      let v : H := A u
      have hv_mem : v ∈ P.ker := by rw [hPN, pow_one]; exact ⟨u, rfl⟩
      have hv_kerP : P v = 0 := LinearMap.mem_ker.mp hv_mem
      have hAv : A v = w - P w := by
        simpa [v, sq, _root_.mul_apply_eq_comp] using hu
      have hAPw : A (P w) = 0 := DFunLike.congr_fun hAP w
      refine ⟨P w + v, ?_⟩
      change A (P w + v) + P (P w + v) = w
      rw [map_add, map_add, hAPw, zero_add, hAv, hPPw, hv_kerP, add_zero, sub_add_cancel]
  have hopen : IsOpen {μ : 𝕜 | IsUnit ((A + P) - μ • (1 - P))} :=
    Units.isOpen.preimage (by fun_prop)
  intro hacc
  obtain ⟨μ, ⟨hne, hμ_spec⟩, hμ_unit⟩ := ((accPt_iff_frequently.mp hacc).and_eventually
    (hopen.mem_nhds (by simpa using hU : (0 : 𝕜) ∈ _))).exists
  have hQ_inv (a b : 𝕜) : ((1 - P) - a • P) * ((1 - P) - b • P) = (1 - P) + (a * b) • P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hP]; module
  have hQ : IsUnit ((1 - P) - μ • P) := ⟨⟨(1 - P) - μ • P, (1 - P) - μ⁻¹ • P,
    by rw [hQ_inv, mul_inv_cancel₀ hne, one_smul, sub_add_cancel],
    by rw [hQ_inv, inv_mul_cancel₀ hne, one_smul, sub_add_cancel]⟩, rfl⟩
  have hfact : ((A + P) - μ • (1 - P)) * ((1 - P) - μ • P) = A - μ • 1 := by
    simp only [sub_mul, mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, hP, hAP, smul_sub]; module
  have hneg : IsUnit (algebraMap 𝕜 (H →L[𝕜] H) μ - A) := by
    rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]; exact (hfact ▸ hμ_unit.mul hQ).neg
  exact (spectrum.mem_iff.mp hμ_spec) hneg

private lemma accPt_zero_spectrum_sub_smul_iff {𝕜 H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] (T : H →L[𝕜] H) (μ : 𝕜) :
    AccPt (0 : 𝕜) (𝓟 (spectrum 𝕜 (T - μ • 1))) ↔ AccPt μ (𝓟 (spectrum 𝕜 T)) := by
  have himg (a : 𝕜) (A : H →L[𝕜] H) : (· + a) '' spectrum 𝕜 A = spectrum 𝕜 (A + a • 1) := by
    ext z; simp only [mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by convert hw using 2; rw [add_smul]; abel,
      fun hz ↦ ⟨z - a, by convert hz using 2; rw [sub_smul]; abel, sub_add_cancel z a⟩⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Filter.map_principal, himg μ (T - μ • 1)] using
      h.map (by fun_prop) (add_left_injective μ)
  · simpa [Filter.map_principal, himg (-μ) T, sub_eq_add_neg, neg_smul] using
      h.map (by fun_prop) (add_left_injective (-μ))

private lemma continuousOn_of_isolated_zero_complex {f : ℂ → ℂ} {s : Set ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y ∈ Metric.ball (0 : ℂ) δ, ¬ (y ≠ 0 ∧ y ∈ s))
    (hcont_away : ∀ x ≠ 0, ContinuousWithinAt f s x) : ContinuousOn f s := fun x _ ↦ by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    refine fun ε hε ↦ ⟨δ, hδ, fun y hy_mem hy_dist ↦ ?_⟩
    have hy0 : y = 0 := by
      by_contra hne; exact hgap y (by simpa [Metric.mem_ball] using hy_dist) ⟨hne, hy_mem⟩
    simpa [hy0] using hε
  · exact hcont_away x hx0

private lemma isFredholm_of_isolated_spectrum_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsStarNormal A)
    (hiso : ¬ AccPt (0 : ℂ) (𝓟 (spectrum ℂ A))) (hfin : FiniteDimensional ℂ A.ker) :
    A.IsFredholm := by
  obtain ⟨δ, hδ, hgap⟩ := Metric.eventually_nhds_iff_ball.mp
    (by rwa [accPt_iff_frequently, not_frequently] at hiso)
  have hcont_P : ContinuousOn (({0} : Set ℂ).indicator (1 : ℂ → ℂ)) (spectrum ℂ A) :=
    continuousOn_of_isolated_zero_complex hδ hgap fun x hx0 ↦ by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      refine fun ε hε ↦ ⟨‖x‖, norm_pos_iff.mpr hx0, fun y _ hy_dist ↦ ?_⟩
      have hy0 : y ≠ 0 := fun h0 ↦
        lt_irrefl _ (by rwa [h0, dist_zero_left] at hy_dist)
      simpa [hx0, hy0] using hε
  let g : ℂ → ℂ := fun x ↦ if x = 0 then 0 else x⁻¹
  have hcont_g : ContinuousOn g (spectrum ℂ A) :=
    continuousOn_of_isolated_zero_complex hδ hgap fun x hx0 ↦ by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hx0) ε hε
      refine ⟨min η ‖x‖, lt_min hη (norm_pos_iff.mpr hx0), fun y _ hy_dist ↦ ?_⟩
      have hy0 : y ≠ 0 := fun h0 ↦ lt_irrefl _ (by
        have hlt := hy_dist.trans_le (min_le_right _ _)
        rwa [h0, dist_zero_left] at hlt)
      simpa [g, hx0, hy0] using hη_ball (hy_dist.trans_le (min_le_left _ _))
  set P : H →L[ℂ] H := cfc (({0} : Set ℂ).indicator (1 : ℂ → ℂ)) A
  set B : H →L[ℂ] H := cfc g A
  have hAP : A * P = 0 := by
    dsimp [P]; nth_rw 1 [← cfc_id ℂ A (ha := hA)]
    rw [← cfc_mul _ _ A continuousOn_id hcont_P, ← cfc_zero ℂ A]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [hx0]
  have hBA : B * A = 1 - P := by
    dsimp [B, P]; nth_rw 2 [← cfc_id ℂ A (ha := hA)]
    rw [← cfc_mul _ _ A hcont_g continuousOn_id, ← cfc_const_one ℂ A (ha := hA),
      ← cfc_sub _ _ A continuousOn_const hcont_P]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [g, hx0]
  have hAB : A * B = 1 - P := by
    dsimp [B, P]; nth_rw 1 [← cfc_id ℂ A (ha := hA)]
    rw [← cfc_mul _ _ A continuousOn_id hcont_g, ← cfc_const_one ℂ A (ha := hA),
      ← cfc_sub _ _ A continuousOn_const hcont_P]
    exact cfc_congr fun x _ ↦ by by_cases hx0 : x = 0 <;> simp [g, hx0]
  have hPrange : P.range ≤ A.ker := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hAP x
  have : FiniteDimensional ℂ P.range := Submodule.finiteDimensional_of_le hPrange
  have hPfin : LinearMap.HasFiniteRange (P : H →ₗ[ℂ] H) := Module.Finite.iff_fg.mp inferInstance
  have hnegP_cpt : IsCompactOperator (-P : H →L[ℂ] H) := by
    simpa only [FunLike.coe_neg] using hPfin.isCompactOperator.neg
  exact IsFredholm.of_isCompactOperator_comp_sub_one (S := B)
    (by have hrw : B.comp A - 1 = -P := by change B * A - 1 = -P; rw [hBA]; abel
        rwa [hrw])
    (by have hrw : A.comp B - 1 = -P := by change A * B - 1 = -P; rw [hAB]; abel
        rwa [hrw])

/-- **Weyl's theorem on the discrete spectrum of a normal operator**: for `IsStarNormal T` on a
complex Hilbert space `H`, `spectrum ℂ T \ weylSpectrum ℂ T` consists precisely of the isolated
points `μ` of `spectrum ℂ T` whose eigenspace `(T - μ • 1).ker` is finite-dimensional. -/
theorem mem_spectrum_diff_weylSpectrum_iff_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T) {μ : ℂ} :
    μ ∈ spectrum ℂ T \ weylSpectrum ℂ T ↔
      μ ∈ spectrum ℂ T ∧ ¬ AccPt μ (𝓟 (spectrum ℂ T)) ∧
        FiniteDimensional ℂ (T - μ • (1 : H →L[ℂ] H)).ker := by
  constructor
  · rintro ⟨hμ_spec, hμ_not_weyl⟩
    rw [mem_weylSpectrum_iff, not_not] at hμ_not_weyl
    exact ⟨hμ_spec, (accPt_zero_spectrum_sub_smul_iff T μ).not.mp
      (not_accPt_spectrum_zero_of_isFredholm_isStarNormal
        (isStarNormal_sub_smul hT μ) hμ_not_weyl.isFredholm),
      hμ_not_weyl.isFredholm.finite_ker⟩
  · rintro ⟨hμ_spec, hiso, hfin⟩
    refine ⟨hμ_spec, ?_⟩
    rw [mem_weylSpectrum_iff, not_not]
    have hA_norm : IsStarNormal (T - μ • (1 : H →L[ℂ] H)) := isStarNormal_sub_smul hT μ
    have hA_fred : (T - μ • (1 : H →L[ℂ] H)).IsFredholm :=
      isFredholm_of_isolated_spectrum_isStarNormal hA_norm
        ((accPt_zero_spectrum_sub_smul_iff T μ).not.mpr hiso) hfin
    exact (hA_fred.isBrowder_of_isStarNormal hA_norm).isWeyl

/-- Essential-spectrum characterization of the discrete spectrum of a complex normal operator. -/
theorem mem_spectrum_diff_essentialSpectrum_iff_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T) {μ : ℂ} :
    μ ∈ spectrum ℂ T \ essentialSpectrum ℂ T ↔
      μ ∈ spectrum ℂ T ∧ ¬ AccPt μ (𝓟 (spectrum ℂ T)) ∧
        FiniteDimensional ℂ (T - μ • (1 : H →L[ℂ] H)).ker := by
  rw [essentialSpectrum_eq_weylSpectrum_of_isStarNormal hT]
  exact mem_spectrum_diff_weylSpectrum_iff_of_isStarNormal hT

/-- Browder-spectrum characterization of the discrete spectrum of a complex normal operator. -/
theorem mem_spectrum_diff_browderSpectrum_iff_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T) {μ : ℂ} :
    μ ∈ spectrum ℂ T \ browderSpectrum ℂ T ↔
      μ ∈ spectrum ℂ T ∧ ¬ AccPt μ (𝓟 (spectrum ℂ T)) ∧
        FiniteDimensional ℂ (T - μ • (1 : H →L[ℂ] H)).ker := by
  rw [← weylSpectrum_eq_browderSpectrum_of_isStarNormal hT]
  exact mem_spectrum_diff_weylSpectrum_iff_of_isStarNormal hT

/-- Every point `μ ∈ spectrum 𝕜 T \ weylSpectrum 𝕜 T` of a normal Hilbert operator `T` is a
genuine eigenvalue (`Nontrivial (T - μ • 1).ker`). -/
theorem nontrivial_ker_of_mem_spectrum_diff_weylSpectrum_of_isStarNormal {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : IsStarNormal T) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 T \ weylSpectrum 𝕜 T) :
    Nontrivial (T - μ • (1 : H →L[𝕜] H)).ker := by
  rw [← essentialSpectrum_eq_weylSpectrum_of_isStarNormal hT] at hμ
  obtain ⟨hμ_spec, hμ_not_ess⟩ := hμ
  rw [mem_essentialSpectrum_iff, not_not] at hμ_not_ess
  rw [Submodule.nontrivial_iff_ne_bot]; intro hbot
  obtain ⟨e, he⟩ := hμ_not_ess.isInvertible_of_injective_of_index_eq_zero
    (LinearMap.ker_eq_bot.mp hbot)
    (index_eq_zero_of_ker_adjoint_eq hμ_not_ess
      (ker_adjoint_eq_ker_of_isStarNormal (isStarNormal_sub_smul hT μ)))
  have hunit : IsUnit (T - μ • (1 : H →L[𝕜] H)) := isUnit_iff_bijective.mpr (he ▸ e.bijective)
  exact (spectrum.mem_iff.mp hμ_spec)
    (by rw [Algebra.algebraMap_eq_smul_one, ← neg_sub]; exact hunit.neg)

/-- Every point `μ ∈ spectrum 𝕜 T \ essentialSpectrum 𝕜 T` of a normal Hilbert operator `T` is a
genuine eigenvalue (`Nontrivial (T - μ • 1).ker`). -/
theorem nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum_of_isStarNormal {𝕜 H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : IsStarNormal T) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 T \ essentialSpectrum 𝕜 T) :
    Nontrivial (T - μ • (1 : H →L[𝕜] H)).ker :=
  nontrivial_ker_of_mem_spectrum_diff_weylSpectrum_of_isStarNormal hT
    (by rwa [← essentialSpectrum_eq_weylSpectrum_of_isStarNormal hT])

/-- Every point `μ ∈ spectrum 𝕜 T \ browderSpectrum 𝕜 T` of a normal Hilbert operator `T` is a
genuine eigenvalue (`Nontrivial (T - μ • 1).ker`). -/
theorem nontrivial_ker_of_mem_spectrum_diff_browderSpectrum_of_isStarNormal {𝕜 H : Type*}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T : H →L[𝕜] H} (hT : IsStarNormal T) {μ : 𝕜}
    (hμ : μ ∈ spectrum 𝕜 T \ browderSpectrum 𝕜 T) :
    Nontrivial (T - μ • (1 : H →L[𝕜] H)).ker :=
  nontrivial_ker_of_mem_spectrum_diff_weylSpectrum_of_isStarNormal hT
    (by rwa [weylSpectrum_eq_browderSpectrum_of_isStarNormal hT])

/-- **Weyl's theorem** for complex normal operators in terms of `isolatedFiniteEigenvalues`:
`π₀₀(T) = σ(T) \ σ_W(T)`. -/
theorem isolatedFiniteEigenvalues_eq_spectrum_diff_weylSpectrum_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    isolatedFiniteEigenvalues ℂ T = spectrum ℂ T \ weylSpectrum ℂ T := by
  ext μ
  rw [mem_isolatedFiniteEigenvalues_iff, mem_spectrum_diff_weylSpectrum_iff_of_isStarNormal hT]
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩, fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩
  have hmem : μ ∈ spectrum ℂ T \ weylSpectrum ℂ T :=
    (mem_spectrum_diff_weylSpectrum_iff_of_isStarNormal hT).mpr ⟨h1, h2, h4⟩
  exact Submodule.nontrivial_iff_ne_bot.mp
    (nontrivial_ker_of_mem_spectrum_diff_weylSpectrum_of_isStarNormal hT hmem)

/-- For a complex normal operator `T`, `π₀₀(T) = σ(T) \ σ_ess(T)`. -/
theorem isolatedFiniteEigenvalues_eq_spectrum_diff_essentialSpectrum_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    isolatedFiniteEigenvalues ℂ T = spectrum ℂ T \ essentialSpectrum ℂ T := by
  rw [essentialSpectrum_eq_weylSpectrum_of_isStarNormal hT]
  exact isolatedFiniteEigenvalues_eq_spectrum_diff_weylSpectrum_of_isStarNormal hT

/-- For a complex normal operator `T`, `π₀₀(T) = σ(T) \ σ_B(T)`. -/
theorem isolatedFiniteEigenvalues_eq_spectrum_diff_browderSpectrum_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    isolatedFiniteEigenvalues ℂ T = spectrum ℂ T \ browderSpectrum ℂ T := by
  rw [← weylSpectrum_eq_browderSpectrum_of_isStarNormal hT]
  exact isolatedFiniteEigenvalues_eq_spectrum_diff_weylSpectrum_of_isStarNormal hT

/-- **Weyl's theorem** for complex normal operators: `σ_W(T) = σ(T) \ π₀₀(T)`. -/
theorem weylSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    weylSpectrum ℂ T = spectrum ℂ T \ isolatedFiniteEigenvalues ℂ T := by
  rw [isolatedFiniteEigenvalues_eq_spectrum_diff_weylSpectrum_of_isStarNormal hT,
    sdiff_sdiff_eq_self (weylSpectrum_subset_spectrum T)]

/-- For a complex normal operator `T`, `σ_ess(T) = σ(T) \ π₀₀(T)`. -/
theorem essentialSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    essentialSpectrum ℂ T = spectrum ℂ T \ isolatedFiniteEigenvalues ℂ T := by
  rw [essentialSpectrum_eq_weylSpectrum_of_isStarNormal hT]
  exact weylSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal hT

/-- For a complex normal operator `T`, `σ_B(T) = σ(T) \ π₀₀(T)`. -/
theorem browderSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    browderSpectrum ℂ T = spectrum ℂ T \ isolatedFiniteEigenvalues ℂ T := by
  rw [← weylSpectrum_eq_browderSpectrum_of_isStarNormal hT]
  exact weylSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal hT

end NormalWeylComplex

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Diagonal projection `(z₁, z₂) ↦ (0, z₂)` on `WithLp 2 (ℂ × ℂ)`. -/
noncomputable def proj01Op : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (0, (WithLp.ofLp x).2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp) }

/-- Application formula for `proj01Op`. -/
@[simp]
theorem proj01Op_apply (x : WithLp 2 (ℂ × ℂ)) :
    proj01Op x = WithLp.toLp 2 (0, (WithLp.ofLp x).2) := by
  rw [proj01Op]
  exact congrFun (LinearMap.coe_toContinuousLinearMap'
    ({ toFun := fun y ↦ WithLp.toLp 2 (0, (WithLp.ofLp y).2)
       map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp)
       map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp) } :
      WithLp 2 (ℂ × ℂ) →ₗ[ℂ] WithLp 2 (ℂ × ℂ))) x

/-- `proj01Op` is self-adjoint on `WithLp 2 (ℂ × ℂ)`. -/
theorem isSelfAdjoint_proj01Op : IsSelfAdjoint proj01Op :=
  isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [proj01Op_apply]

/-- `proj01Op` is a bounded normal operator on `WithLp 2 (ℂ × ℂ)`. -/
theorem isStarNormal_proj01Op : IsStarNormal proj01Op :=
  isSelfAdjoint_proj01Op.isStarNormal

/-- The spectrum of `proj01Op` is `{0, 1}`. -/
theorem spectrum_proj01Op : spectrum ℂ proj01Op = {0, 1} := by
  ext μ
  constructor
  · intro hμ
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    let invLin : WithLp 2 (ℂ × ℂ) →ₗ[ℂ] WithLp 2 (ℂ × ℂ) :=
      { toFun := fun x ↦
          WithLp.toLp 2 (μ⁻¹ * (WithLp.ofLp x).1, (μ - 1)⁻¹ * (WithLp.ofLp x).2)
        map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp [mul_add])
        map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp; ring)
          (by simp; ring)) }
    let invL : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
      LinearMap.toContinuousLinearMap invLin
    have hinvL (x : WithLp 2 (ℂ × ℂ)) :
        invL x = WithLp.toLp 2 (μ⁻¹ * (WithLp.ofLp x).1, (μ - 1)⁻¹ * (WithLp.ofLp x).2) :=
      congrFun (LinearMap.coe_toContinuousLinearMap' invLin) x
    let A : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := μ • 1 - proj01Op
    have hmul1 : A * invL = 1 :=
      ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by
          change μ * (WithLp.ofLp (invL x)).1 - (WithLp.ofLp (proj01Op (invL x))).1 =
            (WithLp.ofLp x).1
          rw [hinvL, proj01Op_apply]
          change μ * (μ⁻¹ * (WithLp.ofLp x).1) - 0 = (WithLp.ofLp x).1
          rw [sub_zero, ← mul_assoc, mul_inv_cancel₀ hnot.1, one_mul])
        (by
          change μ * (WithLp.ofLp (invL x)).2 - (WithLp.ofLp (proj01Op (invL x))).2 =
            (WithLp.ofLp x).2
          rw [hinvL, proj01Op_apply]
          change μ * ((μ - 1)⁻¹ * (WithLp.ofLp x).2) - (μ - 1)⁻¹ * (WithLp.ofLp x).2 =
            (WithLp.ofLp x).2
          have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hnot.2
          calc μ * ((μ - 1)⁻¹ * (WithLp.ofLp x).2) - (μ - 1)⁻¹ * (WithLp.ofLp x).2
              = ((μ - 1) * (μ - 1)⁻¹) * (WithLp.ofLp x).2 := by ring
            _ = (WithLp.ofLp x).2 := by rw [mul_inv_cancel₀ hsub, one_mul])
    have hmul2 : invL * A = 1 :=
      ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by
          change (WithLp.ofLp (invL (A x))).1 = (WithLp.ofLp x).1
          rw [hinvL]
          change μ⁻¹ * (μ * (WithLp.ofLp x).1 - (WithLp.ofLp (proj01Op x)).1) = (WithLp.ofLp x).1
          rw [proj01Op_apply]
          change μ⁻¹ * (μ * (WithLp.ofLp x).1 - 0) = (WithLp.ofLp x).1
          rw [sub_zero, ← mul_assoc, inv_mul_cancel₀ hnot.1, one_mul])
        (by
          change (WithLp.ofLp (invL (A x))).2 = (WithLp.ofLp x).2
          rw [hinvL]
          change (μ - 1)⁻¹ * (μ * (WithLp.ofLp x).2 - (WithLp.ofLp (proj01Op x)).2) =
            (WithLp.ofLp x).2
          rw [proj01Op_apply]
          change (μ - 1)⁻¹ * (μ * (WithLp.ofLp x).2 - (WithLp.ofLp x).2) = (WithLp.ofLp x).2
          have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hnot.2
          calc (μ - 1)⁻¹ * (μ * (WithLp.ofLp x).2 - (WithLp.ofLp x).2)
              = ((μ - 1)⁻¹ * (μ - 1)) * (WithLp.ofLp x).2 := by ring
            _ = (WithLp.ofLp x).2 := by rw [inv_mul_cancel₀ hsub, one_mul])
    exact (spectrum.mem_iff.mp hμ) (by
      rw [Algebra.algebraMap_eq_smul_one]
      exact ⟨⟨A, invL, hmul1, hmul2⟩, rfl⟩)
  · rintro (rfl | rfl)
    · refine pointSpectrum_subset_spectrum proj01Op ?_
      intro hbot
      let e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
      have he1_mem : e1 ∈ (proj01Op - (0 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _)).ker := by
        rw [LinearMap.mem_ker]
        exact WithLp.ofLp_injective 2 (by simp [e1])
      have he10 : e1 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ he1_mem)
      simpa [e1] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) he10
    · refine pointSpectrum_subset_spectrum proj01Op ?_
      intro hbot
      let e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
      have he2_mem : e2 ∈ (proj01Op - (1 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _)).ker := by
        rw [LinearMap.mem_ker]
        exact WithLp.ofLp_injective 2 (by simp [e2])
      have he20 : e2 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ he2_mem)
      simpa [e2] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).2) he20

/-- The essential spectrum of `proj01Op` is empty. -/
theorem essentialSpectrum_proj01Op : essentialSpectrum ℂ proj01Op = ∅ := by
  ext μ
  simp only [mem_essentialSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_not]
  exact isFredholm_of_finiteDimensional _

/-- The Weyl spectrum of `proj01Op` is empty. -/
theorem weylSpectrum_proj01Op : weylSpectrum ℂ proj01Op = ∅ := by
  rw [← essentialSpectrum_eq_weylSpectrum_of_isStarNormal isStarNormal_proj01Op]
  exact essentialSpectrum_proj01Op

/-- All spectral points of `proj01Op` lie in `isolatedFiniteEigenvalues ℂ proj01Op = {0, 1}`. -/
theorem isolatedFiniteEigenvalues_proj01Op :
    isolatedFiniteEigenvalues ℂ proj01Op = {0, 1} := by
  rw [isolatedFiniteEigenvalues_eq_spectrum_diff_weylSpectrum_of_isStarNormal isStarNormal_proj01Op,
    spectrum_proj01Op, weylSpectrum_proj01Op, Set.sdiff_empty]

/-- Positive non-vacuity witness: `0 ∈ isolatedFiniteEigenvalues ℂ proj01Op`. -/
theorem zero_mem_isolatedFiniteEigenvalues_proj01Op :
    (0 : ℂ) ∈ isolatedFiniteEigenvalues ℂ proj01Op := by
  rw [isolatedFiniteEigenvalues_proj01Op]; simp

/-- Positive non-vacuity witness: `0 ∉ weylSpectrum ℂ proj01Op`. -/
theorem zero_notMem_weylSpectrum_proj01Op :
    (0 : ℂ) ∉ weylSpectrum ℂ proj01Op := by
  rw [weylSpectrum_proj01Op]; simp

section HardySharpness

open TauCeti

private lemma mem_spectrum_prodMap_of_left {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {A : E →L[𝕜] E} {B : F →L[𝕜] F} {μ : 𝕜}
    (hA : μ ∈ spectrum 𝕜 A) : μ ∈ spectrum 𝕜 (A.prodMap B) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hA ⊢
  intro hu
  apply hA
  refine isUnit_iff_bijective.mpr ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have heq : (μ • (1 : E × F →L[𝕜] E × F) - A.prodMap B) (x, (0 : F)) =
        (μ • (1 : E × F →L[𝕜] E × F) - A.prodMap B) (y, (0 : F)) :=
      Prod.ext hxy rfl
    exact congrArg Prod.fst ((isUnit_iff_bijective.mp hu).1 heq)
  · obtain ⟨⟨x₁, x₂⟩, hx⟩ := (isUnit_iff_bijective.mp hu).2 (y, (0 : F))
    exact ⟨x₁, congrArg Prod.fst hx⟩

/-- On `HardySpace`, the unilateral shift `S = toeplitz (fourierLp 1 ∞ 1)` satisfies
`essentialSpectrum ℂ S ≠ weylSpectrum ℂ S` (showing normality cannot be dropped from
`essentialSpectrum_eq_weylSpectrum_of_isStarNormal`, even for quasinormal/hyponormal operators). -/
theorem essentialSpectrum_ne_weylSpectrum_toeplitz_one :
    essentialSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) ≠
      weylSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) :=
  essentialSpectrum_ssubset_weylSpectrum_toeplitz_one.ne

/-- On `HardySpace`, `essentialSpectrum ℂ S ≠ spectrum ℂ S \ isolatedFiniteEigenvalues ℂ S`
for the unilateral shift `S = toeplitz (fourierLp 1 ∞ 1)`. -/
theorem essentialSpectrum_ne_spectrum_diff_isolatedFiniteEigenvalues_toeplitz_one :
    essentialSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) ≠
      spectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) \
        isolatedFiniteEigenvalues ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  intro heq
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ S :=
    weylSpectrum_subset_spectrum S zero_mem_weylSpectrum_toeplitz_one
  have h0_not_pi : (0 : ℂ) ∉ isolatedFiniteEigenvalues ℂ S := by
    intro hmem
    have hS_iso : Isometry S := by simpa using isometry_toeplitz_fourierLp_natCast 1
    have hker : (S - (0 : ℂ) • (1 : HardySpace →L[ℂ] HardySpace)).ker = ⊥ := by
      simpa using LinearMap.ker_eq_bot.mpr hS_iso.injective
    exact hmem.2.2.1 hker
  have h0_ess : (0 : ℂ) ∈ essentialSpectrum ℂ S := heq ▸ ⟨h0_spec, h0_not_pi⟩
  exact zero_notMem_essentialSpectrum_toeplitz_one h0_ess

/-- On `HardySpace × HardySpace`, `S.prodMap (adjoint S)` satisfies
`weylSpectrum ℂ T ≠ browderSpectrum ℂ T` (showing normality cannot be dropped from
`weylSpectrum_eq_browderSpectrum_of_isStarNormal`). -/
theorem weylSpectrum_ne_browderSpectrum_toeplitz_prodMap_adjoint :
    weylSpectrum ℂ
        ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
          (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) ≠
      browderSpectrum ℂ
        ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
          (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) :=
  weylSpectrum_ssubset_browderSpectrum_toeplitz_prodMap_adjoint.ne

/-- On `HardySpace × HardySpace`, `S.prodMap (adjoint S)` fails Weyl's theorem
`weylSpectrum ℂ T = spectrum ℂ T \ isolatedFiniteEigenvalues ℂ T` (showing normality cannot be
dropped from `weylSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal`). -/
theorem weylSpectrum_ne_spectrum_diff_isolatedFiniteEigenvalues_toeplitz_prodMap_adjoint :
    weylSpectrum ℂ
        ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
          (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) ≠
      spectrum ℂ
          ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
            (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) \
        isolatedFiniteEigenvalues ℂ
          ((toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).prodMap
            (adjoint (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)))) := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  let T := S.prodMap (adjoint S)
  intro heq
  have hS_fred : S.IsFredholm := isFredholm_toeplitz_fourierLp 1
  have hS_idx : S.index = -1 := index_toeplitz_fourierLp 1
  have hopen : IsOpen {A : HardySpace →L[ℂ] HardySpace | A.IsFredholm ∧ A.index = -1} :=
    TauCeti.isOpen_setOf_isFredholm_index_eq (-1)
  have hnhds : {μ : ℂ | (S - μ • (1 : HardySpace →L[ℂ] HardySpace)).IsFredholm ∧
      (S - μ • (1 : HardySpace →L[ℂ] HardySpace)).index = -1} ∈ 𝓝 (0 : ℂ) :=
    (hopen.preimage (by fun_prop : Continuous fun μ : ℂ ↦ S - μ • 1)).mem_nhds
      (by simpa using ⟨hS_fred, hS_idx⟩)
  have hsub_spec : ∀ᶠ μ in 𝓝 (0 : ℂ), μ ∈ spectrum ℂ T := by
    filter_upwards [hnhds] with μ ⟨_, hind⟩
    refine mem_spectrum_prodMap_of_left ?_
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hu' : IsUnit (S - μ • (1 : HardySpace →L[ℂ] HardySpace)) := by
      simpa only [neg_sub] using hu.neg
    have hidx0 : (S - μ • (1 : HardySpace →L[ℂ] HardySpace)).index = 0 :=
      hu'.isWeyl.index_eq_zero
    omega
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hsub_spec
  have hacc : AccPt (0 : ℂ) (𝓟 (spectrum ℂ T)) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp hU
    let μ : ℂ := ((min δ ε / 2 : ℝ) : ℂ)
    have hpos : 0 < min δ ε / 2 := half_pos (lt_min hδ hε)
    have hdist : dist μ 0 = min δ ε / 2 := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hμ_ne : μ ≠ 0 := by
      intro h0
      rw [h0, dist_self] at hdist
      linarith
    have hμ_U : μ ∈ U := hUε (by rw [Metric.mem_ball, hdist]; linarith [min_le_right δ ε])
    have hμ_spec : μ ∈ spectrum ℂ T := hball (by rw [hdist]; linarith [min_le_left δ ε])
    exact ⟨μ, ⟨hμ_U, hμ_spec⟩, hμ_ne⟩
  have h0_not_pi : (0 : ℂ) ∉ isolatedFiniteEigenvalues ℂ T := fun h ↦ h.2.1 hacc
  have h0_weyl : (0 : ℂ) ∈ weylSpectrum ℂ T :=
    heq.symm ▸ ⟨zero_mem_spectrum_toeplitz_prodMap_adjoint, h0_not_pi⟩
  exact zero_notMem_weylSpectrum_toeplitz_prodMap_adjoint h0_weyl

end HardySharpness

end Witnesses

end ContinuousLinearMap
