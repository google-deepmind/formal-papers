module

public import PaperLib.Analysis.Noncompactness.Weak
public import PaperLib.Analysis.Spectral.RieszPerturbation
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise

/-!
# The Haagerup–Zsidó / Albeverio–Makarov–Motovilov Sylvester Inverse Norm Bound

Quantitative inverse operator-norm bounds `‖(D.sylvester A)⁻¹‖ ≤ π / (2 δ)`, `Metric.infSetDist`
spectral-separation bounds, real Hilbert-space transfer via `L²` complexification (`complexifyL2`),
and concrete `Fin 2` witnesses built on top of `TauCeti`'s pairwise Sylvester bound
`ContinuousLinearMap.mul_norm_le_pi_div_two_mul_norm_sylvester_apply`.

## Main declarations

* `ContinuousLinearMap.disjoint_spectrum_of_sep`,
  `ContinuousLinearMap.pos_infSetDist_spectrum_of_disjoint`: disjointness and positivity of the
  infimal spectral separation on nontrivial complete spaces.
* `ContinuousLinearMap.norm_sylvester_inv_le_of_isSelfAdjoint`:
  `‖(D.sylvester A)⁻¹‖ ≤ Real.pi / (2 * δ)` for self-adjoint `D`, `A` with spectra separated by
  `δ > 0`.
* `ContinuousLinearMap.mul_infSetDist_norm_le_norm_sylvester_of_isSelfAdjoint`,
  `ContinuousLinearMap.norm_sylvester_inv_le_infSetDist_of_isSelfAdjoint`: `Metric.infSetDist`
  variants on complete complex Hilbert spaces.
* `ContinuousLinearMap.mul_norm_le_norm_sylvester_real_of_isSelfAdjoint`: real Hilbert-space
  transfer via `complexifyL2` and `spectrum_complexifyL2`.
* `ContinuousLinearMap.sylvesterNormBound_finTwo_pos_witness`,
  `ContinuousLinearMap.sylvesterNormBound_finTwo_sharpness_witness`: concrete positive and
  sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* Rafa Espínola, Miguel Lacruz, *Applications of fixed point theorems in the theory of invariant
  subspaces*, arXiv:1210.5557 (2012) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Complex Metric Set
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

section SpectralSeparation

/-- Spectral separation by `δ > 0` implies disjointness of the spectra. -/
theorem disjoint_spectrum_of_sep {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : F →L[ℂ] F} {A : E →L[ℂ] E} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ μ ∈ spectrum ℂ D, ∀ ν ∈ spectrum ℂ A, δ ≤ ‖μ - ν‖) :
    Disjoint (spectrum ℂ D) (spectrum ℂ A) :=
  Set.disjoint_left.2 fun μ hμ hν ↦ by
    have h := hsep μ hμ μ hν
    rw [sub_self, norm_zero] at h
    linarith

/-- On nontrivial complete complex Banach spaces, two bounded operators with disjoint spectra have
strictly positive infimal spectral distance `Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A)`. -/
theorem pos_infSetDist_spectrum_of_disjoint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Nontrivial F]
    {D : F →L[ℂ] F} {A : E →L[ℂ] E} (hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A)) :
    0 < Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) := by
  obtain ⟨vE, hvE⟩ := exists_ne (0 : E)
  obtain ⟨vF, hvF⟩ := exists_ne (0 : F)
  have hNE : Nontrivial (E →L[ℂ] E) :=
    ⟨⟨1, 0, fun h ↦ hvE (by simpa using DFunLike.congr_fun h vE)⟩⟩
  have hNF : Nontrivial (F →L[ℂ] F) :=
    ⟨⟨1, 0, fun h ↦ hvF (by simpa using DFunLike.congr_fun h vF)⟩⟩
  obtain ⟨r, hrpos, hr⟩ :=
    Metric.exists_pos_forall_lt_edist (spectrum.isCompact ℂ D) (spectrum.isClosed ℂ A) hdisj
  refine lt_of_lt_of_le (NNReal.coe_pos.mpr hrpos) ?_
  refine (Metric.le_infSetDist_iff (spectrum.nonempty D) (spectrum.nonempty A)).2 fun μ hμ ν hν ↦ ?_
  have hed : (r : ℝ≥0∞) < edist μ ν := hr μ hμ ν hν
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
  by_contra! hlt
  exact hed.not_ge (ENNReal.ofReal_le_ofReal hlt.le)

end SpectralSeparation

section MainBounds

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Sylvester inverse norm bound (complex Hilbert spaces).** If `D : H₂ →L[ℂ] H₂` and
`A : H₁ →L[ℂ] H₁` are bounded self-adjoint operators on complete complex Hilbert spaces whose
spectra are separated by `δ > 0`, then the inverse of `D.sylvester A` from Rosenblum's theorem
satisfies `‖(D.sylvester A)⁻¹‖ ≤ Real.pi / (2 * δ)`. -/
theorem norm_sylvester_inv_le_of_isSelfAdjoint
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ μ ∈ spectrum ℂ D, ∀ ν ∈ spectrum ℂ A, δ ≤ ‖μ - ν‖) :
    ‖(↑(isUnit_sylvester_of_disjoint_spectrum
        (disjoint_spectrum_of_sep hδ hsep)).unit⁻¹ :
        (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ ≤ Real.pi / (2 * δ) := by
  set hu := isUnit_sylvester_of_disjoint_spectrum (disjoint_spectrum_of_sep hδ hsep)
  set invOp : (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂) := ↑hu.unit⁻¹
  refine opNorm_le_bound _ (by positivity) fun Y ↦ ?_
  have hright : D.sylvester A (invOp Y) = Y := DFunLike.congr_fun hu.mul_val_inv Y
  have hlow := mul_norm_le_pi_div_two_mul_norm_sylvester_apply hD hA hsep (invOp Y)
  rw [hright] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * δ)]
  linarith [show ‖invOp Y‖ * (2 * δ) = 2 * (δ * ‖invOp Y‖) by ring,
    show Real.pi * ‖Y‖ = 2 * (Real.pi / 2 * ‖Y‖) by ring]

/-- **Set-distance Sylvester lower bound.** On complete complex Hilbert spaces, if `D` and `A` are
bounded self-adjoint operators, then
`(2 / Real.pi) * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) * ‖X‖ ≤ ‖D.sylvester A X‖`. -/
theorem mul_infSetDist_norm_le_norm_sylvester_of_isSelfAdjoint
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    (X : H₁ →L[ℂ] H₂) :
    (2 / Real.pi) * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) * ‖X‖ ≤
      ‖D.sylvester A X‖ := by
  have h := mul_norm_le_pi_div_two_mul_norm_sylvester_apply hD hA
    (fun μ hμ ν hν ↦ (Metric.infSetDist_le_dist_of_mem hμ hν).trans_eq (Complex.dist_eq μ ν)) X
  calc (2 / Real.pi) * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) * ‖X‖
      = (2 / Real.pi) * (Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) * ‖X‖) := by ring
    _ ≤ (2 / Real.pi) * (Real.pi / 2 * ‖D.sylvester A X‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ‖D.sylvester A X‖ := by field_simp [Real.pi_ne_zero]

/-- **Set-distance Sylvester inverse norm bound.** On nontrivial complete complex Hilbert spaces, if
`D` and `A` are bounded self-adjoint operators with disjoint spectra, then
`‖(D.sylvester A)⁻¹‖ ≤ Real.pi / (2 * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A))`. -/
theorem norm_sylvester_inv_le_infSetDist_of_isSelfAdjoint
    [Nontrivial H₁] [Nontrivial H₂]
    {D : H₂ →L[ℂ] H₂} {A : H₁ →L[ℂ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    (hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A)) :
    ‖(↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹ :
        (H₁ →L[ℂ] H₂) →L[ℂ] (H₁ →L[ℂ] H₂))‖ ≤
      Real.pi / (2 * Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A)) :=
  norm_sylvester_inv_le_of_isSelfAdjoint hD hA
    (pos_infSetDist_spectrum_of_disjoint hdisj)
    (fun μ hμ ν hν ↦ (Metric.infSetDist_le_dist_of_mem hμ hν).trans_eq (Complex.dist_eq μ ν))

end MainBounds

section RealHilbertTransfer

private lemma mem_spectrum_real_of_mem_spectrum_complexifyL2 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) {z : ℂ}
    (hz : z ∈ spectrum ℂ T.complexifyL2) : z.re ∈ spectrum ℝ T := by
  have hTc : IsSelfAdjoint T.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hT
  have hz_re : (z.re : ℂ) ∈ spectrum ℂ T.complexifyL2 := (hTc.mem_spectrum_eq_re hz) ▸ hz
  rw [← spectrum_complexifyL2 hT]
  exact hTc.coe_mem_spectrum_complex.mp hz_re

/-- **Albeverio–Makarov–Motovilov / Haagerup–Zsidó Sylvester norm bound (real Hilbert spaces).**
If `D : H₂ →L[ℝ] H₂` and `A : H₁ →L[ℝ] H₁` are bounded self-adjoint operators on complete real
Hilbert spaces whose real spectra are separated by `δ`, then
`(2 / Real.pi) * δ * ‖X‖ ≤ ‖D.sylvester A X‖` for every `X : H₁ →L[ℝ] H₂`. -/
theorem mul_norm_le_norm_sylvester_real_of_isSelfAdjoint
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {D : H₂ →L[ℝ] H₂} {A : H₁ →L[ℝ] H₁} (hD : IsSelfAdjoint D) (hA : IsSelfAdjoint A)
    {δ : ℝ} (hsep : ∀ μ ∈ spectrum ℝ D, ∀ ν ∈ spectrum ℝ A, δ ≤ |μ - ν|)
    (X : H₁ →L[ℝ] H₂) :
    (2 / Real.pi) * δ * ‖X‖ ≤ ‖D.sylvester A X‖ := by
  have hDc : IsSelfAdjoint D.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hD
  have hAc : IsSelfAdjoint A.complexifyL2 := isSelfAdjoint_complexifyL2_iff.mpr hA
  have hsepC : ∀ μ ∈ spectrum ℂ D.complexifyL2, ∀ ν ∈ spectrum ℂ A.complexifyL2,
      δ ≤ ‖μ - ν‖ := fun μ hμ ν hν ↦ by
    have hμ' : μ.re ∈ spectrum ℝ D := mem_spectrum_real_of_mem_spectrum_complexifyL2 hD hμ
    have hν' : ν.re ∈ spectrum ℝ A := mem_spectrum_real_of_mem_spectrum_complexifyL2 hA hν
    rw [hDc.mem_spectrum_eq_re hμ, hAc.mem_spectrum_eq_re hν, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hsep μ.re hμ' ν.re hν'
  have hbound := mul_norm_le_pi_div_two_mul_norm_sylvester_apply hDc hAc hsepC X.complexifyL2
  rw [sylvester_complexifyL2, norm_complexifyL2, norm_complexifyL2] at hbound
  calc (2 / Real.pi) * δ * ‖X‖
      = (2 / Real.pi) * (δ * ‖X‖) := by ring
    _ ≤ (2 / Real.pi) * (Real.pi / 2 * ‖D.sylvester A X‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ‖D.sylvester A X‖ := by field_simp [Real.pi_ne_zero]

end RealHilbertTransfer

section Witnesses

private lemma isSelfAdjoint_diagTwoOp (a b : ℝ) :
    IsSelfAdjoint (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ)) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x, y⟫_ℂ =
    ⟪x, LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y⟫_ℂ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
  have hx0 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0 = (a : ℂ) * x.ofLp 0 :=
    LinearPMap.diagTwoOp_apply_zero _ _ x
  have hx1 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1 = (b : ℂ) * x.ofLp 1 :=
    LinearPMap.diagTwoOp_apply_one _ _ x
  have hy0 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 0 = (a : ℂ) * y.ofLp 0 :=
    LinearPMap.diagTwoOp_apply_zero _ _ y
  have hy1 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 1 = (b : ℂ) * y.ofLp 1 :=
    LinearPMap.diagTwoOp_apply_one _ _ y
  have h1 : y.ofLp 0 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0 =
      y.ofLp 0 * ((a : ℂ) * star (x.ofLp 0)) := by
    refine congrArg (y.ofLp 0 * ·) ?_
    calc star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0
        = star ((a : ℂ) * x.ofLp 0) := congrArg star hx0
      _ = (a : ℂ) * star (x.ofLp 0) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  have h2 : y.ofLp 1 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1 =
      y.ofLp 1 * ((b : ℂ) * star (x.ofLp 1)) := by
    refine congrArg (y.ofLp 1 * ·) ?_
    calc star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1
        = star ((b : ℂ) * x.ofLp 1) := congrArg star hx1
      _ = (b : ℂ) * star (x.ofLp 1) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  have h3 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 0 * star (x.ofLp 0) =
      ((a : ℂ) * y.ofLp 0) * star (x.ofLp 0) := by rw [hy0]
  have h4 : (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 1 * star (x.ofLp 1) =
      ((b : ℂ) * y.ofLp 1) * star (x.ofLp 1) := by rw [hy1]
  change y.ofLp 0 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 0 +
      y.ofLp 1 * star (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) x).ofLp 1 =
      (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 0 * star (x.ofLp 0) +
      (LinearPMap.diagTwoOp (a : ℂ) (b : ℂ) y).ofLp 1 * star (x.ofLp 1)
  rw [h1, h2, h3, h4]
  ring

private lemma norm_diagTwoOp_one_zero : ‖LinearPMap.diagTwoOp 1 0‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, LinearPMap.diagTwoOp_apply_zero, LinearPMap.diagTwoOp_apply_one,
      one_mul, zero_mul, norm_zero, sq, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    have hmap : LinearPMap.diagTwoOp 1 0 e₀ = e₀ := by
      ext i; fin_cases i <;> simp [e₀]
    simpa [he₀, hmap] using (LinearPMap.diagTwoOp 1 0).le_opNorm e₀

/-- **Positive Sylvester norm-bound witness on `EuclideanSpace ℂ (Fin 2)`.** The self-adjoint
diagonal operators `D = diag(3, 4)` and `A = diag(1, 2)` have disjoint spectra `{3, 4}` and
`{1, 2}` at infimal separation `1`, satisfy `(2 / π) * ‖X‖ ≤ ‖D.sylvester A X‖` for all `X`, and
have `‖(D.sylvester A)⁻¹‖ ≤ π / 2`. -/
theorem sylvesterNormBound_finTwo_pos_witness :
    let D := LinearPMap.diagTwoOp 3 4
    let A := LinearPMap.diagTwoOp 1 2
    IsSelfAdjoint D ∧ IsSelfAdjoint A ∧
      Disjoint (spectrum ℂ D) (spectrum ℂ A) ∧
      Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) = 1 ∧
      (∀ X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
        (2 / Real.pi) * ‖X‖ ≤ ‖D.sylvester A X‖) ∧
      ∀ hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A),
        ‖(↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹ :
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
            (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖ ≤ Real.pi / 2 := by
  intro D A
  have hD : IsSelfAdjoint D := by
    simpa [D] using isSelfAdjoint_diagTwoOp 3 4
  have hA : IsSelfAdjoint A := by
    simpa [A] using isSelfAdjoint_diagTwoOp 1 2
  have hspecD : spectrum ℂ D = {(3 : ℂ), 4} := by
    rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
  have hspecA : spectrum ℂ A = {(1 : ℂ), 2} := by
    rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
  have hdisj : Disjoint (spectrum ℂ D) (spectrum ℂ A) := by
    rw [hspecD, hspecA, Set.disjoint_left]
    rintro z (rfl | rfl) (h | h) <;> norm_num at h
  have hdist : Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) = 1 := by
    have hneD : (spectrum ℂ D).Nonempty := ⟨3, by rw [hspecD]; simp⟩
    have hneA : (spectrum ℂ A).Nonempty := ⟨1, by rw [hspecA]; simp⟩
    refine le_antisymm ?_ ?_
    · have h32 : Metric.infSetDist (spectrum ℂ D) (spectrum ℂ A) ≤ dist (3 : ℂ) 2 :=
        Metric.infSetDist_le_dist_of_mem (by rw [hspecD]; simp) (by rw [hspecA]; simp)
      simpa [Complex.dist_eq, show (3 : ℂ) - 2 = 1 by norm_num] using h32
    · refine (Metric.le_infSetDist_iff hneD hneA).2 ?_
      rw [hspecD, hspecA]
      rintro z (rfl | rfl) w (rfl | rfl) <;>
        simp [Complex.dist_eq, show (3 : ℂ) - 1 = (2 : ℝ) by norm_num,
          show (3 : ℂ) - 2 = (1 : ℝ) by norm_num,
          show (4 : ℂ) - 1 = (3 : ℝ) by norm_num,
          show (4 : ℂ) - 2 = (2 : ℝ) by norm_num]
  refine ⟨hD, hA, hdisj, hdist, fun X ↦ ?_, fun hdisj' ↦ ?_⟩
  · simpa [hdist] using mul_infSetDist_norm_le_norm_sylvester_of_isSelfAdjoint hD hA X
  · simpa [hdist] using norm_sylvester_inv_le_infSetDist_of_isSelfAdjoint hD hA hdisj'

/-- **Sharpness witness on `EuclideanSpace ℂ (Fin 2)`.** First, when spectral separation fails
(`D = diag(1, 2)` and `A = diag(1, 0)` share eigenvalue `1`), `D` and `A` are self-adjoint and
`X = diag(1, 0) ≠ 0` satisfies `D.sylvester A X = 0`, so no positive lower bound holds and
`D.sylvester A` is not invertible. Second, for every `δ > 0`, `D_δ = diag(δ, δ + 1)` and
`A₀ = diag(0, -1)` are self-adjoint with spectra separated by `δ`, yet `X = diag(1, 0)` achieves
`‖D_δ.sylvester A₀ X‖ = δ * ‖X‖`, so `δ⁻¹ ≤ ‖(D_δ.sylvester A₀)⁻¹‖`. -/
theorem sylvesterNormBound_finTwo_sharpness_witness :
    (IsSelfAdjoint (LinearPMap.diagTwoOp 1 2) ∧ IsSelfAdjoint (LinearPMap.diagTwoOp 1 0) ∧
      LinearPMap.diagTwoOp 1 0 ≠ 0 ∧
      (LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0)
        (LinearPMap.diagTwoOp 1 0) = 0 ∧
      ¬ IsUnit ((LinearPMap.diagTwoOp 1 2).sylvester (LinearPMap.diagTwoOp 1 0))) ∧
    (∀ δ : ℝ, 0 < δ →
      let Dδ := LinearPMap.diagTwoOp (δ : ℂ) ((δ + 1 : ℝ) : ℂ)
      let A₀ := LinearPMap.diagTwoOp 0 (-1)
      IsSelfAdjoint Dδ ∧ IsSelfAdjoint A₀ ∧
        (∀ μ ∈ spectrum ℂ Dδ, ∀ ν ∈ spectrum ℂ A₀, δ ≤ ‖μ - ν‖) ∧
        ∀ hdisj : Disjoint (spectrum ℂ Dδ) (spectrum ℂ A₀),
          δ⁻¹ ≤ ‖(↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹ :
            (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
              (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))‖) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun δ hδ ↦ ?_⟩
  · simpa using isSelfAdjoint_diagTwoOp 1 2
  · simpa using isSelfAdjoint_diagTwoOp 1 0
  · exact not_isUnit_sylvester_diagTwoOp_witness
  · intro Dδ A₀
    have hDδ : IsSelfAdjoint Dδ := isSelfAdjoint_diagTwoOp δ (δ + 1)
    have hA₀ : IsSelfAdjoint A₀ := by
      simpa [A₀] using isSelfAdjoint_diagTwoOp 0 (-1)
    have hspecD : spectrum ℂ Dδ = {(δ : ℂ), ((δ + 1 : ℝ) : ℂ)} := by
      rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    have hspecA : spectrum ℂ A₀ = {(0 : ℂ), -1} := by
      rw [← spectrum_toPMap_top, LinearPMap.spectrum_diagTwoOp]
    have hsep : ∀ μ ∈ spectrum ℂ Dδ, ∀ ν ∈ spectrum ℂ A₀, δ ≤ ‖μ - ν‖ := by
      rw [hspecD, hspecA]
      rintro μ (rfl | rfl) ν (rfl | rfl)
      · simp [Complex.norm_real, Real.norm_of_nonneg hδ.le]
      · rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
    refine ⟨hDδ, hA₀, hsep, fun hdisj ↦ ?_⟩
    set invOp : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
      ↑(isUnit_sylvester_of_disjoint_spectrum hdisj).unit⁻¹
    let X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearPMap.diagTwoOp 1 0
    have hsylvX : Dδ.sylvester A₀ X = (δ : ℂ) • X := by
      rw [sylvester_apply]; ext x i; fin_cases i <;> simp [Dδ, A₀, X]
    have hinv_eq : invOp ((δ : ℂ) • X) = X := by
      rw [← hsylvX]
      exact DFunLike.congr_fun (isUnit_sylvester_of_disjoint_spectrum hdisj).val_inv_mul X
    have hnorm_smul : ‖(δ : ℂ) • X‖ = δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_diagTwoOp_one_zero,
        mul_one]
    have hle := invOp.le_opNorm ((δ : ℂ) • X)
    rw [hinv_eq, hnorm_smul, norm_diagTwoOp_one_zero] at hle
    rw [← one_div, div_le_iff₀ hδ]
    exact hle

end Witnesses

end ContinuousLinearMap

end
