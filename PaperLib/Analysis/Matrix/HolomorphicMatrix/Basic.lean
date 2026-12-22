module

public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Riesz–Dunford Holomorphic Functional Calculus for Finite Complex Matrices

For finite complex square matrices `M : Matrix n n ℂ`, this module transports the Riesz–Dunford
holomorphic functional calculus `ContinuousLinearMap.holoCalc` across the canonical
`StarAlgEquiv` isomorphism `Matrix.toEuclideanCLM : Matrix n n ℂ ≃⋆ₐ[ℂ]
(EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)` to define:

1. `PaperLib.Matrix.holoCalc U φ M`: the holomorphic functional calculus on an open neighborhood
   `U ⊇ spectrum ℂ M` (and `0` outside that locus).
2. `PaperLib.Matrix.analyticCalc φ M`: the domain-free analytic functional calculus evaluated on
   the open analyticity locus `{z : ℂ | AnalyticAt ℂ φ z}`.

We establish cycle/open-domain independence, congruence, equivalence with
`PaperLib.Matrix.analyticCalc`, unital algebra homomorphism laws, resolvent and matrix-inversion
formulas, commutation, similarity equivariance (`P * M * P⁻¹`), matrix-topology continuity,
power-series convergence (`HasSum`), spectral mapping, composition, eigenvector action, diagonal
and diagonalizable matrix evaluation, and the `Fin 2` nilpotent Jordan-block formula.

## Main definitions

* `PaperLib.Matrix.holoCalc`, `PaperLib.Matrix.analyticCalc`.

## Main results

* `PaperLib.Matrix.holoCalc_def`, `PaperLib.Matrix.toEuclideanCLM_holoCalc`,
  `PaperLib.Matrix.analyticCalc_def`, `PaperLib.Matrix.holoCalc_congr`,
  `PaperLib.Matrix.holoCalc_domain_indep`, `PaperLib.Matrix.analyticCalc_eq_holoCalc`,
  `PaperLib.Matrix.analyticCalc_congr`: unfolding, congruence, and domain independence.
* `PaperLib.Matrix.holoCalc_one`, `PaperLib.Matrix.holoCalc_smul`,
  `PaperLib.Matrix.holoCalc_const`, `PaperLib.Matrix.holoCalc_id`, `PaperLib.Matrix.holoCalc_add`,
  `PaperLib.Matrix.holoCalc_sub`, `PaperLib.Matrix.holoCalc_mul`,
  `PaperLib.Matrix.holoCalc_fun_pow`, `PaperLib.Matrix.holoCalc_pow`,
  `PaperLib.Matrix.holoCalc_polynomial`, `PaperLib.Matrix.holoCalc_sub_inv`,
  `PaperLib.Matrix.holoCalc_inv`, `PaperLib.Matrix.holoCalc_const_div`,
  `PaperLib.Matrix.analyticCalc_one`, `PaperLib.Matrix.analyticCalc_const`,
  `PaperLib.Matrix.analyticCalc_id`, `PaperLib.Matrix.analyticCalc_add`,
  `PaperLib.Matrix.analyticCalc_sub`, `PaperLib.Matrix.analyticCalc_smul`,
  `PaperLib.Matrix.analyticCalc_mul`, `PaperLib.Matrix.analyticCalc_fun_pow`,
  `PaperLib.Matrix.analyticCalc_pow`, `PaperLib.Matrix.analyticCalc_polynomial`,
  `PaperLib.Matrix.analyticCalc_inv`: unital algebra homomorphism and resolvent laws.
* `PaperLib.Matrix.holoCalc_comm`, `PaperLib.Matrix.holoCalc_conj`,
  `PaperLib.Matrix.analyticCalc_conj`, `PaperLib.Matrix.tendsto_holoCalc_of_tendstoUniformlyOn`,
  `PaperLib.Matrix.continuousAt_holoCalc`, `PaperLib.Matrix.holoCalc_hasSum_pow`,
  `PaperLib.Matrix.analyticCalc_hasSum_pow`, `PaperLib.Matrix.spectrum_holoCalc`,
  `PaperLib.Matrix.spectrum_analyticCalc`, `PaperLib.Matrix.holoCalc_comp`,
  `PaperLib.Matrix.analyticCalc_comp`: commutation, similarity, continuity, power series,
  spectral mapping, and composition.
* `PaperLib.Matrix.holoCalc_mulVec_eigenvector`,
  `PaperLib.Matrix.analyticCalc_mulVec_eigenvector`, `PaperLib.Matrix.holoCalc_diagonal`,
  `PaperLib.Matrix.analyticCalc_diagonal`, `PaperLib.Matrix.holoCalc_eq_of_diagonalizable`,
  `PaperLib.Matrix.analyticCalc_eq_of_diagonalizable`, `PaperLib.Matrix.holoCalc_jordanTwo_eq`,
  `PaperLib.Matrix.analyticCalc_jordanTwo_eq`: eigenvector action, diagonalizable evaluation, and
  nilpotent `2 × 2` Jordan-block formula.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer-Verlag, Berlin, 1995.
  DOI: `10.1007/978-3-642-66282-9`.
* R. Mathias, *A Chain Rule for Matrix Functions and Applications*, SIAM J. Matrix Anal. Appl.,
  1996. DOI: `10.1137/s0895479895283409`.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008.
  DOI: `10.1137/1.9780898717778`.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991.
  DOI: `10.1017/cbo9780511840371`.
* Primitivo B. Acosta-Humánez, Randy Leonardo, Máximo Santana, *Algebraic Aspects of combined
  matrices*, arXiv:2202.06848 (2022) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Matrix Metric Set Topology
open scoped Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Definition, spectral bridge, and domain independence -/

section Definition

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma spectrum_toEuclideanCLM (M : Matrix n n ℂ) :
    spectrum ℂ (toEuclideanCLM (n := n) (𝕜 := ℂ) M) = spectrum ℂ M :=
  AlgEquiv.spectrum_eq (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv M

private lemma differentiableOn_analyticAt (φ : ℂ → ℂ) :
    DifferentiableOn ℂ φ {z : ℂ | AnalyticAt ℂ φ z} :=
  fun _ hz ↦ hz.differentiableAt.differentiableWithinAt

private lemma differentiableOn_of_hasSum_ball {R : ℝ} {φ : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun k ↦ c k * z ^ k) (φ z)) :
    DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R) := by
  intro z hz
  have hz_lt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hr_pos : 0 < (‖z‖ + R) / 2 := by linarith [norm_nonneg z]
  let r : NNReal := ⟨(‖z‖ + R) / 2, hr_pos.le⟩
  have hr_lt : (r : ℝ) < R := by change (‖z‖ + R) / 2 < R; linarith
  have hr_ball : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg r.coe_nonneg] using hr_lt
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have htend : Filter.Tendsto (fun k ↦ ‖p k‖ * (r : ℝ) ^ k) Filter.atTop (𝓝 0) := by
    have h0 := (hsum ((r : ℝ) : ℂ) hr_ball).summable.tendsto_atTop_zero.norm
    simpa [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg] using h0
  have hrad : (r : ENNReal) ≤ p.radius := p.le_radius_of_tendsto htend
  have hp : HasFPowerSeriesOnBall φ p 0 r := by
    refine ⟨hrad, ENNReal.coe_pos.mpr hr_pos, fun {w} hw ↦ ?_⟩
    have hw_lt : ‖w‖ < (r : ℝ) := by
      simpa [Metric.mem_eball, edist_zero_right, ENNReal.coe_lt_coe] using hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_lt.trans hr_lt
    rw [zero_add]
    convert hsum w hw_ball using 2 with k
    simp [p, mul_comm]
  have hz_eb : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_coe_iff (norm_nonneg z)]
    change ‖z‖ < (‖z‖ + R) / 2; linarith
  exact (hp.analyticAt_of_mem hz_eb).differentiableAt.differentiableWithinAt

/-- The **Riesz–Dunford holomorphic functional calculus** `holoCalc U φ M` on finite complex
matrices `M : Matrix n n ℂ`, transported from `ContinuousLinearMap.holoCalc` via the canonical
`StarAlgEquiv` `Matrix.toEuclideanCLM`. Returns `0` when `U` is not an open neighborhood of
`spectrum ℂ M`. -/
noncomputable def holoCalc (U : Set ℂ) (φ : ℂ → ℂ) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
    (ContinuousLinearMap.holoCalc U φ (toEuclideanCLM (n := n) (𝕜 := ℂ) M))

/-- Unfolding lemma for `PaperLib.Matrix.holoCalc`. -/
theorem holoCalc_def (U : Set ℂ) (φ : ℂ → ℂ) (M : Matrix n n ℂ) :
    holoCalc U φ M =
      (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
        (ContinuousLinearMap.holoCalc U φ (toEuclideanCLM (n := n) (𝕜 := ℂ) M)) := by
  rw [holoCalc]

@[simp]
theorem toEuclideanCLM_holoCalc (U : Set ℂ) (φ : ℂ → ℂ) (M : Matrix n n ℂ) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (holoCalc U φ M) =
      ContinuousLinearMap.holoCalc U φ (toEuclideanCLM (n := n) (𝕜 := ℂ) M) := by
  rw [holoCalc_def, StarAlgEquiv.apply_symm_apply]

/-- The **analytic functional calculus** `analyticCalc φ M` of a complex matrix `M`, defined by
evaluating `PaperLib.Matrix.holoCalc` on the open analyticity domain
`{z : ℂ | AnalyticAt ℂ φ z}`. -/
noncomputable def analyticCalc (φ : ℂ → ℂ) (M : Matrix n n ℂ) : Matrix n n ℂ :=
  holoCalc {z : ℂ | AnalyticAt ℂ φ z} φ M

/-- Unfolding lemma for `PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_def (φ : ℂ → ℂ) (M : Matrix n n ℂ) :
    analyticCalc φ M = holoCalc {z : ℂ | AnalyticAt ℂ φ z} φ M := by
  rw [analyticCalc]

/-- `PaperLib.Matrix.holoCalc U φ M` depends only on the values of `φ` on `U`. -/
theorem holoCalc_congr {U : Set ℂ} {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (h : Set.EqOn φ ψ U) :
    holoCalc U φ M = holoCalc U ψ M := by
  rw [holoCalc_def, holoCalc_def,
    ContinuousLinearMap.holoCalc_congr hU ((spectrum_toEuclideanCLM M).symm ▸ hMU) h]

/-- **Open-domain independence:** if `φ` is holomorphic on two open neighborhoods `U₁, U₂` of
`spectrum ℂ M`, then `holoCalc U₁ φ M = holoCalc U₂ φ M`. -/
theorem holoCalc_domain_indep {U₁ U₂ : Set ℂ} {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hMU₁ : spectrum ℂ M ⊆ U₁) (hMU₂ : spectrum ℂ M ⊆ U₂)
    (hφ₁ : DifferentiableOn ℂ φ U₁) (hφ₂ : DifferentiableOn ℂ φ U₂) :
    holoCalc U₁ φ M = holoCalc U₂ φ M := by
  rw [holoCalc_def, holoCalc_def,
    ContinuousLinearMap.holoCalc_domain_indep hU₁ hU₂
      ((spectrum_toEuclideanCLM M).symm ▸ hMU₁) ((spectrum_toEuclideanCLM M).symm ▸ hMU₂)
      hφ₁ hφ₂]

/-- Whenever `φ` is holomorphic on an open neighborhood `U` of `spectrum ℂ M`,
`PaperLib.Matrix.analyticCalc φ M` agrees with `PaperLib.Matrix.holoCalc U φ M`. -/
theorem analyticCalc_eq_holoCalc {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    analyticCalc φ M = holoCalc U φ M := by
  rw [analyticCalc_def]
  exact holoCalc_domain_indep (isOpen_analyticAt ℂ φ) hU
    (fun z hz ↦ hφ.analyticAt (hU.mem_nhds (hMU hz))) hMU
    (differentiableOn_analyticAt φ) hφ

/-- `PaperLib.Matrix.analyticCalc` depends only on the germ of `φ` on an open neighborhood of
`spectrum ℂ M`. -/
theorem analyticCalc_congr {U : Set ℂ} {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U)
    (h : Set.EqOn φ ψ U) :
    analyticCalc φ M = analyticCalc ψ M := by
  have hψ : DifferentiableOn ℂ ψ U := hφ.congr h.symm
  rw [analyticCalc_eq_holoCalc hU hMU hφ, analyticCalc_eq_holoCalc hU hMU hψ,
    holoCalc_congr hU hMU h]

end Definition

/-! ### Unital algebra homomorphism laws and resolvent formulas -/

section AlgebraHomomorphism

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `holoCalc` maps the constant function `1` to the identity matrix `1`. -/
theorem holoCalc_one {U : Set ℂ} {M : Matrix n n ℂ} (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) :
    holoCalc U (fun _ ↦ 1) M = 1 := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_one hU ((spectrum_toEuclideanCLM M).symm ▸ hMU),
    map_one]

/-- Scalar multiplication law for `PaperLib.Matrix.holoCalc`. -/
theorem holoCalc_smul (U : Set ℂ) (c : ℂ) (φ : ℂ → ℂ) (M : Matrix n n ℂ) :
    holoCalc U (fun z ↦ c * φ z) M = c • holoCalc U φ M := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_smul, map_smul, holoCalc_def]

/-- `holoCalc` maps a constant function `c` to `c • 1`. -/
theorem holoCalc_const {U : Set ℂ} (c : ℂ) {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) : holoCalc U (fun _ ↦ c) M = c • 1 := by
  simpa only [mul_one, holoCalc_one hU hMU] using holoCalc_smul U c (fun _ ↦ 1) M

/-- `holoCalc` maps the identity function `id` to `M`. -/
theorem holoCalc_id {U : Set ℂ} {M : Matrix n n ℂ} (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) :
    holoCalc U id M = M := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_id hU ((spectrum_toEuclideanCLM M).symm ▸ hMU),
    StarAlgEquiv.symm_apply_apply]

/-- Additivity of `PaperLib.Matrix.holoCalc` in the holomorphic weight function. -/
theorem holoCalc_add {U : Set ℂ} {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U) :
    holoCalc U (fun z ↦ φ z + ψ z) M = holoCalc U φ M + holoCalc U ψ M := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_add hU
      ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ hψ, map_add, holoCalc_def, holoCalc_def]

/-- Subtractivity of `PaperLib.Matrix.holoCalc` in the holomorphic weight function. -/
theorem holoCalc_sub {U : Set ℂ} {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U) :
    holoCalc U (fun z ↦ φ z - ψ z) M = holoCalc U φ M - holoCalc U ψ M := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_sub hU
      ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ hψ, map_sub, holoCalc_def, holoCalc_def]

/-- Multiplicativity of `PaperLib.Matrix.holoCalc` in the holomorphic weight function. -/
theorem holoCalc_mul {U : Set ℂ} {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U) :
    holoCalc U (fun z ↦ φ z * ψ z) M = holoCalc U φ M * holoCalc U ψ M := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_mul hU
      ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ hψ, map_mul, holoCalc_def, holoCalc_def]

/-- `holoCalc` maps `z ↦ φ z ^ k` to `(holoCalc U φ M) ^ k`. -/
theorem holoCalc_fun_pow {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) (k : ℕ) :
    holoCalc U (fun z ↦ φ z ^ k) M = holoCalc U φ M ^ k := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_fun_pow hU
      ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ k, map_pow, holoCalc_def]

/-- `holoCalc` maps the monomial `z ↦ z ^ k` to `M ^ k`. -/
theorem holoCalc_pow {U : Set ℂ} {M : Matrix n n ℂ} (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (k : ℕ) : holoCalc U (fun z ↦ z ^ k) M = M ^ k := by
  rw [holoCalc_def, ContinuousLinearMap.holoCalc_pow hU
      ((spectrum_toEuclideanCLM M).symm ▸ hMU) k, map_pow, StarAlgEquiv.symm_apply_apply]

/-- `holoCalc` agrees with `Polynomial.aeval M` on polynomials. -/
theorem holoCalc_polynomial {U : Set ℂ} {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) (p : ℂ[X]) :
    holoCalc U (fun z ↦ p.eval z) M = Polynomial.aeval M p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    rw [holoCalc_add hU hMU p.differentiable.differentiableOn q.differentiable.differentiableOn,
      hp, hq]
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [holoCalc_smul, holoCalc_pow hU hMU k, smul_mul_assoc, one_mul]

/-- For `w ∉ U`, `w • 1 - M` has unit determinant and `holoCalc U (fun z ↦ (w - z)⁻¹) M` equals
the resolvent `(w • 1 - M)⁻¹`. -/
theorem holoCalc_sub_inv {U : Set ℂ} {w : ℂ} {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) (hw : w ∉ U) :
    IsUnit (w • (1 : Matrix n n ℂ) - M).det ∧
      holoCalc U (fun z ↦ (w - z)⁻¹) M = (w • (1 : Matrix n n ℂ) - M)⁻¹ := by
  obtain ⟨hu, hinv⟩ := ContinuousLinearMap.holoCalc_sub_inv hU
    ((spectrum_toEuclideanCLM M).symm ▸ hMU) hw
  have hu_op : IsUnit (toEuclideanCLM (n := n) (𝕜 := ℂ) (w • (1 : Matrix n n ℂ) - M)) := by
    simpa only [map_sub, map_smul, map_one] using hu
  have hu_mat : IsUnit (w • (1 : Matrix n n ℂ) - M) := by
    have h1 := hu_op.map (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toRingEquiv.toMonoidHom
    change IsUnit ((toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (toEuclideanCLM (n := n) (𝕜 := ℂ) (w • (1 : Matrix n n ℂ) - M))) at h1
    rwa [StarAlgEquiv.symm_apply_apply] at h1
  refine ⟨(_root_.Matrix.isUnit_iff_isUnit_det _).mp hu_mat,
    (_root_.Matrix.inv_eq_right_inv ?_).symm⟩
  apply EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [map_mul, map_one, map_sub, map_smul, map_one, toEuclideanCLM_holoCalc, hinv,
    Ring.mul_inverse_cancel _ hu]

/-- If `0 ∉ U`, then `M` has unit determinant and `holoCalc U (·⁻¹) M = M⁻¹`. -/
theorem holoCalc_inv {U : Set ℂ} {M : Matrix n n ℂ} (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (h0 : (0 : ℂ) ∉ U) : IsUnit M.det ∧ holoCalc U (·⁻¹) M = M⁻¹ := by
  obtain ⟨hu, hinv⟩ := ContinuousLinearMap.holoCalc_inv hU
    ((spectrum_toEuclideanCLM M).symm ▸ hMU) h0
  have hu_mat : IsUnit M :=
    (StarAlgEquiv.symm_apply_apply (toEuclideanCLM (n := n) (𝕜 := ℂ)) M) ▸
      hu.map (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toRingEquiv.toMonoidHom
  refine ⟨(_root_.Matrix.isUnit_iff_isUnit_det M).mp hu_mat,
    (_root_.Matrix.inv_eq_right_inv ?_).symm⟩
  apply EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [map_mul, map_one, toEuclideanCLM_holoCalc, hinv, Ring.mul_inverse_cancel _ hu]

/-- If `0 ∉ U`, then `holoCalc U (fun z ↦ c / z) M = c • M⁻¹`. -/
theorem holoCalc_const_div {U : Set ℂ} (c : ℂ) {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) (h0 : (0 : ℂ) ∉ U) :
    holoCalc U (fun z ↦ c / z) M = c • M⁻¹ := by
  simpa only [div_eq_mul_inv, holoCalc_smul] using congrArg (c • ·) (holoCalc_inv hU hMU h0).2

/-- `analyticCalc` maps `1` to the identity matrix `1`. -/
theorem analyticCalc_one (M : Matrix n n ℂ) : analyticCalc (fun _ ↦ 1) M = 1 :=
  (analyticCalc_eq_holoCalc isOpen_univ (subset_univ _) (differentiableOn_const 1)).trans
    (holoCalc_one isOpen_univ (subset_univ _))

/-- `analyticCalc` maps a constant function `c` to `c • 1`. -/
theorem analyticCalc_const (c : ℂ) (M : Matrix n n ℂ) : analyticCalc (fun _ ↦ c) M = c • 1 :=
  (analyticCalc_eq_holoCalc isOpen_univ (subset_univ _) (differentiableOn_const c)).trans
    (holoCalc_const c isOpen_univ (subset_univ _))

/-- `analyticCalc` maps `id` to `M`. -/
theorem analyticCalc_id (M : Matrix n n ℂ) : analyticCalc id M = M :=
  (analyticCalc_eq_holoCalc isOpen_univ (subset_univ _) differentiableOn_id).trans
    (holoCalc_id isOpen_univ (subset_univ _))

private lemma analyticCalc_binOp {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (op : ℂ → ℂ → ℂ) (mop : Matrix n n ℂ → Matrix n n ℂ → Matrix n n ℂ)
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ)
    (hψ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ ψ μ)
    (hop_diff : ∀ U, DifferentiableOn ℂ φ U → DifferentiableOn ℂ ψ U →
      DifferentiableOn ℂ (fun z ↦ op (φ z) (ψ z)) U)
    (hop_calc : ∀ U, IsOpen U → spectrum ℂ M ⊆ U → DifferentiableOn ℂ φ U →
      DifferentiableOn ℂ ψ U →
      holoCalc U (fun z ↦ op (φ z) (ψ z)) M = mop (holoCalc U φ M) (holoCalc U ψ M)) :
    analyticCalc (fun z ↦ op (φ z) (ψ z)) M = mop (analyticCalc φ M) (analyticCalc ψ M) := by
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ φ z} ∩ {z : ℂ | AnalyticAt ℂ ψ z}
  have hU : IsOpen U := (isOpen_analyticAt ℂ φ).inter (isOpen_analyticAt ℂ ψ)
  have hMU : spectrum ℂ M ⊆ U := fun μ hμ ↦ ⟨hφ μ hμ, hψ μ hμ⟩
  have hφU : DifferentiableOn ℂ φ U := (differentiableOn_analyticAt φ).mono inter_subset_left
  have hψU : DifferentiableOn ℂ ψ U := (differentiableOn_analyticAt ψ).mono inter_subset_right
  rw [analyticCalc_eq_holoCalc hU hMU (hop_diff U hφU hψU),
    analyticCalc_eq_holoCalc hU hMU hφU, analyticCalc_eq_holoCalc hU hMU hψU]
  exact hop_calc U hU hMU hφU hψU

/-- Additivity of `PaperLib.Matrix.analyticCalc` when both functions are analytic on
`spectrum ℂ M`. -/
theorem analyticCalc_add {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ)
    (hψ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ ψ μ) :
    analyticCalc (fun z ↦ φ z + ψ z) M = analyticCalc φ M + analyticCalc ψ M :=
  analyticCalc_binOp (· + ·) (· + ·) hφ hψ (fun _ ↦ DifferentiableOn.fun_add)
    (fun _ hU hMU ↦ holoCalc_add hU hMU)

/-- Subtractivity of `PaperLib.Matrix.analyticCalc` when both functions are analytic on
`spectrum ℂ M`. -/
theorem analyticCalc_sub {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ)
    (hψ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ ψ μ) :
    analyticCalc (fun z ↦ φ z - ψ z) M = analyticCalc φ M - analyticCalc ψ M :=
  analyticCalc_binOp (· - ·) (· - ·) hφ hψ (fun _ ↦ DifferentiableOn.fun_sub)
    (fun _ hU hMU ↦ holoCalc_sub hU hMU)

/-- Scalar multiplication law for `PaperLib.Matrix.analyticCalc` when `φ` is analytic on
`spectrum ℂ M`. -/
theorem analyticCalc_smul (c : ℂ) {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ) :
    analyticCalc (fun z ↦ c * φ z) M = c • analyticCalc φ M := by
  have hU := isOpen_analyticAt ℂ φ
  have hφU := differentiableOn_analyticAt φ
  rw [analyticCalc_eq_holoCalc hU hφ (hφU.const_mul c), analyticCalc_def]
  exact holoCalc_smul _ c φ M

/-- Multiplicativity of `PaperLib.Matrix.analyticCalc` when both functions are analytic on
`spectrum ℂ M`. -/
theorem analyticCalc_mul {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ)
    (hψ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ ψ μ) :
    analyticCalc (fun z ↦ φ z * ψ z) M = analyticCalc φ M * analyticCalc ψ M :=
  analyticCalc_binOp (· * ·) (· * ·) hφ hψ (fun _ ↦ DifferentiableOn.fun_mul)
    (fun _ hU hMU ↦ holoCalc_mul hU hMU)

/-- `analyticCalc` maps `z ↦ φ z ^ k` to `(analyticCalc φ M) ^ k` when `φ` is analytic on
`spectrum ℂ M`. -/
theorem analyticCalc_fun_pow {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ) (k : ℕ) :
    analyticCalc (fun z ↦ φ z ^ k) M = analyticCalc φ M ^ k := by
  have hU := isOpen_analyticAt ℂ φ
  have hφU := differentiableOn_analyticAt φ
  rw [analyticCalc_eq_holoCalc hU hφ (hφU.fun_pow k), analyticCalc_def]
  exact holoCalc_fun_pow hU hφ hφU k

/-- `analyticCalc` maps `z ↦ z ^ k` to `M ^ k`. -/
theorem analyticCalc_pow (k : ℕ) (M : Matrix n n ℂ) :
    analyticCalc (fun z ↦ z ^ k) M = M ^ k :=
  (analyticCalc_eq_holoCalc isOpen_univ (subset_univ _)
      (differentiable_pow k).differentiableOn).trans
    (holoCalc_pow isOpen_univ (subset_univ _) k)

/-- `analyticCalc` agrees with `Polynomial.aeval M` on every complex polynomial. -/
theorem analyticCalc_polynomial (p : ℂ[X]) (M : Matrix n n ℂ) :
    analyticCalc (fun z ↦ p.eval z) M = Polynomial.aeval M p :=
  (analyticCalc_eq_holoCalc isOpen_univ (subset_univ _) p.differentiable.differentiableOn).trans
    (holoCalc_polynomial isOpen_univ (subset_univ _) p)

/-- If `0 ∉ spectrum ℂ M`, then `M` has unit determinant and `analyticCalc (·⁻¹) M = M⁻¹`. -/
theorem analyticCalc_inv {M : Matrix n n ℂ} (h0 : (0 : ℂ) ∉ spectrum ℂ M) :
    IsUnit M.det ∧ analyticCalc (·⁻¹) M = M⁻¹ := by
  have hU : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hMU : spectrum ℂ M ⊆ ({(0 : ℂ)}ᶜ : Set ℂ) := fun z hz hzero ↦ h0 (hzero ▸ hz)
  have hdiff : DifferentiableOn ℂ (·⁻¹ : ℂ → ℂ) ({(0 : ℂ)}ᶜ : Set ℂ) :=
    differentiableOn_id.fun_inv fun _ hz ↦ hz
  obtain ⟨hu, hinv⟩ := holoCalc_inv hU hMU (by simp)
  exact ⟨hu, (analyticCalc_eq_holoCalc hU hMU hdiff).trans hinv⟩

end AlgebraHomomorphism

/-! ### Commutation, similarity, continuity, power series, spectral mapping, and composition -/

section CalculusProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Any matrix commuting with `M` commutes with `holoCalc U φ M`. -/
theorem holoCalc_comm {U : Set ℂ} {φ : ℂ → ℂ} {A M : Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U)
    (hAM : A * M = M * A) :
    A * holoCalc U φ M = holoCalc U φ M * A := by
  apply EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [map_mul, map_mul, toEuclideanCLM_holoCalc]
  exact ContinuousLinearMap.holoCalc_comm hU ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ
    (by simpa only [← ContinuousLinearMap.mul_def, ← map_mul] using
      congrArg (toEuclideanCLM (n := n) (𝕜 := ℂ)) hAM)

/-- **Similarity equivariance:** if `IsUnit P.det`, then
`holoCalc U φ (P * M * P⁻¹) = P * holoCalc U φ M * P⁻¹`. -/
theorem holoCalc_conj {U : Set ℂ} {φ : ℂ → ℂ} {P M : Matrix n n ℂ}
    (hP : IsUnit P.det) (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ (P * M * P⁻¹) = P * holoCalc U φ M * P⁻¹ := by
  let S : EuclideanSpace ℂ n ≃L[ℂ] EuclideanSpace ℂ n := P.toEuclideanCLE hP.ne_zero
  have hS : S.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) P :=
    _root_.Matrix.coe_toEuclideanCLE P hP.ne_zero
  have hS_symm : S.symm.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) P⁻¹ := by
    ext x i; simp [S]
  have hconj := ContinuousLinearMap.holoCalc_conj S hU
    ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ
  apply EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := ℂ))
  conv_lhs => rw [toEuclideanCLM_holoCalc, map_mul, map_mul, ← hS, ← hS_symm]
  conv_rhs => rw [map_mul, map_mul, toEuclideanCLM_holoCalc, ← hS, ← hS_symm]
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hconj

/-- **Similarity equivariance** for `PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_conj {φ : ℂ → ℂ} {P M : Matrix n n ℂ}
    (hP : IsUnit P.det) (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ) :
    analyticCalc φ (P * M * P⁻¹) = P * analyticCalc φ M * P⁻¹ := by
  let S : EuclideanSpace ℂ n ≃L[ℂ] EuclideanSpace ℂ n := P.toEuclideanCLE hP.ne_zero
  have hS : S.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) P :=
    _root_.Matrix.coe_toEuclideanCLE P hP.ne_zero
  have hS_symm : S.symm.toContinuousLinearMap = toEuclideanCLM (n := n) (𝕜 := ℂ) P⁻¹ := by
    ext x i; simp [S]
  have hconj_eq : toEuclideanCLM (n := n) (𝕜 := ℂ) (P * M * P⁻¹) =
      S.conjContinuousAlgEquiv.toAlgEquiv (toEuclideanCLM (n := n) (𝕜 := ℂ) M) := by
    change toEuclideanCLM (n := n) (𝕜 := ℂ) (P * M * P⁻¹) =
      S.toContinuousLinearMap ∘L toEuclideanCLM (n := n) (𝕜 := ℂ) M ∘L S.symm.toContinuousLinearMap
    rw [hS, hS_symm, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
      ← map_mul, ← map_mul, mul_assoc]
  have hspec : spectrum ℂ (P * M * P⁻¹) = spectrum ℂ M := by
    rw [← spectrum_toEuclideanCLM, hconj_eq,
      AlgEquiv.spectrum_eq S.conjContinuousAlgEquiv.toAlgEquiv, spectrum_toEuclideanCLM]
  rw [analyticCalc_def, analyticCalc_def]
  exact holoCalc_conj hP (isOpen_analyticAt ℂ φ) (hspec ▸ hφ) (differentiableOn_analyticAt φ)

/-- **Uniform convergence on compact subsets:** if `Φ i → φ` uniformly on compact subsets of `U`,
then `holoCalc U (Φ i) M → holoCalc U φ M` in `Matrix n n ℂ`. -/
theorem tendsto_holoCalc_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {U : Set ℂ}
    {Φ : ι → ℂ → ℂ} {φ : ℂ → ℂ} {M : Matrix n n ℂ} (hU : IsOpen U)
    (hMU : spectrum ℂ M ⊆ U) (hΦ : ∀ᶠ i in l, DifferentiableOn ℂ (Φ i) U)
    (hφ : DifferentiableOn ℂ φ U)
    (hconv : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn Φ φ l K) :
    Filter.Tendsto (fun i ↦ holoCalc U (Φ i) M) l (𝓝 (holoCalc U φ M)) := by
  have ht := ContinuousLinearMap.tendsto_holoCalc_of_tendstoUniformlyOn hU
    ((spectrum_toEuclideanCLM M).symm ▸ hMU) hΦ hφ hconv
  exact (_root_.Matrix.continuous_toEuclideanCLM_symm.continuousAt.tendsto.comp ht).congr
    fun _ ↦ rfl

/-- **Continuity in the matrix argument:** for fixed `φ` holomorphic on `U`,
`A ↦ holoCalc U φ A` is continuous at `M` whenever `spectrum ℂ M ⊆ U`. -/
theorem continuousAt_holoCalc {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    ContinuousAt (fun A : Matrix n n ℂ ↦ holoCalc U φ A) M := by
  have h1 := ContinuousLinearMap.continuousAt_holoCalc hU
    ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ
  exact (_root_.Matrix.continuous_toEuclideanCLM_symm.continuousAt.comp h1).comp
    _root_.Matrix.continuous_toEuclideanCLM.continuousAt

/-- **Power-series expansion:** if `Metric.ball 0 R ⊆ U` contains `spectrum ℂ M` and
`HasSum (fun k ↦ c k * z ^ k) (φ z)` on `Metric.ball 0 R`, then
`HasSum (fun k ↦ c k • M ^ k) (holoCalc U φ M)`. -/
theorem holoCalc_hasSum_pow {U : Set ℂ} {R : ℝ} {φ : ℂ → ℂ} {c : ℕ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hR : Metric.ball (0 : ℂ) R ⊆ U)
    (hMR : spectrum ℂ M ⊆ Metric.ball (0 : ℂ) R) (hφ : DifferentiableOn ℂ φ U)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun k ↦ c k * z ^ k) (φ z)) :
    HasSum (fun k ↦ c k • M ^ k) (holoCalc U φ M) := by
  have hs := ContinuousLinearMap.holoCalc_hasSum_pow hU hR
    ((spectrum_toEuclideanCLM M).symm ▸ hMR) hφ hsum
  have hm := hs.map (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toRingEquiv.toAddMonoidHom
    _root_.Matrix.continuous_toEuclideanCLM_symm
  change HasSum
    (fun k ↦ (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (c k • (toEuclideanCLM (n := n) (𝕜 := ℂ) M) ^ k))
    ((toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (ContinuousLinearMap.holoCalc U φ (toEuclideanCLM (n := n) (𝕜 := ℂ) M))) at hm
  simpa only [map_smul, map_pow, StarAlgEquiv.symm_apply_apply, ← holoCalc_def] using hm

/-- **Power-series expansion for `PaperLib.Matrix.analyticCalc`:** if
`spectrum ℂ M ⊆ Metric.ball 0 R` and `HasSum (fun k ↦ c k * z ^ k) (φ z)` for every
`z ∈ Metric.ball 0 R`, then `HasSum (fun k ↦ c k • M ^ k) (analyticCalc φ M)`. -/
theorem analyticCalc_hasSum_pow {R : ℝ} {φ : ℂ → ℂ} {c : ℕ → ℂ} {M : Matrix n n ℂ}
    (hMR : spectrum ℂ M ⊆ Metric.ball (0 : ℂ) R)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun k ↦ c k * z ^ k) (φ z)) :
    HasSum (fun k ↦ c k • M ^ k) (analyticCalc φ M) := by
  have hdiff := differentiableOn_of_hasSum_ball hsum
  rw [analyticCalc_eq_holoCalc isOpen_ball hMR hdiff]
  exact holoCalc_hasSum_pow isOpen_ball Subset.rfl hMR hdiff hsum

/-- **Spectral Mapping Theorem** for `PaperLib.Matrix.holoCalc`. -/
theorem spectrum_holoCalc {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U) (hφ : DifferentiableOn ℂ φ U) :
    spectrum ℂ (holoCalc U φ M) = φ '' spectrum ℂ M := by
  rw [← spectrum_toEuclideanCLM, toEuclideanCLM_holoCalc,
    ContinuousLinearMap.spectrum_holoCalc hU ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ,
    spectrum_toEuclideanCLM]

/-- **Spectral Mapping Theorem** for `PaperLib.Matrix.analyticCalc`. -/
theorem spectrum_analyticCalc {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ μ) :
    spectrum ℂ (analyticCalc φ M) = φ '' spectrum ℂ M :=
  (spectrum_holoCalc (isOpen_analyticAt ℂ φ) hφ (differentiableOn_analyticAt φ))

/-- **Composition Theorem** for `PaperLib.Matrix.holoCalc`. -/
theorem holoCalc_comp {U V : Set ℂ} {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hMU : spectrum ℂ M ⊆ U)
    (hψ : DifferentiableOn ℂ ψ U) (hUV : Set.MapsTo ψ U V)
    (hφ : DifferentiableOn ℂ φ V) :
    spectrum ℂ (holoCalc U ψ M) ⊆ V ∧
      holoCalc U (φ ∘ ψ) M = holoCalc V φ (holoCalc U ψ M) := by
  have hc := ContinuousLinearMap.holoCalc_comp hU hV
    ((spectrum_toEuclideanCLM M).symm ▸ hMU) hψ hUV hφ
  refine ⟨?_, ?_⟩
  · simpa only [← toEuclideanCLM_holoCalc, spectrum_toEuclideanCLM] using hc.1
  · apply EquivLike.injective (toEuclideanCLM (n := n) (𝕜 := ℂ))
    rw [toEuclideanCLM_holoCalc, toEuclideanCLM_holoCalc, toEuclideanCLM_holoCalc]
    exact hc.2

/-- **Composition Theorem** for `PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_comp {φ ψ : ℂ → ℂ} {M : Matrix n n ℂ}
    (hψ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ ψ μ)
    (hφ : ∀ μ ∈ spectrum ℂ M, AnalyticAt ℂ φ (ψ μ)) :
    analyticCalc (φ ∘ ψ) M = analyticCalc φ (analyticCalc ψ M) := by
  let V : Set ℂ := {w : ℂ | AnalyticAt ℂ φ w}
  let U : Set ℂ := {z : ℂ | AnalyticAt ℂ ψ z} ∩ ψ ⁻¹' V
  have hV : IsOpen V := isOpen_analyticAt ℂ φ
  have hψA : DifferentiableOn ℂ ψ {z : ℂ | AnalyticAt ℂ ψ z} := differentiableOn_analyticAt ψ
  have hU : IsOpen U := hψA.continuousOn.isOpen_inter_preimage (isOpen_analyticAt ℂ ψ) hV
  have hMU : spectrum ℂ M ⊆ U := fun μ hμ ↦ ⟨hψ μ hμ, hφ μ hμ⟩
  have hψU : DifferentiableOn ℂ ψ U := hψA.mono inter_subset_left
  have hUV : Set.MapsTo ψ U V := fun _ hz ↦ hz.2
  have hφV : DifferentiableOn ℂ φ V := differentiableOn_analyticAt φ
  obtain ⟨_, hcomp⟩ := holoCalc_comp hU hV hMU hψU hUV hφV
  rw [analyticCalc_eq_holoCalc hU hMU (hφV.comp hψU hUV), hcomp,
    analyticCalc_eq_holoCalc hU hMU hψU, analyticCalc_def]

end CalculusProperties

/-! ### Spectral and diagonalizable matrix evaluation -/

section SpectralAndDiagonalizable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Eigenvector action:** if `M *ᵥ v = μ • v`, then `holoCalc U φ M *ᵥ v = φ μ • v`. -/
theorem holoCalc_mulVec_eigenvector {U : Set ℂ} {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    {μ : ℂ} {v : n → ℂ} (hU : IsOpen U) (hMU : spectrum ℂ M ⊆ U)
    (hφ : DifferentiableOn ℂ φ U) (hv : M *ᵥ v = μ • v) :
    holoCalc U φ M *ᵥ v = φ μ • v := by
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hx : toEuclideanCLM (n := n) (𝕜 := ℂ) M x = μ • x := by
    rw [toEuclideanCLM_toLp, hv]; rfl
  have happ := ContinuousLinearMap.holoCalc_apply_eigenvector hU
    ((spectrum_toEuclideanCLM M).symm ▸ hMU) hφ hx
  rw [← toEuclideanCLM_holoCalc] at happ
  exact congrArg WithLp.ofLp happ

/-- **Eigenvector action** for `PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_mulVec_eigenvector {φ : ℂ → ℂ} {M : Matrix n n ℂ}
    {μ : ℂ} {v : n → ℂ} (hφ : ∀ ν ∈ spectrum ℂ M, AnalyticAt ℂ φ ν)
    (hv : M *ᵥ v = μ • v) :
    analyticCalc φ M *ᵥ v = φ μ • v :=
  holoCalc_mulVec_eigenvector (isOpen_analyticAt ℂ φ) hφ (differentiableOn_analyticAt φ) hv

/-- Evaluation of `PaperLib.Matrix.holoCalc` on a diagonal matrix. -/
theorem holoCalc_diagonal {U : Set ℂ} {φ : ℂ → ℂ} {d : n → ℂ}
    (hU : IsOpen U) (hd : ∀ i, d i ∈ U) (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ (diagonal d) = diagonal (fun i ↦ φ (d i)) := by
  have hspec : spectrum ℂ (diagonal d) ⊆ U := by
    rw [spectrum_diagonal]; rintro _ ⟨i, rfl⟩; exact hd i
  ext i j
  have heig : diagonal d *ᵥ Pi.single j (1 : ℂ) = d j • Pi.single j (1 : ℂ) := by
    rw [diagonal_mulVec_single, mul_one]; ext k; by_cases hk : k = j <;> simp [hk]
  have happ := holoCalc_mulVec_eigenvector hU hspec hφ heig
  rw [mulVec_single_one] at happ
  have hcol := congrFun happ i
  simp only [col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hcol
  rw [hcol, diagonal_apply]; split_ifs with h <;> simp [h]

/-- Evaluation of `PaperLib.Matrix.analyticCalc` on a diagonal matrix. -/
theorem analyticCalc_diagonal {φ : ℂ → ℂ} {d : n → ℂ}
    (hφ : ∀ i, AnalyticAt ℂ φ (d i)) :
    analyticCalc φ (diagonal d) = diagonal (fun i ↦ φ (d i)) :=
  holoCalc_diagonal (isOpen_analyticAt ℂ φ) hφ (differentiableOn_analyticAt φ)

/-- Evaluation of `PaperLib.Matrix.holoCalc` on any diagonalizable matrix
`M = P * diagonal d * P⁻¹`. -/
theorem holoCalc_eq_of_diagonalizable {U : Set ℂ} {φ : ℂ → ℂ} {M P : Matrix n n ℂ}
    {d : n → ℂ} (hU : IsOpen U) (hP : IsUnit P.det) (hM : M = P * diagonal d * P⁻¹)
    (hd : ∀ i, d i ∈ U) (hφ : DifferentiableOn ℂ φ U) :
    holoCalc U φ M = P * diagonal (fun i ↦ φ (d i)) * P⁻¹ := by
  have hspec : spectrum ℂ (diagonal d) ⊆ U := by
    rw [spectrum_diagonal]; rintro _ ⟨i, rfl⟩; exact hd i
  rw [hM, holoCalc_conj hP hU hspec hφ, holoCalc_diagonal hU hd hφ]

/-- Evaluation of `PaperLib.Matrix.analyticCalc` on any diagonalizable matrix
`M = P * diagonal d * P⁻¹`, requiring only pointwise analyticity of `φ` at the eigenvalues
`d i`. -/
theorem analyticCalc_eq_of_diagonalizable {φ : ℂ → ℂ} {M P : Matrix n n ℂ} {d : n → ℂ}
    (hP : IsUnit P.det) (hM : M = P * diagonal d * P⁻¹)
    (hφ : ∀ i, AnalyticAt ℂ φ (d i)) :
    analyticCalc φ M = P * diagonal (fun i ↦ φ (d i)) * P⁻¹ :=
  holoCalc_eq_of_diagonalizable (isOpen_analyticAt ℂ φ) hP hM hφ (differentiableOn_analyticAt φ)

end SpectralAndDiagonalizable

/-! ### Concrete `Fin 2` Jordan-block formula and private witnesses -/

section Witnesses

-- Non-Hermitian diagonalizable witness: for `M = [[1, 1], [0, 2]]`, `M` is not Hermitian,
-- `M = P * diagonal ![1, 2] * P⁻¹` for `P = [[1, 1], [0, 1]]`, and
-- `analyticCalc (·⁻¹) M = [[1, -1/2], [0, 1/2]] = M⁻¹`.
private theorem analyticCalc_nonHermitian_diag_inv_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 1], ![0, 2]]
    let P : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![1, 1], ![0, 1]]
    ¬ M.IsHermitian ∧ IsUnit P.det ∧
      M = P * diagonal ![1, 2] * P⁻¹ ∧
      analyticCalc (·⁻¹) M = _root_.Matrix.of ![![1, -1 / 2], ![0, 1 / 2]] ∧
      analyticCalc (·⁻¹) M = M⁻¹ := by
  intro M P
  have hnotH : ¬ M.IsHermitian := by
    intro hH
    have h01 := congrFun (congrFun hH.eq 1) 0
    simp [M] at h01
  have hPdet : P.det = 1 := by simp [P, _root_.Matrix.det_fin_two]
  have hP : IsUnit P.det := by rw [hPdet]; exact isUnit_one
  have hPinv : P⁻¹ = _root_.Matrix.of ![![1, -1], ![0, 1]] := by
    refine _root_.Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : M = P * diagonal ![1, 2] * P⁻¹ := by
    rw [hPinv]
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, P, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.vecMul_diagonal])
    norm_num
  have hφ : ∀ i : Fin 2, AnalyticAt ℂ (·⁻¹ : ℂ → ℂ) (![(1 : ℂ), 2] i) := by
    intro i; fin_cases i
    · exact analyticAt_inv (by norm_num)
    · exact analyticAt_inv (by norm_num)
  have hcalc : analyticCalc (·⁻¹) M = _root_.Matrix.of ![![1, -1 / 2], ![0, 1 / 2]] := by
    rw [analyticCalc_eq_of_diagonalizable hP hdiag hφ, hPinv]
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.Matrix.vecMul_diagonal])
    norm_num
  have hMinv : M⁻¹ = _root_.Matrix.of ![![1, -1 / 2], ![0, 1 / 2]] := by
    refine _root_.Matrix.inv_eq_right_inv ?_
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, _root_.Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  exact ⟨hnotH, hP, hdiag, hcalc, hcalc.trans hMinv.symm⟩

/-- **Nilpotent `2 × 2` Jordan-block formula** for `PaperLib.Matrix.holoCalc`. -/
theorem holoCalc_jordanTwo_eq {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hφ : DifferentiableOn ℂ φ U) :
    let J : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![0, 1], ![0, 0]]
    holoCalc U φ J = φ 0 • 1 + deriv φ 0 • J := by
  intro J
  have hJ2 : J ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, sq, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hJU : spectrum ℂ J ⊆ U := by
    intro μ hμ
    have hunit : ¬ IsUnit (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).det := by
      rw [← _root_.Matrix.isUnit_iff_isUnit_det]
      simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.mem_iff.mp hμ
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).det = μ ^ 2 := by
      rw [_root_.Matrix.det_fin_two]; simp [J, sq]
    rw [hdet, isUnit_iff_ne_zero, ne_eq, not_not, sq_eq_zero_iff] at hunit
    exact hunit ▸ h0
  have hd₁ : DifferentiableOn ℂ (dslope φ 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hφ
  have hd₂ : DifferentiableOn ℂ (dslope (dslope φ 0) 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hd₁
  have hexp :
      Set.EqOn φ (fun z ↦ (φ 0 + deriv φ 0 * id z) + z ^ 2 * dslope (dslope φ 0) 0 z) U :=
    fun z _ ↦ by
      have h1 := sub_smul_dslope φ 0 z
      have h2 := sub_smul_dslope (dslope φ 0) 0 z
      simp only [sub_zero, smul_eq_mul, dslope_same, id_eq] at h1 h2 ⊢
      linear_combination -h1 - z * h2
  have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ φ 0 + deriv φ 0 * id z) U :=
    (differentiableOn_const _).fun_add (differentiableOn_id.const_mul _)
  have hsq : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) U := (differentiable_pow 2).differentiableOn
  rw [holoCalc_congr hU hJU hexp, holoCalc_add hU hJU hlin (hsq.fun_mul hd₂),
    holoCalc_add hU hJU (differentiableOn_const _) (differentiableOn_id.const_mul _),
    holoCalc_const (φ 0) hU hJU, holoCalc_smul, holoCalc_id hU hJU,
    holoCalc_mul hU hJU hsq hd₂, holoCalc_pow hU hJU 2, hJ2, zero_mul, add_zero]

/-- **Nilpotent `2 × 2` Jordan-block formula** for `PaperLib.Matrix.analyticCalc`. -/
theorem analyticCalc_jordanTwo_eq {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    let J : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![0, 1], ![0, 0]]
    analyticCalc φ J = φ 0 • 1 + deriv φ 0 • J :=
  holoCalc_jordanTwo_eq (isOpen_analyticAt ℂ φ) hφ (differentiableOn_analyticAt φ)

-- Jordan-block sharpness witness: the nilpotent `2 × 2` Jordan block `J = [[0, 1], [0, 0]]`
-- satisfies `spectrum ℂ J = {0}`, `J ^ 2 = 0`, `analyticCalc (fun z ↦ z ^ 2) J = 0`, and
-- `analyticCalc id J = J ≠ 0`, even though `id` vanishes identically on `spectrum ℂ J`.
private theorem analyticCalc_jordanTwo_sharpness_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := _root_.Matrix.of ![![0, 1], ![0, 0]]
    spectrum ℂ J = {0} ∧ J ^ 2 = 0 ∧
      analyticCalc (fun z ↦ z ^ 2) J = 0 ∧
      analyticCalc id J = J ∧ analyticCalc id J ≠ 0 := by
  intro J
  have hspec : spectrum ℂ J = {0} := by
    ext μ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, _root_.Matrix.isUnit_iff_isUnit_det]
    have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).det = μ ^ 2 := by
      rw [_root_.Matrix.det_fin_two]; simp [J, sq]
    rw [hdet, isUnit_iff_ne_zero, ne_eq, not_not, sq_eq_zero_iff, Set.mem_singleton_iff]
  have hJ2 : J ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, sq, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : analyticCalc (fun z ↦ z ^ 2) J = 0 := by
    rw [analyticCalc_pow 2 J, hJ2]
  have hid : analyticCalc id J = J := analyticCalc_id J
  have hne : analyticCalc id J ≠ 0 := by
    rw [hid]
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [J] at h01
  exact ⟨hspec, hJ2, hsq, hid, hne⟩

end Witnesses

end PaperLib.Matrix
