module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Diffusion Covariance Metrics, Divergence Obstructions, Saddle Ratios, and Forward Basins

Geometric, differential, spectral, and dynamical foundations on `EuclideanSpace ℝ (Fin d)` for
Freidlin–Wentzell action functionals and Onsager–Machlup finite-noise divergence penalties.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.diffusionCovariance`, `PaperLib.ProbabilityTheory.covInner`,
  `PaperLib.ProbabilityTheory.covNormSq`, `PaperLib.ProbabilityTheory.covNorm`
- `PaperLib.ProbabilityTheory.jacobianMatrix`, `PaperLib.ProbabilityTheory.vecFieldDiv`,
  `PaperLib.ProbabilityTheory.IsGradientField`
- `PaperLib.ProbabilityTheory.planarDiscriminant`, `PaperLib.ProbabilityTheory.saddleNegEig`,
  `PaperLib.ProbabilityTheory.saddlePosEig`, `PaperLib.ProbabilityTheory.saddleEigRatio`
- `PaperLib.ProbabilityTheory.IsForwardOrbit`,
  `PaperLib.ProbabilityTheory.basinOfAttraction`
- `PaperLib.ProbabilityTheory.planarRotLinearDrift`,
  `PaperLib.ProbabilityTheory.planarSaddlePosTrace`,
  `PaperLib.ProbabilityTheory.planarSaddleZeroTrace`,
  `PaperLib.ProbabilityTheory.planarSaddleNegTrace`

## Main results

- `PaperLib.ProbabilityTheory.posDef_diffusionCovariance_iff`,
  `PaperLib.ProbabilityTheory.exists_rayleigh_bounds_covNormSq`,
  `PaperLib.ProbabilityTheory.covNormSq_eq_norm_sq_of_mul_transpose_eq_one`
- `PaperLib.ProbabilityTheory.trace_jacobianMatrix_eq_vecFieldDiv`,
  `PaperLib.ProbabilityTheory.not_isGradientField_of_fderiv_asymm`,
  `PaperLib.ProbabilityTheory.not_isGradientField_fin_two_of_ne`
- `PaperLib.ProbabilityTheory.saddleEigRatio_lt_one_iff_trace_pos`,
  `PaperLib.ProbabilityTheory.saddleEigRatio_eq_one_iff_trace_eq_zero`,
  `PaperLib.ProbabilityTheory.one_lt_saddleEigRatio_iff_trace_neg`
- `PaperLib.ProbabilityTheory.eqOn_Ici_of_isForwardOrbit`,
  `PaperLib.ProbabilityTheory.exists_isForwardOrbit_sublevel_le`,
  `PaperLib.ProbabilityTheory.lyapunov_sublevel_subset_basinOfAttraction`,
  `PaperLib.ProbabilityTheory.isOpen_basinOfAttraction_of_nhds`

## References

- Mark I. Freidlin and Alexander D. Wentzell, *Random Perturbations of Dynamical Systems*,
  Springer, 2012, doi:10.1007/978-3-642-25847-3.
- Amir Dembo and Ofer Zeitouni, *Large Deviations Techniques and Applications*,
  Springer, 2009, doi:10.1007/978-3-642-03311-7.
- Alexander D. Wentzell and Mark I. Freidlin, *On small random perturbations of dynamical systems*,
  Russian Math. Surveys, 1970, doi:10.1070/rm1970v025n01abeh001254.
- Detlef Dürr and Alexander Bach, *The Onsager-Machlup function as Lagrangian for the most
  probable path of a diffusion process*, Comm. Math. Phys., 1978, doi:10.1007/bf01609446.
- Lars Onsager and Stefan Machlup, *Fluctuations and Irreversible Processes*,
  Phys. Rev., 1953, doi:10.1103/physrev.91.1505.
* Reyk Börner, Ryan Deeley, Raphael Römer, Tobias Grafke, Valerio Lucarini, et al., *Saddle
  avoidance of noise-induced transitions in multiscale systems*, arXiv:2311.10231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Matrix Set Topology
open scoped BigOperators ComplexOrder InnerProductSpace NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Diffusion Covariance Matrices and Weighted Metrics -/

section CovarianceDefs
variable {d : ℕ} (σ Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (x v w : EuclideanSpace ℝ (Fin d))

/-- The diffusion covariance matrix `Q(x) = σ(x) σ(x)ᵀ` of a volatility field `σ`. -/
noncomputable def diffusionCovariance : Matrix (Fin d) (Fin d) ℝ := σ x * (σ x)ᵀ

theorem diffusionCovariance_def : diffusionCovariance σ = fun y ↦ σ y * (σ y)ᵀ := by rfl

@[grind =] theorem diffusionCovariance_apply : diffusionCovariance σ x = σ x * (σ x)ᵀ := by rfl

@[simp, grind =] theorem diffusionCovariance_entry (i j : Fin d) :
    diffusionCovariance σ x i j = ∑ k : Fin d, σ x i k * σ x j k := by
  simp [diffusionCovariance, Matrix.mul_apply]

@[simp, grind =] theorem diffusionCovariance_const_one :
    diffusionCovariance (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x = 1 := by
  simp [diffusionCovariance]

/-- Every diffusion covariance matrix `σ(x) σ(x)ᵀ` is symmetric. -/
theorem isSymm_diffusionCovariance : (diffusionCovariance σ x).IsSymm := by
  rw [Matrix.IsSymm, diffusionCovariance_apply, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Every diffusion covariance matrix `σ(x) σ(x)ᵀ` is positive semidefinite. -/
theorem posSemidef_diffusionCovariance : (diffusionCovariance σ x).PosSemidef := by
  simpa [diffusionCovariance_apply] using Matrix.posSemidef_self_mul_conjTranspose (σ x)

/-- `σ(x) σ(x)ᵀ` is positive definite if and only if `(σ x).det` is a unit (`det σ(x) ≠ 0`). -/
theorem posDef_diffusionCovariance_iff :
    (diffusionCovariance σ x).PosDef ↔ IsUnit (σ x).det := by
  rw [(posSemidef_diffusionCovariance σ x).posDef_iff_det_ne_zero, diffusionCovariance_apply,
    Matrix.det_mul, Matrix.det_transpose, isUnit_iff_ne_zero, mul_self_ne_zero]

/-- The inverse-covariance weighted inner product `⟪v, Q(x)⁻¹ w⟫_ℝ`. -/
noncomputable def covInner : ℝ := ⟪v, Matrix.toEuclideanLin (Q x)⁻¹ w⟫_ℝ

/-- The squared inverse-covariance norm `‖v‖_{Q(x)}² = ⟪v, Q(x)⁻¹ v⟫_ℝ`. -/
noncomputable def covNormSq : ℝ := covInner Q x v v

/-- The inverse-covariance norm `‖v‖_{Q(x)} = √(⟪v, Q(x)⁻¹ v⟫_ℝ)`. -/
noncomputable def covNorm : ℝ := Real.sqrt (covNormSq Q x v)

theorem covInner_def : covInner Q = fun y u z ↦ ⟪u, Matrix.toEuclideanLin (Q y)⁻¹ z⟫_ℝ := by rfl

@[grind =]
theorem covInner_apply : covInner Q x v w = ⟪v, Matrix.toEuclideanLin (Q x)⁻¹ w⟫_ℝ := by rfl

theorem covNormSq_def : covNormSq Q = fun y u ↦ covInner Q y u u := by rfl

@[grind =] theorem covNormSq_apply : covNormSq Q x v = covInner Q x v v := by rfl

theorem covNorm_def : covNorm Q = fun y u ↦ Real.sqrt (covNormSq Q y u) := by rfl

@[grind =] theorem covNorm_apply : covNorm Q x v = Real.sqrt (covNormSq Q x v) := by rfl

@[simp, grind =] theorem covInner_zero_left : covInner Q x 0 w = 0 := by simp [covInner]

@[simp, grind =] theorem covInner_zero_right : covInner Q x v 0 = 0 := by simp [covInner]

@[simp, grind =] theorem covInner_neg_left : covInner Q x (-v) w = -covInner Q x v w := by
  simp [covInner]

@[simp, grind =] theorem covInner_neg_right : covInner Q x v (-w) = -covInner Q x v w := by
  simp [covInner]

@[simp, grind =] theorem covInner_const_one :
    covInner (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x v w = ⟪v, w⟫_ℝ := by
  simp [covInner, Matrix.toLpLin_one]

@[simp, grind =] theorem covNormSq_zero : covNormSq Q x 0 = 0 := by simp [covNormSq]

@[simp, grind =] theorem covNormSq_neg : covNormSq Q x (-v) = covNormSq Q x v := by simp [covNormSq]

@[simp, grind =] theorem covNorm_zero : covNorm Q x 0 = 0 := by simp [covNorm]

@[simp, grind =] theorem covNorm_neg : covNorm Q x (-v) = covNorm Q x v := by simp [covNorm]

theorem covNorm_nonneg : 0 ≤ covNorm Q x v := Real.sqrt_nonneg _

@[simp, grind =] theorem covNormSq_const_one :
    covNormSq (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x v = ‖v‖ ^ 2 := by simp [covNormSq]

@[simp, grind =] theorem covNorm_const_one :
    covNorm (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x v = ‖v‖ := by simp [covNorm]
end CovarianceDefs

section CovarianceAlgebra
variable {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (x : EuclideanSpace ℝ (Fin d))

theorem covInner_add_left (v₁ v₂ w : EuclideanSpace ℝ (Fin d)) :
    covInner Q x (v₁ + v₂) w = covInner Q x v₁ w + covInner Q x v₂ w := by
  simp [covInner_apply, inner_add_left]

theorem covInner_add_right (v w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
    covInner Q x v (w₁ + w₂) = covInner Q x v w₁ + covInner Q x v w₂ := by
  rw [covInner_apply, map_add, inner_add_right, ← covInner_apply, ← covInner_apply]

@[simp, grind =] theorem covInner_smul_left (c : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    covInner Q x (c • v) w = c * covInner Q x v w := by simp [covInner_apply, real_inner_smul_left]

@[simp, grind =] theorem covInner_smul_right (c : ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    covInner Q x v (c • w) = c * covInner Q x v w := by simp [covInner_apply, real_inner_smul_right]

@[simp, grind =] theorem covNormSq_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    covNormSq Q x (c • v) = c ^ 2 * covNormSq Q x v := by
  rw [covNormSq_apply, covInner_smul_left, covInner_smul_right, ← covNormSq_apply]; ring

@[simp, grind =] theorem covNorm_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    covNorm Q x (c • v) = |c| * covNorm Q x v := by
  rw [covNorm_apply, covNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← covNorm_apply]
end CovarianceAlgebra

section CovarianceProps

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {x : EuclideanSpace ℝ (Fin d)}

/-- Symmetry of the covariance-weighted inner product when `Q x` is symmetric. -/
theorem covInner_comm (hQ : (Q x).IsSymm) (v w : EuclideanSpace ℝ (Fin d)) :
    covInner Q x v w = covInner Q x w v := by
  have hinv_symm : (Q x)⁻¹ᴴ = (Q x)⁻¹ := by
    change ((Q x)⁻¹)ᵀ = (Q x)⁻¹; rw [Matrix.transpose_nonsing_inv, hQ.eq]
  rw [covInner_apply, covInner_apply, ← LinearMap.adjoint_inner_left,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hinv_symm, real_inner_comm]

private lemma covNormSq_eq_dotProduct_mulVec (v : EuclideanSpace ℝ (Fin d)) :
    covNormSq Q x v = v.ofLp ⬝ᵥ ((Q x)⁻¹ *ᵥ v.ofLp) := by
  rw [covNormSq_apply, covInner_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]

/-- Nonnegativity of `covNormSq Q x v` when `Q x` is positive definite. -/
theorem covNormSq_nonneg (hQ : (Q x).PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ covNormSq Q x v := by
  rw [covNormSq_eq_dotProduct_mulVec]
  simpa using hQ.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity characterization `0 < covNormSq Q x v ↔ v ≠ 0` under `(Q x).PosDef`. -/
theorem covNormSq_pos_iff (hQ : (Q x).PosDef) {v : EuclideanSpace ℝ (Fin d)} :
    0 < covNormSq Q x v ↔ v ≠ 0 := by
  refine ⟨fun h hv ↦ by simp [hv] at h, fun hv ↦ ?_⟩
  rw [covNormSq_eq_dotProduct_mulVec]
  exact hQ.inv.dotProduct_mulVec_pos fun h ↦ hv ((WithLp.ofLp_eq_zero _).mp h)

/-- Definite vanishing characterization `covNormSq Q x v = 0 ↔ v = 0` under `(Q x).PosDef`. -/
theorem covNormSq_eq_zero_iff (hQ : (Q x).PosDef) {v : EuclideanSpace ℝ (Fin d)} :
    covNormSq Q x v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hv; exact ((covNormSq_pos_iff hQ).mpr hv).ne' h

@[simp] theorem sq_covNorm (hQ : (Q x).PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    covNorm Q x v ^ 2 = covNormSq Q x v := Real.sq_sqrt (covNormSq_nonneg hQ v)

/-- Joint continuity of `(x, v) ↦ covNormSq Q x v` where `Q` is continuous and `PosDef`. -/
theorem continuousOn_covNormSq {s : Set (EuclideanSpace ℝ (Fin d))} (hQcont : ContinuousOn Q s)
    (hQpos : ∀ y ∈ s, (Q y).PosDef) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ covNormSq Q p.1 p.2)
      (s ×ˢ Set.univ) := by
  have hQfst : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ Q p.1)
      (s ×ˢ Set.univ) := hQcont.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hdet_ne : ∀ p ∈ s ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), (Q p.1).det ≠ 0 :=
    fun p hp ↦ (hQpos p.1 hp.1).det_pos.ne'
  have hdet := continuous_id.matrix_det.comp_continuousOn hQfst
  have hadj := continuous_id.matrix_adjugate.comp_continuousOn hQfst
  have hinv : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (Q p.1)⁻¹)
      (s ×ˢ Set.univ) := ((hdet.inv₀ hdet_ne).smul hadj).congr fun p _ ↦ by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  have heq : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      covNormSq Q p.1 p.2 = ∑ i : Fin d, ∑ j : Fin d, p.2 i * ((Q p.1)⁻¹ i j * p.2 j) := fun p ↦ by
    rw [covNormSq_eq_dotProduct_mulVec]; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [heq]
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  have hc (k : Fin d) :
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  have hentry := ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hinv
  exact (hc i).continuousOn.mul (hentry.mul (hc j).continuousOn)

/-- **Rayleigh bounds on compact sets**: uniform equivalence of `covNormSq Q y v` and `‖v‖ ^ 2`. -/
theorem exists_rayleigh_bounds_covNormSq {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hQcont : ContinuousOn Q K) (hQpos : ∀ y ∈ K, (Q y).PosDef) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ y ∈ K, ∀ v : EuclideanSpace ℝ (Fin d),
      c₁ * ‖v‖ ^ 2 ≤ covNormSq Q y v ∧ covNormSq Q y v ≤ c₂ * ‖v‖ ^ 2 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 1, one_pos, fun _ hy ↦ False.elim hy⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ v ↦ by simp [Subsingleton.elim v 0]⟩
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hSne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [S]⟩
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ covNormSq Q p.1 p.2
  have hf : ContinuousOn f (K ×ˢ S) :=
    (continuousOn_covNormSq hQcont hQpos).mono (prod_mono_right (subset_univ S))
  obtain ⟨p₁, hp₁, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn (hKne.prod hSne) hf
  obtain ⟨p₂, _, hmax⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMaxOn (hKne.prod hSne) hf
  have hmin' := isMinOn_iff.mp hmin
  have hmax' := isMaxOn_iff.mp hmax
  have hp₁_ne : p₁.2 ≠ 0 := fun h0 ↦ by simpa [S, h0] using hp₁.2
  have hc₁ : 0 < f p₁ := (covNormSq_pos_iff (hQpos p₁.1 hp₁.1)).mpr hp₁_ne
  refine ⟨f p₁, hc₁, f p₂, hc₁.trans_le (hmax' p₁ hp₁), fun y hy v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hnv.ne']
    have hv_u : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
    have hu_eq : covNormSq Q y v = covNormSq Q y u * ‖v‖ ^ 2 := by
      conv_lhs => rw [hv_u]
      rw [covNormSq_smul, mul_comm]
    rw [hu_eq]
    exact ⟨mul_le_mul_of_nonneg_right (hmin' (y, u) (Set.mk_mem_prod hy huS)) (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_right (hmax' (y, u) (Set.mk_mem_prod hy huS)) (sq_nonneg ‖v‖)⟩

/-- **Covariance-flattening identity**: `J * Q x * Jᵀ = 1` implies `covNormSq Q x v = ‖J v‖ ^ 2`. -/
theorem covNormSq_eq_norm_sq_of_mul_transpose_eq_one {J : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J * Q x * Jᵀ = 1) (v : EuclideanSpace ℝ (Fin d)) :
    covNormSq Q x v = ‖Matrix.toEuclideanLin J v‖ ^ 2 := by
  have hQinv : (Q x)⁻¹ = Jᵀ * J :=
    Matrix.inv_eq_left_inv (by rw [Matrix.mul_assoc]; exact mul_eq_one_comm.mp hJ)
  have hJT : Jᵀ = Jᴴ := rfl
  rw [covNormSq_apply, covInner_apply, hQinv, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    hJT, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

end CovarianceProps

/-! ### 2. Jacobian Matrix, Divergence, and Curl Obstruction to Gradient Fields -/

section DivergenceDefs
variable {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x : EuclideanSpace ℝ (Fin d))

/-- The Jacobian matrix `(Db(x))_{i, j} = ∂_{x_j} b_i(x)` of `b` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def jacobianMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ b x (EuclideanSpace.single j 1) i

theorem jacobianMatrix_def :
    jacobianMatrix b x = Matrix.of fun i j ↦ fderiv ℝ b x (EuclideanSpace.single j 1) i := by rfl

@[simp, grind =] theorem jacobianMatrix_apply (i j : Fin d) :
    jacobianMatrix b x i j = fderiv ℝ b x (EuclideanSpace.single j 1) i := by rfl

/-- The divergence `∇ · b(x) = ∑ i, ∂_{x_i} b_i(x)` of `b` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecFieldDiv : ℝ := ∑ i : Fin d, fderiv ℝ b x (EuclideanSpace.single i 1) i

theorem vecFieldDiv_def :
    vecFieldDiv b = fun y ↦ ∑ i : Fin d, fderiv ℝ b y (EuclideanSpace.single i 1) i := by rfl

@[grind =] theorem vecFieldDiv_apply :
    vecFieldDiv b x = ∑ i : Fin d, fderiv ℝ b x (EuclideanSpace.single i 1) i := by rfl

/-- The trace of `jacobianMatrix b x` equals `vecFieldDiv b x`. -/
@[simp, grind =] theorem trace_jacobianMatrix_eq_vecFieldDiv :
    (jacobianMatrix b x).trace = vecFieldDiv b x := by simp [Matrix.trace, vecFieldDiv_apply]

@[simp, grind =] theorem vecFieldDiv_neg : vecFieldDiv (-b) x = -vecFieldDiv b x := by
  simp [vecFieldDiv_apply, fderiv_neg]

/-- A vector field `b` is a gradient vector field if `b = -∇V` for some differentiable `V`. -/
def IsGradientField : Prop :=
  ∃ V : EuclideanSpace ℝ (Fin d) → ℝ, Differentiable ℝ V ∧ ∀ y, gradient V y = -b y

theorem isGradientField_def : IsGradientField b =
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ, Differentiable ℝ V ∧ ∀ y, gradient V y = -b y := by rfl

@[grind =] theorem isGradientField_iff : IsGradientField b ↔
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ, Differentiable ℝ V ∧ ∀ y, gradient V y = -b y := by rfl
end DivergenceDefs

section DivergenceProps
variable {d : ℕ}

theorem vecFieldDiv_const (c x : EuclideanSpace ℝ (Fin d)) : vecFieldDiv (fun _ ↦ c) x = 0 := by
  simp [vecFieldDiv_apply]

@[simp, grind =] theorem vecFieldDiv_smul (c : ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    vecFieldDiv (c • b) x = c * vecFieldDiv b x := by
  simp [vecFieldDiv_apply, fderiv_const_smul_field, Finset.mul_sum]

/-- Additivity of `vecFieldDiv` at points where both vector fields are differentiable. -/
theorem vecFieldDiv_add {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hb₁ : DifferentiableAt ℝ b₁ x)
    (hb₂ : DifferentiableAt ℝ b₂ x) :
    vecFieldDiv (b₁ + b₂) x = vecFieldDiv b₁ x + vecFieldDiv b₂ x := by
  simp [vecFieldDiv_apply, fderiv_add hb₁ hb₂, Finset.sum_add_distrib]

/-- Continuity of `vecFieldDiv b` when `b` is `C¹`. -/
theorem continuous_vecFieldDiv {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ContDiff ℝ 1 b) : Continuous (vecFieldDiv b) := by
  rw [vecFieldDiv_def]
  refine continuous_finsetSum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).comp ?_
  exact (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp
    (hb.continuous_fderiv one_ne_zero)

/-- Explicit two-coordinate formula for `vecFieldDiv` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem vecFieldDiv_fin_two (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecFieldDiv b x =
      fderiv ℝ b x (EuclideanSpace.single 0 1) 0 + fderiv ℝ b x (EuclideanSpace.single 1 1) 1 := by
  rw [vecFieldDiv_apply, Fin.sum_univ_two]

/-- The zero vector field is a gradient vector field. -/
theorem isGradientField_zero :
    IsGradientField (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  ⟨fun _ ↦ 0, differentiable_const 0, fun _ ↦ by simp [gradient]⟩

/-- Gradient vector fields are closed under pointwise addition. -/
theorem IsGradientField.add {b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsGradientField b₁) (h₂ : IsGradientField b₂) : IsGradientField (b₁ + b₂) := by
  obtain ⟨V₁, hV₁, hg₁⟩ := h₁
  obtain ⟨V₂, hV₂, hg₂⟩ := h₂
  refine ⟨V₁ + V₂, hV₁.add hV₂, fun x ↦ ?_⟩
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [toDual_gradient, fderiv_add (hV₁ x) (hV₂ x), ← toDual_gradient, ← toDual_gradient,
    hg₁ x, hg₂ x, Pi.add_apply, ← map_add, neg_add]

/-- **Asymmetric-Jacobian obstruction to gradient structure**: if `b` is `C¹` and `fderiv ℝ b x` is
not self-adjoint at some `x`, then `b` is not a gradient vector field. -/
theorem not_isGradientField_of_fderiv_asymm
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 1 b)
    {x u v : EuclideanSpace ℝ (Fin d)}
    (hasymm : ⟪fderiv ℝ b x u, v⟫_ℝ ≠ ⟪fderiv ℝ b x v, u⟫_ℝ) : ¬ IsGradientField b := by
  rintro ⟨V, hVdiff, hVgrad⟩
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    innerSL ℝ (E := EuclideanSpace ℝ (Fin d))
  have hfV : fderiv ℝ V = fun y ↦ -(D (b y)) := by
    funext y; ext w; rw [← inner_gradient_left, hVgrad y, inner_neg_left]; rfl
  have hV2 : ContDiff ℝ 2 V := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    exact ⟨hVdiff, by simp, hfV ▸ (D.contDiff.comp hb).neg⟩
  have hsymm := (hV2.contDiffAt (x := x)).isSymmSndFDerivAt (n := 2) (by simp) u v
  have hsnd (w₁ w₂ : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fderiv ℝ V) x w₁ w₂ = -⟪fderiv ℝ b x w₁, w₂⟫_ℝ := by
    have hd : HasFDerivAt (fderiv ℝ V) (-D.comp (fderiv ℝ b x)) x :=
      hfV ▸ (D.hasFDerivAt.comp x (hb.differentiable one_ne_zero x).hasFDerivAt).neg
    rw [hd.fderiv]; exact neg_inj.mpr rfl
  rw [hsnd u v, hsnd v u, neg_inj] at hsymm
  exact hasymm hsymm

/-- Planar curl obstruction: `∂_{x_2} b_1(x) ≠ ∂_{x_1} b_2(x)` prevents `IsGradientField b`. -/
theorem not_isGradientField_fin_two_of_ne
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hb : ContDiff ℝ 1 b)
    {x : EuclideanSpace ℝ (Fin 2)} (hne : jacobianMatrix b x 0 1 ≠ jacobianMatrix b x 1 0) :
    ¬ IsGradientField b :=
  not_isGradientField_of_fderiv_asymm hb (u := EuclideanSpace.single 1 1)
    (v := EuclideanSpace.single 0 1)
    (by simpa [jacobianMatrix_apply, EuclideanSpace.inner_single_right] using hne)

end DivergenceProps

/-! ### 3. Planar Hyperbolic Saddle Eigenvalues and Eigenvalue Ratio Trichotomy -/

section PlanarSaddle
/-- The characteristic discriminant `(tr A)² - 4 det A` of a `2 × 2` real matrix `A`. -/
def planarDiscriminant (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A.trace ^ 2 - 4 * A.det

/-- The negative (contracting) eigenvalue `(tr A - √Δ(A)) / 2` of a planar hyperbolic saddle. -/
noncomputable def saddleNegEig (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A.trace - Real.sqrt (planarDiscriminant A)) / 2

/-- The positive (expanding) eigenvalue `(tr A + √Δ(A)) / 2` of a planar hyperbolic saddle. -/
noncomputable def saddlePosEig (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (A.trace + Real.sqrt (planarDiscriminant A)) / 2

/-- The saddle eigenvalue ratio `μ(A) = |λ_-(A)| / λ_+(A)` of a planar `2 × 2` matrix. -/
noncomputable def saddleEigRatio (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  |saddleNegEig A| / saddlePosEig A

theorem planarDiscriminant_def :
    planarDiscriminant = fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.trace ^ 2 - 4 * A.det := by rfl

@[grind =] theorem planarDiscriminant_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    planarDiscriminant A = A.trace ^ 2 - 4 * A.det := by rfl

theorem saddleNegEig_def : saddleNegEig = fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
    (A.trace - Real.sqrt (planarDiscriminant A)) / 2 := by rfl

@[grind =] theorem saddleNegEig_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    saddleNegEig A = (A.trace - Real.sqrt (planarDiscriminant A)) / 2 := by rfl

theorem saddlePosEig_def : saddlePosEig = fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
    (A.trace + Real.sqrt (planarDiscriminant A)) / 2 := by rfl

@[grind =] theorem saddlePosEig_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    saddlePosEig A = (A.trace + Real.sqrt (planarDiscriminant A)) / 2 := by rfl

theorem saddleEigRatio_def :
    saddleEigRatio = fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ |saddleNegEig A| / saddlePosEig A := by rfl

@[grind =] theorem saddleEigRatio_apply (A : Matrix (Fin 2) (Fin 2) ℝ) :
    saddleEigRatio A = |saddleNegEig A| / saddlePosEig A := by rfl

@[simp, grind =] theorem saddlePosEig_add_saddleNegEig (A : Matrix (Fin 2) (Fin 2) ℝ) :
    saddlePosEig A + saddleNegEig A = A.trace := by
  rw [saddlePosEig_apply, saddleNegEig_apply]; ring

variable {A : Matrix (Fin 2) (Fin 2) ℝ}
/-- If `A.det < 0`, then `planarDiscriminant A > 0`. -/
theorem planarDiscriminant_pos_of_det_neg (hdet : A.det < 0) : 0 < planarDiscriminant A := by
  rw [planarDiscriminant_apply]; nlinarith [sq_nonneg A.trace]

private lemma abs_trace_lt_sqrt_planarDiscriminant (hdet : A.det < 0) :
    |A.trace| < Real.sqrt (planarDiscriminant A) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg A.trace) (by rw [planarDiscriminant_apply]; linarith)

/-- If `A.det < 0`, then `saddleNegEig A < 0`. -/
theorem saddleNegEig_lt_zero (hdet : A.det < 0) : saddleNegEig A < 0 := by
  have h := (abs_lt.mp (abs_trace_lt_sqrt_planarDiscriminant hdet)).2
  rw [saddleNegEig_apply]; linarith

/-- If `A.det < 0`, then `0 < saddlePosEig A`. -/
theorem saddlePosEig_pos (hdet : A.det < 0) : 0 < saddlePosEig A := by
  have h := (abs_lt.mp (abs_trace_lt_sqrt_planarDiscriminant hdet)).1
  rw [saddlePosEig_apply]; linarith

/-- If `A.det < 0`, then `0 < saddleEigRatio A`. -/
theorem saddleEigRatio_pos (hdet : A.det < 0) : 0 < saddleEigRatio A :=
  div_pos (abs_pos.mpr (saddleNegEig_lt_zero hdet).ne) (saddlePosEig_pos hdet)

/-- Vieta product identity `λ_+(A) * λ_-(A) = det A` when `A.det < 0`. -/
theorem saddlePosEig_mul_saddleNegEig (hdet : A.det < 0) :
    saddlePosEig A * saddleNegEig A = A.det := by
  have hsq := Real.sq_sqrt (planarDiscriminant_pos_of_det_neg hdet).le
  rw [saddlePosEig_apply, saddleNegEig_apply]
  calc (A.trace + Real.sqrt (planarDiscriminant A)) / 2 *
        ((A.trace - Real.sqrt (planarDiscriminant A)) / 2)
      = (A.trace ^ 2 - Real.sqrt (planarDiscriminant A) ^ 2) / 4 := by ring
    _ = A.det := by rw [hsq, planarDiscriminant_apply]; ring

private lemma charpoly_eval_of_vieta {r s : ℝ} (hsum : r + s = A.trace) (hmul : r * s = A.det) :
    Polynomial.eval r A.charpoly = 0 := by
  rw [Matrix.charpoly_fin_two, ← hsum, ← hmul]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]; ring

/-- `saddleNegEig A` is a root of `A.charpoly` when `A.det < 0`. -/
theorem charpoly_eval_saddleNegEig (hdet : A.det < 0) :
    Polynomial.eval (saddleNegEig A) A.charpoly = 0 :=
  charpoly_eval_of_vieta (by rw [add_comm, saddlePosEig_add_saddleNegEig])
    (by rw [mul_comm, saddlePosEig_mul_saddleNegEig hdet])

/-- `saddlePosEig A` is a root of `A.charpoly` when `A.det < 0`. -/
theorem charpoly_eval_saddlePosEig (hdet : A.det < 0) :
    Polynomial.eval (saddlePosEig A) A.charpoly = 0 :=
  charpoly_eval_of_vieta (saddlePosEig_add_saddleNegEig A) (saddlePosEig_mul_saddleNegEig hdet)

/-- For a planar hyperbolic saddle (`A.det < 0`), `saddleEigRatio A < 1 ↔ 0 < A.trace`. -/
theorem saddleEigRatio_lt_one_iff_trace_pos (hdet : A.det < 0) :
    saddleEigRatio A < 1 ↔ 0 < A.trace := by
  rw [saddleEigRatio_apply, div_lt_one (saddlePosEig_pos hdet),
    abs_of_neg (saddleNegEig_lt_zero hdet), ← saddlePosEig_add_saddleNegEig A]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For a planar hyperbolic saddle (`A.det < 0`), `saddleEigRatio A = 1 ↔ A.trace = 0`. -/
theorem saddleEigRatio_eq_one_iff_trace_eq_zero (hdet : A.det < 0) :
    saddleEigRatio A = 1 ↔ A.trace = 0 := by
  rw [saddleEigRatio_apply, div_eq_one_iff_eq (saddlePosEig_pos hdet).ne',
    abs_of_neg (saddleNegEig_lt_zero hdet), ← saddlePosEig_add_saddleNegEig A]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For a planar hyperbolic saddle (`A.det < 0`), `1 < saddleEigRatio A ↔ A.trace < 0`. -/
theorem one_lt_saddleEigRatio_iff_trace_neg (hdet : A.det < 0) :
    1 < saddleEigRatio A ↔ A.trace < 0 := by
  rw [saddleEigRatio_apply, one_lt_div (saddlePosEig_pos hdet),
    abs_of_neg (saddleNegEig_lt_zero hdet), ← saddlePosEig_add_saddleNegEig A]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
end PlanarSaddle

/-! ### 4. Forward ODE Trajectories and Basins of Attraction -/

section ForwardOrbitDefs
variable {d : ℕ} (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- `IsForwardOrbit b x₀ γ` means `γ(0) = x₀`, `γ` is continuous on `[0, ∞)`, and `γ' = b ∘ γ`. -/
def IsForwardOrbit (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  γ 0 = x₀ ∧ ContinuousOn γ (Set.Ici 0) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (b (γ t)) (Set.Ici 0) t

theorem isForwardOrbit_def (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsForwardOrbit b x₀ γ = (γ 0 = x₀ ∧ ContinuousOn γ (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (b (γ t)) (Set.Ici 0) t) := by rfl

@[grind =] theorem isForwardOrbit_iff (x₀ : EuclideanSpace ℝ (Fin d))
    (γ : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsForwardOrbit b x₀ γ ↔ γ 0 = x₀ ∧ ContinuousOn γ (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (b (γ t)) (Set.Ici 0) t := by rfl

/-- The basin of attraction `{x₀ | ∃ γ, IsForwardOrbit b x₀ γ ∧ Tendsto γ atTop (nhds xStar)}`. -/
def basinOfAttraction (xStar : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x₀ | ∃ γ, IsForwardOrbit b x₀ γ ∧ Filter.Tendsto γ Filter.atTop (nhds xStar)}

theorem basinOfAttraction_def (xStar : EuclideanSpace ℝ (Fin d)) :
    basinOfAttraction b xStar =
      {x₀ | ∃ γ, IsForwardOrbit b x₀ γ ∧ Filter.Tendsto γ Filter.atTop (nhds xStar)} := by rfl

@[grind =] theorem mem_basinOfAttraction_iff (xStar x₀ : EuclideanSpace ℝ (Fin d)) :
    x₀ ∈ basinOfAttraction b xStar ↔
      ∃ γ, IsForwardOrbit b x₀ γ ∧ Filter.Tendsto γ Filter.atTop (nhds xStar) := by rfl
end ForwardOrbitDefs

section ForwardOrbitProps

variable {d : ℕ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **Forward uniqueness of trajectories** on `[0, ∞)` for locally Lipschitz `b`. -/
theorem eqOn_Ici_of_isForwardOrbit (hb : LocallyLipschitz b) {x₀ : EuclideanSpace ℝ (Fin d)}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ₁ : IsForwardOrbit b x₀ γ₁)
    (hγ₂ : IsForwardOrbit b x₀ γ₂) : Set.EqOn γ₁ γ₂ (Set.Ici 0) := fun T hT ↦ by
  let K : Set (EuclideanSpace ℝ (Fin d)) := γ₁ '' Set.Icc 0 T ∪ γ₂ '' Set.Icc 0 T
  have hK : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (hγ₁.2.1.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn (hγ₂.2.1.mono Icc_subset_Ici_self))
  obtain ⟨L, hL⟩ := hb.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y ↦ b y) (s := fun _ ↦ K)
    (fun _ _ ↦ hL) (hγ₁.2.1.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hγ₁.2.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) (hγ₂.2.1.mono Icc_subset_Ici_self)
    (fun t ht ↦ (hγ₂.2.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩) (hγ₁.1.trans hγ₂.1.symm) ⟨hT, le_rfl⟩

/-- If `b xStar = 0`, the constant trajectory `fun _ ↦ xStar` is a forward orbit from `xStar`. -/
theorem isForwardOrbit_const_of_eq_zero {xStar : EuclideanSpace ℝ (Fin d)} (hb : b xStar = 0) :
    IsForwardOrbit b xStar (fun _ ↦ xStar) :=
  ⟨rfl, continuousOn_const, fun t _ ↦ by
    simpa [hb] using (hasDerivAt_const t xStar).hasDerivWithinAt⟩

/-- Every equilibrium `xStar` (`b xStar = 0`) belongs to its own basin of attraction. -/
theorem self_mem_basinOfAttraction_of_eq_zero {xStar : EuclideanSpace ℝ (Fin d)}
    (hb : b xStar = 0) : xStar ∈ basinOfAttraction b xStar :=
  ⟨fun _ ↦ xStar, isForwardOrbit_const_of_eq_zero hb, tendsto_const_nhds⟩

/-- Forward time-shift invariance of `IsForwardOrbit`. -/
theorem isForwardOrbit_shift {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsForwardOrbit b x₀ γ) {s : ℝ} (hs : 0 ≤ s) :
    IsForwardOrbit b (γ s) (fun t ↦ γ (t + s)) := by
  have hm : Set.MapsTo (fun t : ℝ ↦ t + s) (Set.Ici 0) (Set.Ici 0) := fun _ ht ↦ add_nonneg ht hs
  refine ⟨by simp, hγ.2.1.comp (continuous_id.add continuous_const).continuousOn hm, fun t ht ↦ ?_⟩
  have h1 : HasDerivWithinAt (fun r : ℝ ↦ r + s) 1 (Set.Ici 0) t := by
    simpa using ((hasDerivAt_id t).add_const s).hasDerivWithinAt
  have h2 := (hγ.2.2 (t + s) (hm ht)).scomp t h1 hm
  simp only [one_smul] at h2
  exact h2.congr (fun _ _ ↦ rfl) rfl

private theorem isForwardOrbit_splice {x₀ : EuclideanSpace ℝ (Fin d)}
    {γ η : ℝ → EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : 0 ≤ s) (hγ0 : γ 0 = x₀)
    (hγc : ContinuousOn γ (Set.Icc 0 s))
    (hγd : ∀ t ∈ Set.Icc 0 s, HasDerivWithinAt γ (b (γ t)) (Set.Icc 0 s) t)
    (hη : IsForwardOrbit b (γ s) η) :
    IsForwardOrbit b x₀ (fun t ↦ if t ≤ s then γ t else η (t - s)) := by
  let ζ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ if t ≤ s then γ t else η (t - s)
  have hζ_le (t : ℝ) (ht : t ≤ s) : ζ t = γ t := by simp [ζ, ht]
  have hζ_ge (t : ℝ) (ht : s ≤ t) : ζ t = η (t - s) :=
    ht.eq_or_lt.elim (fun h ↦ by simp [ζ, ← h, hη.1]) fun h ↦ by simp [ζ, h.not_ge]
  have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 s ∪ Set.Ici s := by
    ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    exact ⟨fun ht ↦ (le_total t s).imp (⟨ht, ·⟩) id, fun h ↦ h.elim And.left (hs.trans ·)⟩
  have hm : Set.MapsTo (fun t : ℝ ↦ t - s) (Set.Ici s) (Set.Ici 0) := fun _ ht ↦ sub_nonneg.mpr ht
  have hc_l : ContinuousOn ζ (Set.Icc 0 s) := hγc.congr fun t ht ↦ hζ_le t ht.2
  have hc_r : ContinuousOn ζ (Set.Ici s) :=
    (hη.2.1.comp (continuous_id.sub continuous_const).continuousOn hm).congr hζ_ge
  have hd_r (t : ℝ) (ht : s ≤ t) : HasDerivWithinAt ζ (b (ζ t)) (Set.Ici s) t := by
    have h1 : HasDerivWithinAt (fun r : ℝ ↦ r - s) 1 (Set.Ici s) t := by
      simpa using ((hasDerivAt_id t).sub_const s).hasDerivWithinAt
    have hsub := (hη.2.2 (t - s) (sub_nonneg.mpr ht)).scomp t h1 hm
    simp only [one_smul] at hsub
    rw [← hζ_ge t ht] at hsub; exact hsub.congr hζ_ge (hζ_ge t ht)
  have hd_l (t : ℝ) (ht : t ∈ Set.Icc 0 s) : HasDerivWithinAt ζ (b (ζ t)) (Set.Icc 0 s) t := by
    rw [hζ_le t ht.2]; exact (hγd t ht).congr (fun r hr ↦ hζ_le r hr.2) (hζ_le t ht.2)
  refine ⟨by simp [hs, hγ0], hunion ▸ hc_l.union_of_isClosed hc_r isClosed_Icc isClosed_Ici,
    fun t ht ↦ ?_⟩
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · exact (hd_l t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio s, isOpen_Iio, hlt, fun _ hr ↦ ⟨hr.2, hr.1.le⟩⟩)
  · exact hunion ▸ (hd_l t ⟨ht, le_rfl⟩).union (hd_r t le_rfl)
  · exact (hd_r t hgt.le).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Ioi s, isOpen_Ioi, hgt, fun _ hr ↦ hr.1.le⟩)

/-- Shift invariance of `basinOfAttraction` along any forward orbit of locally Lipschitz `b`. -/
theorem mem_basinOfAttraction_iff_of_isForwardOrbit (hb : LocallyLipschitz b)
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : IsForwardOrbit b x₀ γ) {s : ℝ} (hs : 0 ≤ s) :
    x₀ ∈ basinOfAttraction b xStar ↔ γ s ∈ basinOfAttraction b xStar := by
  refine ⟨fun ⟨γ', hγ', htend⟩ ↦ ?_, fun ⟨η, hη, htend⟩ ↦ ?_⟩
  · have heq : γ =ᶠ[Filter.atTop] γ' := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact eqOn_Ici_of_isForwardOrbit hb hγ hγ' ht
    exact ⟨fun t ↦ γ (t + s), isForwardOrbit_shift hγ hs,
      (htend.congr' heq.symm).comp (Filter.tendsto_atTop_add_const_right _ s Filter.tendsto_id)⟩
  · refine ⟨fun t ↦ if t ≤ s then γ t else η (t - s),
      isForwardOrbit_splice hs hγ.1 (hγ.2.1.mono Icc_subset_Ici_self)
        (fun t ht ↦ (hγ.2.2 t ht.1).mono Icc_subset_Ici_self) hη, ?_⟩
    refine (htend.comp (Filter.tendsto_atTop_add_const_right _ (-s) Filter.tendsto_id)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop s] with t ht using by
      simp [ht.not_ge, sub_eq_add_neg]

/-- Basins of attraction of distinct points are disjoint when `b` is locally Lipschitz. -/
theorem disjoint_basinOfAttraction_of_ne (hb : LocallyLipschitz b)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hne : x₁ ≠ x₂) :
    Disjoint (basinOfAttraction b x₁) (basinOfAttraction b x₂) := by
  rw [Set.disjoint_left]; rintro x₀ ⟨γ₁, hγ₁, ht₁⟩ ⟨γ₂, hγ₂, ht₂⟩
  have heq : γ₁ =ᶠ[Filter.atTop] γ₂ := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact eqOn_Ici_of_isForwardOrbit hb hγ₁ hγ₂ ht
  exact hne (tendsto_nhds_unique ht₁ (ht₂.congr' heq.symm))

private lemma hasDerivAt_comp_gradient {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW : ContDiff ℝ 1 W)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hγ : HasDerivAt γ v t) : HasDerivAt (fun s ↦ W (γ s)) ⟪gradient W (γ t), v⟫_ℝ t := by
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  exact (((hW.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t
    hγ).congr_of_eventuallyEq Filter.EventuallyEq.rfl

private theorem exists_global_sublevel_trap {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hb : ContDiff ℝ 1 b) (hW : ContDiff ℝ 1 W)
    (hRM : R < M) (hKM : IsCompact {x | W x ≤ M}) (hx₀ : W x₀ ≤ R)
    (htrap : ∀ x, R ≤ W x → W x ≤ M → ⟪gradient W x, b x⟫_ℝ ≤ 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d), γ 0 = x₀ ∧ Continuous γ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt γ (b (γ t)) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), W (γ t) ≤ R) := by
  obtain ⟨g, hg, hgc, -, -, hgeq⟩ :=
    hb.contDiffOn.exists_contDiff_eventuallyEq_on_isCompact hKM isOpen_univ (subset_univ _)
  obtain ⟨L, hL⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      γ 0 = x₀ ∧ Continuous γ ∧ ∀ t, HasDerivAt γ (g (γ t)) t :=
    ⟨fun t ↦ TauCeti.flowOfLipschitz g hL t x₀, Flow.map_zero_apply _ x₀,
      (TauCeti.flowOfLipschitz g hL).continuous continuous_id continuous_const,
      TauCeti.hasDerivAt_flowOfLipschitz hL x₀⟩
  let w : ℝ → ℝ := fun t ↦ W (γ t)
  have hwderiv (t : ℝ) : HasDerivAt w ⟪gradient W (γ t), g (γ t)⟫_ℝ t :=
    hasDerivAt_comp_gradient hW (hγderiv t)
  have hwcont : Continuous w := hW.continuous.comp hγcont
  have hw_le (T : ℝ) (hT : 0 ≤ T) : w T ≤ R := by
    rcases hT.eq_or_lt with rfl | hTpos
    · simpa [w, hγ0] using hx₀
    · by_contra hgt; push Not at hgt
      let η : ℝ := min (w T - R) (M - R)
      have hη_pos : 0 < η := lt_min (sub_pos.mpr hgt) (sub_pos.mpr hRM)
      let δ : ℝ := η / (4 * T)
      have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
      have hδT : δ * T = η / 4 := by dsimp [δ]; field_simp [hTpos.ne']
      let u : ℝ → ℝ := fun t ↦ w t - δ * t
      have hucont : Continuous u := hwcont.sub (continuous_const.mul continuous_id)
      have huderiv (t : ℝ) : HasDerivAt u (⟪gradient W (γ t), g (γ t)⟫_ℝ - δ) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ δ * s) δ t := by
          simpa using (hasDerivAt_id t).const_mul δ
        exact ((hwderiv t).sub hlin).congr_of_eventuallyEq Filter.EventuallyEq.rfl
      let S : Set ℝ := Set.Icc 0 T ∩ {t | R + η / 2 ≤ u t}
      have hTS : T ∈ S := ⟨⟨hTpos.le, le_rfl⟩,
        by change R + η / 2 ≤ w T - δ * T; linarith [min_le_left (w T - R) (M - R)]⟩
      have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
      let tStar : ℝ := sInf S
      have htStar_mem : tStar ∈ S :=
        (isClosed_Icc.inter (isClosed_le continuous_const hucont)).csInf_mem ⟨T, hTS⟩ hSbdd
      have htStar_ge : R + η / 2 ≤ u tStar := htStar_mem.2
      have htStar_pos : 0 < tStar := htStar_mem.1.1.lt_of_ne' fun h0 ↦ by
        have hu0 : u 0 ≤ R := by simpa [u, w, hγ0] using hx₀
        have hge0 : R + η / 2 ≤ u 0 := h0 ▸ htStar_ge; linarith
      have hu_lt (s : ℝ) (hs : s ∈ Set.Ico 0 tStar) : u s < R + η / 2 := by
        by_contra hsge; push Not at hsge
        exact hs.2.not_ge (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hsge⟩)
      have hwtStar_gt : R < w tStar := by
        change R + η / 2 ≤ w tStar - δ * tStar at htStar_ge
        linarith [mul_nonneg hδ_pos.le htStar_pos.le]
      have hu_tStar_le : u tStar ≤ R + η / 2 := by
        refine le_of_tendsto
          (hucont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio tStar))) ?_
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with s hs using (hu_lt s ⟨hs.1.le, hs.2⟩).le
      have hwtStar_le : w tStar ≤ M := by
        have hδt : δ * tStar ≤ η / 4 := by nlinarith [htStar_mem.1.2, hδ_pos, hδT]
        have hRη : R + η ≤ M := by linarith [min_le_right (w T - R) (M - R)]
        change w tStar - δ * tStar ≤ R + η / 2 at hu_tStar_le; linarith
      have hgrad_nonpos : ⟪gradient W (γ tStar), g (γ tStar)⟫_ℝ ≤ 0 := by
        rw [(hgeq (γ tStar) hwtStar_le).eq_of_nhds]
        exact htrap (γ tStar) hwtStar_gt.le hwtStar_le
      have hud_left : HasDerivWithinAt u (⟪gradient W (γ tStar), g (γ tStar)⟫_ℝ - δ)
          (Set.Iio tStar) tStar := (huderiv tStar).hasDerivWithinAt
      have hslope_tendsto := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl tStar)).mp hud_left
      have hslope_nonneg : 0 ≤ ⟪gradient W (γ tStar), g (γ tStar)⟫_ℝ - δ := by
        refine ge_of_tendsto hslope_tendsto ?_
        filter_upwards [Ioo_mem_nhdsLT htStar_pos] with s hs
        rw [slope_def_field]
        exact (div_pos_of_neg_of_neg (by linarith [hu_lt s ⟨hs.1.le, hs.2⟩])
          (sub_neg.mpr hs.2)).le
      linarith
  refine ⟨γ, hγ0, hγcont, fun t ht ↦ ?_, hw_le⟩
  rw [← (hgeq (γ t) ((hw_le t ht).trans hRM.le)).eq_of_nhds]; exact hγderiv t

/-- **Global forward existence via a compact positively invariant sublevel trap**. -/
theorem exists_isForwardOrbit_sublevel_le {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hb : ContDiff ℝ 1 b) (hW : ContDiff ℝ 1 W)
    (hK : IsCompact {x | W x ≤ R + 1}) (hx₀ : W x₀ ≤ R)
    (htrap : ∀ x, R ≤ W x → ⟪gradient W x, b x⟫_ℝ ≤ 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      IsForwardOrbit b x₀ γ ∧ ∀ t ∈ Set.Ici (0 : ℝ), W (γ t) ≤ R := by
  obtain ⟨γ, hγ0, hγcont, hγderiv, hw⟩ :=
    exists_global_sublevel_trap hb hW (lt_add_one R) hK hx₀ (fun x hx _ ↦ htrap x hx)
  exact ⟨γ, ⟨hγ0, hγcont.continuousOn, fun t ht ↦ (hγderiv t ht).hasDerivWithinAt⟩, hw⟩

/-- **Exponential Lyapunov local attraction** with `W (γ t) ≤ W x₀ * exp (-c * t)`. -/
theorem exists_isForwardOrbit_exp_decay_of_lyapunov {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {r₀ c : ℝ} (hb0 : b xStar = 0) (hb : ContDiff ℝ 1 b)
    (hW : ContDiff ℝ 1 W) (hW0 : W xStar = 0) (hWpos : ∀ x ≠ xStar, 0 < W x)
    (hKr₀ : IsCompact {x | W x ≤ r₀}) (hc : 0 < c)
    (hdecay : ∀ x, W x ≤ r₀ → ⟪gradient W x, b x⟫_ℝ ≤ -c * W x)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : W x₀ < r₀) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      IsForwardOrbit b x₀ γ ∧ Filter.Tendsto γ Filter.atTop (nhds xStar) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), W (γ t) ≤ W x₀ * Real.exp (-c * t) := by
  have hW_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ W x :=
    (eq_or_ne x xStar).elim (fun h ↦ h ▸ hW0.ge) fun h ↦ (hWpos x h).le
  rcases eq_or_ne x₀ xStar with rfl | _
  · exact ⟨fun _ ↦ x₀, isForwardOrbit_const_of_eq_zero hb0, tendsto_const_nhds,
      fun t _ ↦ by simp [hW0]⟩
  obtain ⟨γ, hγ0, hγcont, hγderiv, hw_le⟩ := exists_global_sublevel_trap hb hW hx₀ hKr₀ le_rfl
    fun x _ hxM ↦ by nlinarith [hdecay x hxM, hW_nn x, hc]
  have hwderiv (s : ℝ) (hs : s ∈ Set.Ici (0 : ℝ)) :
      HasDerivAt (fun t ↦ W (γ t)) ⟪gradient W (γ s), b (γ s)⟫_ℝ s :=
    hasDerivAt_comp_gradient hW (hγderiv s hs)
  have hexp (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : W (γ t) ≤ W x₀ * Real.exp (-c * t) := by
    simpa [hγ0, neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (T := 0) (lam := c) (hW.continuous.comp hγcont).continuousOn
      (fun s hs ↦ (hwderiv s hs).hasDerivWithinAt)
      (fun s hs ↦ hdecay (γ s) ((hw_le s hs).trans hx₀.le)) ht
  have htendW : Filter.Tendsto (fun t ↦ W (γ t)) Filter.atTop (nhds 0) := by
    have hzero : Filter.Tendsto (fun t : ℝ ↦ W x₀ * Real.exp (-c * t)) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul (W x₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (.of_forall fun t ↦ hW_nn (γ t)) ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht using hexp t ht
  have htendγ : Filter.Tendsto γ Filter.atTop (nhds xStar) := by
    rw [tendsto_nhds]; intro U hU hxU
    let F : Set (EuclideanSpace ℝ (Fin d)) := {x | W x ≤ r₀} ∩ Uᶜ
    have hF : IsCompact F := hKr₀.inter_right hU.isClosed_compl
    rcases F.eq_empty_or_nonempty with hFemp | hFne
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      by_contra hnotU
      have hmem : γ t ∈ F := ⟨(hw_le t ht).trans hx₀.le, hnotU⟩; rwa [hFemp] at hmem
    · obtain ⟨z, hzF, hzmin⟩ := hF.exists_isMinOn hFne hW.continuous.continuousOn
      have hWz : 0 < W z := hWpos z fun h ↦ hzF.2 (h ▸ hxU)
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
        htendW.eventually (gt_mem_nhds hWz)] with t ht hWt
      by_contra hnotU; exact hWt.not_ge (hzmin ⟨(hw_le t ht).trans hx₀.le, hnotU⟩)
  exact ⟨γ, ⟨hγ0, hγcont.continuousOn, fun t ht ↦ (hγderiv t ht).hasDerivWithinAt⟩, htendγ, hexp⟩

/-- Strict Lyapunov sublevel inclusion `{x | W x < r₀} ⊆ basinOfAttraction b xStar`. -/
theorem lyapunov_sublevel_subset_basinOfAttraction {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {r₀ c : ℝ} (hb0 : b xStar = 0) (hb : ContDiff ℝ 1 b)
    (hW : ContDiff ℝ 1 W) (hW0 : W xStar = 0) (hWpos : ∀ x ≠ xStar, 0 < W x)
    (hKr₀ : IsCompact {x | W x ≤ r₀}) (hc : 0 < c)
    (hdecay : ∀ x, W x ≤ r₀ → ⟪gradient W x, b x⟫_ℝ ≤ -c * W x) :
    {x | W x < r₀} ⊆ basinOfAttraction b xStar := fun _ hx₀ ↦
  let ⟨γ, hγ, htend, _⟩ := exists_isForwardOrbit_exp_decay_of_lyapunov hb0 hb hW hW0 hWpos
    hKr₀ hc hdecay hx₀
  ⟨γ, hγ, htend⟩

/-- **Openness of the basin of attraction**: if `b` is `C¹` and `basinOfAttraction b xStar` is a
neighborhood of `xStar`, then `basinOfAttraction b xStar` is open. -/
theorem isOpen_basinOfAttraction_of_nhds {xStar : EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 1 b)
    (hnhds : basinOfAttraction b xStar ∈ nhds xStar) :
    IsOpen (basinOfAttraction b xStar) := by
  obtain ⟨V, hVB, hVopen, hxV⟩ := mem_nhds_iff.mp hnhds
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  obtain ⟨γ, hγ, htend⟩ := (mem_basinOfAttraction_iff b xStar x₀).mp hx₀
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (htend.eventually (hVopen.mem_nhds hxV))
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right T₀ 0
  have hK : IsCompact (γ '' Set.Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hγ.2.1.mono Icc_subset_Ici_self)
  obtain ⟨K₀, B, hK₀, hBopen, hKB, hBK₀⟩ :
      ∃ K₀ B : Set (EuclideanSpace ℝ (Fin d)),
        IsCompact K₀ ∧ IsOpen B ∧ γ '' Set.Icc 0 T ⊆ B ∧ B ⊆ K₀ := by
    obtain ⟨R, hRsub⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    exact ⟨Metric.closedBall 0 R, Metric.ball 0 R, isCompact_closedBall 0 R,
      Metric.isOpen_ball, hRsub, Metric.ball_subset_closedBall⟩
  obtain ⟨g, hg, hgc, -, -, hgeq⟩ :=
    hb.contDiffOn.exists_contDiff_eventuallyEq_on_isCompact hK₀ isOpen_univ (subset_univ _)
  obtain ⟨L, hL⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  have hγ_int : IsIntegralCurveOn γ (fun _ y ↦ g y) (Set.Icc 0 T) := fun t ht ↦ by
    dsimp only
    rw [(hgeq (γ t) (hBK₀ (hKB ⟨t, ht, rfl⟩))).eq_of_nhds]
    exact (hγ.2.2 t ht.1).mono Icc_subset_Ici_self
  obtain ⟨ψ, hψ0, hψ_joint, hψ_deriv, hψ_eq⟩ :
      ∃ ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        (∀ y, ψ 0 y = y) ∧
        Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ p.1 p.2) ∧
        (∀ y t, HasDerivAt (fun s ↦ ψ s y) (g (ψ t y)) t) ∧
        (∀ t ∈ Set.Icc 0 T, ψ t x₀ = γ t) :=
    ⟨fun t y ↦ TauCeti.flowOfLipschitz g hL t y, Flow.map_zero_apply _,
      (TauCeti.flowOfLipschitz g hL).continuous continuous_fst continuous_snd,
      fun y t ↦ TauCeti.hasDerivAt_flowOfLipschitz hL y t, fun t ht ↦ by
        have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hL hγ_int
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
        rwa [hγ.1, eq_comm] at heq⟩
  obtain ⟨_, U₁, -, hU₁open, hIcc_sub, hx₀U₁, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_singleton (x := x₀))
      (hBopen.preimage hψ_joint) fun p hp ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff.mp hp.2, hψ_eq p.1 hp.1]
        exact hKB ⟨p.1, hp.1, rfl⟩
  have hψT_cont : Continuous (ψ T) := hψ_joint.comp (continuous_const.prodMk continuous_id)
  have hN : U₁ ∩ (ψ T) ⁻¹' V ∈ nhds x₀ :=
    Filter.inter_mem (hU₁open.mem_nhds (hx₀U₁ rfl))
      ((hVopen.preimage hψT_cont).mem_nhds <| by
        rw [Set.mem_preimage, hψ_eq T ⟨hT_nn, le_rfl⟩]; exact hT₀ T (le_max_left T₀ 0))
  filter_upwards [hN] with y₀ hy₀
  obtain ⟨η, hη, htendη⟩ := (mem_basinOfAttraction_iff b xStar (ψ T y₀)).mp (hVB hy₀.2)
  have hy_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivWithinAt (fun s ↦ ψ s y₀) (b (ψ t y₀)) (Set.Icc 0 T) t := by
    have hmemB : ψ t y₀ ∈ B := Set.mem_preimage.mp (hprod_sub (Set.mk_mem_prod (hIcc_sub ht) hy₀.1))
    rw [← (hgeq (ψ t y₀) (hBK₀ hmemB)).eq_of_nhds]
    exact (hψ_deriv y₀ t).hasDerivWithinAt
  have hy_cont : ContinuousOn (fun s ↦ ψ s y₀) (Set.Icc 0 T) :=
    (hψ_joint.comp (continuous_id.prodMk continuous_const)).continuousOn
  rw [mem_basinOfAttraction_iff]
  refine ⟨fun t ↦ if t ≤ T then ψ t y₀ else η (t - T),
    isForwardOrbit_splice hT_nn (hψ0 y₀) hy_cont hy_deriv hη, ?_⟩
  refine (htendη.comp (Filter.tendsto_atTop_add_const_right _ (-T) Filter.tendsto_id)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop T] with t ht using by
    simp [ht.not_ge, sub_eq_add_neg]
end ForwardOrbitProps

/-! ### 5. Planar Non-Vacuity and Regime-Separation Benchmarks -/

section PlanarBenchmarks

/-- The planar rotation-perturbed linear contraction
`b_ω(x_0, x_1) = (-x_0 - ω x_1, ω x_0 - x_1)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarRotLinearDrift (ω : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin <| Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -1 else -ω) else (if j = 0 then ω else -1)

/-- `planarRotLinearDrift ω` is infinitely smooth (in particular `C¹`). -/
theorem contDiff_planarRotLinearDrift (ω : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planarRotLinearDrift ω) :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -1 else -ω) else (if j = 0 then ω else -1)
  (Matrix.toEuclideanLin A).toContinuousLinearMap.contDiff

private lemma gradient_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) x = x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  ext v
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) =
      (2 : ℝ)⁻¹ • fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 := by
    funext y; simp [div_eq_inv_mul]
  rw [toDual_gradient, heq, fderiv_const_smul_field]
  simp [fderiv_norm_sq_apply, innerSL_apply_apply]

/-- For `ω = 0`, `planarRotLinearDrift 0` is the gradient field of `V(x) = ‖x‖² / 2`. -/
theorem isGradientField_planarRotLinearDrift_zero :
    IsGradientField (planarRotLinearDrift 0) := by
  refine ⟨fun x ↦ ‖x‖ ^ 2 / 2, ((contDiff_norm_sq ℝ).div_const 2).differentiable one_ne_zero,
    fun x ↦ ?_⟩
  rw [gradient_half_norm_sq]; ext i; fin_cases i <;>
    simp [planarRotLinearDrift, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For every `ω ≠ 0`, `planarRotLinearDrift ω` is **not** a gradient vector field. -/
theorem not_isGradientField_planarRotLinearDrift_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) :
    ¬ IsGradientField (planarRotLinearDrift ω) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then -1 else -ω) else (if j = 0 then ω else -1)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  refine not_isGradientField_fin_two_of_ne (contDiff_planarRotLinearDrift ω (n := 1)) (x := 0) ?_
  have hfderiv : fderiv ℝ (planarRotLinearDrift ω) 0 = L := L.fderiv
  rw [jacobianMatrix_apply, jacobianMatrix_apply, hfderiv]
  have h01 : L (EuclideanSpace.single 1 1) 0 = -ω := by
    simp [L, A, Matrix.toLpLin_apply, Function.swap]
  have h10 : L (EuclideanSpace.single 0 1) 1 = ω := by
    simp [L, A, Matrix.toLpLin_apply, Function.swap]
  rw [h01, h10]; exact fun h ↦ hω (by linarith)

/-- Despite being non-gradient for `ω ≠ 0`, `planarRotLinearDrift ω` has global basin `Set.univ`. -/
theorem basinOfAttraction_planarRotLinearDrift_eq_univ (ω : ℝ) :
    basinOfAttraction (planarRotLinearDrift ω) 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun x₀ ↦ ?_
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let r₀ : ℝ := W x₀ + 1
  have hKr₀ : IsCompact {x : EuclideanSpace ℝ (Fin 2) | W x ≤ r₀} := by
    have hsub : {x : EuclideanSpace ℝ (Fin 2) | W x ≤ r₀} =
        Metric.closedBall 0 (Real.sqrt (2 * r₀)) := by
      ext x; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, W]
      rw [div_le_iff₀ two_pos, ← Real.sqrt_le_sqrt_iff (by positivity),
        Real.sqrt_sq (norm_nonneg x)]; ring_nf
    exact hsub ▸ isCompact_closedBall _ _
  have hdecay (x : EuclideanSpace ℝ (Fin 2)) (_ : W x ≤ r₀) :
      ⟪gradient W x, planarRotLinearDrift ω x⟫_ℝ ≤ -2 * W x := by
    rw [gradient_half_norm_sq x, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [W, planarRotLinearDrift, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      one_ne_zero, ↓reduceIte]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; linarith
  exact lyapunov_sublevel_subset_basinOfAttraction (by simp [planarRotLinearDrift])
    (contDiff_planarRotLinearDrift ω (n := 1)) ((contDiff_norm_sq ℝ).div_const 2) (by simp)
    (fun x hx ↦ div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) two_pos)
    hKr₀ two_pos hdecay (lt_add_one (W x₀))

/-- Concrete planar hyperbolic saddle `diag(2, -1)` with positive trace (`μ < 1`). -/
@[expose] def planarSaddlePosTrace : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]

/-- Concrete non-diagonal planar hyperbolic saddle `[[1, 2], [2, -1]]` with zero trace (`μ = 1`). -/
@[expose] def planarSaddleZeroTrace : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 2 else -1)

/-- Concrete planar hyperbolic saddle `diag(1, -2)` with negative trace (`μ > 1`). -/
@[expose] def planarSaddleNegTrace : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]

/-- Benchmark check: `planarSaddlePosTrace` is a hyperbolic saddle with `saddleEigRatio < 1`. -/
theorem saddleEigRatio_planarSaddlePosTrace_lt_one :
    planarSaddlePosTrace.det < 0 ∧ saddleEigRatio planarSaddlePosTrace < 1 := by
  have hdet : planarSaddlePosTrace.det < 0 := by simp [planarSaddlePosTrace]
  exact ⟨hdet, (saddleEigRatio_lt_one_iff_trace_pos hdet).mpr (by simp [planarSaddlePosTrace])⟩

/-- Benchmark check: `planarSaddleZeroTrace` is a non-diagonal saddle with `saddleEigRatio = 1`. -/
theorem saddleEigRatio_planarSaddleZeroTrace_eq_one :
    planarSaddleZeroTrace.det < 0 ∧ saddleEigRatio planarSaddleZeroTrace = 1 := by
  have hdet : planarSaddleZeroTrace.det < 0 := by
    norm_num [planarSaddleZeroTrace, Matrix.det_fin_two]
  exact ⟨hdet, (saddleEigRatio_eq_one_iff_trace_eq_zero hdet).mpr
    (by norm_num [planarSaddleZeroTrace, Matrix.trace_fin_two])⟩

/-- Benchmark check: `planarSaddleNegTrace` is a hyperbolic saddle with `1 < saddleEigRatio`. -/
theorem one_lt_saddleEigRatio_planarSaddleNegTrace :
    planarSaddleNegTrace.det < 0 ∧ 1 < saddleEigRatio planarSaddleNegTrace := by
  have hdet : planarSaddleNegTrace.det < 0 := by simp [planarSaddleNegTrace]
  exact ⟨hdet, (one_lt_saddleEigRatio_iff_trace_neg hdet).mpr (by simp [planarSaddleNegTrace])⟩
end PlanarBenchmarks

end PaperLib.ProbabilityTheory
