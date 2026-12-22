module

public import PaperLib.Analysis.OperatorIdeal.SchattenHolder
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Yue's Multiplicative Singular-Value Rearrangement Inequality and Log-Det Bounds

This module formalizes Yue's differential criterion for Weyl's multiplicative-to-additive
majorization (`Real.monotoneOn_of_monotoneOn_mul_deriv`,
`Real.convexOn_comp_exp_of_monotoneOn_mul_deriv`), derives Yue's multiplicative singular-value
rearrangement inequality for products of rectangular matrices over any `[RCLike 𝕜]`
(`Matrix.sum_map_singularValues_mul_le`) and its conjugate-transpose and real transpose
specializations, bridges `LinearMap.singularValues` with `Matrix.IsHermitian.eigenvalues₀` and
`CFC.sqrt`, establishes the singular-value log-determinant formula
`Matrix.log_det_one_add_mul_transpose_eq_sum_singularValues`, and proves the sharp log-det
rearrangement bounds `Matrix.log_det_one_add_mul_transpose_le`,
`Matrix.log_det_one_add_mul_transpose_le_min`, and
`Matrix.log_det_one_add_mul_transpose_le_singularValues`, together with `Fin 2` attainment, strict
separation, and sharpness witnesses.

## Main declarations

- `Real.monotoneOn_of_monotoneOn_mul_deriv`, `Real.convexOn_comp_exp_of_monotoneOn_mul_deriv`,
  `Real.monotoneOn_of_differentiableOn_Ici_mul_deriv`,
  `Real.convexOn_comp_exp_of_differentiableOn_Ici_mul_deriv`: Yue's monotonicity and exponential
  convexity criteria from monotonicity of `x ↦ x * deriv f x`.
- `Matrix.isLogMajorizedBy_singularValues_mul`,
  `Matrix.sum_map_singularValues_mul_le`, `Matrix.sum_map_singularValues_mul_conjTranspose_le`,
  `Matrix.sum_map_singularValues_mul_transpose_le`,
  `Matrix.sum_card_singularValues_mul_conjTranspose_le`,
  `Matrix.sum_card_singularValues_mul_transpose_le`: rectangular singular-value log-majorization and
  Yue's singular-value rearrangement inequalities.
- `Matrix.PosSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀`,
  `Matrix.PosSemidef.singularValues_cfcSqrt_sq`, `Matrix.singularValues_conjTranspose_mul_self`,
  `Matrix.singularValues_toEuclideanLin_transpose_mul_self`: spectral bridges between singular
  values, sorted eigenvalues, square roots, and Gram matrices.
- `Matrix.det_one_add_mul_transpose_eq_prod_singularValues`,
  `Matrix.log_det_one_add_mul_transpose_eq_sum_singularValues`,
  `Matrix.log_det_one_add_mul_transpose_eq_sum_singularValues_right`,
  `Matrix.log_det_one_add_mul_transpose_eq_sum_singularValues_min`,
  `Matrix.log_det_one_add_mul_transpose_le`, `Matrix.log_det_one_add_mul_transpose_le_min`,
  `Matrix.log_det_one_add_mul_transpose_le_singularValues`: determinant identity and log-det
  rearrangement inequalities.
- `Matrix.exists_log_det_one_add_mul_transpose_eq_fin_two`,
  `Matrix.exists_log_det_one_add_mul_transpose_lt_fin_two`,
  `Matrix.exists_not_sum_map_singularValues_mul_le_fin_two`: concrete `Fin 2` attainment, strict
  separation, and hypothesis-sharpness witnesses.

## References

* Keyi Wu, Peng Chen, Omar Ghattas, *An efficient method for goal-oriented linear Bayesian
  optimal experimental design: Application to optimal sensor placement*, arXiv:2102.06627 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### 1. Calculus and Exponential-Convexity Criteria -/

namespace Real

/-- If `f : ℝ → ℝ` is continuous on `[0, ∞)`, differentiable on `(0, ∞)`, and `x ↦ x * deriv f x`
is monotone on `(0, ∞)`, then `f` is monotone on `[0, ∞)`. -/
theorem monotoneOn_of_monotoneOn_mul_deriv {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    MonotoneOn f (Set.Ici 0) := by
  have hderiv_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv f x := by
    intro x₀ hx₀
    by_contra! hx₀_neg
    set c : ℝ := -(x₀ * deriv f x₀)
    have hc_pos : 0 < c := neg_pos.mpr (mul_neg_of_pos_of_neg hx₀ hx₀_neg)
    set g : ℝ → ℝ := fun t ↦ f t + c * Real.log t
    have hg_cont : ContinuousOn g (Set.Ioc 0 x₀) :=
      (hf_cont.mono fun _ ht ↦ (Set.mem_Ioc.mp ht).1.le).add
        (continuousOn_const.mul (Real.continuousOn_log.mono fun _ ht ↦ (Set.mem_Ioc.mp ht).1.ne'))
    have hg_diff : DifferentiableOn ℝ g (interior (Set.Ioc 0 x₀)) := by
      rw [interior_Ioc]
      intro t ht
      have hft : DifferentiableAt ℝ f t :=
        (hf_diff t ht.1).differentiableAt (Ioi_mem_nhds ht.1)
      have hlog : DifferentiableAt ℝ (fun s ↦ c * Real.log s) t :=
        (Real.differentiableAt_log ht.1.ne').const_mul c
      exact (hft.add hlog).differentiableWithinAt
    have hg_nonpos : ∀ t ∈ interior (Set.Ioc 0 x₀), deriv g t ≤ 0 := by
      rw [interior_Ioc]
      intro t ht
      have hft : DifferentiableAt ℝ f t :=
        (hf_diff t ht.1).differentiableAt (Ioi_mem_nhds ht.1)
      have hlog : HasDerivAt (fun s ↦ c * Real.log s) (c * t⁻¹) t :=
        (Real.hasDerivAt_log ht.1.ne').const_mul c
      have hdg : deriv g t = deriv f t + c * t⁻¹ := (hft.hasDerivAt.add hlog).deriv
      have hmul_le : t * deriv f t ≤ x₀ * deriv f x₀ := hf_mono ht.1 hx₀ ht.2.le
      have hnum : t * deriv f t + c ≤ 0 := by dsimp [c]; linarith
      rw [hdg]
      have hrewrite : deriv f t + c * t⁻¹ = (t * deriv f t + c) / t := by
        field_simp [ht.1.ne']
      rw [hrewrite]
      exact div_nonpos_of_nonpos_of_nonneg hnum ht.1.le
    have hg_anti : AntitoneOn g (Set.Ioc 0 x₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 x₀) hg_cont hg_diff hg_nonpos
    have hlower : ∀ᶠ a in 𝓝[>] (0 : ℝ), f x₀ + c * Real.log x₀ - c * Real.log a ≤ f a := by
      filter_upwards [Ioo_mem_nhdsGT hx₀] with a ha
      have hga : g x₀ ≤ g a := hg_anti ⟨ha.1, ha.2.le⟩ ⟨hx₀, le_rfl⟩ ha.2.le
      dsimp [g] at hga
      linarith
    have hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf_cont 0 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)).mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hlog_lim :
        Tendsto (fun a : ℝ ↦ f x₀ + c * Real.log x₀ - c * Real.log a) (𝓝[>] (0 : ℝ)) atTop := by
      have hmul : Tendsto (fun a : ℝ ↦ c * Real.log a) (𝓝[>] (0 : ℝ)) atBot :=
        Tendsto.const_mul_atBot hc_pos Real.tendsto_log_nhdsGT_zero
      simpa [sub_eq_add_neg] using
        tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hmul)
    have hcontra :
        ∀ᶠ a in 𝓝[>] (0 : ℝ),
          f x₀ + c * Real.log x₀ - c * Real.log a ≤ f a ∧
            f 0 + 1 < f x₀ + c * Real.log x₀ - c * Real.log a ∧
            f a < f 0 + 1 :=
      hlower.and ((hlog_lim.eventually_gt_atTop (f 0 + 1)).and
        (hf_lim.eventually_lt_const (lt_add_one (f 0))))
    obtain ⟨a, ha₁, ha₂, ha₃⟩ := hcontra.exists
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont ?_ ?_
  · rwa [interior_Ici]
  · rwa [interior_Ici]

/-- If `f : ℝ → ℝ` is differentiable on `(0, ∞)` and `x ↦ x * deriv f x` is monotone on
`(0, ∞)`, then `t ↦ f (Real.exp t)` is convex on `ℝ`. -/
theorem convexOn_comp_exp_of_monotoneOn_mul_deriv {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ConvexOn ℝ Set.univ (fun t ↦ f (Real.exp t)) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ f (Real.exp s)) (Real.exp t * deriv f (Real.exp t)) t := by
    intro t
    have hft : DifferentiableAt ℝ f (Real.exp t) :=
      (hf_diff (Real.exp t) (Real.exp_pos t)).differentiableAt (Ioi_mem_nhds (Real.exp_pos t))
    exact (hft.hasDerivAt.comp t (Real.hasDerivAt_exp t)).congr_deriv (mul_comm _ _)
  have hdiff : Differentiable ℝ (fun s ↦ f (Real.exp s)) := fun t ↦ (hderiv t).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  intro s _ t _ hst
  rw [(hderiv s).deriv, (hderiv t).deriv]
  exact hf_mono (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.mpr hst)

/-- Convenience variant of `Real.monotoneOn_of_monotoneOn_mul_deriv` assuming differentiability
on `[0, ∞)`. -/
theorem monotoneOn_of_differentiableOn_Ici_mul_deriv {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_monotoneOn_mul_deriv hf_diff.continuousOn
    (hf_diff.mono Set.Ioi_subset_Ici_self) hf_mono

/-- Convenience variant of `Real.convexOn_comp_exp_of_monotoneOn_mul_deriv` assuming
differentiability on `[0, ∞)`. -/
theorem convexOn_comp_exp_of_differentiableOn_Ici_mul_deriv {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ConvexOn ℝ Set.univ (fun t ↦ f (Real.exp t)) :=
  convexOn_comp_exp_of_monotoneOn_mul_deriv (hf_diff.mono Set.Ioi_subset_Ici_self) hf_mono

end Real

/-! ### 2. Rectangular Matrix Singular-Value Rearrangement Inequalities -/

namespace Matrix

section SingularValueRearrangement

/-- The singular values of a matrix product `A * B` are log-majorized by the entrywise product of
the singular values of `A` and `B` up to any truncation length `N`. -/
theorem isLogMajorizedBy_singularValues_mul {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β 𝕜) (B : Matrix β γ 𝕜) (N : ℕ) :
    TauCeti.IsLogMajorizedBy
      (fun i : Fin N ↦ (toEuclideanLin (A * B)).singularValues i)
      (fun i : Fin N ↦ (toEuclideanLin A).singularValues i *
        (toEuclideanLin B).singularValues i) := by
  let S : EuclideanSpace 𝕜 β →L[𝕜] EuclideanSpace 𝕜 α :=
    LinearMap.toContinuousLinearMap (toEuclideanLin A)
  let T : EuclideanSpace 𝕜 γ →L[𝕜] EuclideanSpace 𝕜 β :=
    LinearMap.toContinuousLinearMap (toEuclideanLin B)
  have hcomp : ((S ∘L T : EuclideanSpace 𝕜 γ →L[𝕜] EuclideanSpace 𝕜 α) :
      EuclideanSpace 𝕜 γ →ₗ[𝕜] EuclideanSpace 𝕜 α) = toEuclideanLin (A * B) := by
    change toEuclideanLin A ∘ₗ toEuclideanLin B = toEuclideanLin (A * B)
    exact (toLpLin_mul_same 2 A B).symm
  have h := ContinuousLinearMap.isLogMajorizedBy_singularValue_comp S T N
  simpa only [ContinuousLinearMap.singularValue_eq_linearMap_singularValues, hcomp, S, T,
    LinearMap.coe_toContinuousLinearMap] using h

/-- **Yue's multiplicative singular-value rearrangement inequality** for rectangular matrix
products `A * B` over `[RCLike 𝕜]`, without requiring `f 0 = 0`. -/
theorem sum_map_singularValues_mul_le {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β 𝕜) (B : Matrix β γ 𝕜) (N : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ∑ i : Fin N, f ((toEuclideanLin (A * B)).singularValues i) ≤
      ∑ i : Fin N, f ((toEuclideanLin A).singularValues i *
        (toEuclideanLin B).singularValues i) :=
  (isLogMajorizedBy_singularValues_mul A B N).sum_map_le
    (Real.monotoneOn_of_monotoneOn_mul_deriv hf_cont hf_diff hf_mono)
    (Real.convexOn_comp_exp_of_monotoneOn_mul_deriv hf_diff hf_mono)

/-- **Yue's singular-value rearrangement inequality** for `A * Bᴴ` over `[RCLike 𝕜]`. -/
theorem sum_map_singularValues_mul_conjTranspose_le {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β 𝕜) (B : Matrix γ β 𝕜) (N : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ∑ i : Fin N, f ((toEuclideanLin (A * Bᴴ)).singularValues i) ≤
      ∑ i : Fin N, f ((toEuclideanLin A).singularValues i *
        (toEuclideanLin B).singularValues i) := by
  classical
  simpa only [singularValues_toEuclideanLin_conjTranspose] using
    sum_map_singularValues_mul_le A Bᴴ N hf_cont hf_diff hf_mono

/-- **Yue's singular-value rearrangement inequality** for `A * Bᵀ` over `ℝ`. -/
theorem sum_map_singularValues_mul_transpose_le {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix γ β ℝ) (N : ℕ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ∑ i : Fin N, f ((toEuclideanLin (A * Bᵀ)).singularValues i) ≤
      ∑ i : Fin N, f ((toEuclideanLin A).singularValues i *
        (toEuclideanLin B).singularValues i) := by
  simpa only [← conjTranspose_eq_transpose_of_trivial] using
    sum_map_singularValues_mul_conjTranspose_le A B N hf_cont hf_diff hf_mono

/-- Specialization of `Matrix.sum_map_singularValues_mul_conjTranspose_le` to
`N = Fintype.card α`. -/
theorem sum_card_singularValues_mul_conjTranspose_le {𝕜 α β γ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β 𝕜) (B : Matrix γ β 𝕜) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ∑ i : Fin (Fintype.card α), f ((toEuclideanLin (A * Bᴴ)).singularValues i) ≤
      ∑ i : Fin (Fintype.card α), f ((toEuclideanLin A).singularValues i *
        (toEuclideanLin B).singularValues i) :=
  sum_map_singularValues_mul_conjTranspose_le A B (Fintype.card α) hf_cont hf_diff hf_mono

/-- Specialization of `Matrix.sum_map_singularValues_mul_transpose_le` to
`N = Fintype.card α`. -/
theorem sum_card_singularValues_mul_transpose_le {α β γ : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix γ β ℝ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0))
    (hf_mono : MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0)) :
    ∑ i : Fin (Fintype.card α), f ((toEuclideanLin (A * Bᵀ)).singularValues i) ≤
      ∑ i : Fin (Fintype.card α), f ((toEuclideanLin A).singularValues i *
        (toEuclideanLin B).singularValues i) :=
  sum_map_singularValues_mul_transpose_le A B (Fintype.card α) hf_cont hf_diff hf_mono

end SingularValueRearrangement

/-! ### 3. Spectral Bridges and Log-Determinant Rearrangement -/

section SpectralBridges

/-- For a positive-semidefinite matrix `M`, the singular values of `M.toEuclideanLin` coincide
with the decreasing eigenvalue enumeration `hM.isHermitian.eigenvalues₀`. -/
theorem PosSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀ {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι 𝕜} (hM : M.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    (toEuclideanLin M).singularValues (i : ℕ) = hM.isHermitian.eigenvalues₀ i := by
  let T := toEuclideanLin M
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  let e : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι) :=
    hT.eigenvectorBasis finrank_euclideanSpace
  let μ : Fin (Fintype.card ι) → ℝ := fun k ↦ hM.isHermitian.eigenvalues₀ k ^ 2
  have hμ_anti : Antitone μ := fun _ _ hkl ↦
    pow_le_pow_left₀ (hM.eigenvalues₀_nonneg _) (hM.isHermitian.eigenvalues₀_antitone hkl) 2
  have hTadj : LinearMap.adjoint T = T := by
    change LinearMap.adjoint (toEuclideanLin M) = toEuclideanLin M
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hM.isHermitian.eq]
  have he : ∀ k, (LinearMap.adjoint T ∘ₗ T) (e k) = ((μ k : ℝ) : 𝕜) • e k := fun k ↦ by
    have hk : T (e k) = ((hM.isHermitian.eigenvalues₀ k : ℝ) : 𝕜) • e k :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace k
    rw [LinearMap.comp_apply, hTadj, hk, map_smul, hk, smul_smul,
      ← RCLike.ofReal_mul, ← sq]
  have hsq : T.singularValues i ^ 2 = hM.isHermitian.eigenvalues₀ i ^ 2 :=
    T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he i
  exact (sq_eq_sq₀ (T.singularValues_nonneg i) (hM.eigenvalues₀_nonneg i)).mp hsq

/-- For a positive-semidefinite matrix `B`, the squared singular values of `CFC.sqrt B` equal
the singular values of `B`. -/
theorem PosSemidef.singularValues_cfcSqrt_sq {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {B : Matrix ι ι 𝕜} (hB : B.PosSemidef) (i : ℕ) :
    (toEuclideanLin (CFC.sqrt B)).singularValues i ^ 2 = (toEuclideanLin B).singularValues i := by
  rcases lt_or_ge i (Fintype.card ι) with hi | hi
  · have hsqB : (CFC.sqrt B).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
    have hcomp : LinearMap.adjoint (toEuclideanLin (CFC.sqrt B)) ∘ₗ
        toEuclideanLin (CFC.sqrt B) = toEuclideanLin B := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, hsqB.isHermitian.eq,
        ← toLpLin_mul_same, CFC.sqrt_mul_sqrt_self B hB.nonneg]
    rw [(toEuclideanLin (CFC.sqrt B)).sq_singularValues_of_lt finrank_euclideanSpace hi,
      LinearMap.IsSymmetric.eigenvalues_congr hcomp
        (toEuclideanLin (CFC.sqrt B)).isSymmetric_adjoint_comp_self
        (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian)]
    exact (hB.singularValues_toEuclideanLin_eq_eigenvalues₀ ⟨i, hi⟩).symm
  · have hfr : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) ≤ i := by
      rwa [finrank_euclideanSpace]
    rw [LinearMap.singularValues_of_finrank_le _ hfr,
      LinearMap.singularValues_of_finrank_le _ hfr, sq, zero_mul]

/-- The singular values of the Gram matrix `Aᴴ * A` equal the squared singular values of `A`. -/
theorem singularValues_conjTranspose_mul_self {𝕜 α β : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β 𝕜) (i : ℕ) :
    (toEuclideanLin (Aᴴ * A)).singularValues i = (toEuclideanLin A).singularValues i ^ 2 := by
  classical
  rcases lt_or_ge i (Fintype.card β) with hi | hi
  · have hcomp : toEuclideanLin (Aᴴ * A) =
        LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same]
    rw [(posSemidef_conjTranspose_mul_self A).singularValues_toEuclideanLin_eq_eigenvalues₀
      ⟨i, hi⟩]
    rw [IsHermitian.eigenvalues₀,
      LinearMap.IsSymmetric.eigenvalues_congr hcomp
        (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self A))
        (toEuclideanLin A).isSymmetric_adjoint_comp_self,
      ← (toEuclideanLin A).sq_singularValues_of_lt finrank_euclideanSpace hi]
  · have hfr : Module.finrank 𝕜 (EuclideanSpace 𝕜 β) ≤ i := by
      rwa [finrank_euclideanSpace]
    rw [LinearMap.singularValues_of_finrank_le _ hfr,
      LinearMap.singularValues_of_finrank_le _ hfr, sq, zero_mul]

/-- The singular values of the real Gram matrix `Aᵀ * A` equal the squared singular values of
`A`. -/
theorem singularValues_toEuclideanLin_transpose_mul_self {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (i : ℕ) :
    (toEuclideanLin (Aᵀ * A)).singularValues i = (toEuclideanLin A).singularValues i ^ 2 := by
  rw [← conjTranspose_eq_transpose_of_trivial, singularValues_conjTranspose_mul_self]

private lemma sum_fin_eq_sum_fin_of_le {p N : ℕ} (hpN : p ≤ N) (g : ℕ → ℝ)
    (hg : ∀ i, p ≤ i → g i = 0) :
    ∑ i : Fin N, g i = ∑ i : Fin p, g i := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_subset (Finset.range_mono hpN) fun i _ hni ↦
    hg i (not_lt.mp (Finset.mem_range.not.mp hni))).symm

/-- Determinant identity `(1 + X * Xᵀ).det = ∏ i : Fin (card α), (1 + σ_i(X)^2)` for any real
rectangular matrix `X`. -/
theorem det_one_add_mul_transpose_eq_prod_singularValues {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Matrix α β ℝ) :
    (1 + X * Xᵀ).det =
      ∏ i : Fin (Fintype.card α), (1 + (toEuclideanLin X).singularValues i ^ 2) := by
  have hXX : (X * Xᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self X
  have hXX_psd : (X * Xᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X
  let φ := Unitary.conjStarAlgAut ℝ (Matrix α α ℝ) hXX.eigenvectorUnitary
  have hdiag : 1 + X * Xᵀ = φ (diagonal (fun i ↦ 1 + hXX.eigenvalues i)) := by
    have h1 : (1 : Matrix α α ℝ) = φ 1 := (map_one φ).symm
    have h2 : X * Xᵀ = φ (diagonal (RCLike.ofReal ∘ hXX.eigenvalues)) := hXX.spectral_theorem
    conv_lhs => rw [h1, h2]
    rw [← map_add, ← diagonal_one, diagonal_add]
    rfl
  have hdet_conj : (φ (diagonal (fun i ↦ 1 + hXX.eigenvalues i))).det =
      (diagonal (fun i ↦ 1 + hXX.eigenvalues i)).det := by
    rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, det_one, one_mul]
  rw [hdiag, hdet_conj, det_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card α))
  rw [← Fintype.prod_equiv e (fun i ↦ 1 + hXX.eigenvalues₀ i) (fun i ↦ 1 + hXX.eigenvalues i)
    fun i ↦ by rw [hXX.eigenvalues_apply_equivOfCardEq]]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsv : (toEuclideanLin (X * Xᵀ)).singularValues i =
      (toEuclideanLin X).singularValues i ^ 2 := by
    have hXX' : X * Xᵀ = Xᵀᴴ * Xᵀ := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    rw [hXX', singularValues_conjTranspose_mul_self, singularValues_toEuclideanLin_transpose]
  rw [← hsv, hXX_psd.singularValues_toEuclideanLin_eq_eigenvalues₀ i]

/-- Log-determinant singular-value identity over `Fin (Fintype.card α)`:
`Real.log (1 + X * Xᵀ).det = ∑ i : Fin (Fintype.card α), Real.log (1 + σ_i(X)^2)`. -/
theorem log_det_one_add_mul_transpose_eq_sum_singularValues {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Matrix α β ℝ) :
    Real.log (1 + X * Xᵀ).det =
      ∑ i : Fin (Fintype.card α), Real.log (1 + (toEuclideanLin X).singularValues i ^ 2) := by
  rw [det_one_add_mul_transpose_eq_prod_singularValues,
    Real.log_prod fun i _ ↦ by positivity]

/-- Log-determinant singular-value identity over `Fin (min (Fintype.card α) (Fintype.card β))`. -/
theorem log_det_one_add_mul_transpose_eq_sum_singularValues_min {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Matrix α β ℝ) :
    Real.log (1 + X * Xᵀ).det =
      ∑ i : Fin (min (Fintype.card α) (Fintype.card β)),
        Real.log (1 + (toEuclideanLin X).singularValues i ^ 2) := by
  rw [log_det_one_add_mul_transpose_eq_sum_singularValues]
  exact sum_fin_eq_sum_fin_of_le (min_le_left _ _)
    (fun i ↦ Real.log (1 + (toEuclideanLin X).singularValues i ^ 2)) fun i hi ↦ by
      rw [singularValues_toEuclideanLin_eq_zero_of_min_le X hi]
      simp

/-- Log-determinant singular-value identity over `Fin (Fintype.card β)`. -/
theorem log_det_one_add_mul_transpose_eq_sum_singularValues_right {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Matrix α β ℝ) :
    Real.log (1 + X * Xᵀ).det =
      ∑ i : Fin (Fintype.card β), Real.log (1 + (toEuclideanLin X).singularValues i ^ 2) := by
  rw [log_det_one_add_mul_transpose_eq_sum_singularValues_min]
  exact (sum_fin_eq_sum_fin_of_le (min_le_right _ _)
    (fun i ↦ Real.log (1 + (toEuclideanLin X).singularValues i ^ 2)) fun i hi ↦ by
      rw [singularValues_toEuclideanLin_eq_zero_of_min_le X hi]
      simp).symm

private lemma log_one_add_sq_differentiableOn :
    DifferentiableOn ℝ (fun x : ℝ ↦ Real.log (1 + x ^ 2)) (Set.Ici 0) := fun x _ ↦ by
  have hpos : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  exact ((Real.differentiableAt_log hpos).comp x
    ((differentiableAt_const 1).add (differentiableAt_pow 2))).differentiableWithinAt

private lemma log_one_add_sq_monotoneOn_mul_deriv :
    MonotoneOn (fun x : ℝ ↦ x * deriv (fun t : ℝ ↦ Real.log (1 + t ^ 2)) x) (Set.Ioi 0) := by
  have hd : ∀ x : ℝ,
      x * deriv (fun t : ℝ ↦ Real.log (1 + t ^ 2)) x = 2 * x ^ 2 / (1 + x ^ 2) := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hlog := h1.log (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
    rw [hlog.deriv]
    ring
  intro x hx y hy hxy
  dsimp only
  rw [hd x, hd y]
  have hxy_sq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma log_det_one_add_mul_transpose_le_of_min_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) {B : Matrix β β ℝ} (hB : B.PosSemidef)
    {N : ℕ} (hN : min (Fintype.card α) (Fintype.card β) ≤ N) :
    Real.log (1 + A * B * Aᵀ).det ≤
      ∑ i : Fin N, Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
        (toEuclideanLin B).singularValues i) := by
  let X : Matrix α β ℝ := A * CFC.sqrt B
  have hXX : A * B * Aᵀ = X * Xᵀ := by
    calc A * B * Aᵀ = A * (CFC.sqrt B * (CFC.sqrt B)ᵀ) * Aᵀ := by
          rw [hB.sqrt_mul_transpose_sqrt]
      _ = X * Xᵀ := by simp only [X, transpose_mul, Matrix.mul_assoc]
  have hlog_eq : Real.log (1 + X * Xᵀ).det =
      ∑ i : Fin N, Real.log (1 + (toEuclideanLin X).singularValues i ^ 2) := by
    rw [log_det_one_add_mul_transpose_eq_sum_singularValues_min]
    exact (sum_fin_eq_sum_fin_of_le hN
      (fun i ↦ Real.log (1 + (toEuclideanLin X).singularValues i ^ 2)) fun i hi ↦ by
        rw [singularValues_toEuclideanLin_eq_zero_of_min_le X hi]
        simp).symm
  rw [hXX, hlog_eq]
  have hrearr := sum_map_singularValues_mul_le A (CFC.sqrt B) N
    log_one_add_sq_differentiableOn.continuousOn
    (log_one_add_sq_differentiableOn.mono Set.Ioi_subset_Ici_self)
    log_one_add_sq_monotoneOn_mul_deriv
  refine hrearr.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_pow, ← singularValues_toEuclideanLin_transpose_mul_self A i,
    hB.singularValues_cfcSqrt_sq i]

/-- **Yue's log-det rearrangement inequality** over `Fin (Fintype.card β)`: for `A : Matrix α β ℝ`
and positive-semidefinite `B : Matrix β β ℝ`,
`Real.log (1 + A * B * Aᵀ).det` is bounded above by
`∑ i : Fin (Fintype.card β), Real.log (1 + σ_i(Aᵀ * A) * σ_i(B))`. -/
theorem log_det_one_add_mul_transpose_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) {B : Matrix β β ℝ} (hB : B.PosSemidef) :
    Real.log (1 + A * B * Aᵀ).det ≤
      ∑ i : Fin (Fintype.card β),
        Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
          (toEuclideanLin B).singularValues i) :=
  log_det_one_add_mul_transpose_le_of_min_le A hB (min_le_right _ _)

/-- **Yue's log-det rearrangement inequality** truncated to
`Fin (min (Fintype.card α) (Fintype.card β))`. -/
theorem log_det_one_add_mul_transpose_le_min {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) {B : Matrix β β ℝ} (hB : B.PosSemidef) :
    Real.log (1 + A * B * Aᵀ).det ≤
      ∑ i : Fin (min (Fintype.card α) (Fintype.card β)),
        Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
          (toEuclideanLin B).singularValues i) :=
  log_det_one_add_mul_transpose_le_of_min_le A hB le_rfl

/-- **Yue's log-det rearrangement inequality** in terms of `σ_i(A)^2 * σ_i(B)` over
`Fin (min (Fintype.card α) (Fintype.card β))`. -/
theorem log_det_one_add_mul_transpose_le_singularValues {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) {B : Matrix β β ℝ} (hB : B.PosSemidef) :
    Real.log (1 + A * B * Aᵀ).det ≤
      ∑ i : Fin (min (Fintype.card α) (Fintype.card β)),
        Real.log (1 + (toEuclideanLin A).singularValues i ^ 2 *
          (toEuclideanLin B).singularValues i) := by
  simpa only [singularValues_toEuclideanLin_transpose_mul_self] using
    log_det_one_add_mul_transpose_le_min A hB

end SpectralBridges

/-! ### 4. Concrete `Fin 2` Attainment, Separation, and Sharpness Witnesses -/

section Witnesses

private lemma posSemidef_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal ![a, b]).PosSemidef :=
  PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [ha, hb]

private lemma singularValues_diagonal_fin_two_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (i : Fin 2) :
    (toEuclideanLin (diagonal ![a, b])).singularValues i = if i = 0 then a else b := by
  have hanti : Antitone fun k : Fin 2 ↦ ‖(![a, b] : Fin 2 → ℝ) (Equiv.refl (Fin 2) k)‖ := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [abs_of_nonneg hb, abs_of_nonneg (hb.trans hba), hba] at huv ⊢
  have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
    (![a, b] : Fin 2 → ℝ) (Equiv.refl (Fin 2)) hanti i
  rw [← toEuclideanLin_eq_toLin_orthonormal] at h
  fin_cases i <;> simpa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hba)] using h

private lemma singularValues_diagonal_fin_two_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (i : Fin 2) :
    (toEuclideanLin (diagonal ![a, b])).singularValues i = if i = 0 then b else a := by
  have hanti : Antitone fun k : Fin 2 ↦ ‖(![a, b] : Fin 2 → ℝ) (Fin.revPerm k)‖ := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab), hab] at huv ⊢
  have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
    (![a, b] : Fin 2 → ℝ) Fin.revPerm hanti i
  rw [← toEuclideanLin_eq_toLin_orthonormal] at h
  fin_cases i <;> simpa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)] using h

/-- Attainment witness on `Fin 2`: `A = diagonal ![2, 1]` and `B = diagonal ![3, 1]` attain
equality in `Matrix.log_det_one_add_mul_transpose_le` (both sides equal `Real.log 26`). -/
theorem exists_log_det_one_add_mul_transpose_eq_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    B.PosSemidef ∧
      Real.log (1 + A * B * Aᵀ).det =
        ∑ i : Fin (Fintype.card (Fin 2)),
          Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
            (toEuclideanLin B).singularValues i) ∧
      Real.log (1 + A * B * Aᵀ).det = Real.log 26 := by
  intro A B
  have hB : B.PosSemidef := posSemidef_diagonal_fin_two (by norm_num) (by norm_num)
  have hAtA : Aᵀ * A = diagonal ![4, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hLHS_mat : (1 + A * B * Aᵀ).det = 26 := by
    have hdiag : 1 + A * B * Aᵀ = diagonal ![13, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    rw [hdiag, det_diagonal, Fin.prod_univ_two]; norm_num
  have hσA0 : (toEuclideanLin (Aᵀ * A)).singularValues (0 : Fin 2) = 4 := by
    rw [hAtA, singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσA1 : (toEuclideanLin (Aᵀ * A)).singularValues (1 : Fin 2) = 1 := by
    rw [hAtA, singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσB0 : (toEuclideanLin B).singularValues (0 : Fin 2) = 3 := by
    rw [singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσB1 : (toEuclideanLin B).singularValues (1 : Fin 2) = 1 := by
    rw [singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hRHS :
      (∑ i : Fin (Fintype.card (Fin 2)),
        Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
          (toEuclideanLin B).singularValues i)) = Real.log 26 := by
    change (∑ i : Fin 2, Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
      (toEuclideanLin B).singularValues i)) = Real.log 26
    rw [Fin.sum_univ_two, hσA0, hσA1, hσB0, hσB1, show (1 : ℝ) + 4 * 3 = 13 by norm_num,
      show (1 : ℝ) + 1 * 1 = 2 by norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hB, ?_, by rw [hLHS_mat]⟩
  rw [hLHS_mat, hRHS]

/-- Strict separation witness on `Fin 2`: `A = diagonal ![2, 1]` and `B = diagonal ![1, 3]`
satisfy `Real.log (1 + A * B * Aᵀ).det = Real.log 20 < Real.log 26` strictly. -/
theorem exists_log_det_one_add_mul_transpose_lt_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
    B.PosSemidef ∧
      Real.log (1 + A * B * Aᵀ).det <
        ∑ i : Fin (Fintype.card (Fin 2)),
          Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
            (toEuclideanLin B).singularValues i) := by
  intro A B
  have hB : B.PosSemidef := posSemidef_diagonal_fin_two (by norm_num) (by norm_num)
  have hAtA : Aᵀ * A = diagonal ![4, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hLHS_mat : (1 + A * B * Aᵀ).det = 20 := by
    have hdiag : 1 + A * B * Aᵀ = diagonal ![5, 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    rw [hdiag, det_diagonal, Fin.prod_univ_two]; norm_num
  have hσA0 : (toEuclideanLin (Aᵀ * A)).singularValues (0 : Fin 2) = 4 := by
    rw [hAtA, singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσA1 : (toEuclideanLin (Aᵀ * A)).singularValues (1 : Fin 2) = 1 := by
    rw [hAtA, singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσB0 : (toEuclideanLin B).singularValues (0 : Fin 2) = 3 := by
    rw [singularValues_diagonal_fin_two_of_le (by norm_num) (by norm_num)]; rfl
  have hσB1 : (toEuclideanLin B).singularValues (1 : Fin 2) = 1 := by
    rw [singularValues_diagonal_fin_two_of_le (by norm_num) (by norm_num)]; rfl
  refine ⟨hB, ?_⟩
  rw [hLHS_mat]
  change Real.log 20 < ∑ i : Fin 2, Real.log (1 + (toEuclideanLin (Aᵀ * A)).singularValues i *
    (toEuclideanLin B).singularValues i)
  rw [Fin.sum_univ_two, hσA0, hσA1, hσB0, hσB1, show (1 : ℝ) + 4 * 3 = 13 by norm_num,
    show (1 : ℝ) + 1 * 1 = 2 by norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Hypothesis-sharpness witness on `Fin 2`: when `f x := -x` violates monotonicity of
`x ↦ x * deriv f x` on `(0, ∞)`, `A = diagonal ![2, 1]` and `B = diagonal ![1, 2]` reverse
Yue's rearrangement inequality (`-5 < -4`). -/
theorem exists_not_sum_map_singularValues_mul_le_fin_two :
    let f : ℝ → ℝ := fun x ↦ -x
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    ContinuousOn f (Set.Ici 0) ∧ DifferentiableOn ℝ f (Set.Ioi 0) ∧
      ¬ MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0) ∧
      ∑ i : Fin 2, f ((toEuclideanLin A).singularValues i * (toEuclideanLin B).singularValues i) <
        ∑ i : Fin 2, f ((toEuclideanLin (A * B)).singularValues i) := by
  intro f A B
  have hderiv : ∀ x : ℝ, deriv f x = -1 := fun x ↦ (hasDerivAt_id x).neg.deriv
  have hnot_mono : ¬ MonotoneOn (fun x ↦ x * deriv f x) (Set.Ioi 0) := by
    intro hmono
    have h12 := hmono (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    simp only [hderiv] at h12
    linarith
  have hAB : A * B = diagonal ![2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hσAB0 : (toEuclideanLin (A * B)).singularValues (0 : Fin 2) = 2 := by
    rw [hAB, singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσAB1 : (toEuclideanLin (A * B)).singularValues (1 : Fin 2) = 2 := by
    rw [hAB, singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσA0 : (toEuclideanLin A).singularValues (0 : Fin 2) = 2 := by
    rw [singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσA1 : (toEuclideanLin A).singularValues (1 : Fin 2) = 1 := by
    rw [singularValues_diagonal_fin_two_of_ge (by norm_num) (by norm_num)]; rfl
  have hσB0 : (toEuclideanLin B).singularValues (0 : Fin 2) = 2 := by
    rw [singularValues_diagonal_fin_two_of_le (by norm_num) (by norm_num)]; rfl
  have hσB1 : (toEuclideanLin B).singularValues (1 : Fin 2) = 1 := by
    rw [singularValues_diagonal_fin_two_of_le (by norm_num) (by norm_num)]; rfl
  refine ⟨continuousOn_neg, differentiableOn_neg (Set.Ioi 0), hnot_mono, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hσAB0, hσAB1, hσA0, hσA1, hσB0, hσB1]
  dsimp [f]
  norm_num

end Witnesses

end Matrix
