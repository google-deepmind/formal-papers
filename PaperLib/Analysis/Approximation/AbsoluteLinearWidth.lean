module

public import PaperLib.Analysis.Approximation.GelfandLinearWidth
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Universal Isometric Extensions, Absolute Linear $n$-Widths, and Ismagilov's Theorem

This module formalizes the universal Banach space extension
$\widehat{E} = \ell_\infty(B_{E^*}, \mathbb{K})$ (`NormedSpace.DualBallBoundedSpace`), the
canonical linear isometric embeddings $E^{**} \hookrightarrow \widehat{E}$
(`NormedSpace.doubleDualToDualBallBounded`) and $j_E \colon E \hookrightarrow \widehat{E}$
(`NormedSpace.universalIsometricExtension`), finite-codimension subspace extensions
(`NormedSpace.dualBallSubspaceExtension`, `NormedSpace.universalIsometricExtensionSubspace`),
the absolute linear $n$-width `Metric.absoluteLinearWidth`
($\Lambda_n(S) = \inf_{j \colon E \hookrightarrow Y} \lambda_n(j(S))$), the finite-dimensional
Hahn–Banach best-approximation functional on $B_{E^*}$, Ismagilov's duality theorem
$\Lambda_n(S) = \lambda_n(j_E(S)) = d^n(S)$ for bounded balanced convex subsets over $\mathbb{R}$
and $\mathbb{C}$, unit-ball formulas, and concrete witnesses including the three-dimensional
Euclidean octahedron exhibiting the strict separation
$\Lambda_1(S) = d^1(S) = 1 / \sqrt{2} < \sqrt{2 / 3} = \lambda_1(S)$.

All declarations are proved unconditionally under standard Lean axioms.

## Main declarations

* `NormedSpace.DualBallBoundedSpace`, `NormedSpace.doubleDualToDualBallBounded`,
  `NormedSpace.universalIsometricExtension`, `NormedSpace.extendStrongDualToDualBallBounded`,
  `NormedSpace.dualBallSubspaceExtension`, `NormedSpace.universalIsometricExtensionSubspace`,
  `NormedSpace.not_surjective_universalIsometricExtension`,
  `NormedSpace.not_finite_dualBallBoundedSpace`: the universal Banach space
  $\ell_\infty(B_{E^*}, \mathbb{K})$, canonical isometric embeddings, norm-preserving coordinate
  extension of dual functionals, finite-codimension subspace extensions, and genuine
  infinite-dimensionality when $E$ is nontrivial.
* `Metric.linearWidth_image_linearIsometryEquiv`, `Metric.setGelfandWidth_le_linearWidth_isometry`,
  `Metric.absoluteLinearWidth`, `Metric.absoluteLinearWidth_def`–
  `Metric.absoluteLinearWidth_image_linearIsometryEquiv`: absolute linear $n$-width calculus and
  the universal inequalities $d^n(S) \le \Lambda_n(S) \le \lambda_n(S)$.
* `Metric.exists_bounded_bestApprox_dualBall`, `Metric.exists_bounded_dualBall_approx`,
  `Metric.exists_bounded_dualBall_approx_real`, `Metric.linearWidth_subspace_extension_le`:
  Hahn–Banach construction of bounded dual-ball coefficient functionals minimizing the
  $S$-seminorm residual and finite-codimension subspace extensions.
* `Metric.linearWidth_universalIsometricExtension_eq_setGelfandWidth`–
  `Metric.absoluteLinearWidth_eq_setGelfandWidth_real`: Ismagilov's theorem over $\mathbb{R}$ and
  $\mathbb{C}$ and $\varepsilon$-attainment in finite-dimensional extensions.
* `Metric.absoluteLinearWidth_closedBall_zero_one`–
  `Metric.absoluteLinearWidth_lt_linearWidth_euclideanThreeOctahedron_one`: unit-ball formulas,
  Euclidean plane witnesses, and the three-dimensional octahedron strict-gap witness.

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section

open scoped ENNReal NNReal Pointwise

/-! ### Universal Banach Extension $\ell_\infty(B_{E^*}, \mathbb{K})$ -/

namespace NormedSpace

section UniversalIsometricExtension

universe u v

/-- The Banach space $\widehat{E} = \ell_\infty(B_{E^*}, \mathbb{K})$ of bounded scalar-valued
functions on the closed unit ball of `StrongDual 𝕜 E` equipped with the supremum norm. -/
abbrev DualBallBoundedSpace (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : Type (max u v) :=
  lp (fun _ : Metric.closedBall (0 : StrongDual 𝕜 E) 1 ↦ 𝕜) ⊤

private lemma memℓp_eval_dualBall {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (F : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    Memℓp (fun φ : Metric.closedBall (0 : StrongDual 𝕜 E) 1 ↦ F φ.val) ⊤ := by
  rw [memℓp_infty_iff]
  refine ⟨‖F‖, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact (F.le_opNorm φ.val).trans
    ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp φ.property) (norm_nonneg F)).trans_eq
      (mul_one _))

/-- Canonical linear isometric embedding of the bidual `StrongDual 𝕜 (StrongDual 𝕜 E)` into
`NormedSpace.DualBallBoundedSpace 𝕜 E` by restriction to the dual unit ball. -/
noncomputable def doubleDualToDualBallBounded (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    StrongDual 𝕜 (StrongDual 𝕜 E) →ₗᵢ[𝕜] DualBallBoundedSpace 𝕜 E where
  toFun F := ⟨fun φ ↦ F φ.val, memℓp_eval_dualBall F⟩
  map_add' _ _ := by ext φ; rfl
  map_smul' _ _ := by ext φ; rfl
  norm_map' F := by
    let g : DualBallBoundedSpace 𝕜 E := ⟨fun φ ↦ F φ.val, memℓp_eval_dualBall F⟩
    change ‖g‖ = ‖F‖
    refine le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg F) fun φ ↦
        (F.le_opNorm φ.val).trans ((mul_le_mul_of_nonneg_left
            (mem_closedBall_zero_iff.mp φ.property)
          (norm_nonneg F)).trans_eq (mul_one _))) ?_
    refine F.opNorm_le_bound (lp.norm_nonneg' g) fun ψ ↦ ?_
    by_cases hψ : ‖ψ‖ = 0
    · have hle := F.le_opNorm ψ
      rw [hψ, mul_zero] at hle ⊢
      exact hle
    · have hψ_pos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ)
      let c : 𝕜 := algebraMap ℝ 𝕜 ‖ψ‖
      have hc_norm : ‖c‖ = ‖ψ‖ := by rw [RCLike.norm_ofReal, abs_of_pos hψ_pos]
      have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm.trans_ne hψ)
      let φ₀ : Metric.closedBall (0 : StrongDual 𝕜 E) 1 :=
        ⟨c⁻¹ • ψ, by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hc_norm, inv_mul_cancel₀ hψ]⟩
      have hval : F ψ = c * g φ₀ := by
        change F ψ = c * F (c⁻¹ • ψ)
        rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ hc_ne]
      calc ‖F ψ‖ = ‖c‖ * ‖g φ₀‖ := by rw [hval, norm_mul]
        _ ≤ ‖ψ‖ * ‖g‖ := by
            rw [hc_norm]
            exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero g φ₀)
              hψ_pos.le
        _ = ‖g‖ * ‖ψ‖ := mul_comm _ _

@[simp]
theorem doubleDualToDualBallBounded_apply {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (F : StrongDual 𝕜 (StrongDual 𝕜 E))
    (φ : Metric.closedBall (0 : StrongDual 𝕜 E) 1) :
    doubleDualToDualBallBounded 𝕜 E F φ = F φ.val := by
  rfl

/-- Canonical universal linear isometric embedding `E →ₗᵢ[𝕜] NormedSpace.DualBallBoundedSpace 𝕜 E`
sending `x : E` to point evaluation `φ ↦ φ x` on the closed dual unit ball. -/
noncomputable def universalIsometricExtension (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    E →ₗᵢ[𝕜] DualBallBoundedSpace 𝕜 E :=
  (doubleDualToDualBallBounded 𝕜 E).comp (inclusionInDoubleDualLi 𝕜 (E := E))

@[simp]
theorem universalIsometricExtension_apply {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E)
    (φ : Metric.closedBall (0 : StrongDual 𝕜 E) 1) :
    universalIsometricExtension 𝕜 E x φ = φ.val x := by
  rfl

/-- `NormedSpace.universalIsometricExtension` factors isometrically through
`NormedSpace.inclusionInDoubleDualLi`. -/
theorem universalIsometricExtension_eq_comp (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    universalIsometricExtension 𝕜 E =
      (doubleDualToDualBallBounded 𝕜 E).comp (inclusionInDoubleDualLi 𝕜 (E := E)) := by
  rfl

/-- Continuous-linear-map factorization of `NormedSpace.universalIsometricExtension` through
`NormedSpace.inclusionInDoubleDual`. -/
theorem universalIsometricExtension_toContinuousLinearMap (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (universalIsometricExtension 𝕜 E).toContinuousLinearMap =
      (doubleDualToDualBallBounded 𝕜 E).toContinuousLinearMap.comp
        (inclusionInDoubleDual 𝕜 E) := by
  ext x φ; rfl

/-- Explicit norm-preserving extension of `φ : StrongDual 𝕜 E` to a continuous linear functional on
`NormedSpace.DualBallBoundedSpace 𝕜 E` via normalized coordinate evaluation. -/
noncomputable def extendStrongDualToDualBallBounded {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (φ : StrongDual 𝕜 E) :
    StrongDual 𝕜 (DualBallBoundedSpace 𝕜 E) := by
  classical
  exact if hφ : ‖φ‖ = 0 then 0 else
    let c : 𝕜 := algebraMap ℝ 𝕜 ‖φ‖
    let u : Metric.closedBall (0 : StrongDual 𝕜 E) 1 :=
      ⟨c⁻¹ • φ, by
        have hc : ‖c‖ = ‖φ‖ := by
          rw [RCLike.norm_ofReal, abs_of_pos (lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ))]
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, hc, inv_mul_cancel₀ hφ]⟩
    c • lp.evalCLM 𝕜 (fun _ : Metric.closedBall (0 : StrongDual 𝕜 E) 1 ↦ 𝕜) ⊤ u

@[simp]
theorem extendStrongDualToDualBallBounded_universalIsometricExtension {𝕜 : Type u} {E : Type v}
    [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (φ : StrongDual 𝕜 E) (x : E) :
    extendStrongDualToDualBallBounded φ (universalIsometricExtension 𝕜 E x) = φ x := by
  classical
  rw [extendStrongDualToDualBallBounded]
  split_ifs with hφ
  · have hle := φ.le_opNorm x
    rw [hφ, zero_mul] at hle
    exact (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))).symm
  · have hc : ‖(algebraMap ℝ 𝕜 ‖φ‖ : 𝕜)‖ = ‖φ‖ := by
      rw [RCLike.norm_ofReal, abs_of_pos (lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ))]
    have hc_ne : (algebraMap ℝ 𝕜 ‖φ‖ : 𝕜) ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne hφ)
    change (algebraMap ℝ 𝕜 ‖φ‖ : 𝕜) * (((algebraMap ℝ 𝕜 ‖φ‖ : 𝕜)⁻¹ • φ) x) = φ x
    rw [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc_ne]

@[simp]
theorem norm_extendStrongDualToDualBallBounded {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (φ : StrongDual 𝕜 E) :
    ‖extendStrongDualToDualBallBounded φ‖ = ‖φ‖ := by
  classical
  by_cases hφ : ‖φ‖ = 0
  · rw [extendStrongDualToDualBallBounded]; split_ifs; simp [hφ]
  · refine le_antisymm ?_ ?_
    · have hc : ‖(algebraMap ℝ 𝕜 ‖φ‖ : 𝕜)‖ = ‖φ‖ := by
        rw [RCLike.norm_ofReal, abs_of_pos (lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ))]
      rw [extendStrongDualToDualBallBounded]; split_ifs
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
      rw [smul_apply, smul_eq_mul, norm_mul, hc]
      exact mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero f _) (norm_nonneg φ)
    · refine φ.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
      rw [← extendStrongDualToDualBallBounded_universalIsometricExtension φ x]
      exact ((extendStrongDualToDualBallBounded φ).le_opNorm _).trans_eq
        (by rw [(universalIsometricExtension 𝕜 E).norm_map])

/-- The finite-codimension extension submodule
`range (universalIsometricExtension 𝕜 E) ⊔ span 𝕜 (range c)` inside
`NormedSpace.DualBallBoundedSpace 𝕜 E`. -/
noncomputable def dualBallSubspaceExtension {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}
    (c : Fin n → DualBallBoundedSpace 𝕜 E) : Submodule 𝕜 (DualBallBoundedSpace 𝕜 E) :=
  LinearMap.range (universalIsometricExtension 𝕜 E).toLinearMap ⊔
    Submodule.span 𝕜 (Set.range c)

/-- Definitional formula for `NormedSpace.dualBallSubspaceExtension`. -/
theorem dualBallSubspaceExtension_def {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}
    (c : Fin n → DualBallBoundedSpace 𝕜 E) :
    dualBallSubspaceExtension c =
      LinearMap.range (universalIsometricExtension 𝕜 E).toLinearMap ⊔
        Submodule.span 𝕜 (Set.range c) := by
  rfl

/-- Canonical linear isometric embedding of `E` into `NormedSpace.dualBallSubspaceExtension c`. -/
noncomputable def universalIsometricExtensionSubspace {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}
    (c : Fin n → DualBallBoundedSpace 𝕜 E) : E →ₗᵢ[𝕜] dualBallSubspaceExtension c where
  toLinearMap := (universalIsometricExtension 𝕜 E).toLinearMap.codRestrict
    (dualBallSubspaceExtension c) fun x ↦
      Submodule.mem_sup_left (LinearMap.mem_range_self _ x)
  norm_map' x := (universalIsometricExtension 𝕜 E).norm_map x

@[simp]
theorem universalIsometricExtensionSubspace_coe {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}
    (c : Fin n → DualBallBoundedSpace 𝕜 E) (x : E) :
    (universalIsometricExtensionSubspace c x : DualBallBoundedSpace 𝕜 E) =
      universalIsometricExtension 𝕜 E x := by
  rfl

/-- `NormedSpace.universalIsometricExtension` is never surjective because every image function
vanishes at the zero functional while the constant function `1` lies in
`NormedSpace.DualBallBoundedSpace 𝕜 E`. -/
theorem not_surjective_universalIsometricExtension (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ¬ Function.Surjective (universalIsometricExtension 𝕜 E) := by
  rintro hsurj
  let oneVec : DualBallBoundedSpace 𝕜 E := ⟨fun _ ↦ 1, one_memℓp_infty⟩
  let z₀ : Metric.closedBall (0 : StrongDual 𝕜 E) 1 := ⟨0, by simp⟩
  obtain ⟨x, hx⟩ := hsurj oneVec
  have hval := congrArg (fun f : DualBallBoundedSpace 𝕜 E ↦ f z₀) hx
  simp [oneVec, z₀] at hval

/-- Whenever `E` is a nontrivial normed space over `ℝ` or `ℂ`, its universal Banach extension
`NormedSpace.DualBallBoundedSpace 𝕜 E` is infinite-dimensional. -/
theorem not_finite_dualBallBoundedSpace (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    ¬ Module.Finite 𝕜 (DualBallBoundedSpace 𝕜 E) := by
  classical
  intro hfin
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  obtain ⟨φ₀, hφ₀_norm, -⟩ := exists_dual_vector 𝕜 x₀ (norm_ne_zero_iff.mpr hx₀)
  let pt : ℕ → Metric.closedBall (0 : StrongDual 𝕜 E) 1 := fun k ↦
    ⟨(algebraMap ℝ 𝕜 (1 / ((k : ℝ) + 2))) • φ₀, by
      have hk : 0 < (k : ℝ) + 2 := by positivity
      rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (div_pos one_pos hk), hφ₀_norm, mul_one, div_le_one hk]
      linarith [Nat.cast_nonneg (α := ℝ) k]⟩
  have hpt_inj : Function.Injective pt := by
    intro k₁ k₂ hk
    have hnorm : ‖(pt k₁).val‖ = ‖(pt k₂).val‖ := congrArg (fun p ↦ ‖p.val‖) hk
    have hk₁ : 0 < (k₁ : ℝ) + 2 := by positivity
    have hk₂ : 0 < (k₂ : ℝ) + 2 := by positivity
    change ‖(algebraMap ℝ 𝕜 (1 / ((k₁ : ℝ) + 2))) • φ₀‖ =
      ‖(algebraMap ℝ 𝕜 (1 / ((k₂ : ℝ) + 2))) • φ₀‖ at hnorm
    rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, hφ₀_norm, mul_one, mul_one,
      abs_of_pos (div_pos one_pos hk₁), abs_of_pos (div_pos one_pos hk₂), one_div, one_div,
      inv_inj] at hnorm
    exact Nat.cast_injective (R := ℝ) (by linarith)
  let fam : ℕ → DualBallBoundedSpace 𝕜 E := fun k ↦ lp.single ⊤ (pt k) (1 : 𝕜)
  have hli : LinearIndependent 𝕜 fam := by
    rw [linearIndependent_iff']
    intro s c hc k hk
    have heval := congrArg (fun f : DualBallBoundedSpace 𝕜 E ↦ f (pt k)) hc
    simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply, fam] at heval
    have hsum : (∑ i ∈ s, c i • (lp.single ⊤ (pt i) (1 : 𝕜) :
        DualBallBoundedSpace 𝕜 E) (pt k)) = c k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        rw [lp.coeFn_single, Pi.single_eq_of_ne (fun h ↦ hik (hpt_inj.eq_iff.mp h.symm)),
          smul_zero]
      · intro hk'; exact absurd hk hk'
    rwa [hsum] at heval
  have hlt := hli.lt_aleph0_of_finiteDimensional
  simp at hlt

end UniversalIsometricExtension

end NormedSpace

/-! ### Absolute Linear $n$-Width and Isometric Invariance Bounds -/

namespace Metric

section AbsoluteLinearWidth

universe u v w

private lemma exists_conj_linearIsometryEquiv {𝕜 : Type u} {E : Type v} {F : Type w}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) {S : Set E} {n : ℕ}
    (P : E →L[𝕜] E) (hP : Module.rank 𝕜 (LinearMap.range (P : E →ₗ[𝕜] E)) ≤ n)
    (hbdd : BddAbove ((fun x ↦ ‖x - P x‖) '' S)) :
    ∃ Q : F →L[𝕜] F, Module.rank 𝕜 (LinearMap.range (Q : F →ₗ[𝕜] F)) ≤ n ∧
      BddAbove ((fun y ↦ ‖y - Q y‖) '' (e '' S)) ∧
      linearOperatorError Q (e '' S) = linearOperatorError P S := by
  let eCLM : E →L[𝕜] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eSymmCLM : F →L[𝕜] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Q : F →L[𝕜] F := eCLM.comp (P.comp eSymmCLM)
  have hQ_range : LinearMap.range (Q : F →ₗ[𝕜] F) =
      Submodule.map e.toLinearEquiv.toLinearMap (LinearMap.range (P : E →ₗ[𝕜] E)) := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range]
    exact ⟨by rintro ⟨z, rfl⟩; exact ⟨P (e.symm z), ⟨e.symm z, rfl⟩, rfl⟩,
           by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, by simp [Q, eCLM, eSymmCLM]⟩⟩
  have hQ_rank : Module.rank 𝕜 (LinearMap.range (Q : F →ₗ[𝕜] F)) ≤ n := by
    rw [hQ_range]
    have heq := (e.toLinearEquiv.submoduleMap (LinearMap.range (P : E →ₗ[𝕜] E))).lift_rank_eq
    have hle : Cardinal.lift.{v} (Module.rank 𝕜
        (Submodule.map e.toLinearEquiv.toLinearMap (LinearMap.range (P : E →ₗ[𝕜] E)))) ≤
        (n : Cardinal) := by rw [← heq]; simpa using hP
    simpa using hle
  have himg : ((fun y ↦ ‖y - Q y‖) '' (e '' S)) = ((fun x ↦ ‖x - P x‖) '' S) := by
    ext r; simp only [Set.mem_image]
    have hnorm (x : E) : ‖e x - Q (e x)‖ = ‖x - P x‖ := by
      have hsub : e x - Q (e x) = e (x - P x) := by simp [Q, eCLM, eSymmCLM, map_sub]
      rw [hsub, e.norm_map]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (hnorm x).symm⟩,
           by rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, hnorm x⟩⟩
  refine ⟨Q, hQ_rank, himg ▸ hbdd, ?_⟩
  rw [linearOperatorError_def, linearOperatorError_def, himg]

/-- Linear $n$-width is invariant under linear isometric equivalences. -/
theorem linearWidth_image_linearIsometryEquiv {𝕜 : Type u} {E : Type v} {F : Type w}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) (S : Set E) (n : ℕ) :
    linearWidth 𝕜 (e '' S) n = linearWidth 𝕜 S n := by
  rw [linearWidth_def, linearWidth_def]
  congr 1; ext r
  constructor
  · rintro ⟨Q, hQ, hbdd, rfl⟩
    obtain ⟨P, hP, hbddP, herr⟩ := exists_conj_linearIsometryEquiv e.symm Q hQ hbdd
    have hsymm : e.symm '' (e '' S) = S := by ext x; simp
    rw [hsymm] at hbddP herr
    exact ⟨P, hP, hbddP, herr⟩
  · rintro ⟨P, hP, hbdd, rfl⟩
    exact exists_conj_linearIsometryEquiv e P hP hbdd

/-- Universal lower bound `d^n(S) ≤ λ_n(j '' S)` under any linear isometric embedding
`j : E →ₗᵢ[𝕜] Y` into a normed space `Y` in any universe. -/
theorem setGelfandWidth_le_linearWidth_isometry {𝕜 : Type u} {E : Type v} {Y : Type w}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (j : E →ₗᵢ[𝕜] Y) {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    setGelfandWidth 𝕜 S n ≤ linearWidth 𝕜 (j '' S) n := by
  have hjS : Bornology.IsBounded (j '' S) := j.isometry.lipschitzWith.isBounded_image hS
  refine (le_linearWidth_iff hjS).mpr fun P hP ↦ ?_
  let Ψ : E →L[𝕜] Y := P.comp j.toContinuousLinearMap
  let M : Submodule 𝕜 E := LinearMap.ker (Ψ : E →ₗ[𝕜] Y)
  have hMc : IsClosed (M : Set E) := isClosed_singleton.preimage Ψ.continuous
  have hMrank : Module.rank 𝕜 (E ⧸ M) ≤ n := by
    have hsub : LinearMap.range (Ψ : E →ₗ[𝕜] Y) ≤ LinearMap.range (P : Y →ₗ[𝕜] Y) := by
      rintro _ ⟨x, rfl⟩; exact ⟨j x, rfl⟩
    have hlift := (Ψ : E →ₗ[𝕜] Y).quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr ((Submodule.rank_mono hsub).trans hP))
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] using hlift
  refine setGelfandWidth_le_of_forall_norm_le hMc hMrank (linearOperatorError_nonneg P (j '' S)) ?_
  intro x hx hxM
  have hPjx : P (j x) = 0 := hxM
  calc ‖x‖ = ‖j x‖ := (j.norm_map x).symm
    _ = ‖j x - P (j x)‖ := by simp [hPjx]
    _ ≤ linearOperatorError P (j '' S) :=
        norm_sub_le_linearOperatorError (bddAbove_image_norm_sub_of_isBounded P hjS) ⟨x, hx, rfl⟩

/-- The absolute linear $n$-width $\Lambda_n(S)$ of a subset `S : Set E`: the infimum of
`Metric.linearWidth 𝕜 (j '' S) n` over all normed spaces `Y` and linear isometric embeddings
`j : E →ₗᵢ[𝕜] Y`. -/
noncomputable def absoluteLinearWidth (𝕜 : Type u) {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (Y : Type (max u v)) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y)
    (j : E →ₗᵢ[𝕜] Y), linearWidth 𝕜 (j '' S) n = r }

/-- Definitional formula for `Metric.absoluteLinearWidth`. -/
theorem absoluteLinearWidth_def (𝕜 : Type u) {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    absoluteLinearWidth 𝕜 S n =
      sInf { r : ℝ | ∃ (Y : Type (max u v)) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y)
        (j : E →ₗᵢ[𝕜] Y), linearWidth 𝕜 (j '' S) n = r } := by
  rfl

private def uliftLinearIsometryEquiv (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : E ≃ₗᵢ[𝕜] ULift.{u} E where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma bddBelow_absoluteLinearWidthSet (𝕜 : Type u) {E : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    BddBelow { r : ℝ | ∃ (Y : Type (max u v)) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y)
      (j : E →ₗᵢ[𝕜] Y), linearWidth 𝕜 (j '' S) n = r } :=
  ⟨0, by rintro _ ⟨Y, _, _, j, rfl⟩; exact linearWidth_nonneg 𝕜 (j '' S) n⟩

private lemma nonempty_absoluteLinearWidthSet (𝕜 : Type u) {E : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    { r : ℝ | ∃ (Y : Type (max u v)) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y)
      (j : E →ₗᵢ[𝕜] Y), linearWidth 𝕜 (j '' S) n = r }.Nonempty :=
  ⟨_, ULift.{u} E, inferInstance, inferInstance,
    (uliftLinearIsometryEquiv 𝕜 E).toLinearIsometry, rfl⟩

/-- The absolute linear $n$-width is always nonnegative. -/
theorem absoluteLinearWidth_nonneg (𝕜 : Type u) {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    0 ≤ absoluteLinearWidth 𝕜 S n :=
  Real.sInf_nonneg <| by rintro _ ⟨Y, _, _, j, rfl⟩; exact linearWidth_nonneg 𝕜 (j '' S) n

/-- Every linear isometric embedding `j : E →ₗᵢ[𝕜] Y` with `Y : Type (max u v)` bounds
`Metric.absoluteLinearWidth 𝕜 S n` from above. -/
theorem absoluteLinearWidth_le_of_isometry {𝕜 : Type u} {E : Type v} {Y : Type (max u v)}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (j : E →ₗᵢ[𝕜] Y) (S : Set E) (n : ℕ) :
    absoluteLinearWidth 𝕜 S n ≤ linearWidth 𝕜 (j '' S) n :=
  csInf_le (bddBelow_absoluteLinearWidthSet 𝕜 S n) ⟨Y, inferInstance, inferInstance, j, rfl⟩

/-- Lower-bound characterization of `Metric.absoluteLinearWidth 𝕜 S n`. -/
theorem le_absoluteLinearWidth_iff {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} {n : ℕ} {r : ℝ} :
    r ≤ absoluteLinearWidth 𝕜 S n ↔
      ∀ (Y : Type (max u v)) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (j : E →ₗᵢ[𝕜] Y),
        r ≤ linearWidth 𝕜 (j '' S) n := by
  rw [absoluteLinearWidth_def,
    le_csInf_iff (bddBelow_absoluteLinearWidthSet 𝕜 S n) (nonempty_absoluteLinearWidthSet 𝕜 S n)]
  exact ⟨fun h Y _ _ j ↦ h _ ⟨Y, inferInstance, inferInstance, j, rfl⟩,
    by rintro h _ ⟨Y, _, _, j, rfl⟩; exact h Y j⟩

/-- Universal upper bound `Λ_n(S) ≤ λ_n(S)`. -/
theorem absoluteLinearWidth_le_linearWidth {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) (n : ℕ) :
    absoluteLinearWidth 𝕜 S n ≤ linearWidth 𝕜 S n := by
  let e := uliftLinearIsometryEquiv 𝕜 E
  calc absoluteLinearWidth 𝕜 S n
      ≤ linearWidth 𝕜 (e.toLinearIsometry '' S) n :=
        absoluteLinearWidth_le_of_isometry e.toLinearIsometry S n
    _ = linearWidth 𝕜 (e '' S) n := rfl
    _ = linearWidth 𝕜 S n := linearWidth_image_linearIsometryEquiv e S n

/-- Universal lower bound `d^n(S) ≤ Λ_n(S)` on any bounded subset `S`. -/
theorem setGelfandWidth_le_absoluteLinearWidth {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) :
    setGelfandWidth 𝕜 S n ≤ absoluteLinearWidth 𝕜 S n :=
  le_absoluteLinearWidth_iff.mpr fun _ _ _ j ↦ setGelfandWidth_le_linearWidth_isometry j hS n

@[simp]
theorem absoluteLinearWidth_empty (𝕜 : Type u) {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :
    absoluteLinearWidth 𝕜 (∅ : Set E) n = 0 :=
  le_antisymm
    ((absoluteLinearWidth_le_linearWidth (𝕜 := 𝕜) (∅ : Set E) n).trans_eq (linearWidth_empty 𝕜 n))
    (absoluteLinearWidth_nonneg 𝕜 ∅ n)

/-- On a bounded subset `S`, `Metric.absoluteLinearWidth 𝕜 S` is antitone in `n`. -/
theorem absoluteLinearWidth_antitone (𝕜 : Type u) {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    Antitone (absoluteLinearWidth 𝕜 S) := fun _ n hmn ↦
  le_absoluteLinearWidth_iff.mpr fun _ _ _ j ↦
    (absoluteLinearWidth_le_of_isometry j S n).trans
      (linearWidth_antitone 𝕜 (j.isometry.lipschitzWith.isBounded_image hS) hmn)

/-- Absolute linear $n$-width is monotone under subset inclusion when the larger set is bounded. -/
theorem absoluteLinearWidth_mono_set (𝕜 : Type u) {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂)
    (hS₂ : Bornology.IsBounded S₂) (n : ℕ) :
    absoluteLinearWidth 𝕜 S₁ n ≤ absoluteLinearWidth 𝕜 S₂ n :=
  le_absoluteLinearWidth_iff.mpr fun _ _ _ j ↦
    (absoluteLinearWidth_le_of_isometry j S₁ n).trans
      (linearWidth_mono_set (𝕜 := 𝕜) (Set.image_mono hsub)
        (j.isometry.lipschitzWith.isBounded_image hS₂) n)

/-- On a bounded subset `S`, the $0$-th absolute linear width equals
`sSup ((norm : E → ℝ) '' S)`. -/
theorem absoluteLinearWidth_zero (𝕜 : Type u) {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} (hS : Bornology.IsBounded S) :
    absoluteLinearWidth 𝕜 S 0 = sSup ((norm : E → ℝ) '' S) :=
  le_antisymm
    ((absoluteLinearWidth_le_linearWidth (𝕜 := 𝕜) S 0).trans_eq (linearWidth_zero 𝕜 hS))
    ((setGelfandWidth_zero 𝕜 hS).symm.trans_le (setGelfandWidth_le_absoluteLinearWidth hS 0))

/-- If `Module.rank 𝕜 E ≤ n`, every subset `S` has vanishing absolute linear $n$-width. -/
theorem absoluteLinearWidth_eq_zero_of_rank_le (𝕜 : Type u) {E : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (S : Set E) {n : ℕ}
    (hE : Module.rank 𝕜 E ≤ n) : absoluteLinearWidth 𝕜 S n = 0 :=
  le_antisymm
    ((absoluteLinearWidth_le_linearWidth (𝕜 := 𝕜) S n).trans_eq
      (linearWidth_eq_zero_of_rank_le 𝕜 S hE))
    (absoluteLinearWidth_nonneg 𝕜 S n)

/-- Scaling a bounded subset `S` by `c : 𝕜` scales its absolute linear $n$-width by `‖c‖`. -/
theorem absoluteLinearWidth_smul {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) {S : Set E} (hS : Bornology.IsBounded S)
    (n : ℕ) : absoluteLinearWidth 𝕜 (c • S) n = ‖c‖ * absoluteLinearWidth 𝕜 S n := by
  have hbdd_smul (a : 𝕜) {T : Set E} (hT : Bornology.IsBounded T) :
      Bornology.IsBounded (a • T) := by
    obtain ⟨C, hC⟩ := hT.subset_closedBall (0 : E)
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖a‖ * max C 0)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxC : ‖x‖ ≤ max C 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx : ‖x‖ ≤ C).trans
        (le_max_left _ _)
    simpa [Metric.mem_closedBall, dist_zero_right, norm_smul] using
      mul_le_mul_of_nonneg_left hxC (norm_nonneg a)
  have hle (a : 𝕜) {T : Set E} (hT : Bornology.IsBounded T) :
      absoluteLinearWidth 𝕜 (a • T) n ≤ ‖a‖ * absoluteLinearWidth 𝕜 T n := by
    by_cases ha : a = 0
    · subst ha; simp only [norm_zero, zero_mul]
      refine (absoluteLinearWidth_le_linearWidth (𝕜 := 𝕜) ((0 : 𝕜) • T) n).trans ?_
      exact linearWidth_le_of_forall_norm_sub_le (P := (0 : E →L[𝕜] E)) (by simp) le_rfl
        (by rintro _ ⟨x, -, rfl⟩; simp)
    · have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← div_le_iff₀' hanorm]
      refine le_absoluteLinearWidth_iff.mpr fun Y _ _ j ↦ ?_
      rw [div_le_iff₀' hanorm]
      have himg : j '' (a • T) = a • (j '' T) := by
        ext y; simp only [Set.mem_image, Set.mem_smul_set]
        exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨j x, ⟨x, hx, rfl⟩, (map_smul j a x).symm⟩,
               by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨a • x, ⟨x, hx, rfl⟩, map_smul j a x⟩⟩
      rw [← linearWidth_smul a (j.isometry.lipschitzWith.isBounded_image hT) n, ← himg]
      exact absoluteLinearWidth_le_of_isometry j (a • T) n
  refine (hle c hS).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [absoluteLinearWidth_nonneg]
  have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc ‖c‖ * absoluteLinearWidth 𝕜 S n
      = ‖c‖ * absoluteLinearWidth 𝕜 (c⁻¹ • c • S) n := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ * (‖c⁻¹‖ * absoluteLinearWidth 𝕜 (c • S) n) :=
        mul_le_mul_of_nonneg_left (hle c⁻¹ (hbdd_smul c hS)) hcnorm.le
    _ = absoluteLinearWidth 𝕜 (c • S) n := by
        rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ hcnorm.ne', one_mul]

/-- Absolute linear $n$-width is invariant under linear isometric equivalences between spaces in
the same universe. -/
theorem absoluteLinearWidth_image_linearIsometryEquiv {𝕜 : Type u} {E F : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) (S : Set E) (n : ℕ) :
    absoluteLinearWidth 𝕜 (e '' S) n = absoluteLinearWidth 𝕜 S n := by
  refine le_antisymm ?_ ?_
  · refine le_absoluteLinearWidth_iff.mpr fun Y _ _ j ↦ ?_
    have himg : (j.comp e.symm.toLinearIsometry) '' (e '' S) = j '' S := by ext y; simp
    rw [← himg]
    exact absoluteLinearWidth_le_of_isometry (j.comp e.symm.toLinearIsometry) (e '' S) n
  · refine le_absoluteLinearWidth_iff.mpr fun Y _ _ j ↦ ?_
    have himg : (j.comp e.toLinearIsometry) '' S = j '' (e '' S) := by ext y; simp
    rw [← himg]
    exact absoluteLinearWidth_le_of_isometry (j.comp e.toLinearIsometry) S n

end AbsoluteLinearWidth

/-! ### Hahn–Banach Dual-Ball Approximation and Ismagilov's Theorem -/

section HahnBanachDualBall

universe u v

private lemma absorbent_preimage_span {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hSne : S.Nonempty) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S) :
    Absorbent ℝ (Subtype.val ⁻¹' S : Set ((Submodule.span 𝕜 S).restrictScalars ℝ)) := by
  let G := (Submodule.span 𝕜 S).restrictScalars ℝ
  let S₀ : Set G := Subtype.val ⁻¹' S
  obtain ⟨x₀, hx₀⟩ := hSne
  have hzero_S : (0 : E) ∈ S := by simpa using hS_bal.smul_mem (a := (0 : 𝕜)) (by simp) hx₀
  have hS₀_bal_𝕜 : Balanced 𝕜 S₀ := by
    rw [balanced_iff_smul_mem]; intro a ha x hx; exact hS_bal.smul_mem ha hx
  have hS₀_bal_real : Balanced ℝ S₀ := by
    rw [balanced_iff_smul_mem]; intro t ht x hx
    have hsmul : (t • x : G) = (algebraMap ℝ 𝕜 t) • x :=
      Subtype.ext (algebraMap_smul 𝕜 t (x : E)).symm
    rw [hsmul]; exact hS₀_bal_𝕜.smul_mem (by simpa [RCLike.norm_ofReal] using ht) hx
  have hS₀_conv : Convex ℝ S₀ := fun x hx y hy a b ha hb hab ↦ hS_conv hx hy ha hb hab
  have hind (v : E) (hv : v ∈ Submodule.span 𝕜 S) : Absorbs ℝ S₀ {(⟨v, hv⟩ : G)} := by
    refine Submodule.span_induction (p := fun v hv ↦ Absorbs ℝ S₀ {(⟨v, hv⟩ : G)}) ?_ ?_ ?_ ?_ hv
    · intro x hx; exact hS₀_bal_real.absorbs_self.mono_right (Set.singleton_subset_iff.mpr hx)
    · exact hS₀_bal_real.absorbs_self.mono_right (Set.singleton_subset_iff.mpr hzero_S)
    · intro x y hx hy ihx ihy
      obtain ⟨r₁, _, hr₁⟩ := ihx.exists_pos
      obtain ⟨r₂, _, hr₂⟩ := ihy.exists_pos
      refine Absorbs.of_norm ⟨2 * max r₁ r₂, fun c hc ↦ Set.singleton_subset_iff.mpr ?_⟩
      have hc2 : max r₁ r₂ ≤ ‖c / 2‖ := by
        rw [norm_div, Real.norm_ofNat]; linarith [Real.norm_eq_abs c]
      obtain ⟨s₁, hs₁, eq₁⟩ := hr₁ (c / 2) ((le_max_left r₁ r₂).trans hc2) rfl
      obtain ⟨s₂, hs₂, eq₂⟩ := hr₂ (c / 2) ((le_max_right r₁ r₂).trans hc2) rfl
      refine ⟨(1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₂,
        hS₀_conv hs₁ hs₂ (by norm_num) (by norm_num) (by norm_num), Subtype.ext ?_⟩
      have h1 : (c / 2 : ℝ) • (s₁ : E) = x := congrArg Subtype.val eq₁
      have h2 : (c / 2 : ℝ) • (s₂ : E) = y := congrArg Subtype.val eq₂
      change c • ((1 / 2 : ℝ) • (s₁ : E) + (1 / 2 : ℝ) • (s₂ : E)) = x + y
      rw [smul_add, smul_smul, smul_smul]
      have hc_half : c * (1 / 2 : ℝ) = c / 2 := by ring
      rw [hc_half, h1, h2]
    · intro a x hx ihx
      by_cases ha : a = 0
      · subst ha
        have hzero_eq : (⟨(0 : 𝕜) • x, Submodule.smul_mem _ 0 hx⟩ : G) =
            (⟨0, Submodule.zero_mem _⟩ : G) := by ext; simp
        rw [hzero_eq]
        exact hS₀_bal_real.absorbs_self.mono_right (Set.singleton_subset_iff.mpr hzero_S)
      · have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
        obtain ⟨r, _, hr⟩ := ihx.exists_pos
        refine Absorbs.of_norm ⟨‖a‖ * r, fun c hc ↦ Set.singleton_subset_iff.mpr ?_⟩
        have hc₁ : r ≤ ‖c / ‖a‖‖ := by
          rw [norm_div, Real.norm_of_nonneg hanorm.le, le_div_iff₀' hanorm]; exact hc
        obtain ⟨s, hs, eqs⟩ := hr (c / ‖a‖) hc₁ rfl
        let u : 𝕜 := (algebraMap ℝ 𝕜 ‖a‖)⁻¹ * a
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hanorm,
            inv_mul_cancel₀ hanorm.ne']
        refine ⟨u • s, hS₀_bal_𝕜.smul_mem hu_norm hs, Subtype.ext ?_⟩
        have hs_eq : (c / ‖a‖ : ℝ) • (s : E) = x := congrArg Subtype.val eqs
        have han_ne : (algebraMap ℝ 𝕜 ‖a‖ : 𝕜) ≠ 0 := fun h0 ↦ by
          have := congrArg norm h0
          rw [norm_zero, RCLike.norm_ofReal, abs_of_pos hanorm] at this
          exact hanorm.ne' this
        calc (c • (u • s) : G).val
            = (algebraMap ℝ 𝕜 c) • (u • (s : E)) := (algebraMap_smul 𝕜 c _).symm
          _ = ((algebraMap ℝ 𝕜 c) * ((algebraMap ℝ 𝕜 ‖a‖)⁻¹ * a)) • (s : E) := smul_smul _ _ _
          _ = (a * algebraMap ℝ 𝕜 (c / ‖a‖)) • (s : E) := by
              congr 1; rw [map_div₀]; field_simp [han_ne]
          _ = a • x := by rw [← smul_smul, algebraMap_smul, hs_eq]
  exact fun x ↦ hind x.val x.property

/-- **Finite-Dimensional Hahn–Banach Best-Approximation Theorem on $B_{E^*}$**:
For any bounded, `𝕜`-balanced, `ℝ`-convex subset `S` of a seminormed space `E` over `ℝ` or `ℂ` and
any `n` continuous linear functionals `φ : Fin n → StrongDual 𝕜 E`, there exist bounded coefficient
functions `c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E` such that:
1. for every `ψ ∈ closedBall 0 1`, `c · ψ` minimizes `sup_{x ∈ S} ‖ψ x - ∑ i, b i * φ i x‖` over
   all `b : Fin n → 𝕜` and attains `sSup ((fun x ↦ ‖ψ.1 x‖) '' (S ∩ {x | ∀ i, φ i x = 0}))`;
2. in `NormedSpace.DualBallBoundedSpace 𝕜 E`, the worst-case approximation error of
   `x ↦ ∑ i, φ i x • c i` on `S` equals `sSup ((norm : E → ℝ) '' (S ∩ {x | ∀ i, φ i x = 0}))`. -/
theorem exists_bounded_bestApprox_dualBall {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S)
    {n : ℕ} (φ : Fin n → StrongDual 𝕜 E) :
    ∃ c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E,
      (∀ ψ : Metric.closedBall (0 : StrongDual 𝕜 E) 1,
        sSup ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, c i ψ * φ i x‖) '' S) =
          sSup ((fun x ↦ ‖ψ.val x‖) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) ∧
        ∀ b : Fin n → 𝕜,
          BddAbove ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, b i * φ i x‖) '' S) →
          sSup ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, c i ψ * φ i x‖) '' S) ≤
            sSup ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, b i * φ i x‖) '' S)) ∧
      sSup ((fun x ↦
          ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖) '' S) =
        sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨0, fun _ ↦ ⟨by simp, fun _ _ ↦ by simp⟩, by simp⟩
  obtain ⟨x₀, hx₀⟩ := hSne
  have hzero_S : (0 : E) ∈ S := by simpa using hS_bal.smul_mem (a := (0 : 𝕜)) (by simp) hx₀
  obtain ⟨C₀, hC₀⟩ := hS_bdd.subset_closedBall (0 : E)
  let R : ℝ := max C₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hS_norm (x : E) (hx : x ∈ S) : ‖x‖ ≤ R :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ hx : ‖x‖ ≤ C₀).trans
      (le_max_left _ _)
  let G := (Submodule.span 𝕜 S).restrictScalars ℝ
  let S₀ : Set G := Subtype.val ⁻¹' S
  have hS₀_bal : Balanced 𝕜 S₀ := by
    rw [balanced_iff_smul_mem]; intro a ha x hx; exact hS_bal.smul_mem ha hx
  have hS₀_conv : Convex ℝ S₀ := fun x hx y hy a b ha hb hab ↦ hS_conv hx hy ha hb hab
  have hS₀_abs : Absorbent ℝ S₀ := absorbent_preimage_span ⟨x₀, hx₀⟩ hS_bal hS_conv
  let q : Seminorm 𝕜 G := gaugeSeminorm hS₀_bal hS₀_conv hS₀_abs
  let Φ₀ : G →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun x i ↦ φ i x.val
      map_add' := fun x y ↦ by ext i; exact map_add (φ i) x.val y.val
      map_smul' := fun a x ↦ by ext i; exact map_smul (φ i) a x.val }
  let K₀ : Submodule 𝕜 G := LinearMap.ker Φ₀
  let U : Submodule 𝕜 (Fin n → 𝕜) := LinearMap.range Φ₀
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hπ_apply (u : U) : π u.val = u := LinearMap.congr_fun hπ u
  let d : ℕ := Module.finrank 𝕜 U
  let bU : Module.Basis (Fin d) 𝕜 U := Module.finBasis 𝕜 U
  choose z hz using fun j : Fin d ↦ (bU j).property
  let KS : Set E := S ∩ {x : E | ∀ i : Fin n, φ i x = 0}
  have hzero_KS : (0 : E) ∈ KS := ⟨hzero_S, fun _ ↦ by simp⟩
  have hex_coeff (ψ : Metric.closedBall (0 : StrongDual 𝕜 E) 1) :
      ∃ a : Fin n → 𝕜,
        (∀ x ∈ S, ‖ψ.val x - ∑ i : Fin n, a i * φ i x‖ ≤ sSup ((fun x : E ↦ ‖ψ.val x‖) '' KS)) ∧
        ∀ i : Fin n, ‖a i‖ ≤
          ∑ j : Fin d, ‖bU.coord j (π (Pi.single i 1))‖ * (‖(z j).val‖ + R * q (z j)) := by
    have hψ_norm : ‖ψ.val‖ ≤ 1 := mem_closedBall_zero_iff.mp ψ.property
    have hKS_ψ (x : E) (hx : x ∈ KS) : ‖ψ.val x‖ ≤ R :=
      (ψ.val.le_opNorm x).trans
        ((mul_le_mul hψ_norm (hS_norm x hx.1) (norm_nonneg x) zero_le_one).trans_eq (one_mul R))
    have hbdd_ψ : BddAbove ((fun x : E ↦ ‖ψ.val x‖) '' KS) :=
      ⟨R, by rintro _ ⟨x, hx, rfl⟩; exact hKS_ψ x hx⟩
    let Mψ : ℝ := sSup ((fun x : E ↦ ‖ψ.val x‖) '' KS)
    have hMψ_nonneg : 0 ≤ Mψ := Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)
    have hMψ_le_R : Mψ ≤ R :=
      Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hKS_ψ x hx) hR_nonneg
    let Mnn : ℝ≥0 := ⟨Mψ, hMψ_nonneg⟩
    let ψG : G →ₗ[𝕜] 𝕜 :=
      { toFun := fun x ↦ ψ.val x.val
        map_add' := fun x y ↦ map_add ψ.val x.val y.val
        map_smul' := fun a x ↦ map_smul ψ.val a x.val }
    have hdom (y : K₀) : ‖(ψG.comp K₀.subtype) y‖ ≤ (Mnn • q) y := by
      change ‖ψ.val y.val.val‖ ≤ Mψ * gauge S₀ y.val
      have hker_scale {t : ℝ} (ht : 0 < t) {s : G} (hs : s ∈ S₀) (hys : t • s = y.val) :
          s.val ∈ KS := by
        refine ⟨hs, fun i ↦ ?_⟩
        have hyi : φ i y.val.val = 0 := congrFun y.property i
        have hts : y.val.val = (algebraMap ℝ 𝕜 t) • s.val :=
          (congrArg Subtype.val hys).symm.trans (algebraMap_smul 𝕜 t s.val).symm
        rw [hts, map_smul, smul_eq_mul] at hyi
        have ht_ne : (algebraMap ℝ 𝕜 t : 𝕜) ≠ 0 := fun h0 ↦ by
          have := congrArg norm h0
          rw [norm_zero, RCLike.norm_ofReal, abs_of_pos ht] at this
          exact ht.ne' this
        exact (mul_eq_zero.mp hyi).resolve_left ht_ne
      rcases eq_or_lt_of_le hMψ_nonneg with hM0 | hMpos
      · rw [← hM0, zero_mul]
        obtain ⟨t, ht, s, hs, hys⟩ := hS₀_abs.gauge_set_nonempty (x := y.val)
        have hψs : ‖ψ.val s.val‖ ≤ 0 := hM0 ▸ le_csSup hbdd_ψ ⟨s.val, hker_scale ht hs hys, rfl⟩
        have hts : y.val.val = (algebraMap ℝ 𝕜 t) • s.val :=
          (congrArg Subtype.val hys).symm.trans (algebraMap_smul 𝕜 t s.val).symm
        rw [hts, map_smul, norm_smul]
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hψs
      · rw [← div_le_iff₀' hMpos]
        refine le_csInf hS₀_abs.gauge_set_nonempty ?_
        rintro t ⟨ht, s, hs, hys⟩
        rw [div_le_iff₀' hMpos]
        have hψs : ‖ψ.val s.val‖ ≤ Mψ := le_csSup hbdd_ψ ⟨s.val, hker_scale ht hs hys, rfl⟩
        have hts : y.val.val = (algebraMap ℝ 𝕜 t) • s.val :=
          (congrArg Subtype.val hys).symm.trans (algebraMap_smul 𝕜 t s.val).symm
        rw [hts, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos ht, mul_comm Mψ t]
        exact mul_le_mul_of_nonneg_left hψs ht.le
    obtain ⟨g, hg_ext, hg_le⟩ :=
      Module.Dual.exists_extension_of_le_seminorm K₀ (ψG.comp K₀.subtype) hdom
    let h : G →ₗ[𝕜] 𝕜 := ψG - g
    have hker_h : K₀ ≤ LinearMap.ker h := fun y hy ↦ by simp [h, hg_ext ⟨y, hy⟩]
    let L : U →ₗ[𝕜] 𝕜 := (K₀.liftQ h hker_h).comp Φ₀.quotKerEquivRange.symm.toLinearMap
    have hL_apply (x : G) : L ⟨Φ₀ x, LinearMap.mem_range_self Φ₀ x⟩ = h x := by
      have hmk : Φ₀.quotKerEquivRange (K₀.mkQ x) = ⟨Φ₀ x, LinearMap.mem_range_self Φ₀ x⟩ :=
        Subtype.ext (LinearMap.quotKerEquivRange_apply_mk Φ₀ x)
      have hsymm : Φ₀.quotKerEquivRange.symm ⟨Φ₀ x, LinearMap.mem_range_self Φ₀ x⟩ = K₀.mkQ x := by
        rw [← hmk, LinearEquiv.symm_apply_apply]
      simp [L, hsymm]
    let Ltilde : (Fin n → 𝕜) →ₗ[𝕜] 𝕜 := L.comp π
    let a : Fin n → 𝕜 := fun i ↦ Ltilde (Pi.single i 1)
    refine ⟨a, fun x hx ↦ ?_, fun i ↦ ?_⟩
    · let xG : G := ⟨x, Submodule.subset_span hx⟩
      have hsum : ∑ i : Fin n, a i * φ i x = h xG := by
        have hpi : Φ₀ xG = ∑ i : Fin n, φ i x • Pi.single i (1 : 𝕜) := by
          ext k; simp [Φ₀, xG, Finset.sum_apply, Pi.single_apply]
        calc ∑ i : Fin n, a i * φ i x
            = ∑ i : Fin n, φ i x • Ltilde (Pi.single i 1) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
          _ = Ltilde (∑ i : Fin n, φ i x • Pi.single i 1) := by rw [map_sum]; simp [map_smul]
          _ = L (π (Φ₀ xG)) := by rw [← hpi]; rfl
          _ = L ⟨Φ₀ xG, LinearMap.mem_range_self Φ₀ xG⟩ := by
              rw [hπ_apply ⟨Φ₀ xG, LinearMap.mem_range_self Φ₀ xG⟩]
          _ = h xG := hL_apply xG
      have hdiff : ψ.val x - ∑ i : Fin n, a i * φ i x = g xG := by
        rw [hsum]; change ψ.val x - (ψ.val x - g xG) = g xG; ring
      have hgx : gauge S₀ xG ≤ 1 := gauge_le_one_of_mem (s := S₀) hx
      rw [hdiff]
      exact (hg_le xG).trans ((mul_le_mul_of_nonneg_left hgx hMψ_nonneg).trans_eq (mul_one Mψ))
    · classical
      have hexp : π (Pi.single i 1) = ∑ j : Fin d, bU.coord j (π (Pi.single i 1)) • bU j :=
        (bU.sum_repr (π (Pi.single i 1))).symm
      have hai : a i = ∑ j : Fin d, bU.coord j (π (Pi.single i 1)) * L (bU j) := by
        change L (π (Pi.single i 1)) = _; rw [hexp, map_sum]; simp [map_smul, smul_eq_mul]
      rw [hai]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hLb : L (bU j) = h (z j) := by
        have hzj : (⟨Φ₀ (z j), LinearMap.mem_range_self Φ₀ (z j)⟩ : U) = bU j :=
          Subtype.ext (hz j)
        rw [← hzj, hL_apply]
      rw [hLb]
      calc ‖h (z j)‖ ≤ ‖ψ.val (z j).val‖ + ‖g (z j)‖ := norm_sub_le _ _
        _ ≤ ‖(z j).val‖ + Mψ * q (z j) := add_le_add
            ((ψ.val.le_opNorm (z j).val).trans
              ((mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg _)).trans_eq (one_mul _)))
            (hg_le (z j))
        _ ≤ ‖(z j).val‖ + R * q (z j) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hMψ_le_R (apply_nonneg q (z j)))
  choose aFun ha_approx ha_bound using hex_coeff
  let c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E := fun i ↦
    ⟨fun ψ ↦ aFun ψ i, memℓp_infty
      ⟨∑ j : Fin d, ‖bU.coord j (π (Pi.single i 1))‖ * (‖(z j).val‖ + R * q (z j)),
        by rintro _ ⟨ψ, rfl⟩; exact ha_bound ψ i⟩⟩
  have hlower_any (ψ : Metric.closedBall (0 : StrongDual 𝕜 E) 1) (b : Fin n → 𝕜)
      (hbdd : BddAbove ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, b i * φ i x‖) '' S)) :
      sSup ((fun x : E ↦ ‖ψ.val x‖) '' KS) ≤
        sSup ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, b i * φ i x‖) '' S) := by
    refine csSup_le ⟨0, 0, hzero_KS, by simp⟩ ?_
    rintro _ ⟨x, ⟨hxS, hxK⟩, rfl⟩
    have hsum0 : ∑ i : Fin n, b i * φ i x = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hxK i, mul_zero]
    calc ‖ψ.val x‖ = ‖ψ.val x - ∑ i : Fin n, b i * φ i x‖ := by rw [hsum0, sub_zero]
      _ ≤ sSup ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, b i * φ i x‖) '' S) := le_csSup hbdd ⟨x, hxS, rfl⟩
  refine ⟨c, fun ψ ↦ ?_, ?_⟩
  · have hMψ_nonneg : 0 ≤ sSup ((fun x : E ↦ ‖ψ.val x‖) '' KS) :=
      Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)
    have hbdd_c : BddAbove ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, c i ψ * φ i x‖) '' S) :=
      ⟨sSup ((fun x : E ↦ ‖ψ.val x‖) '' KS), by rintro _ ⟨x, hx, rfl⟩; exact ha_approx ψ x hx⟩
    have heq_c : sSup ((fun x ↦ ‖ψ.val x - ∑ i : Fin n, c i ψ * φ i x‖) '' S) =
        sSup ((fun x : E ↦ ‖ψ.val x‖) '' KS) :=
      le_antisymm
        (Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact ha_approx ψ x hx) hMψ_nonneg)
        (hlower_any ψ (fun i ↦ c i ψ) hbdd_c)
    exact ⟨heq_c, fun b hbdd_b ↦ heq_c.trans_le (hlower_any ψ b hbdd_b)⟩
  · have hKS_bdd : BddAbove ((norm : E → ℝ) '' KS) :=
      ⟨R, by rintro _ ⟨x, hx, rfl⟩; exact hS_norm x hx.1⟩
    have hKS_nonneg : 0 ≤ sSup ((norm : E → ℝ) '' KS) :=
      Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)
    have hpt_le (x : E) (hx : x ∈ S) :
        ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖ ≤
          sSup ((norm : E → ℝ) '' KS) := by
      refine lp.norm_le_of_forall_le hKS_nonneg fun ψ ↦ ?_
      have hval : (NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i) ψ =
          ψ.val x - ∑ i : Fin n, c i ψ * φ i x := by
        simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          NormedSpace.universalIsometricExtension_apply]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hval]
      refine (ha_approx ψ x hx).trans (Real.sSup_le ?_ hKS_nonneg)
      rintro _ ⟨y, hy, rfl⟩
      exact (ψ.val.le_opNorm y).trans
        ((mul_le_mul (mem_closedBall_zero_iff.mp ψ.property) (le_csSup hKS_bdd ⟨y, hy, rfl⟩)
          (norm_nonneg y) zero_le_one).trans_eq (one_mul _))
    refine le_antisymm
      (Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hpt_le x hx) hKS_nonneg) ?_
    have hbdd_err : BddAbove ((fun x ↦
        ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖) '' S) :=
      ⟨sSup ((norm : E → ℝ) '' KS), by rintro _ ⟨x, hx, rfl⟩; exact hpt_le x hx⟩
    refine csSup_le ⟨0, 0, hzero_KS, norm_zero⟩ ?_
    rintro _ ⟨x, ⟨hxS, hxK⟩, rfl⟩
    have hsum0 : ∑ i : Fin n, φ i x • c i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hxK i, zero_smul]
    calc ‖x‖ = ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖ := by
            rw [hsum0, sub_zero, (NormedSpace.universalIsometricExtension 𝕜 E).norm_map]
      _ ≤ sSup ((fun x ↦
            ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖) '' S) :=
          le_csSup hbdd_err ⟨x, hxS, rfl⟩

/-- Uniform-bound form of the Hahn–Banach dual-ball approximation theorem: if `‖x‖ ≤ M` (`0 ≤ M`)
on `S ∩ ⋂ i, ker (φ i)`, there exist `c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E` achieving
residual bound `M` both pointwise on `closedBall (0 : StrongDual 𝕜 E) 1` and in the supremum norm
of `NormedSpace.DualBallBoundedSpace 𝕜 E`. -/
theorem exists_bounded_dualBall_approx {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S)
    {n : ℕ} (φ : Fin n → StrongDual 𝕜 E) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ S, (∀ i : Fin n, φ i x = 0) → ‖x‖ ≤ M) :
    ∃ c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E,
      (∀ ψ : Metric.closedBall (0 : StrongDual 𝕜 E) 1, ∀ x ∈ S,
        ‖ψ.val x - ∑ i : Fin n, c i ψ * φ i x‖ ≤ M) ∧
      ∀ x ∈ S, ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖ ≤ M := by
  rcases S.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, fun _ _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩
  obtain ⟨c, -, hc_sup⟩ := exists_bounded_bestApprox_dualBall hS_bdd hS_bal hS_conv φ
  have hKS_le : sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) ≤ M :=
    Real.sSup_le (by rintro _ ⟨x, ⟨hxS, hxK⟩, rfl⟩; exact hM x hxS hxK) hM0
  obtain ⟨C₀, hC₀⟩ := hS_bdd.subset_closedBall (0 : E)
  have hyC (y : E) (hy : y ∈ S) : ‖y‖ ≤ max C₀ 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ hy : ‖y‖ ≤ C₀).trans
      (le_max_left _ _)
  have hbdd_sup : BddAbove ((fun y ↦
      ‖NormedSpace.universalIsometricExtension 𝕜 E y - ∑ i : Fin n, φ i y • c i‖) '' S) := by
    refine ⟨max C₀ 0 + ∑ i : Fin n, ‖φ i‖ * max C₀ 0 * ‖c i‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    calc ‖NormedSpace.universalIsometricExtension 𝕜 E y - ∑ i : Fin n, φ i y • c i‖
        ≤ ‖NormedSpace.universalIsometricExtension 𝕜 E y‖ + ‖∑ i : Fin n, φ i y • c i‖ :=
          norm_sub_le _ _
      _ ≤ max C₀ 0 + ∑ i : Fin n, ‖φ i‖ * max C₀ 0 * ‖c i‖ := by
          rw [(NormedSpace.universalIsometricExtension 𝕜 E).norm_map]
          refine add_le_add (hyC y hy) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right
            ((φ i).le_opNorm y |>.trans (mul_le_mul_of_nonneg_left (hyC y hy) (norm_nonneg _)))
            (norm_nonneg _)
  have hsup_bound (x : E) (hx : x ∈ S) :
      ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖ ≤ M :=
    (le_csSup hbdd_sup ⟨x, hx, rfl⟩).trans (hc_sup.trans_le hKS_le)
  refine ⟨c, fun ψ x hx ↦ ?_, hsup_bound⟩
  have hval : ψ.val x - ∑ i : Fin n, c i ψ * φ i x =
      (NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i) ψ := by
    simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_smul, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, NormedSpace.universalIsometricExtension_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hval]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ ψ).trans (hsup_bound x hx)

/-- Real-scalar specialization of `Metric.exists_bounded_dualBall_approx` assuming only convexity
and origin symmetry (`∀ x ∈ S, -x ∈ S`). -/
theorem exists_bounded_dualBall_approx_real {E : Type v} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (hS_symm : ∀ x ∈ S, -x ∈ S) {n : ℕ} (φ : Fin n → StrongDual ℝ E) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ S, (∀ i : Fin n, φ i x = 0) → ‖x‖ ≤ M) :
    ∃ c : Fin n → NormedSpace.DualBallBoundedSpace ℝ E,
      (∀ ψ : Metric.closedBall (0 : StrongDual ℝ E) 1, ∀ x ∈ S,
        ‖ψ.val x - ∑ i : Fin n, c i ψ * φ i x‖ ≤ M) ∧
      ∀ x ∈ S, ‖NormedSpace.universalIsometricExtension ℝ E x - ∑ i : Fin n, φ i x • c i‖ ≤ M :=
  exists_bounded_dualBall_approx hS_bdd ((balanced_iff_neg_mem hS_conv).mpr hS_symm) hS_conv φ
    hM0 hM

private theorem linearWidth_subspace_extension_aux {𝕜 : Type u} {E : Type v}
    {V : Type (max u v)} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (j : E →ₗᵢ[𝕜] V) {S : Set E} {n : ℕ}
    (φ : Fin n → StrongDual 𝕜 E) (extφ : Fin n → StrongDual 𝕜 V)
    (hext : ∀ i x, extφ i (j x) = φ i x) (c : Fin n → V) (W : Submodule 𝕜 V)
    (hW : W = LinearMap.range j.toLinearMap ⊔ Submodule.span 𝕜 (Set.range c))
    (jW : E →ₗᵢ[𝕜] W) (hjW : ∀ x, (jW x : V) = j x) {M : ℝ} (hM0 : 0 ≤ M)
    (hc : ∀ x ∈ S, ‖j x - ∑ i : Fin n, φ i x • c i‖ ≤ M) :
    Module.rank 𝕜 (W ⧸ LinearMap.range jW.toLinearMap) ≤ n ∧
      linearWidth 𝕜 (jW '' S) n ≤ M := by
  have hcW (i : Fin n) : c i ∈ W := hW ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  let cW : Fin n → W := fun i ↦ ⟨c i, hcW i⟩
  constructor
  · let Rj : Submodule 𝕜 W := LinearMap.range jW.toLinearMap
    let qMap : Fin n → W ⧸ Rj := fun i ↦ Rj.mkQ (cW i)
    have htop : Submodule.span 𝕜 (Set.range qMap) = ⊤ := by
      rw [Submodule.eq_top_iff']
      rintro ⟨w, hw⟩
      have hw' : w ∈ LinearMap.range j.toLinearMap ⊔ Submodule.span 𝕜 (Set.range c) := hW ▸ hw
      rcases Submodule.mem_sup.mp hw' with ⟨_, ⟨x, rfl⟩, v, hv, rfl⟩
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hv
      subst ha
      have hdecomp : (⟨j.toLinearMap x + ∑ i : Fin n, a i • c i, hw⟩ : W) =
          jW x + ∑ i : Fin n, a i • cW i := by
        apply Subtype.ext; simp [cW, hjW x]
      have hzero : Rj.mkQ (jW x) = 0 := (Submodule.Quotient.mk_eq_zero Rj).mpr ⟨x, rfl⟩
      change Rj.mkQ ⟨_, hw⟩ ∈ Submodule.span 𝕜 (Set.range qMap)
      rw [hdecomp, map_add, hzero, zero_add, map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    change Module.rank 𝕜 (W ⧸ Rj) ≤ n
    rw [← rank_top, ← htop]
    have hcard : Cardinal.mk (Set.range qMap) ≤ (n : Cardinal) := by
      simpa using Cardinal.mk_range_le_lift (f := qMap)
    exact (rank_span_le (Set.range qMap)).trans hcard
  · let ψW : Fin n → StrongDual 𝕜 W := fun i ↦ (extφ i).comp W.subtypeL
    let P : W →L[𝕜] W := ∑ i : Fin n, (ψW i).smulRight (cW i)
    refine linearWidth_le_of_forall_norm_sub_le (rank_range_sum_smulRight_le ψW cW) hM0 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hPx : (P (jW x) : V) = ∑ i : Fin n, φ i x • c i := by
      rw [sum_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, Submodule.coe_smul]
      change (extφ i (jW x : V)) • c i = φ i x • c i
      rw [hjW x, hext i x]
    change ‖(jW x : V) - (P (jW x) : V)‖ ≤ M
    rw [hjW x, hPx]
    exact hc x hx

/-- **Finite-Codimension Subspace Extension Bound**:
Given `c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E` with
`∀ x ∈ S, ‖universalIsometricExtension 𝕜 E x - ∑ i, φ i x • c i‖ ≤ M` (`0 ≤ M`), the submodule
`NormedSpace.dualBallSubspaceExtension c` enlarges `E` by codimension at most `n` and satisfies
`Metric.linearWidth 𝕜 (universalIsometricExtensionSubspace c '' S) n ≤ M`. -/
theorem linearWidth_subspace_extension_le {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} {n : ℕ}
    (φ : Fin n → StrongDual 𝕜 E) (c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hc : ∀ x ∈ S,
      ‖NormedSpace.universalIsometricExtension 𝕜 E x - ∑ i : Fin n, φ i x • c i‖ ≤ M) :
    Module.rank 𝕜 (NormedSpace.dualBallSubspaceExtension c ⧸
        LinearMap.range (NormedSpace.universalIsometricExtensionSubspace c).toLinearMap) ≤ n ∧
      linearWidth 𝕜 (NormedSpace.universalIsometricExtensionSubspace c '' S) n ≤ M :=
  linearWidth_subspace_extension_aux (NormedSpace.universalIsometricExtension 𝕜 E) φ
    (fun i ↦ NormedSpace.extendStrongDualToDualBallBounded (φ i))
    (fun i x ↦ NormedSpace.extendStrongDualToDualBallBounded_universalIsometricExtension (φ i) x)
    c (NormedSpace.dualBallSubspaceExtension c) (NormedSpace.dualBallSubspaceExtension_def c)
    (NormedSpace.universalIsometricExtensionSubspace c)
    (NormedSpace.universalIsometricExtensionSubspace_coe c) hM0 hc

/-- **Ismagilov's Theorem in the Universal Extension**:
For any bounded, `𝕜`-balanced, `ℝ`-convex subset `S` of a normed space `E` over `ℝ` or `ℂ`,
the linear $n$-width of `S` inside `NormedSpace.DualBallBoundedSpace 𝕜 E` equals its Gelfand
$n$-width `Metric.setGelfandWidth 𝕜 S n`. -/
theorem linearWidth_universalIsometricExtension_eq_setGelfandWidth {𝕜 : Type u} {E : Type v}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S)
    (n : ℕ) :
    linearWidth 𝕜 (NormedSpace.universalIsometricExtension 𝕜 E '' S) n = setGelfandWidth 𝕜 S n := by
  let j := NormedSpace.universalIsometricExtension 𝕜 E
  refine le_antisymm ?_ (setGelfandWidth_le_linearWidth_isometry j hS_bdd n)
  have hne_dual :
      { r : ℝ | ∃ φ : Fin n → StrongDual 𝕜 E,
        BddAbove ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) ∧
        sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) = r }.Nonempty := by
    obtain ⟨C₀, hC₀⟩ := hS_bdd.subset_closedBall (0 : E)
    refine ⟨_, 0, ⟨C₀, ?_⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ hx.1
  rw [setGelfandWidth_eq_sInf_strongDual S n]
  refine le_csInf hne_dual ?_
  rintro _ ⟨φ, hbdd, rfl⟩
  let M : ℝ := sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0}))
  have hM0 : 0 ≤ M := Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)
  obtain ⟨c, -, hc⟩ := exists_bounded_dualBall_approx hS_bdd hS_bal hS_conv φ hM0
    fun x hxS hxK ↦ le_csSup hbdd ⟨x, ⟨hxS, hxK⟩, rfl⟩
  let φhat : Fin n → StrongDual 𝕜 (NormedSpace.DualBallBoundedSpace 𝕜 E) :=
    fun i ↦ NormedSpace.extendStrongDualToDualBallBounded (φ i)
  let P : NormedSpace.DualBallBoundedSpace 𝕜 E →L[𝕜] NormedSpace.DualBallBoundedSpace 𝕜 E :=
    ∑ i : Fin n, (φhat i).smulRight (c i)
  refine linearWidth_le_of_forall_norm_sub_le (rank_range_sum_smulRight_le φhat c) hM0 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hPj : P (j x) = ∑ i : Fin n, φ i x • c i := by simp [P, φhat, j]
  rw [hPj]; exact hc x hx

/-- **Ismagilov's Duality Theorem** ($\Lambda_n(S) = d^n(S)$):
For any bounded, `𝕜`-balanced, `ℝ`-convex subset `S` of a normed space `E` over `ℝ` or `ℂ`, the
absolute linear $n$-width equals the Gelfand $n$-width. -/
theorem absoluteLinearWidth_eq_setGelfandWidth {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S)
    (n : ℕ) :
    absoluteLinearWidth 𝕜 S n = setGelfandWidth 𝕜 S n :=
  le_antisymm
    ((absoluteLinearWidth_le_of_isometry (NormedSpace.universalIsometricExtension 𝕜 E) S n).trans_eq
      (linearWidth_universalIsometricExtension_eq_setGelfandWidth hS_bdd hS_bal hS_conv n))
    (setGelfandWidth_le_absoluteLinearWidth hS_bdd n)

/-- The universal isometric extension `NormedSpace.universalIsometricExtension 𝕜 E` attains the
absolute linear $n$-width on every bounded, `𝕜`-balanced, `ℝ`-convex subset `S`. -/
theorem absoluteLinearWidth_eq_linearWidth_universalIsometricExtension {𝕜 : Type u} {E : Type v}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S)
    (n : ℕ) :
    absoluteLinearWidth 𝕜 S n =
      linearWidth 𝕜 (NormedSpace.universalIsometricExtension 𝕜 E '' S) n := by
  rw [absoluteLinearWidth_eq_setGelfandWidth hS_bdd hS_bal hS_conv n,
    linearWidth_universalIsometricExtension_eq_setGelfandWidth hS_bdd hS_bal hS_conv n]

/-- Universe-unrestricted optimality of `Metric.absoluteLinearWidth`: for any bounded, `𝕜`-balanced,
`ℝ`-convex subset `S` and any normed space `Y` in *any* universe `Type w` with `j : E →ₗᵢ[𝕜] Y`,
`absoluteLinearWidth 𝕜 S n ≤ linearWidth 𝕜 (j '' S) n`. -/
theorem absoluteLinearWidth_le_linearWidth_isometry {𝕜 : Type u} {E : Type v} {Y : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (j : E →ₗᵢ[𝕜] Y) {S : Set E}
    (hS_bdd : Bornology.IsBounded S) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S) (n : ℕ) :
    absoluteLinearWidth 𝕜 S n ≤ linearWidth 𝕜 (j '' S) n := by
  rw [absoluteLinearWidth_eq_setGelfandWidth hS_bdd hS_bal hS_conv n]
  exact setGelfandWidth_le_linearWidth_isometry j hS_bdd n

/-- **Finite-Dimensional Extension Attainment**:
For every `ε > 0`, there exist `n` vectors `c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E` such
that enlarging `E` inside `DualBallBoundedSpace 𝕜 E` to `NormedSpace.dualBallSubspaceExtension c`
(codimension at most `n`) achieves `linearWidth ≤ absoluteLinearWidth 𝕜 S n + ε`. -/
theorem exists_finDim_extension_linearWidth_le {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {S : Set E} (hS_bdd : Bornology.IsBounded S) (hS_bal : Balanced 𝕜 S) (hS_conv : Convex ℝ S)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin n → NormedSpace.DualBallBoundedSpace 𝕜 E,
      Module.rank 𝕜 (NormedSpace.dualBallSubspaceExtension c ⧸
          LinearMap.range (NormedSpace.universalIsometricExtensionSubspace c).toLinearMap) ≤ n ∧
        linearWidth 𝕜 (NormedSpace.universalIsometricExtensionSubspace c '' S) n ≤
          absoluteLinearWidth 𝕜 S n + ε := by
  have hne_dual :
      { r : ℝ | ∃ φ : Fin n → StrongDual 𝕜 E,
        BddAbove ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) ∧
        sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0})) = r }.Nonempty := by
    obtain ⟨C₀, hC₀⟩ := hS_bdd.subset_closedBall (0 : E)
    refine ⟨_, 0, ⟨C₀, ?_⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC₀ hx.1
  have hlt : setGelfandWidth 𝕜 S n < setGelfandWidth 𝕜 S n + ε := lt_add_of_pos_right _ hε
  rw [setGelfandWidth_eq_sInf_strongDual S n] at hlt
  obtain ⟨r, ⟨φ, hbdd, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne_dual hlt
  let M : ℝ := sSup ((norm : E → ℝ) '' (S ∩ {x : E | ∀ i : Fin n, φ i x = 0}))
  have hM0 : 0 ≤ M := Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg x)
  obtain ⟨c, -, hc⟩ := exists_bounded_dualBall_approx hS_bdd hS_bal hS_conv φ hM0
    fun x hxS hxK ↦ le_csSup hbdd ⟨x, ⟨hxS, hxK⟩, rfl⟩
  obtain ⟨hrank, hlw⟩ := linearWidth_subspace_extension_le φ c hM0 hc
  refine ⟨c, hrank, ?_⟩
  rw [absoluteLinearWidth_eq_setGelfandWidth hS_bdd hS_bal hS_conv n,
    setGelfandWidth_eq_sInf_strongDual S n]
  exact hlw.trans hr_lt.le

/-- Real-scalar form of Ismagilov's theorem inside `NormedSpace.DualBallBoundedSpace ℝ E`,
requiring only boundedness, convexity, and origin symmetry (`∀ x ∈ S, -x ∈ S`). -/
theorem linearWidth_universalIsometricExtension_eq_setGelfandWidth_real {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS_bdd : Bornology.IsBounded S)
    (hS_conv : Convex ℝ S) (hS_symm : ∀ x ∈ S, -x ∈ S) (n : ℕ) :
    linearWidth ℝ (NormedSpace.universalIsometricExtension ℝ E '' S) n = setGelfandWidth ℝ S n :=
  linearWidth_universalIsometricExtension_eq_setGelfandWidth hS_bdd
    ((balanced_iff_neg_mem hS_conv).mpr hS_symm) hS_conv n

/-- Real-scalar form of Ismagilov's duality theorem $\Lambda_n(S) = d^n(S)$, requiring only
boundedness, convexity, and origin symmetry (`∀ x ∈ S, -x ∈ S`). -/
theorem absoluteLinearWidth_eq_setGelfandWidth_real {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS_bdd : Bornology.IsBounded S)
    (hS_conv : Convex ℝ S) (hS_symm : ∀ x ∈ S, -x ∈ S) (n : ℕ) :
    absoluteLinearWidth ℝ S n = setGelfandWidth ℝ S n :=
  absoluteLinearWidth_eq_setGelfandWidth hS_bdd ((balanced_iff_neg_mem hS_conv).mpr hS_symm)
    hS_conv n

end HahnBanachDualBall

/-! ### Closed Unit-Ball Formulas and Concrete Witnesses -/

section ClosedBallAndEuclideanTwo

universe u v

/-- Over `ℝ` or `ℂ`, `Metric.absoluteLinearWidth 𝕜 (Metric.closedBall (0 : E) 1) n` equals `1`
below `Module.rank 𝕜 E` and `0` onwards. -/
theorem absoluteLinearWidth_closedBall_zero_one (𝕜 : Type u) {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (n : ℕ) :
    absoluteLinearWidth 𝕜 (Metric.closedBall (0 : E) 1) n =
      if (n : Cardinal) < Module.rank 𝕜 E then 1 else 0 :=
  le_antisymm
    ((absoluteLinearWidth_le_linearWidth (𝕜 := 𝕜) (Metric.closedBall (0 : E) 1) n).trans_eq
      (linearWidth_closedBall_zero_one 𝕜 n))
    ((setGelfandWidth_closedBall_zero_one 𝕜 n).symm.trans_le
      (setGelfandWidth_le_absoluteLinearWidth Metric.isBounded_closedBall n))

/-- Closed unit ball absolute linear $0$-width in `EuclideanSpace ℝ (Fin 2)` equals `1`. -/
theorem absoluteLinearWidth_euclideanTwo_closedBall_zero :
    absoluteLinearWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 := by
  have hrank : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  rw [absoluteLinearWidth_closedBall_zero_one, hrank]; norm_num

/-- Closed unit ball absolute linear $1$-width in `EuclideanSpace ℝ (Fin 2)` equals `1`. -/
theorem absoluteLinearWidth_euclideanTwo_closedBall_one :
    absoluteLinearWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  have hrank : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  rw [absoluteLinearWidth_closedBall_zero_one, hrank]; norm_num

/-- Closed unit ball absolute linear $2$-width in `EuclideanSpace ℝ (Fin 2)` equals `0`. -/
theorem absoluteLinearWidth_euclideanTwo_closedBall_two :
    absoluteLinearWidth ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 = 0 := by
  have hrank : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  rw [absoluteLinearWidth_closedBall_zero_one, hrank]; norm_num

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has absolute linear
$0$-width `1`. -/
theorem absoluteLinearWidth_euclideanTwo_symmSegment_zero :
    absoluteLinearWidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 0 = 1 := by
  have hbdd : Bornology.IsBounded
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset ?_
    intro x hx
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    rw [segment_eq_image'] at hx
    rcases hx with ⟨t, ht, rfl⟩
    dsimp only
    have he : ‖e₀‖ = 1 := by simp [e₀]
    have hsm : (-e₀) + t • (e₀ - (-e₀)) = (2 * t - 1) • e₀ := by module
    rw [Metric.mem_closedBall, dist_zero_right, hsm, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith [ht.1, ht.2]
  exact le_antisymm
    ((absoluteLinearWidth_le_linearWidth _ 0).trans_eq linearWidth_euclideanTwo_symmSegment_zero)
    (setGelfandWidth_euclideanTwo_symmSegment_zero.symm.trans_le
      (setGelfandWidth_le_absoluteLinearWidth hbdd 0))

/-- Symmetric unit segment `[-e₀, e₀]` in `EuclideanSpace ℝ (Fin 2)` has absolute linear
$1$-width `0`. -/
theorem absoluteLinearWidth_euclideanTwo_symmSegment_one :
    absoluteLinearWidth ℝ
      (segment ℝ (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 (1 : ℝ))) 1 = 0 :=
  le_antisymm
    ((absoluteLinearWidth_le_linearWidth _ 1).trans_eq linearWidth_euclideanTwo_symmSegment_one)
    (absoluteLinearWidth_nonneg ℝ _ 1)

end ClosedBallAndEuclideanTwo

/-! ### Three-Dimensional Euclidean Octahedron Strict-Gap Witness -/

section EuclideanThreeOctahedron

/-- The closed $\ell_1$-unit ball (regular octahedron / cross-polytope) inside three-dimensional
Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
def euclideanThreeOctahedron : Set (EuclideanSpace ℝ (Fin 3)) :=
  { x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, |x.ofLp i| ≤ 1 }

/-- Definitional formula for `Metric.euclideanThreeOctahedron`. -/
theorem euclideanThreeOctahedron_def :
    euclideanThreeOctahedron =
      { x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, |x.ofLp i| ≤ 1 } := by
  rfl

@[simp]
theorem mem_euclideanThreeOctahedron_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ euclideanThreeOctahedron ↔ ∑ i : Fin 3, |x.ofLp i| ≤ 1 := by
  rfl

private lemma euclideanThreeOctahedron_norm_le_one {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ euclideanThreeOctahedron) : ‖x‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : |x.ofLp 0| + |x.ofLp 1| + |x.ofLp 2| ≤ 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hx
  have h0 : 0 ≤ |x.ofLp 0| := abs_nonneg _
  have h1 : 0 ≤ |x.ofLp 1| := abs_nonneg _
  have h2 : 0 ≤ |x.ofLp 2| := abs_nonneg _
  have hsum_sq : (|x.ofLp 0| + |x.ofLp 1| + |x.ofLp 2|) ^ 2 ≤ 1 := by nlinarith
  have hsq : ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 ≤ 1 := by
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (x.ofLp 0), sq_abs (x.ofLp 1), sq_abs (x.ofLp 2),
      mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]
  exact Real.sqrt_le_one.mpr hsq

private lemma euclideanThreeOctahedron_isBounded :
    Bornology.IsBounded euclideanThreeOctahedron :=
  (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).subset fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using euclideanThreeOctahedron_norm_le_one hx

private lemma euclideanThreeOctahedron_convex : Convex ℝ euclideanThreeOctahedron := by
  intro x hx y hy a b ha hb hab
  rw [mem_euclideanThreeOctahedron_iff] at hx hy ⊢
  calc ∑ i : Fin 3, |(a • x + b • y).ofLp i|
      ≤ ∑ i : Fin 3, (a * |x.ofLp i| + b * |y.ofLp i|) := Finset.sum_le_sum fun i _ ↦ by
          change |a * x.ofLp i + b * y.ofLp i| ≤ a * |x.ofLp i| + b * |y.ofLp i|
          exact (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ = a * (∑ i : Fin 3, |x.ofLp i|) + b * (∑ i : Fin 3, |y.ofLp i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

private lemma euclideanThreeOctahedron_symm :
    ∀ x ∈ euclideanThreeOctahedron, -x ∈ euclideanThreeOctahedron := fun _ hx ↦ by
  simpa [mem_euclideanThreeOctahedron_iff] using hx

private lemma single_mem_euclideanThreeOctahedron (k : Fin 3) :
    EuclideanSpace.single k (1 : ℝ) ∈ euclideanThreeOctahedron := by
  rw [mem_euclideanThreeOctahedron_iff, Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The Gelfand $1$-width of `Metric.euclideanThreeOctahedron` equals `1 / Real.sqrt 2`. -/
theorem setGelfandWidth_euclideanThreeOctahedron_one :
    setGelfandWidth ℝ euclideanThreeOctahedron 1 = 1 / Real.sqrt 2 := by
  refine le_antisymm ?_ ?_
  · let sumCLM : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun x ↦ ∑ i : Fin 3, x.ofLp i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum]
        cont := continuous_finsetSum _ fun i _ ↦
          (continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous }
    let φ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ sumCLM
    refine setGelfandWidth_le_of_forall_norm_le (isClosed_iInf_ker φ) (rank_quotient_iInf_ker_le φ)
      (by positivity) fun x hx hxM ↦ ?_
    have hsum0 : x.ofLp 0 + x.ofLp 1 + x.ofLp 2 = 0 := by
      have h0 : sumCLM x = 0 := by rw [Submodule.mem_iInf] at hxM; exact hxM 0
      change ∑ i : Fin 3, x.ofLp i = 0 at h0; rw [Fin.sum_univ_three] at h0; linarith
    have hl1 : |x.ofLp 0| + |x.ofLp 1| + |x.ofLp 2| ≤ 1 := by
      simpa [mem_euclideanThreeOctahedron_iff, Fin.sum_univ_three, add_assoc] using hx
    have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 ≤ 1 / 2 := by
      rcases le_total 0 (x.ofLp 0) with h0 | h0 <;>
        rcases le_total 0 (x.ofLp 1) with h1 | h1 <;>
        rcases le_total 0 (x.ofLp 2) with h2 | h2
      all_goals simp only [abs_of_nonneg, abs_of_nonpos, *] at hl1; nlinarith
    rw [EuclideanSpace.norm_eq, one_div, ← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt
      (by simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc] using hsq)
  · rw [setGelfandWidth_eq_sInf_strongDual]
    refine le_csInf ⟨_, 0, ⟨1, by rintro _ ⟨x, hx, rfl⟩
                                  exact euclideanThreeOctahedron_norm_le_one hx.1⟩, rfl⟩ ?_
    rintro _ ⟨φ, hbdd, rfl⟩
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let a₀ : ℝ := φ 0 e₀
    let a₁ : ℝ := φ 0 e₁
    have hone_ge : 1 / Real.sqrt 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr (by norm_num))
    by_cases ha₀ : a₀ = 0
    · exact hone_ge.trans ((by simp [e₀] : (1 : ℝ) ≤ ‖e₀‖).trans (le_csSup hbdd
        ⟨e₀, ⟨single_mem_euclideanThreeOctahedron 0, fun i ↦ by fin_cases i; exact ha₀⟩, rfl⟩))
    · by_cases ha₁ : a₁ = 0
      · exact hone_ge.trans ((by simp [e₁] : (1 : ℝ) ≤ ‖e₁‖).trans (le_csSup hbdd
          ⟨e₁, ⟨single_mem_euclideanThreeOctahedron 1, fun i ↦ by fin_cases i; exact ha₁⟩, rfl⟩))
      · have hden_pos : 0 < |a₀| + |a₁| := add_pos (abs_pos.mpr ha₀) (abs_pos.mpr ha₁)
        let w : EuclideanSpace ℝ (Fin 3) :=
          (a₁ / (|a₀| + |a₁|)) • e₀ - (a₀ / (|a₀| + |a₁|)) • e₁
        have hw0 : w.ofLp 0 = a₁ / (|a₀| + |a₁|) := by simp [w, e₀, e₁]
        have hw1 : w.ofLp 1 = -(a₀ / (|a₀| + |a₁|)) := by simp [w, e₀, e₁]
        have hw2 : w.ofLp 2 = 0 := by simp [w, e₀, e₁]
        have hw_oct : w ∈ euclideanThreeOctahedron := by
          rw [mem_euclideanThreeOctahedron_iff, Fin.sum_univ_three, hw0, hw1, hw2, abs_zero,
            add_zero, abs_neg, abs_div, abs_div, abs_of_pos hden_pos, ← add_div,
            add_comm |a₁| |a₀|, div_self hden_pos.ne']
        have hw_ker : ∀ i : Fin 1, φ i w = 0 := fun i ↦ by
          fin_cases i; simp only [w, map_sub, map_smul, smul_eq_mul]
          change (a₁ / (|a₀| + |a₁|)) * a₀ - (a₀ / (|a₀| + |a₁|)) * a₁ = 0; ring
        have hw_norm : 1 / Real.sqrt 2 ≤ ‖w‖ := by
          rw [EuclideanSpace.norm_eq, one_div, ← Real.sqrt_inv]
          refine Real.sqrt_le_sqrt ?_
          simp only [Fin.sum_univ_three, hw0, hw1, hw2, Real.norm_eq_abs, sq_abs, neg_sq,
            zero_pow (by norm_num : 2 ≠ 0), add_zero]
          rw [div_pow, div_pow, ← add_div, ← one_div,
            div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (pow_pos hden_pos 2)]
          nlinarith [sq_abs a₀, sq_abs a₁, sq_nonneg (|a₀| - |a₁|)]
        exact hw_norm.trans (le_csSup hbdd ⟨w, ⟨hw_oct, hw_ker⟩, rfl⟩)

/-- By Ismagilov's theorem, the absolute linear $1$-width of `Metric.euclideanThreeOctahedron`
equals `1 / Real.sqrt 2`. -/
theorem absoluteLinearWidth_euclideanThreeOctahedron_one :
    absoluteLinearWidth ℝ euclideanThreeOctahedron 1 = 1 / Real.sqrt 2 := by
  rw [absoluteLinearWidth_eq_setGelfandWidth_real euclideanThreeOctahedron_isBounded
    euclideanThreeOctahedron_convex euclideanThreeOctahedron_symm 1,
    setGelfandWidth_euclideanThreeOctahedron_one]

/-- The intrinsic linear $1$-width of `Metric.euclideanThreeOctahedron` inside
`EuclideanSpace ℝ (Fin 3)` equals `Real.sqrt (2 / 3)`. -/
theorem linearWidth_euclideanThreeOctahedron_one :
    linearWidth ℝ euclideanThreeOctahedron 1 = Real.sqrt (2 / 3) := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k 1
  refine le_antisymm ?_ ?_
  · let sumCLM : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun x ↦ ∑ i : Fin 3, x.ofLp i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [Finset.mul_sum]
        cont := continuous_finsetSum _ fun i _ ↦
          (continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous }
    let v : EuclideanSpace ℝ (Fin 3) := (1 / 3 : ℝ) • (e 0 + e 1 + e 2)
    let φ₁ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ sumCLM
    let v₁ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ v
    let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ∑ k : Fin 1, (φ₁ k).smulRight (v₁ k)
    refine linearWidth_le_of_forall_norm_sub_le (P := P) (rank_range_sum_smulRight_le φ₁ v₁)
      (by positivity) fun x hx ↦ ?_
    have hx_decomp : x = ∑ k : Fin 3, x.ofLp k • e k := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, e]
    have hPe (k : Fin 3) : ‖e k - P (e k)‖ = Real.sqrt (2 / 3) := by
      have hsum_ek : sumCLM (e k) = 1 := by
        change ∑ i : Fin 3, (e k).ofLp i = 1
        rw [Finset.sum_eq_single k]
        · simp [e]
        · intro i _ hik; simp [e, hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hPek : P (e k) = v := by simp [P, φ₁, v₁, hsum_ek]
      rw [hPek, EuclideanSpace.norm_eq]; congr 1
      fin_cases k <;> simp [Fin.sum_univ_three, e, v, Real.norm_eq_abs] <;> norm_num
    have hsub : x - P x = ∑ k : Fin 3, x.ofLp k • (e k - P (e k)) := by
      conv_lhs => rw [hx_decomp]
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_sub]
    rw [hsub]
    calc ‖∑ k : Fin 3, x.ofLp k • (e k - P (e k))‖
        ≤ ∑ k : Fin 3, ‖x.ofLp k • (e k - P (e k))‖ := norm_sum_le _ _
      _ = (∑ k : Fin 3, |x.ofLp k|) * Real.sqrt (2 / 3) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_eq_abs, hPe k]
      _ ≤ 1 * Real.sqrt (2 / 3) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = Real.sqrt (2 / 3) := one_mul _
  · refine (le_linearWidth_iff euclideanThreeOctahedron_isBounded).mpr fun P hP ↦ ?_
    have hbdd := bddAbove_image_norm_sub_of_isBounded P euclideanThreeOctahedron_isBounded
    let RP : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.range (P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    by_cases hbot : RP = ⊥
    · have hPe0 : P (e 0) = 0 := by
        have hm : P (e 0) ∈ RP := LinearMap.mem_range_self _ _
        rwa [hbot, Submodule.mem_bot] at hm
      exact (by rw [hPe0, sub_zero, show ‖e 0‖ = 1 by simp [e]]
                exact Real.sqrt_le_one.mpr (by norm_num) : Real.sqrt (2 / 3) ≤ ‖e 0 - P (e 0)‖)
        |>.trans (norm_sub_le_linearOperatorError hbdd (single_mem_euclideanThreeOctahedron 0))
    · obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
      have hu_mem : u ∈ RP := Submodule.smul_mem _ _ hw_mem
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm),
          inv_mul_cancel₀ hwnorm.ne']
      have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) (hu_norm.symm.trans (EuclideanSpace.norm_eq u))
        rw [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
        simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc] using h1.symm
      have hspan : Submodule.span ℝ {u} = RP := by
        have hle : Submodule.span ℝ {u} ≤ RP :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
        have : Module.Finite ℝ RP := Module.Finite.of_injective RP.subtype Subtype.coe_injective
        have hfr_le : Module.finrank ℝ RP ≤ 1 := by
          rw [← Module.finrank_eq_rank] at hP; exact_mod_cast hP
        have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
        exact Submodule.eq_of_le_of_finrank_le hle
          (hfr_le.trans_eq (finrank_span_singleton hu_ne).symm)
      have hex_c (k : Fin 3) : ∃ c : ℝ, P (e k) = c • u := by
        have hm : P (e k) ∈ Submodule.span ℝ {u} := hspan.symm ▸ LinearMap.mem_range_self _ _
        rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
      choose c hc using hex_c
      have hdist_sq (k : Fin 3) : 1 - u.ofLp k ^ 2 ≤ ‖e k - P (e k)‖ ^ 2 := by
        rw [hc k, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
        have he (i k : Fin 3) : (e k).ofLp i = if i = k then 1 else 0 := by simp [e]
        simp only [Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Real.norm_eq_abs, sq_abs, he]
        fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.reduceEq]
          nlinarith [hu_sq, sq_nonneg (c 0 - u.ofLp 0)]
        · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
          nlinarith [hu_sq, sq_nonneg (c 1 - u.ofLp 1)]
        · change 1 - u.ofLp 2 ^ 2 ≤ ((if (0 : Fin 3) = 2 then 1 else 0) - c 2 * u.ofLp 0) ^ 2 +
            ((if (1 : Fin 3) = 2 then 1 else 0) - c 2 * u.ofLp 1) ^ 2 +
            ((if (2 : Fin 3) = 2 then 1 else 0) - c 2 * u.ofLp 2) ^ 2
          simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
          nlinarith [hu_sq, sq_nonneg (c 2 - u.ofLp 2)]
      by_contra! hlt
      have hsq_k (k : Fin 3) : ‖e k - P (e k)‖ ^ 2 < 2 / 3 := by
        have hk := (norm_sub_le_linearOperatorError hbdd
          (single_mem_euclideanThreeOctahedron k)).trans_lt hlt
        have h1 : ‖e k - P (e k)‖ ^ 2 < Real.sqrt (2 / 3) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hk)
        rwa [Real.sq_sqrt (by norm_num)] at h1
      linarith [hdist_sq 0, hdist_sq 1, hdist_sq 2, hsq_k 0, hsq_k 1, hsq_k 2, hu_sq]

/-- **Strict Gap Witness**: On the regular octahedron `Metric.euclideanThreeOctahedron` in
three-dimensional Euclidean space, the absolute linear $1$-width (`1 / √2`) is strictly smaller
than the intrinsic linear $1$-width (`√(2 / 3)`). -/
theorem absoluteLinearWidth_lt_linearWidth_euclideanThreeOctahedron_one :
    absoluteLinearWidth ℝ euclideanThreeOctahedron 1 <
      linearWidth ℝ euclideanThreeOctahedron 1 := by
  rw [absoluteLinearWidth_euclideanThreeOctahedron_one, linearWidth_euclideanThreeOctahedron_one,
    one_div, ← Real.sqrt_inv]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end EuclideanThreeOctahedron

end Metric
