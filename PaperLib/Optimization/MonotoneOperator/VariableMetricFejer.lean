module

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Positive Self-Adjoint Operator Cones, Vigier Convergence, and Variable-Metric Quasi-Fejér

Reusable Hilbert-space variable-metric theory for monotone inclusions and nonsmooth convex
optimization (Kato, Combettes 2001, Combettes–Vũ 2013/2014): Loewner order, $\mathcal{P}_\alpha(H)$,
Reid's inequality, and Loewner inversion; renormed Hilbert spaces $H_P$, preconditioned resolvents,
and variable-metric proximity operators; Vigier's theorem, Combettes–Vũ perturbed strong operator
convergence, and variable-metric $\phi$-quasi-Fejér weak convergence; plus nontrivial witnesses.

## Main declarations & source correspondence

-: `LoewnerLE`,
  `loewnerLE_def`, `loewnerLE_iff`, `InPosSelfAdjointCone`, `inPosSelfAdjointCone_def`,
  `inPosSelfAdjointCone_iff`, `piMetricOp`, `piMetricOp_def`, `piMetricOp_apply`, `loewnerLE_refl`,
  `loewnerLE_trans`, `loewnerLE_antisymm`, `loewnerLE_antisymm_of_isSelfAdjoint`, `LoewnerLE.smul`,
  `LoewnerLE.add`, `LoewnerLE.prod`, `LoewnerLE.piLp`, `loewnerLE_opNorm_smul_id`,
  `InPosSelfAdjointCone.smul_id_loewnerLE`, `InPosSelfAdjointCone.mono`,
  `InPosSelfAdjointCone.inner_symm`, `inPosSelfAdjointCone_id`, `InPosSelfAdjointCone.smul`,
  `InPosSelfAdjointCone.add`, `InPosSelfAdjointCone.isMetricOperator`,
  `InPosSelfAdjointCone.le_opNorm`.
-: `reid_inequality`,
  `InPosSelfAdjointCone.isUnit`, `posConeInv`, `posConeInv_def`, `posConeInv_smul_id`,
  `comp_posConeInv`, `posConeInv_comp`, `apply_posConeInv`, `posConeInv_apply_apply`,
  `isSelfAdjoint_posConeInv`, `posConeInv_posConeInv`, `metricNorm_posConeInv_apply`,
  `loewnerLE_inv_of_bounds`, `norm_sq_le_opNorm_mul_inner_posConeInv`, `opNorm_posConeInv_le`,
  `inPosSelfAdjointCone_posConeInv`.
-:
  `PosSelfAdjointOp`, `PosSelfAdjointOp.inv`, `RenormedHilbert`, `RenormedHilbert.completeSpace`,
  `isMaximalMonotone_renormed`, `isCocoercive_one_resolvent_renormed`,
  `isFirmlyNonexpansive_resolvent_renormed`, `lipschitzWith_one_resolvent_renormed`,
  `isMetricFirmlyNonexpansive_resolvent_image`, `metricNorm_resolvent_image_sub_le`,
  `resolvent_smul_image_one_eq`, `opInv_opAdd_posConeInv_eq_singleton_resolvent`,
  `resolvent_image_eq_precondResolvent`, `metricProx`, `metricProx_def`, `metricProjector`,
  `metricProjector_def`, `eq_metricProx_iff_isMinOn`, `eq_metricProx_iff_mem_subdifferential`,
  `metricProx_eq_resolvent_posConeInv_subdifferential`,
  `metricProx_posConeInv_coe_mul_eq_resolvent_subdifferential`, `metricProx_id_eq_proximalOp`,
  `metricProx_posConeInv_smul_id_eq_proximalOp`.
-:
  `combettes_scalar_recurrence`, `vigier_monotone_tendsto`, `vigier_antitone_tendsto`,
  `exists_posSelfAdjointCone_tendsto_of_loewnerLE_one_add`, `exists_posConeInv_tendsto_of_bounds`.
-
:
  `IsVarMetricQuasiFejer`, `isVarMetricQuasiFejer_def`, `isVarMetricQuasiFejer_iff`,
  `IsWeakSeqClusterPt`, `isWeakSeqClusterPt_def`, `isWeakSeqClusterPt_iff`,
  `IsVarMetricQuasiFejer.tendsto_metricNorm`, `IsVarMetricQuasiFejer.isBounded_range`,
  `IsVarMetricQuasiFejer.exists_mem_tendsto_toWeakSpace_iff_forall_isWeakSeqClusterPt`,
  `varMetric_witness_convergent`, `varMetric_witness_discontinuous_phi`,
  `varMetric_witness_cluster_pt_sharpness`.

## References

* Buris Tongnoi, *Tseng's Algorithm with Extrapolation from the Past Endowed with Variable
  Metrics and Error Terms*, arXiv:2207.11107 (2022) (source licensed under CC BY 4.0).
-/
@[expose] public section

open Bornology ContinuousLinearMap Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal
namespace MonotoneOperator
/-! ### Loewner Order, Positive Self-Adjoint Cone, Reid's Inequality, and Loewner Inversion -/

section LoewnerOrderAndCone
variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
/-- Loewner quadratic dominance relation $V \preccurlyeq U$ on continuous linear operators:
$\langle V x, x \rangle \le \langle U x, x \rangle$ for all $x \in H$. -/
def LoewnerLE (V U : H →L[ℝ] H) : Prop := ∀ x : H, ⟪V x, x⟫_ℝ ≤ ⟪U x, x⟫_ℝ
/-- Definitional unfolding of `MonotoneOperator.LoewnerLE`. -/
theorem loewnerLE_def (V U : H →L[ℝ] H) : LoewnerLE V U = (∀ x : H, ⟪V x, x⟫_ℝ ≤ ⟪U x, x⟫_ℝ) := rfl
/-- Unfolding characterization of `MonotoneOperator.LoewnerLE`. -/
@[simp, grind =] theorem loewnerLE_iff {V U : H →L[ℝ] H} :
    LoewnerLE V U ↔ ∀ x : H, ⟪V x, x⟫_ℝ ≤ ⟪U x, x⟫_ℝ := Iff.rfl
/-- `LoewnerLE` is reflexive on `H →L[ℝ] H`. -/
theorem loewnerLE_refl (U : H →L[ℝ] H) : LoewnerLE U U := fun _ ↦ le_rfl
/-- `LoewnerLE` is transitive on `H →L[ℝ] H`. -/
theorem loewnerLE_trans {W V U : H →L[ℝ] H} (hWV : LoewnerLE W V) (hVU : LoewnerLE V U) :
    LoewnerLE W U := fun x ↦ (hWV x).trans (hVU x)
/-- Antisymmetry of `LoewnerLE` on symmetric operators (hence on self-adjoint operators). -/
theorem loewnerLE_antisymm {V U : H →L[ℝ] H} (hV : V.toLinearMap.IsSymmetric)
    (hU : U.toLinearMap.IsSymmetric) (hVU : LoewnerLE V U) (hUV : LoewnerLE U V) : V = U := by
  have hsym : (U - V).toLinearMap.IsSymmetric := fun x y ↦ by
    simp only [toLinearMap_sub, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hU x y,
      hV x y]
  have h0 : ∀ x : H, ⟪(U - V).toLinearMap x, x⟫_ℝ = 0 := fun x ↦ by
    have hle : ⟪U x, x⟫_ℝ ≤ ⟪V x, x⟫_ℝ := hUV x; have hge : ⟪V x, x⟫_ℝ ≤ ⟪U x, x⟫_ℝ := hVU x
    change ⟪U x - V x, x⟫_ℝ = 0; rw [inner_sub_left]; linarith
  exact (sub_eq_zero.mp (ContinuousLinearMap.coe_inj.mp (hsym.inner_map_self_eq_zero.mp h0))).symm
/-- Antisymmetry of `LoewnerLE` for `IsSelfAdjoint` operators on a Hilbert space. -/
theorem loewnerLE_antisymm_of_isSelfAdjoint [CompleteSpace H] {V U : H →L[ℝ] H}
    (hV : IsSelfAdjoint V) (hU : IsSelfAdjoint U) (hVU : LoewnerLE V U) (hUV : LoewnerLE U V) :
    V = U := loewnerLE_antisymm hV.isSymmetric hU.isSymmetric hVU hUV
/-- `LoewnerLE` is preserved under multiplication by nonnegative scalars. -/
theorem LoewnerLE.smul {c : ℝ} (hc : 0 ≤ c) {V U : H →L[ℝ] H} (hVU : LoewnerLE V U) :
    LoewnerLE (c • V) (c • U) := fun x ↦ by
  simp only [smul_apply, real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (hVU x) hc
/-- `LoewnerLE` is preserved under operator addition. -/
theorem LoewnerLE.add {V₁ U₁ V₂ U₂ : H →L[ℝ] H} (h₁ : LoewnerLE V₁ U₁) (h₂ : LoewnerLE V₂ U₂) :
    LoewnerLE (V₁ + V₂) (U₁ + U₂) := fun x ↦ by
  simp only [add_apply, inner_add_left]; exact add_le_add (h₁ x) (h₂ x)
/-- Block-diagonal product `prodMetricOp` preserves `LoewnerLE` on `WithLp 2 (H₁ × H₂)`. -/
theorem LoewnerLE.prod {V₁ U₁ : H₁ →L[ℝ] H₁} {V₂ U₂ : H₂ →L[ℝ] H₂}
    (h₁ : LoewnerLE V₁ U₁) (h₂ : LoewnerLE V₂ U₂) :
    LoewnerLE (prodMetricOp V₁ V₂) (prodMetricOp U₁ U₂) := fun x ↦ by
  simp only [WithLp.prod_inner_apply, prodMetricOp_apply]
  exact add_le_add (h₁ x.ofLp.1) (h₂ x.ofLp.2)
/-- Block-diagonal continuous linear operator on the $L^2$-product `PiLp 2 G`. -/
def piMetricOp {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    (M : ∀ i, G i →L[ℝ] G i) : PiLp 2 G →L[ℝ] PiLp 2 G :=
  (PiLp.continuousLinearEquiv 2 ℝ G).symm.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.piMap M).comp (PiLp.continuousLinearEquiv 2 ℝ G).toContinuousLinearMap
/-- Definitional unfolding of `MonotoneOperator.piMetricOp`. -/
theorem piMetricOp_def {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] (M : ∀ i, G i →L[ℝ] G i) :
    piMetricOp M = (PiLp.continuousLinearEquiv 2 ℝ G).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.piMap M).comp
        (PiLp.continuousLinearEquiv 2 ℝ G).toContinuousLinearMap) := rfl
/-- Coordinatewise evaluation of `MonotoneOperator.piMetricOp`. -/
@[simp, grind =] theorem piMetricOp_apply {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    (M : ∀ i, G i →L[ℝ] G i) (x : PiLp 2 G) (i : ι) : piMetricOp M x i = M i (x i) := rfl
/-- Finite $L^2$-block-diagonal product `piMetricOp` preserves `LoewnerLE`. -/
theorem LoewnerLE.piLp {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    {V U : ∀ i, G i →L[ℝ] G i} (hVU : ∀ i, LoewnerLE (V i) (U i)) :
    LoewnerLE (piMetricOp V) (piMetricOp U) := fun x ↦ by
  simp only [PiLp.inner_apply, piMetricOp_apply]; exact Finset.sum_le_sum fun i _ ↦ hVU i (x i)
/-- The positive self-adjoint cone $\mathcal{P}_\alpha(H)$: self-adjoint continuous linear
operators $U : H \to_L H$ satisfying $\alpha \|x\|^2 \le \langle U x, x \rangle$ for all $x \in H$.
-/
def InPosSelfAdjointCone [CompleteSpace H] (α : ℝ) (U : H →L[ℝ] H) : Prop :=
  IsSelfAdjoint U ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪U x, x⟫_ℝ
/-- Definitional unfolding of `MonotoneOperator.InPosSelfAdjointCone`. -/
theorem inPosSelfAdjointCone_def [CompleteSpace H] (α : ℝ) (U : H →L[ℝ] H) :
    InPosSelfAdjointCone α U = (IsSelfAdjoint U ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪U x, x⟫_ℝ) := rfl
/-- Unfolding characterization of `MonotoneOperator.InPosSelfAdjointCone`. -/
@[simp, grind =] theorem inPosSelfAdjointCone_iff [CompleteSpace H] {α : ℝ} {U : H →L[ℝ] H} :
    InPosSelfAdjointCone α U ↔ IsSelfAdjoint U ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ⟪U x, x⟫_ℝ := Iff.rfl
/-- Every continuous linear operator satisfies `U ≼ ‖U‖ • id`. -/
theorem loewnerLE_opNorm_smul_id (U : H →L[ℝ] H) :
    LoewnerLE U (‖U‖ • ContinuousLinearMap.id ℝ H) := fun x ↦ by
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  calc ⟪U x, x⟫_ℝ ≤ ‖U x‖ * ‖x‖ := real_inner_le_norm (U x) x
    _ ≤ (‖U‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (U.le_opNorm x) (norm_nonneg x)
    _ = ‖U‖ * ‖x‖ ^ 2 := by ring
/-- The inverse $U^{-1} = \mathrm{Ring.inverse}(U)$ of a continuous linear operator on $H$,
coinciding with the true continuous linear inverse whenever $U \in \mathcal{P}_\alpha(H)$
($\alpha > 0$). -/
noncomputable def posConeInv (U : H →L[ℝ] H) : H →L[ℝ] H := Ring.inverse U
/-- Definitional unfolding of `MonotoneOperator.posConeInv`. -/
theorem posConeInv_def (U : H →L[ℝ] H) : posConeInv U = Ring.inverse U := rfl
/-- `posConeInv (c • ContinuousLinearMap.id ℝ H) = c⁻¹ • ContinuousLinearMap.id ℝ H` for `c ≠ 0`. -/
@[simp] theorem posConeInv_smul_id {c : ℝ} (hc : c ≠ 0) :
    posConeInv (c • ContinuousLinearMap.id ℝ H) = c⁻¹ • ContinuousLinearMap.id ℝ H := by
  let u : (H →L[ℝ] H)ˣ := ⟨c • ContinuousLinearMap.id ℝ H, c⁻¹ • ContinuousLinearMap.id ℝ H,
    by ext x; simp [smul_smul, hc], by ext x; simp [smul_smul, hc]⟩
  rw [posConeInv_def, show c • ContinuousLinearMap.id ℝ H = (u : H →L[ℝ] H) from rfl,
    Ring.inverse_unit]
  rfl

section ConeAndInversion
variable [CompleteSpace H]
/-- Any operator `U` in `InPosSelfAdjointCone α` satisfies `LoewnerLE (α • id) U`. -/
theorem InPosSelfAdjointCone.smul_id_loewnerLE {α : ℝ} {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) : LoewnerLE (α • ContinuousLinearMap.id ℝ H) U := fun x ↦ by
  simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq] using hU.2 x
/-- Monotonicity of `InPosSelfAdjointCone` in the coercivity parameter $\alpha$. -/
theorem InPosSelfAdjointCone.mono {α β : ℝ} (hβα : β ≤ α) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) : InPosSelfAdjointCone β U :=
  ⟨hU.1, fun x ↦ (mul_le_mul_of_nonneg_right hβα (sq_nonneg ‖x‖)).trans (hU.2 x)⟩
/-- Every operator in `InPosSelfAdjointCone α` is symmetric in the inner product:
$\langle U x, y \rangle = \langle x, U y \rangle$. -/
theorem InPosSelfAdjointCone.inner_symm {α : ℝ} {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) (x y : H) : ⟪U x, y⟫_ℝ = ⟪x, U y⟫_ℝ := hU.1.isSymmetric x y
/-- The identity operator belongs to `InPosSelfAdjointCone 1`. -/
theorem inPosSelfAdjointCone_id : InPosSelfAdjointCone 1 (ContinuousLinearMap.id ℝ H) :=
  ⟨(LinearMap.IsSymmetric.id (𝕜 := ℝ) (E := H)).isSelfAdjoint, fun _ ↦ by simp⟩
/-- Positive scalar multiplication preserves `InPosSelfAdjointCone`. -/
theorem InPosSelfAdjointCone.smul {α c : ℝ} (hc : 0 ≤ c) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) : InPosSelfAdjointCone (c * α) (c • U) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · change star (c • U) = c • U; rw [star_smul, star_trivial, hU.1.star_eq]
  · simp only [smul_apply, real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hU.2 x) hc
/-- Addition preserves `InPosSelfAdjointCone`. -/
theorem InPosSelfAdjointCone.add {α β : ℝ} {U V : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) (hV : InPosSelfAdjointCone β V) :
    InPosSelfAdjointCone (α + β) (U + V) := by
  refine ⟨hU.1.add hV.1, fun x ↦ ?_⟩
  simp only [add_apply, inner_add_left, add_mul]; exact add_le_add (hU.2 x) (hV.2 x)
/-- An operator `U` satisfying `InPosSelfAdjointCone α U` with `0 < α` and `‖U‖ ≤ μ` is a metric
operator with spectral bounds `(α, max α μ)`. -/
theorem InPosSelfAdjointCone.isMetricOperator {α μ : ℝ} (hα : 0 < α)
    {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U) (hμ : ‖U‖ ≤ μ) :
    IsMetricOperator U α (max α μ) := by
  refine ⟨hU.1.isSymmetric, hα, fun x ↦ by rw [real_inner_comm]; exact hU.2 x, fun x ↦ ?_⟩
  rw [real_inner_comm]
  have h1 : ⟪U x, x⟫_ℝ ≤ ‖U‖ * ‖x‖ ^ 2 := by
    simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] using loewnerLE_opNorm_smul_id U x
  exact h1.trans (mul_le_mul_of_nonneg_right (hμ.trans (le_max_right α μ)) (sq_nonneg ‖x‖))
/-- On a nontrivial Hilbert space, `InPosSelfAdjointCone α U` implies `α ≤ ‖U‖`. -/
theorem InPosSelfAdjointCone.le_opNorm [Nontrivial H] {α : ℝ} {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) : α ≤ ‖U‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hup := loewnerLE_opNorm_smul_id U v
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hup
  exact le_of_mul_le_mul_right ((hU.2 v).trans hup) (sq_pos_of_pos (norm_pos_iff.mpr hv))
private lemma pos_op_norm_sq_le_mul_inner {S : H →L[ℝ] H} (hS_sa : IsSelfAdjoint S)
    (hS_nn : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℝ) {C : ℝ}
    (hC : ∀ x : H, ⟪S x, x⟫_ℝ ≤ C * ‖x‖ ^ 2) (x : H) :
    ‖S x‖ ^ 2 ≤ C * ⟪S x, x⟫_ℝ := by
  by_cases hSx : S x = 0
  · simp [hSx]
  · have hpos : 0 < ‖S x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hSx)
    have hS : S.IsPositive := (ContinuousLinearMap.isPositive_iff' S).mpr ⟨hS_sa, hS_nn⟩
    have hsym : ⟪S (S x), x⟫_ℝ = ⟪S x, S x⟫_ℝ := by
      rw [hS.inner_left_eq_inner_right (S x) x, real_inner_comm]
    have hquad : ∀ t : ℝ, 0 ≤ ⟪S (S x), S x⟫_ℝ * (t * t) +
        2 * ⟪S x, S x⟫_ℝ * t + ⟪S x, x⟫_ℝ := fun t ↦ by
      have h0 := hS_nn (x + t • S x)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, hsym] at h0
      linarith
    have hd := discrim_le_zero hquad
    rw [discrim, real_inner_self_eq_norm_sq] at hd
    have hcs_xx : (‖S x‖ ^ 2) ^ 2 ≤ ⟪S x, x⟫_ℝ * ⟪S (S x), S x⟫_ℝ := by nlinarith
    have hmul : ‖S x‖ ^ 2 * ‖S x‖ ^ 2 ≤ (C * ⟪S x, x⟫_ℝ) * ‖S x‖ ^ 2 := by
      calc ‖S x‖ ^ 2 * ‖S x‖ ^ 2 = (‖S x‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ ⟪S x, x⟫_ℝ * ⟪S (S x), S x⟫_ℝ := hcs_xx
        _ ≤ ⟪S x, x⟫_ℝ * (C * ‖S x‖ ^ 2) := mul_le_mul_of_nonneg_left (hC (S x)) (hS_nn x)
        _ = (C * ⟪S x, x⟫_ℝ) * ‖S x‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul hpos
/-- **Reid's inequality** for positive self-adjoint operators: if $S : H \to_L H$ is self-adjoint
and satisfies $\langle S x, x \rangle \ge 0$ for all $x \in H$, then
$\|S x\|^2 \le \|S\| \langle S x, x \rangle$ for all $x \in H$. -/
theorem reid_inequality {S : H →L[ℝ] H} (hS_sa : IsSelfAdjoint S)
    (hS_pos : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℝ) (x : H) : ‖S x‖ ^ 2 ≤ ‖S‖ * ⟪S x, x⟫_ℝ :=
  pos_op_norm_sq_le_mul_inner hS_sa hS_pos
    (fun y ↦ by
      simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] using loewnerLE_opNorm_smul_id S y) x
/-- Every operator in `InPosSelfAdjointCone α` with `0 < α` on a Hilbert space is a unit in
`H →L[ℝ] H`. -/
theorem InPosSelfAdjointCone.isUnit {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) : IsUnit U := by
  let e := (hU.isMetricOperator hα (le_refl ‖U‖)).toContinuousLinearEquiv
  exact ⟨⟨U, e.symm.toContinuousLinearMap,
    by ext x; exact e.apply_symm_apply x, by ext x; exact e.symm_apply_apply x⟩, rfl⟩
/-- Right inverse identity $U \circ U^{-1} = \mathrm{Id}$ for `U ∈ InPosSelfAdjointCone α` with
`0 < α`. -/
theorem comp_posConeInv {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U) :
    U.comp (posConeInv U) = ContinuousLinearMap.id ℝ H := by
  rw [posConeInv_def, ← ContinuousLinearMap.mul_def]; exact Ring.mul_inverse_cancel U (hU.isUnit hα)
/-- Left inverse identity $U^{-1} \circ U = \mathrm{Id}$ for `U ∈ InPosSelfAdjointCone α` with
`0 < α`. -/
theorem posConeInv_comp {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U) :
    (posConeInv U).comp U = ContinuousLinearMap.id ℝ H := by
  rw [posConeInv_def, ← ContinuousLinearMap.mul_def]; exact Ring.inverse_mul_cancel U (hU.isUnit hα)
/-- Pointwise right inverse identity $U(U^{-1} x) = x$. -/
theorem apply_posConeInv {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H} (hU : InPosSelfAdjointCone α U)
    (x : H) : U (posConeInv U x) = x := DFunLike.congr_fun (comp_posConeInv hα hU) x
/-- Pointwise left inverse identity $U^{-1}(U x) = x$. -/
theorem posConeInv_apply_apply {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) (x : H) : posConeInv U (U x) = x :=
  DFunLike.congr_fun (posConeInv_comp hα hU) x
/-- `posConeInv U` is self-adjoint whenever `U` is self-adjoint. -/
theorem isSelfAdjoint_posConeInv {U : H →L[ℝ] H} (hU : IsSelfAdjoint U) :
    IsSelfAdjoint (posConeInv U) := by
  rw [posConeInv_def, isSelfAdjoint_iff, ← Ring.inverse_star, hU.star_eq]
/-- Involution law `(posConeInv (posConeInv U)) = U` for `U ∈ InPosSelfAdjointCone α` (`0 < α`). -/
theorem posConeInv_posConeInv {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) : posConeInv (posConeInv U) = U :=
  Ring.inverse_inverse (hU.isUnit hα)
/-- Weighted-norm duality identity $\|U x\|_{U^{-1}} = \|x\|_U$. -/
theorem metricNorm_posConeInv_apply {α : ℝ} (hα : 0 < α) {U : H →L[ℝ] H}
    (hU : InPosSelfAdjointCone α U) (x : H) :
    metricNorm (posConeInv U) (U x) = metricNorm U x := by
  rw [metricNorm_def, metricNorm_def, posConeInv_apply_apply hα hU x, real_inner_comm]
private lemma loewnerLE_posConeInv_of_loewnerLE {α : ℝ} (hα : 0 < α) {A B : H →L[ℝ] H}
    (hB : InPosSelfAdjointCone α B) (hA_sa : IsSelfAdjoint A) (hBA : LoewnerLE B A) :
    LoewnerLE (posConeInv A) (posConeInv B) := by
  have hA : InPosSelfAdjointCone α A := ⟨hA_sa, fun x ↦ (hB.2 x).trans (hBA x)⟩
  intro x
  let u : H := posConeInv B x; let v : H := posConeInv A x
  have hBu : B u = x := apply_posConeInv hα hB x
  have hAv : A v = x := apply_posConeInv hα hA x
  have hBvu : ⟪B v, u⟫_ℝ = ⟪v, x⟫_ℝ := by rw [hB.inner_symm v u, hBu]
  have hid : ⟪B (u - v), u - v⟫_ℝ + ⟪(A - B) v, v⟫_ℝ = ⟪u, x⟫_ℝ - ⟪v, x⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, sub_apply, inner_sub_left,
      hBu, hAv, real_inner_comm u x, real_inner_comm v x, hBvu]; ring
  have h1 : 0 ≤ ⟪B (u - v), u - v⟫_ℝ := (mul_nonneg hα.le (sq_nonneg ‖u - v‖)).trans (hB.2 _)
  have h2 : 0 ≤ ⟪(A - B) v, v⟫_ℝ := by rw [sub_apply, inner_sub_left, sub_nonneg]; exact hBA v
  have hdiff : 0 ≤ ⟪u, x⟫_ℝ - ⟪v, x⟫_ℝ := hid ▸ add_nonneg h1 h2
  change ⟪v, x⟫_ℝ ≤ ⟪u, x⟫_ℝ; linarith
/-- **Loewner inversion theorem (i)**: if $0 < \alpha$, $0 < \mu$, and self-adjoint operators
$A, B : H \to_L H$ satisfy $\alpha I \preccurlyeq B \preccurlyeq A \preccurlyeq \mu I$, then
$\mu^{-1} I \preccurlyeq A^{-1} \preccurlyeq B^{-1} \preccurlyeq \alpha^{-1} I$. -/
theorem loewnerLE_inv_of_bounds {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {A B : H →L[ℝ] H}
    (hA_sa : IsSelfAdjoint A) (hB_sa : IsSelfAdjoint B)
    (hαB : LoewnerLE (α • ContinuousLinearMap.id ℝ H) B) (hBA : LoewnerLE B A)
    (hAμ : LoewnerLE A (μ • ContinuousLinearMap.id ℝ H)) :
    LoewnerLE (μ⁻¹ • ContinuousLinearMap.id ℝ H) (posConeInv A) ∧
      LoewnerLE (posConeInv A) (posConeInv B) ∧
      LoewnerLE (posConeInv B) (α⁻¹ • ContinuousLinearMap.id ℝ H) := by
  have hα_cone : InPosSelfAdjointCone α (α • ContinuousLinearMap.id ℝ H) :=
    (inPosSelfAdjointCone_id (H := H)).smul hα.le |>.mono (by rw [mul_one])
  have hB_cone : InPosSelfAdjointCone α B := ⟨hB_sa, fun x ↦ by
    simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] using hαB x⟩
  have hA_cone : InPosSelfAdjointCone α A := ⟨hA_sa, fun x ↦ (hB_cone.2 x).trans (hBA x)⟩
  have hμ_sa : IsSelfAdjoint (μ • ContinuousLinearMap.id ℝ H) :=
    (inPosSelfAdjointCone_id (H := H)).smul hμ.le |>.1
  exact ⟨posConeInv_smul_id (H := H) hμ.ne' ▸
      loewnerLE_posConeInv_of_loewnerLE hα hA_cone hμ_sa hAμ,
    loewnerLE_posConeInv_of_loewnerLE hα hB_cone hA_sa hBA,
    posConeInv_smul_id (H := H) hα.ne' ▸
      loewnerLE_posConeInv_of_loewnerLE hα hα_cone hB_sa hαB⟩
/-- **Loewner inversion theorem (ii)**: if $0 < \alpha$ and $A \in \mathcal{P}_\alpha(H)$, then
$\|A\|^{-1} \|x\|^2 \le \langle A^{-1} x, x \rangle$ for every $x \in H$. -/
theorem norm_sq_le_opNorm_mul_inner_posConeInv {α : ℝ} (hα : 0 < α) {A : H →L[ℝ] H}
    (hA : InPosSelfAdjointCone α A) (x : H) : ‖A‖⁻¹ * ‖x‖ ^ 2 ≤ ⟪posConeInv A x, x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · have : Nontrivial H := ⟨⟨x, 0, hx⟩⟩
    have hreid := reid_inequality hA.1 (fun y ↦
      (mul_nonneg hα.le (sq_nonneg ‖y‖)).trans (hA.2 y)) (posConeInv A x)
    rw [apply_posConeInv hα hA x, real_inner_comm] at hreid
    exact (inv_mul_le_iff₀ (hα.trans_le hA.le_opNorm)).mpr hreid
/-- **Loewner inversion theorem (iii, norm bound)**: if $0 < \alpha$ and
$A \in \mathcal{P}_\alpha(H)$, then $\|A^{-1}\| \le \alpha^{-1}$. -/
theorem opNorm_posConeInv_le {α : ℝ} (hα : 0 < α) {A : H →L[ℝ] H}
    (hA : InPosSelfAdjointCone α A) : ‖posConeInv A‖ ≤ α⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun x ↦ ?_
  set v : H := posConeInv A x
  have h1 : α * ‖v‖ ^ 2 ≤ ‖x‖ * ‖v‖ :=
    (hA.2 v).trans ((apply_posConeInv hα hA x).symm ▸ real_inner_le_norm x v)
  by_cases hv : v = 0
  · simp [v, hv, mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg x)]
  · exact (le_inv_mul_iff₀ hα).mpr (le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hv))
/-- **Loewner inversion theorem (iii, cone membership)**: if $0 < \alpha$, $0 < \mu$, and
$A \in \mathcal{P}_\alpha(H)$ satisfies $A \preccurlyeq \mu I$, then
$A^{-1} \in \mathcal{P}_{\mu^{-1}}(H)$. -/
theorem inPosSelfAdjointCone_posConeInv {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) {A : H →L[ℝ] H}
    (hA : InPosSelfAdjointCone α A) (hAμ : LoewnerLE A (μ • ContinuousLinearMap.id ℝ H)) :
    InPosSelfAdjointCone μ⁻¹ (posConeInv A) := by
  refine ⟨isSelfAdjoint_posConeInv hA.1, fun x ↦ ?_⟩
  simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq] using
    (loewnerLE_inv_of_bounds hα hμ hA.1 hA.1 hA.smul_id_loewnerLE (loewnerLE_refl A) hAμ).1 x

end ConeAndInversion
end LoewnerOrderAndCone
/-! ### Renormed Hilbert Space, Preconditioned Resolvents, and Variable-Metric Proximity -/

section RenormedHilbertAndProx
/-- A bounded positive-definite self-adjoint operator $P \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$)
on a real Hilbert space $H$, inducing the $P$-weighted Hilbert norm and inner product. -/
@[ext]
structure PosSelfAdjointOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  /-- The underlying continuous linear operator on $H$. -/
  op : H →L[ℝ] H
  /-- Uniform coercivity lower bound $\alpha > 0$. -/
  α : ℝ
  /-- Positivity of the coercivity bound $\alpha > 0$. -/
  α_pos : 0 < α
  /-- Membership of `op` in $\mathcal{P}_\alpha(H)$. -/
  inCone : InPosSelfAdjointCone α op
/-- Self-adjointness of the underlying operator of a `PosSelfAdjointOp`. -/
theorem PosSelfAdjointOp.isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : PosSelfAdjointOp H) : IsSelfAdjoint P.op :=
  P.inCone.1
/-- Lower quadratic bound for a bundled `PosSelfAdjointOp`. -/
theorem PosSelfAdjointOp.lower_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : PosSelfAdjointOp H) (x : H) : P.α * ‖x‖ ^ 2 ≤ ⟪P.op x, x⟫_ℝ :=
  P.inCone.2 x
/-- The metric-operator interpretation of `P : PosSelfAdjointOp H` with spectral bounds
`(P.α, max P.α ‖P.op‖)`. -/
theorem PosSelfAdjointOp.isMetricOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : PosSelfAdjointOp H) :
    IsMetricOperator P.op P.α (max P.α ‖P.op‖) :=
  P.inCone.isMetricOperator P.α_pos (le_refl ‖P.op‖)
/-- The inverse `PosSelfAdjointOp` $P^{-1} \in \mathcal{P}_{\beta}(H)$ with
$\beta = \max(\alpha, \|P\|)^{-1} > 0$ on a complete Hilbert space. -/
noncomputable def PosSelfAdjointOp.inv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : PosSelfAdjointOp H) : PosSelfAdjointOp H where
  op := posConeInv P.op
  α := (max P.α ‖P.op‖)⁻¹
  α_pos := inv_pos.mpr (lt_max_of_lt_left P.α_pos)
  inCone := inPosSelfAdjointCone_posConeInv P.α_pos (lt_max_of_lt_left P.α_pos) P.inCone fun x ↦ by
    have h1 := loewnerLE_opNorm_smul_id P.op x
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right P.α ‖P.op‖) (sq_nonneg ‖x‖))
/-- Definitional unfolding of `(PosSelfAdjointOp.inv P).op`. -/
theorem PosSelfAdjointOp.inv_op_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : PosSelfAdjointOp H) : P.inv.op = posConeInv P.op := rfl
/-- Renormed Hilbert space $H_P$ carrying the $P$-weighted inner product
$\langle x, y \rangle_P = \langle x, P y \rangle$ and norm $\|x\|_P = \langle x, P x \rangle^{1/2}$.
-/
@[ext]
structure RenormedHilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : PosSelfAdjointOp H) where
  /-- Constructor wrapping a vector of $H$ inside the renormed Hilbert space $H_P$. -/
  ofBase ::
  /-- Coercion back to the underlying Hilbert space $H$. -/
  toBase : H

section RenormedInstances
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : PosSelfAdjointOp H)
/-- Underlying bijection `RenormedHilbert P ≃ H`. -/
def RenormedHilbert.baseEquiv : RenormedHilbert P ≃ H :=
  ⟨RenormedHilbert.toBase, RenormedHilbert.ofBase, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance : AddCommGroup (RenormedHilbert P) := (RenormedHilbert.baseEquiv P).addCommGroup
instance : SMul ℝ (RenormedHilbert P) := (RenormedHilbert.baseEquiv P).smul ℝ
/-- Additive equivalence `RenormedHilbert P ≃+ H`. -/
def RenormedHilbert.baseAddEquiv : RenormedHilbert P ≃+ H := (RenormedHilbert.baseEquiv P).addEquiv
instance : Module ℝ (RenormedHilbert P) := (RenormedHilbert.baseAddEquiv P).module ℝ
@[simp] theorem RenormedHilbert.toBase_zero : (0 : RenormedHilbert P).toBase = 0 := rfl
@[simp] theorem RenormedHilbert.toBase_add (x y : RenormedHilbert P) :
    (x + y).toBase = x.toBase + y.toBase := rfl
@[simp] theorem RenormedHilbert.toBase_neg (x : RenormedHilbert P) :
    (-x).toBase = -x.toBase := rfl
@[simp] theorem RenormedHilbert.toBase_sub (x y : RenormedHilbert P) :
    (x - y).toBase = x.toBase - y.toBase := rfl
@[simp] theorem RenormedHilbert.toBase_smul (c : ℝ) (x : RenormedHilbert P) :
    (c • x).toBase = c • x.toBase := rfl
/-- Inner product core on `RenormedHilbert P`. -/
@[instance_reducible]
noncomputable def renormedCore : InnerProductSpace.Core ℝ (RenormedHilbert P) where
  inner x y := ⟪x.toBase, P.op y.toBase⟫_ℝ
  conj_inner_symm x y := by
    rw [conj_trivial]
    exact (P.inCone.inner_symm y.toBase x.toBase).symm.trans (real_inner_comm _ _)
  re_inner_nonneg x := RCLike.re_to_real ▸ P.isMetricOperator.inner_nonneg x.toBase
  add_left x y z := inner_add_left x.toBase y.toBase (P.op z.toBase)
  smul_left x y r := by
    change ⟪r • x.toBase, P.op y.toBase⟫_ℝ = starRingEnd ℝ r * ⟪x.toBase, P.op y.toBase⟫_ℝ
    rw [real_inner_smul_left, conj_trivial]
  definite x hx := by
    have h0 : P.α * ‖x.toBase‖ ^ 2 ≤ 0 := by
      have hlo := P.lower_le x.toBase; rwa [real_inner_comm, hx] at hlo
    exact RenormedHilbert.ext <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm (nonpos_of_mul_nonpos_right h0 P.α_pos) (sq_nonneg _)
noncomputable instance : NormedAddCommGroup (RenormedHilbert P) :=
  (renormedCore P).toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (RenormedHilbert P) :=
  InnerProductSpace.ofCore (renormedCore P).toCore
/-- Inner product formula on `RenormedHilbert P`: $\langle x, y \rangle_P =
\langle x_{\mathrm{base}}, P y_{\mathrm{base}} \rangle$. -/
@[simp, grind =] theorem RenormedHilbert.inner_eq (x y : RenormedHilbert P) :
    ⟪x, y⟫_ℝ = ⟪x.toBase, P.op y.toBase⟫_ℝ := rfl
/-- Norm formula on `RenormedHilbert P`: $\|x\|_P = \mathrm{metricNorm}\ P\ x_{\mathrm{base}}$. -/
@[simp, grind =] theorem RenormedHilbert.norm_eq (x : RenormedHilbert P) :
    ‖x‖ = metricNorm P.op x.toBase := by
  have h1 : ‖x‖ = √(RCLike.re ⟪x.toBase, P.op x.toBase⟫_ℝ) := rfl
  rw [h1, RCLike.re_to_real, metricNorm_def]
/-- Canonical continuous linear equivalence between `RenormedHilbert P` and `H`. -/
noncomputable def RenormedHilbert.toBaseEquiv : RenormedHilbert P ≃L[ℝ] H :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := RenormedHilbert.toBase, invFun := RenormedHilbert.ofBase,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (1 / Real.sqrt P.α) (Real.sqrt (max P.α ‖P.op‖))
    (fun x ↦ by
      change ‖x.toBase‖ ≤ 1 / Real.sqrt P.α * ‖x‖
      rw [RenormedHilbert.norm_eq, one_div, inv_mul_eq_div,
        le_div_iff₀' (Real.sqrt_pos.mpr P.α_pos)]
      exact sqrt_lower_mul_norm_le_metricNorm P.isMetricOperator x.toBase)
    (fun x ↦ by
      change ‖RenormedHilbert.ofBase (P := P) x‖ ≤ Real.sqrt (max P.α ‖P.op‖) * ‖x‖
      rw [RenormedHilbert.norm_eq]
      exact metricNorm_le_sqrt_upper_mul_norm P.isMetricOperator x)
@[simp, grind =] theorem RenormedHilbert.toBaseEquiv_apply (x : RenormedHilbert P) :
    RenormedHilbert.toBaseEquiv P x = x.toBase := rfl
@[simp, grind =] theorem RenormedHilbert.toBaseEquiv_symm_apply (x : H) :
    (RenormedHilbert.toBaseEquiv P).symm x = RenormedHilbert.ofBase x := rfl
/-- Completeness of `RenormedHilbert P` whenever `H` is complete. -/
noncomputable instance RenormedHilbert.completeSpace : CompleteSpace (RenormedHilbert P) :=
  ((RenormedHilbert.toBaseEquiv P).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (RenormedHilbert.toBaseEquiv P).surjective).mpr inferInstance

end RenormedInstances
section PreconditionedResolventTheorem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **Combettes–Vũ (2014) Lemma 3.7(i)**: for a maximally monotone operator $A : H \to
\mathcal{P}(H)$ and $U \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$), the lifted operator
$U A$ on $G := H_{U^{-1}}$ is maximally monotone. -/
theorem isMaximalMonotone_renormed (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    IsMaximalMonotone (fun x : RenormedHilbert U.inv ↦
      (RenormedHilbert.ofBase : H → RenormedHilbert U.inv) '' (U.op '' A x.toBase)) := by
  have hlift_iff : ∀ x w : RenormedHilbert U.inv,
      w ∈ (RenormedHilbert.ofBase : H → RenormedHilbert U.inv) '' (U.op '' A x.toBase) ↔
        posConeInv U.op w.toBase ∈ A x.toBase := fun x w ↦ by
    simp only [Set.mem_image]
    refine ⟨?_, fun h ↦ ⟨U.op (posConeInv U.op w.toBase), ⟨posConeInv U.op w.toBase, h, rfl⟩,
      by ext; exact apply_posConeInv U.α_pos U.inCone w.toBase⟩⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
    have hw : w.toBase = U.op u := (congrArg RenormedHilbert.toBase h).symm
    rwa [hw, posConeInv_apply_apply U.α_pos U.inCone u]
  refine ⟨fun x y w₁ w₂ hw₁ hw₂ ↦ ?_, fun x w h ↦ ?_⟩
  · rw [hlift_iff] at hw₁ hw₂; rw [RenormedHilbert.inner_eq]
    change 0 ≤ ⟪x.toBase - y.toBase, U.inv.op (w₁.toBase - w₂.toBase)⟫_ℝ
    rw [PosSelfAdjointOp.inv_op_def, map_sub]; exact hA.isSetMonotone hw₁ hw₂
  · rw [hlift_iff]; refine hA.mem_of_monotone fun y u hu ↦ ?_
    have hineq := h (y := RenormedHilbert.ofBase y) (v := RenormedHilbert.ofBase (U.op u))
      ⟨U.op u, ⟨u, hu, rfl⟩, rfl⟩
    rw [RenormedHilbert.inner_eq] at hineq
    change 0 ≤ ⟪x.toBase - y, U.inv.op (w.toBase - U.op u)⟫_ℝ at hineq
    rwa [PosSelfAdjointOp.inv_op_def, map_sub, posConeInv_apply_apply U.α_pos U.inCone u] at hineq
private lemma existsUnique_resolvent_image (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    ∃! x : H, ∃ v ∈ U.op '' A x, x + γ • v = y := by
  let γU : PosSelfAdjointOp H := ⟨γ • U.op, γ * U.α, mul_pos hγ U.α_pos, U.inCone.smul hγ.le⟩
  obtain ⟨z, ⟨w, ⟨_, ⟨u, hu, rfl⟩, hw_eq⟩, hz_sum⟩, hz_uniq⟩ :=
    (isMaximalMonotone_renormed γU hA).existsUnique_resolvent_eq zero_lt_one
      (RenormedHilbert.ofBase y)
  have hw_base : w.toBase = (γ • U.op) u := (congrArg RenormedHilbert.toBase hw_eq).symm
  have hsum_base : z.toBase + γ • U.op u = y := by
    have h1 := congrArg RenormedHilbert.toBase hz_sum
    change z.toBase + (1 : ℝ) • w.toBase = y at h1; rwa [one_smul, hw_base, smul_apply] at h1
  refine ⟨z.toBase, ⟨U.op u, ⟨u, hu, rfl⟩, hsum_base⟩, fun x' ⟨v', ⟨u', hu', hv'⟩, hx'⟩ ↦ ?_⟩
  exact congrArg RenormedHilbert.toBase <| hz_uniq (RenormedHilbert.ofBase x')
    ⟨RenormedHilbert.ofBase ((γ • U.op) u'), ⟨(γ • U.op) u', ⟨u', hu', rfl⟩, rfl⟩, by
      ext; change x' + (1 : ℝ) • (γ • U.op) u' = y; rwa [one_smul, smul_apply, hv']⟩
private lemma eq_resolvent_image_iff (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) {x y : H} :
    x = resolvent (fun z ↦ U.op '' A z) γ y ↔ ∃ v ∈ U.op '' A x, x + γ • v = y := by
  have hspec := resolvent_spec_of_exists (existsUnique_resolvent_image U hA hγ y).exists
  obtain ⟨_, _, huniq⟩ := existsUnique_resolvent_image U hA hγ y
  exact ⟨fun h ↦ h ▸ hspec, fun hx ↦ (huniq x hx).trans (huniq _ hspec).symm⟩
private lemma resolvent_renormedLiftOp_toBase (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) (y : H) :
    (resolvent (fun x : RenormedHilbert U.inv ↦
      (RenormedHilbert.ofBase : H → RenormedHilbert U.inv) '' (U.op '' A x.toBase))
      1 (RenormedHilbert.ofBase y)).toBase = resolvent (fun x ↦ U.op '' A x) 1 y := by
  obtain ⟨w, ⟨_, ⟨u, hu, rfl⟩, hw_eq⟩, hsum⟩ :=
    (isMaximalMonotone_renormed U hA).resolvent_spec zero_lt_one (RenormedHilbert.ofBase y)
  have hw_base : w.toBase = U.op u := (congrArg RenormedHilbert.toBase hw_eq).symm
  have h1 := congrArg RenormedHilbert.toBase hsum
  change _ + (1 : ℝ) • w.toBase = y at h1
  exact (eq_resolvent_image_iff U hA zero_lt_one).mpr ⟨U.op u, ⟨u, hu, rfl⟩, hw_base ▸ h1⟩
/-- **Combettes–Vũ (2014) Lemma 3.7(ii, cocoercivity)**: `resolvent (U A) 1` is `1`-cocoercive
on `RenormedHilbert U.inv`. -/
theorem isCocoercive_one_resolvent_renormed (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    IsCocoercive 1 (resolvent (fun x : RenormedHilbert U.inv ↦
      (RenormedHilbert.ofBase : H → RenormedHilbert U.inv) '' (U.op '' A x.toBase)) 1) :=
  isFirmlyNonexpansive_iff_isCocoercive_one.mp
    ((isMaximalMonotone_renormed U hA).isFirmlyNonexpansive_resolvent zero_lt_one)
/-- **Combettes–Vũ (2014) Lemma 3.7(ii, firm nonexpansiveness)**: `resolvent (U A) 1` is firmly
nonexpansive on `RenormedHilbert U.inv`. -/
theorem isFirmlyNonexpansive_resolvent_renormed (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    IsFirmlyNonexpansive (resolvent (fun x : RenormedHilbert U.inv ↦
      (RenormedHilbert.ofBase : H → RenormedHilbert U.inv) '' (U.op '' A x.toBase)) 1) :=
  (isMaximalMonotone_renormed U hA).isFirmlyNonexpansive_resolvent zero_lt_one
/-- **Combettes–Vũ (2014) Lemma 3.7(ii, nonexpansiveness)**: `resolvent (U A) 1` is `1`-Lipschitz
on `RenormedHilbert U.inv`. -/
theorem lipschitzWith_one_resolvent_renormed (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    LipschitzWith 1 (resolvent (fun x : RenormedHilbert U.inv ↦
      (RenormedHilbert.ofBase : H → RenormedHilbert U.inv) '' (U.op '' A x.toBase)) 1) :=
  (isFirmlyNonexpansive_resolvent_renormed U hA).lipschitzWith_one
/-- Base-coordinate firm nonexpansiveness: `resolvent (fun x ↦ U.op '' A x) 1` is
`(posConeInv U.op)`-firmly nonexpansive on $H$. -/
theorem isMetricFirmlyNonexpansive_resolvent_image (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    IsMetricFirmlyNonexpansive (posConeInv U.op) (resolvent (fun x ↦ U.op '' A x) 1) := fun x y ↦ by
  have hcoc := (isCocoercive_iff.mp (isCocoercive_one_resolvent_renormed U hA))
    (RenormedHilbert.ofBase x) (RenormedHilbert.ofBase y)
  rwa [one_mul, ← real_inner_self_eq_norm_sq, RenormedHilbert.inner_eq, RenormedHilbert.inner_eq,
    RenormedHilbert.toBase_sub, RenormedHilbert.toBase_sub, PosSelfAdjointOp.inv_op_def,
    resolvent_renormedLiftOp_toBase U hA x, resolvent_renormedLiftOp_toBase U hA y] at hcoc
/-- Base-coordinate $U^{-1}$-nonexpansiveness of `resolvent (fun x ↦ U.op '' A x) 1`. -/
theorem metricNorm_resolvent_image_sub_le (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) (x y : H) :
    metricNorm (posConeInv U.op)
        (resolvent (fun z ↦ U.op '' A z) 1 x - resolvent (fun z ↦ U.op '' A z) 1 y) ≤
      metricNorm (posConeInv U.op) (x - y) := by
  have hlip := (lipschitzWith_one_resolvent_renormed U hA).dist_le_mul
    (RenormedHilbert.ofBase x) (RenormedHilbert.ofBase y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, RenormedHilbert.norm_eq,
    RenormedHilbert.toBase_sub, PosSelfAdjointOp.inv_op_def] at hlip
  rwa [resolvent_renormedLiftOp_toBase U hA x, resolvent_renormedLiftOp_toBase U hA y] at hlip
/-- Scaling law for preconditioned resolvents: for $\gamma > 0$,
$J_{(\gamma U) A} = J_{\gamma (U A)}$. -/
theorem resolvent_smul_image_one_eq (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (y : H) :
    resolvent (fun x ↦ (γ • U.op) '' A x) 1 y = resolvent (fun x ↦ U.op '' A x) γ y := by
  let γU : PosSelfAdjointOp H := ⟨γ • U.op, γ * U.α, mul_pos hγ U.α_pos, U.inCone.smul hγ.le⟩
  obtain ⟨v, ⟨u, hu, hv⟩, hsum⟩ := (eq_resolvent_image_iff γU hA zero_lt_one (y := y)).mp rfl
  refine (eq_resolvent_image_iff U hA hγ).mpr ⟨U.op u, ⟨u, hu, rfl⟩, ?_⟩
  rwa [one_smul, ← hv, smul_apply] at hsum
/-- **Combettes–Vũ (2014) Lemma 3.7(iii)**: set-valued identity
$(U^{-1} + A)^{-1}(U^{-1} y) = \{J_{U A}(y)\}$. -/
theorem opInv_opAdd_posConeInv_eq_singleton_resolvent (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) (y : H) :
    opInv (opAdd (ofFun (posConeInv U.op)) A) (posConeInv U.op y) =
      {resolvent (fun x ↦ U.op '' A x) 1 y} := by
  ext x; simp only [mem_opInv_iff, mem_opAdd_iff, mem_ofFun_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl, u, hu, hsum⟩
    rw [eq_resolvent_image_iff U hA zero_lt_one]
    refine ⟨U.op u, ⟨u, hu, rfl⟩, ?_⟩
    have hU := congrArg U.op hsum
    rw [map_add, apply_posConeInv U.α_pos U.inCone x, apply_posConeInv U.α_pos U.inCone y] at hU
    simpa only [one_smul] using hU
  · rintro rfl
    obtain ⟨v, ⟨u, hu, rfl⟩, hsum⟩ := (eq_resolvent_image_iff U hA zero_lt_one).mp rfl
    refine ⟨posConeInv U.op (resolvent (fun z ↦ U.op '' A z) 1 y), rfl, u, hu, ?_⟩
    have hinv := congrArg (posConeInv U.op) (show resolvent (fun z ↦ U.op '' A z) 1 y + U.op u = y
      by simpa using hsum)
    simpa only [map_add, posConeInv_apply_apply U.α_pos U.inCone u] using hinv
/-- Single-valued bridge between `resolvent (fun x ↦ U.op '' A x) 1 y` and
`precondResolvent (posConeInv U.op) A 1 y`. -/
theorem resolvent_image_eq_precondResolvent (U : PosSelfAdjointOp H) {A : H → Set H}
    (hA : IsMaximalMonotone A) (y : H) :
    resolvent (fun x ↦ U.op '' A x) 1 y = precondResolvent (posConeInv U.op) A 1 y := by
  have hpre := hA.precondResolvent_mem U.inv.isMetricOperator zero_lt_one y
  rw [one_div, inv_one, one_smul, PosSelfAdjointOp.inv_op_def] at hpre
  rw [eq_comm, eq_resolvent_image_iff U hA zero_lt_one]
  refine ⟨U.op (posConeInv U.op (y - precondResolvent (posConeInv U.op) A 1 y)), ⟨_, hpre, rfl⟩, ?_⟩
  rw [one_smul, apply_posConeInv U.α_pos U.inCone, add_sub_cancel]

end PreconditionedResolventTheorem
section VariableMetricProximity
/-- The variable-metric proximity operator $\mathrm{prox}_f^U : H \to H$ relative to a continuous
linear operator $U : H \to_L H$: selects a global minimizer $y \in H$ of
$z \mapsto f(z) + \frac{1}{2}\|x - z\|_U^2$ when one exists, and returns $x$ otherwise. -/
noncomputable def metricProx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (f : H → EReal) (x : H) : H := by
  classical
  exact if h : ∃ y : H,
      IsMinOn (fun z : H ↦ f z + (((2 : ℝ)⁻¹ * metricNorm U (x - z) ^ 2 : ℝ) : EReal)) Set.univ y
    then h.choose else x
/-- Definitional unfolding of `MonotoneOperator.metricProx`. -/
theorem metricProx_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (f : H → EReal) (x : H) :
    metricProx U f x = (by
      classical
      exact if h : ∃ y : H,
          IsMinOn (fun z : H ↦ f z + (((2 : ℝ)⁻¹ * metricNorm U (x - z) ^ 2 : ℝ) : EReal))
            Set.univ y
        then h.choose else x) := rfl
/-- Variable-metric projector $P_C^U := \mathrm{prox}_{\iota_C}^U$ onto $C \subseteq H$ relative to
$U$. -/
noncomputable def metricProjector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (C : Set H) (x : H) : H :=
  metricProx U (VariationalAnalysis.charIndicator C) x
/-- Definitional unfolding of `MonotoneOperator.metricProjector`. -/
@[simp, grind =] theorem metricProjector_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : H →L[ℝ] H) (C : Set H) (x : H) :
    metricProjector U C x = metricProx U (VariationalAnalysis.charIndicator C) x := rfl

section HilbertMetricProx
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma inGamma0_comp_toBase (U : PosSelfAdjointOp H) {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) :
    VariationalAnalysis.InGamma0 (fun z : RenormedHilbert U ↦ f z.toBase) :=
  ⟨⟨fun z ↦ hf.ne_bot z.toBase,
      let ⟨x₀, hx₀⟩ := hf.exists_ne_top; ⟨RenormedHilbert.ofBase x₀, hx₀⟩⟩,
    hf.lowerSemicontinuous.comp (RenormedHilbert.toBaseEquiv U).continuous,
    fun ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ _ _ ha hb hab ↦
      hf.convex_epigraph (x := (z₁.toBase, t₁)) (y := (z₂.toBase, t₂)) h₁ h₂ ha hb hab⟩
private lemma mem_subdifferential_renormed_iff (U : PosSelfAdjointOp H) {f : H → EReal}
    {y w : RenormedHilbert U} :
    w ∈ TauCeti.subdifferential (innerₗ (RenormedHilbert U))
        (fun z : RenormedHilbert U ↦ f z.toBase) y ↔
      U.op w.toBase ∈ TauCeti.subdifferential (innerₗ H) f y.toBase := by
  simp only [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply, RenormedHilbert.inner_eq,
    RenormedHilbert.toBase_sub]
  exact ⟨fun ⟨hb, ht, h⟩ ↦ ⟨hb, ht, fun x' ↦ h (RenormedHilbert.ofBase x')⟩,
    fun ⟨hb, ht, h⟩ ↦ ⟨hb, ht, fun z' ↦ h z'.toBase⟩⟩
private lemma mem_moreauYosidaResolvent_one_renormed_iff_isMinOn (U : PosSelfAdjointOp H)
    (f : H → EReal) (x y : H) :
    RenormedHilbert.ofBase y ∈
        TauCeti.moreauYosidaResolvent (fun z : RenormedHilbert U ↦ f z.toBase) 1
          (RenormedHilbert.ofBase x) ↔
      IsMinOn (fun z : H ↦ f z + (((2 : ℝ)⁻¹ * metricNorm U.op (x - z) ^ 2 : ℝ) : EReal))
        Set.univ y := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  have hterm (z : H) :
      ((edist (RenormedHilbert.ofBase (P := U) x) (RenormedHilbert.ofBase z) ^ 2 /
        (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
        (((2 : ℝ)⁻¹ * metricNorm U.op (x - z) ^ 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm,
      RenormedHilbert.norm_eq, RenormedHilbert.toBase_sub, NNReal.coe_one, mul_one, div_eq_inv_mul]
  exact ⟨fun h z ↦ by have hz := h (RenormedHilbert.ofBase z); rwa [hterm y, hterm z] at hz,
    fun h z ↦ by have hz := h z.toBase; rwa [← hterm y, ← hterm z.toBase] at hz⟩
private lemma metricProx_eq_proximalOp_renormed (U : PosSelfAdjointOp H) {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (x : H) :
    metricProx U.op f x =
      (VariationalAnalysis.proximalOp (fun z : RenormedHilbert U ↦ f z.toBase) 1
        (RenormedHilbert.ofBase x)).toBase := by
  have hg := inGamma0_comp_toBase U hf
  obtain ⟨p, hp, huniq⟩ := VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
    hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one
    (RenormedHilbert.ofBase x)
  have hp_eq : p = VariationalAnalysis.proximalOp (fun z : RenormedHilbert U ↦ f z.toBase) 1
      (RenormedHilbert.ofBase x) :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent
      hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one).mpr hp
  have hex : ∃ y : H, IsMinOn
      (fun z : H ↦ f z + (((2 : ℝ)⁻¹ * metricNorm U.op (x - z) ^ 2 : ℝ) : EReal)) Set.univ y :=
    ⟨p.toBase, (mem_moreauYosidaResolvent_one_renormed_iff_isMinOn U f x p.toBase).mp hp⟩
  rw [metricProx_def]; classical simp only [hex, ↓reduceDIte]
  exact congrArg RenormedHilbert.toBase <| (huniq _
    ((mem_moreauYosidaResolvent_one_renormed_iff_isMinOn U f x hex.choose).mpr
      hex.choose_spec)).trans hp_eq
/-- **Variational characterization of `metricProx`**: for $U \in \mathcal{P}_\alpha(H)$
($\alpha > 0$) and $f \in \Gamma_0(H)$, $y = \mathrm{prox}_f^U(x)$ iff $y$ globally minimizes
$z \mapsto f(z) + \frac{1}{2}\|x - z\|_U^2$. -/
theorem eq_metricProx_iff_isMinOn (U : PosSelfAdjointOp H) {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x y : H} :
    y = metricProx U.op f x ↔
      IsMinOn (fun z : H ↦ f z + (((2 : ℝ)⁻¹ * metricNorm U.op (x - z) ^ 2 : ℝ) : EReal))
        Set.univ y := by
  have hg := inGamma0_comp_toBase U hf
  rw [metricProx_eq_proximalOp_renormed U hf x,
    ← mem_moreauYosidaResolvent_one_renormed_iff_isMinOn U f x y,
    ← VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent
      hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one]
  exact ⟨fun h ↦ RenormedHilbert.ext h, congrArg RenormedHilbert.toBase⟩
/-- **Subdifferential characterization of `metricProx`**: for $U \in \mathcal{P}_\alpha(H)$
($\alpha > 0$) and $f \in \Gamma_0(H)$, $y = \mathrm{prox}_f^U(x) \iff U(x - y) \in \partial f(y)$.
-/
theorem eq_metricProx_iff_mem_subdifferential (U : PosSelfAdjointOp H) {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {x y : H} :
    y = metricProx U.op f x ↔ U.op (x - y) ∈ TauCeti.subdifferential (innerₗ H) f y := by
  have hg := inGamma0_comp_toBase U hf
  rw [metricProx_eq_proximalOp_renormed U hf x,
    (⟨RenormedHilbert.ext, congrArg RenormedHilbert.toBase⟩ : y = _ ↔ RenormedHilbert.ofBase y = _),
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one,
    NNReal.coe_one, inv_one, one_smul, mem_subdifferential_renormed_iff]
  rfl
/-- **Preconditioned resolvent identity**: $\mathrm{prox}_f^U(x) = J_{U^{-1} \partial f}(x)$ for
$U \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$) and $f \in \Gamma_0(H)$. -/
theorem metricProx_eq_resolvent_posConeInv_subdifferential (U : PosSelfAdjointOp H)
    {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f) (x : H) :
    metricProx U.op f x =
      resolvent (fun z ↦ posConeInv U.op '' TauCeti.subdifferential (innerₗ H) f z) 1 x := by
  have hmax := isMaximalMonotone_subdifferential hf.isProperPotential hf.convex_epigraph
    hf.lowerSemicontinuous
  have hsub := (eq_metricProx_iff_mem_subdifferential U hf (x := x)).mp rfl
  rw [← PosSelfAdjointOp.inv_op_def U, eq_resolvent_image_iff U.inv hmax zero_lt_one]
  refine ⟨U.inv.op (U.op (x - metricProx U.op f x)), ⟨_, hsub, rfl⟩, ?_⟩
  rw [one_smul, PosSelfAdjointOp.inv_op_def, posConeInv_apply_apply U.α_pos U.inCone,
    add_sub_cancel]
omit [CompleteSpace H] in
private lemma mem_subdifferential_coe_mul_pos_iff {f : H → EReal} {γ : ℝ} (hγ : 0 < γ) {x g : H} :
    g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (γ : EReal) * f z) x ↔
      γ⁻¹ • g ∈ TauCeti.subdifferential (innerₗ H) f x := by
  rw [TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  cases hfx : f x with
  | bot => simp [EReal.coe_mul_bot_of_pos hγ]
  | top => simp [EReal.coe_mul_top_of_pos hγ]
  | coe rx =>
    simp only [← EReal.coe_mul, ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top,
      true_and]
    refine forall_congr' fun x' ↦ ?_
    cases hfx' : f x' with
    | top => simp [EReal.coe_mul_top_of_pos hγ]
    | bot =>
      rw [EReal.coe_mul_bot_of_pos hγ, ← EReal.coe_add, ← EReal.coe_add]
      exact ⟨fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _)),
        fun h ↦ absurd h (not_le_of_gt (EReal.bot_lt_coe _))⟩
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        EReal.coe_le_coe_iff, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right]
      have hne : γ ≠ 0 := hγ.ne'
      exact ⟨fun h ↦ by
          have h1 := mul_le_mul_of_nonneg_left h (inv_pos.2 hγ).le; field_simp at h1 ⊢; linarith,
        fun h ↦ by
          have h1 := mul_le_mul_of_nonneg_left h hγ.le; field_simp at h1 ⊢; linarith⟩
/-- **Scaled inverse-metric proximity identity**: for $U \in \mathcal{P}_\alpha(H)$ ($\alpha > 0$),
$f \in \Gamma_0(H)$, and $\gamma > 0$,
$\mathrm{prox}_{\gamma f}^{U^{-1}}(x) = J_{\gamma U \partial f}(x)$. -/
theorem metricProx_posConeInv_coe_mul_eq_resolvent_subdifferential (U : PosSelfAdjointOp H)
    {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    metricProx (posConeInv U.op) (fun z ↦ (γ : EReal) * f z) x =
      resolvent (fun z ↦ (γ • U.op) '' TauCeti.subdifferential (innerₗ H) f z) 1 x := by
  have hmax := isMaximalMonotone_subdifferential hf.isProperPotential hf.convex_epigraph
    hf.lowerSemicontinuous
  let γU : PosSelfAdjointOp H := ⟨γ • U.op, γ * U.α, mul_pos hγ U.α_pos, U.inCone.smul hγ.le⟩
  set y : H := metricProx U.inv.op (fun z ↦ (γ : EReal) * f z) x
  have hsub := (eq_metricProx_iff_mem_subdifferential U.inv (hf.smul_pos hγ) (x := x)).mp rfl
  rw [mem_subdifferential_coe_mul_pos_iff hγ, PosSelfAdjointOp.inv_op_def] at hsub
  change y = resolvent (fun z ↦ γU.op '' TauCeti.subdifferential (innerₗ H) f z) 1 x
  rw [eq_resolvent_image_iff γU hmax zero_lt_one]
  refine ⟨γU.op (γ⁻¹ • posConeInv U.op (x - y)), ⟨_, hsub, rfl⟩, ?_⟩
  change y + (1 : ℝ) • ((γ • U.op) (γ⁻¹ • posConeInv U.op (x - y))) = x
  rw [one_smul, smul_apply, map_smul, smul_inv_smul₀ hγ.ne',
    apply_posConeInv U.α_pos U.inCone, add_sub_cancel]
/-- Euclidean specialization $\mathrm{prox}_f^{\mathrm{Id}}(x) = \mathrm{prox}_f(x)$. -/
theorem metricProx_id_eq_proximalOp {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f) (x : H) :
    metricProx (ContinuousLinearMap.id ℝ H) f x = VariationalAnalysis.proximalOp f 1 x := by
  let Uid : PosSelfAdjointOp H :=
    ⟨ContinuousLinearMap.id ℝ H, 1, zero_lt_one, inPosSelfAdjointCone_id⟩
  have hsub := (eq_metricProx_iff_mem_subdifferential Uid hf (x := x)).mp rfl
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous zero_lt_one,
    NNReal.coe_one, inv_one, one_smul]
  exact hsub
/-- Scalar-metric specialization: for $\tau, \gamma > 0$ and $f \in \Gamma_0(H)$,
$\mathrm{prox}_{\gamma f}^{(\tau \mathrm{Id})^{-1}}(x) = \mathrm{prox}_{\tau \gamma f}(x)$. -/
theorem metricProx_posConeInv_smul_id_eq_proximalOp {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (x : H) :
    metricProx (posConeInv (τ • ContinuousLinearMap.id ℝ H)) (fun z ↦ (γ : EReal) * f z) x =
      VariationalAnalysis.proximalOp f ⟨τ * γ, (mul_pos hτ hγ).le⟩ x := by
  let τγ : ℝ≥0 := ⟨τ * γ, (mul_pos hτ hγ).le⟩
  have hτγ : 0 < τγ := mul_pos hτ hγ
  have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  let Uτinv : PosSelfAdjointOp H :=
    ⟨τ⁻¹ • ContinuousLinearMap.id ℝ H, τ⁻¹ * 1, mul_pos hτinv zero_lt_one,
      inPosSelfAdjointCone_id.smul hτinv.le⟩
  rw [posConeInv_smul_id hτ.ne']
  set y : H := metricProx Uτinv.op (fun z ↦ (γ : EReal) * f z) x
  have hsub := (eq_metricProx_iff_mem_subdifferential Uτinv (hf.smul_pos hγ) (x := x)).mp rfl
  rw [mem_subdifferential_coe_mul_pos_iff hγ] at hsub
  change y = VariationalAnalysis.proximalOp f τγ x
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hτγ]
  have hcoef : (τγ : ℝ)⁻¹ • (x - y) = γ⁻¹ • Uτinv.op (x - y) := by
    change (τ * γ)⁻¹ • (x - y) = γ⁻¹ • (τ⁻¹ • (x - y)); rw [smul_smul, mul_inv, mul_comm]
  rwa [hcoef]

end HilbertMetricProx
end VariableMetricProximity
end RenormedHilbertAndProx
/-! ### Perturbed Scalar Recurrence, Vigier's Theorem, and Combettes–Vũ Convergence -/

section VigierAndCombettesVu
/-- **Combettes (2001) Lemma 3.1**: if $\chi \in (0, 1]$, $(\alpha_n), (\beta_n) \ge 0$,
$(\varepsilon_n) \ge 0$ is summable, and $\alpha_{n+1} \le \chi \alpha_n - \beta_n + \varepsilon_n$
for all $n$, then $(\alpha_n)$ is bounded and convergent to a nonnegative limit, $(\beta_n)$ is
summable, and if $\chi \ne 1$ then $(\alpha_n)$ is summable. -/
theorem combettes_scalar_recurrence {χ : ℝ} (hχ : χ ∈ Set.Ioc 0 1) {α β ε : ℕ → ℝ}
    (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n) (hε : ∀ n, 0 ≤ ε n) (hε_sum : Summable ε)
    (hrec : ∀ n, α (n + 1) ≤ χ * α n - β n + ε n) :
    Bornology.IsBounded (Set.range α) ∧ (∃ l ≥ 0, Tendsto α atTop (𝓝 l)) ∧
      Summable β ∧ (χ ≠ 1 → Summable α) := by
  let b : ℕ → ℝ := fun n ↦ (1 - χ) * α n + β n
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr hχ.2) (hα n)) (hβ n)
  have hrec' : ∀ n, α (n + 1) ≤ (1 + (0 : ℕ → ℝ) n) * α n - b n + ε n := fun n ↦ by
    dsimp only [b, Pi.zero_apply]; linarith [hrec n]
  obtain ⟨⟨M, hM⟩, hb_sum, -, hl⟩ :=
    robbins_siegmund_deterministic hα (fun _ ↦ le_rfl) hb_nn hε hrec' summable_zero hε_sum
  have hbdd : Bornology.IsBounded (Set.range α) := isBounded_iff_forall_norm_le.mpr
    ⟨max 0 M, by rintro _ ⟨n, rfl⟩; rw [Real.norm_of_nonneg (hα n)]
                 exact (hM (mem_range_self n)).trans (le_max_right 0 M)⟩
  have hβ_sum : Summable β := Summable.of_nonneg_of_le hβ
    (fun n ↦ le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hχ.2) (hα n))) hb_sum
  refine ⟨hbdd, hl, hβ_sum, fun hne ↦ ?_⟩
  have h1χ : 0 < 1 - χ := sub_pos.mpr (lt_of_le_of_ne hχ.2 hne)
  exact Summable.of_nonneg_of_le hα
    (fun n ↦ (le_inv_mul_iff₀ h1χ).mpr (le_add_of_nonneg_right (hβ n))) (hb_sum.mul_left (1 - χ)⁻¹)

section HilbertVigier
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma isSelfAdjoint_of_pointwise_tendsto {A : ℕ → H →L[ℝ] H} {L : H →L[ℝ] H}
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hlim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (L x))) :
    IsSelfAdjoint L :=
  (LinearMap.IsSymmetric.isSelfAdjoint (𝕜 := ℝ) (A := L)) fun x y ↦ tendsto_nhds_unique
    (((hlim x).inner tendsto_const_nhds).congr fun n ↦ (hsa n).isSymmetric x y)
    (tendsto_const_nhds.inner (hlim y))
omit [CompleteSpace H] in
private lemma loewnerLE_of_pointwise_tendsto {A B : ℕ → H →L[ℝ] H} {L M : H →L[ℝ] H}
    (hle : ∀ n, LoewnerLE (A n) (B n))
    (hA : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (L x)))
    (hB : ∀ x, Tendsto (fun n ↦ B n x) atTop (𝓝 (M x))) : LoewnerLE L M := fun x ↦
  le_of_tendsto_of_tendsto ((hA x).inner tendsto_const_nhds)
    ((hB x).inner tendsto_const_nhds) (Eventually.of_forall fun n ↦ hle n x)
private lemma opNorm_le_of_isSelfAdjoint_nonneg {S : H →L[ℝ] H} (hS_sa : IsSelfAdjoint S)
    (hS_nn : ∀ x : H, 0 ≤ ⟪S x, x⟫_ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : H, ⟪S x, x⟫_ℝ ≤ C * ‖x‖ ^ 2) : ‖S‖ ≤ C := by
  refine S.opNorm_le_bound hC0 fun x ↦ ?_
  have h2 : ‖S x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    calc ‖S x‖ ^ 2 ≤ C * ⟪S x, x⟫_ℝ := pos_op_norm_sq_le_mul_inner hS_sa hS_nn hC x
      _ ≤ C * (C * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hC x) hC0
      _ = (C * ‖x‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp h2
/-- **Vigier's theorem (monotone case)**: every Loewner-monotone sequence $(A_n)$ of self-adjoint
operators bounded above by a self-adjoint operator $B$ converges strongly pointwise to a
self-adjoint operator $L$ with $A_n \preccurlyeq L \preccurlyeq B$. -/
theorem vigier_monotone_tendsto {A : ℕ → H →L[ℝ] H} {B : H →L[ℝ] H}
    (hA_sa : ∀ n, IsSelfAdjoint (A n)) (_hB_sa : IsSelfAdjoint B)
    (hmono : ∀ n, LoewnerLE (A n) (A (n + 1))) (hbdd : ∀ n, LoewnerLE (A n) B) :
    ∃ L : H →L[ℝ] H, IsSelfAdjoint L ∧ (∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (L x))) ∧
      (∀ n, LoewnerLE (A n) L) ∧ LoewnerLE L B := by
  have hle_of_le : ∀ {m n : ℕ}, m ≤ n → LoewnerLE (A m) (A n) := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact loewnerLE_refl _
    | step _ ih => exact loewnerLE_trans ih (hmono _)
  set M : ℝ := ‖B - A 0‖
  have hdiff_sa : ∀ {m n : ℕ}, IsSelfAdjoint (A n - A m) := fun {m n} ↦ (hA_sa n).sub (hA_sa m)
  have hdiff_nn : ∀ {m n : ℕ}, m ≤ n → ∀ y : H, 0 ≤ ⟪(A n - A m) y, y⟫_ℝ := fun hmn y ↦ by
    rw [sub_apply, inner_sub_left, sub_nonneg]; exact hle_of_le hmn y
  have hdiff_up : ∀ {m n : ℕ}, m ≤ n → ∀ y : H, ⟪(A n - A m) y, y⟫_ℝ ≤ M * ‖y‖ ^ 2 :=
    fun {m n} _ y ↦ by
      have h0m := hle_of_le (Nat.zero_le m) y; have hnB := hbdd n y
      have hBA : ⟪(B - A 0) y, y⟫_ℝ ≤ M * ‖y‖ ^ 2 := by
        simpa only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
          real_inner_self_eq_norm_sq] using loewnerLE_opNorm_smul_id (B - A 0) y
      simp only [sub_apply, inner_sub_left] at hBA ⊢; linarith
  have hdiff_norm : ∀ {m n : ℕ}, m ≤ n → ‖A n - A m‖ ≤ M := fun hmn ↦
    opNorm_le_of_isSelfAdjoint_nonneg hdiff_sa (hdiff_nn hmn) (norm_nonneg _) (hdiff_up hmn)
  have hpt : ∀ x : H, ∃ y : H, Tendsto (fun n ↦ A n x) atTop (𝓝 y) := fun x ↦ by
    have hq_lim : Tendsto (fun n ↦ ⟪A n x, x⟫_ℝ) atTop (𝓝 (⨆ n, ⟪A n x, x⟫_ℝ)) :=
      tendsto_atTop_ciSup (fun _ _ hmn ↦ hle_of_le hmn x)
        ⟨⟪B x, x⟫_ℝ, by rintro _ ⟨n, rfl⟩; exact hbdd n x⟩
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    set δ : ℝ := ε ^ 2 / (4 * (M + 1))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_lim δ (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound_pair : ∀ {p q : ℕ}, N ≤ p → p ≤ q → dist (A p x) (A q x) < ε := by
      intro p q hp hpq
      have hreid := reid_inequality (hdiff_sa (m := p) (n := q)) (hdiff_nn hpq) x
      have hnrm : ‖A q - A p‖ ≤ M := hdiff_norm hpq
      have h1 := hN p hp; have h2 := hN q (hp.trans hpq)
      rw [Real.dist_eq] at h1 h2
      have hgap : ⟪(A q - A p) x, x⟫_ℝ < 2 * δ := by
        rw [sub_apply, inner_sub_left]; linarith [abs_lt.mp h1, abs_lt.mp h2]
      have hsq : ‖(A q - A p) x‖ ^ 2 < ε ^ 2 := by
        calc ‖(A q - A p) x‖ ^ 2 ≤ ‖A q - A p‖ * ⟪(A q - A p) x, x⟫_ℝ := hreid
          _ ≤ (M + 1) * ⟪(A q - A p) x, x⟫_ℝ :=
              mul_le_mul_of_nonneg_right (by linarith) (hdiff_nn hpq x)
          _ < (M + 1) * (2 * δ) := mul_lt_mul_of_pos_left hgap (by positivity)
          _ ≤ ε ^ 2 := by
              have hM1 : (M + 1 : ℝ) ≠ 0 := (by positivity : 0 < M + 1).ne'
              have hhalf : (M + 1) * (2 * δ) = ε ^ 2 / 2 := by
                dsimp only [δ]; field_simp [hM1]; ring
              linarith [sq_pos_of_pos hε]
      rw [dist_comm, dist_eq_norm, ← sub_apply]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq
    rcases le_total m n with hmn | hnm
    · exact hbound_pair hm hmn
    · rw [dist_comm]; exact hbound_pair hn hnm
  choose f hf using hpt
  have hAn_norm : ∀ n, ‖A n‖ ≤ ‖A 0‖ + M := fun n ↦
    (add_sub_cancel (A 0) (A n) ▸ norm_add_le (A 0) (A n - A 0)).trans
      (add_le_add_right (hdiff_norm (Nat.zero_le n)) _)
  let Llin : H →ₗ[ℝ] H :=
    { toFun := f
      map_add' := fun x y ↦ tendsto_nhds_unique
        (by simpa only [map_add] using hf (x + y)) ((hf x).add (hf y))
      map_smul' := fun c x ↦ tendsto_nhds_unique
        (by simpa only [map_smul] using hf (c • x)) ((hf x).const_smul c) }
  let L : H →L[ℝ] H := Llin.mkContinuous (‖A 0‖ + M) fun x ↦
    le_of_tendsto (hf x).norm (Eventually.of_forall fun n ↦ (A n).le_of_opNorm_le (hAn_norm n) x)
  have hL_lim : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (L x)) := hf
  exact ⟨L, isSelfAdjoint_of_pointwise_tendsto hA_sa hL_lim, hL_lim,
    fun n x ↦ ge_of_tendsto ((hL_lim x).inner tendsto_const_nhds)
      ((eventually_ge_atTop n).mono fun k hk ↦ hle_of_le hk x),
    loewnerLE_of_pointwise_tendsto hbdd hL_lim (fun _ ↦ tendsto_const_nhds)⟩
/-- **Vigier's theorem (antitone case)**: every Loewner-antitone sequence $(A_n)$ of self-adjoint
operators bounded below by a self-adjoint operator $B$ converges strongly pointwise to a
self-adjoint operator $L$ with $B \preccurlyeq L \preccurlyeq A_n$. -/
theorem vigier_antitone_tendsto {A : ℕ → H →L[ℝ] H} {B : H →L[ℝ] H}
    (hA_sa : ∀ n, IsSelfAdjoint (A n)) (hB_sa : IsSelfAdjoint B)
    (hanti : ∀ n, LoewnerLE (A (n + 1)) (A n)) (hbdd : ∀ n, LoewnerLE B (A n)) :
    ∃ L : H →L[ℝ] H, IsSelfAdjoint L ∧ (∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (L x))) ∧
      (∀ n, LoewnerLE L (A n)) ∧ LoewnerLE B L := by
  have hmono : ∀ n, LoewnerLE (-A n) (-A (n + 1)) := fun n x ↦ by
    simp only [neg_apply, inner_neg_left, neg_le_neg_iff]; exact hanti n x
  have hbdd' : ∀ n, LoewnerLE (-A n) (-B) := fun n x ↦ by
    simp only [neg_apply, inner_neg_left, neg_le_neg_iff]; exact hbdd n x
  obtain ⟨M, hM_sa, hM_lim, hAM, hMB⟩ :=
    vigier_monotone_tendsto (fun n ↦ (hA_sa n).neg) hB_sa.neg hmono hbdd'
  refine ⟨-M, hM_sa.neg, fun x ↦ by simpa only [neg_apply, neg_neg] using (hM_lim x).neg,
    fun n x ↦ ?_, fun x ↦ ?_⟩
  · have h := hAM n x; simp only [neg_apply, inner_neg_left] at h ⊢; linarith
  · have h := hMB x; simp only [neg_apply, inner_neg_left] at h ⊢; linarith
/-- **Combettes–Vũ (2013) Lemma 2.2**: if $\alpha > 0$, $(\eta_n) \ge 0$ is summable, $(W_n)$ lies
in $\mathcal{P}_\alpha(H)$ with bounded operator norms, and either
$W_{n+1} \preccurlyeq (1 + \eta_n) W_n$ for all $n$ or $W_n \preccurlyeq (1 + \eta_n) W_{n+1}$ for
all $n$, then there exists $W_\infty \in \mathcal{P}_\alpha(H)$ such that $W_n x \to W_\infty x$
strongly for all $x \in H$. -/
theorem exists_posSelfAdjointCone_tendsto_of_loewnerLE_one_add {α : ℝ} (hα : 0 < α)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (hη_sum : Summable η)
    {W : ℕ → H →L[ℝ] H} (hW : ∀ n, InPosSelfAdjointCone α (W n))
    (hbdd : BddAbove (Set.range fun n ↦ ‖W n‖))
    (hstep : (∀ n, LoewnerLE (W (n + 1)) ((1 + η n) • W n)) ∨
      (∀ n, LoewnerLE (W n) ((1 + η n) • W (n + 1)))) :
    ∃ W_inf : H →L[ℝ] H, InPosSelfAdjointCone α W_inf ∧
      ∀ x : H, Tendsto (fun n ↦ W n x) atTop (𝓝 (W_inf x)) := by
  let p : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, (1 + η k)
  have hp_succ : ∀ n, p (n + 1) = p n * (1 + η n) := fun n ↦ Finset.prod_range_succ _ n
  have hp_ge_one : ∀ n, 1 ≤ p n := fun n ↦ by
    induction n with
    | zero => simp [p]
    | succ m ih => rw [hp_succ]; nlinarith [hη m]
  have hp_pos : ∀ n, 0 < p n := fun n ↦ zero_lt_one.trans_le (hp_ge_one n)
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun n ↦ by
    rw [hp_succ]; exact le_mul_of_one_le_right (hp_pos n).le (by linarith [hη n])
  set E : ℝ := Real.exp (∑' k, η k)
  have hE_pos : 0 < E := Real.exp_pos _
  have hp_le_E : ∀ n, p n ≤ E := fun n ↦
    (Real.prod_one_add_le_exp_sum (Finset.range n) hη).trans
      (Real.exp_le_exp.mpr (hη_sum.sum_le_tsum (Finset.range n) fun k _ ↦ hη k))
  set p_inf : ℝ := ⨆ n, p n
  have hp_lim : Tendsto p atTop (𝓝 p_inf) :=
    tendsto_atTop_ciSup hp_mono ⟨E, by rintro _ ⟨n, rfl⟩; exact hp_le_E n⟩
  have hp_inf_pos : 0 < p_inf := zero_lt_one.trans_le (ge_of_tendsto' hp_lim hp_ge_one)
  suffices hex : ∃ W_inf : H →L[ℝ] H, IsSelfAdjoint W_inf ∧
      ∀ x : H, Tendsto (fun n ↦ W n x) atTop (𝓝 (W_inf x)) by
    obtain ⟨W_inf, hW_sa, hW_lim⟩ := hex
    exact ⟨W_inf, ⟨hW_sa, fun x ↦ ge_of_tendsto ((hW_lim x).inner tendsto_const_nhds)
      (Eventually.of_forall fun n ↦ (hW n).2 x)⟩, hW_lim⟩
  rcases hstep with hdown | hup
  · let Wt : ℕ → H →L[ℝ] H := fun n ↦ (p n)⁻¹ • W n
    have hWt_sa : ∀ n, IsSelfAdjoint (Wt n) := fun n ↦
      ((hW n).smul (inv_nonneg.mpr (hp_pos n).le)).1
    have hWt_anti : ∀ n, LoewnerLE (Wt (n + 1)) (Wt n) := fun n x ↦ by
      have h1η_pos : 0 < 1 + η n := by linarith [hη n]
      have hd := (hdown n).smul (inv_nonneg.mpr (hp_pos (n + 1)).le) x
      have heq : (p (n + 1))⁻¹ • ((1 + η n) • W n) = (p n)⁻¹ • W n := by
        rw [smul_smul, hp_succ n, mul_inv, mul_assoc, inv_mul_cancel₀ h1η_pos.ne', mul_one]
      simpa only [Wt, heq] using hd
    have hWt_bdd : ∀ n, LoewnerLE 0 (Wt n) := fun n x ↦ by
      simp only [zero_apply, inner_zero_left, Wt, smul_apply, real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr (hp_pos n).le)
        ((mul_nonneg hα.le (sq_nonneg ‖x‖)).trans ((hW n).2 x))
    obtain ⟨L, hL_sa, hL_lim, -, -⟩ := vigier_antitone_tendsto hWt_sa
      (IsSelfAdjoint.zero (H →L[ℝ] H)) hWt_anti hWt_bdd
    refine ⟨p_inf • L, ?_, fun x ↦ ?_⟩
    · change star (p_inf • L) = p_inf • L; rw [star_smul, star_trivial, hL_sa.star_eq]
    · exact (hp_lim.smul (hL_lim x)).congr fun n ↦ by
        simp only [Wt, smul_apply, smul_inv_smul₀ (hp_pos n).ne']
  · obtain ⟨M, hM⟩ := hbdd
    set μ : ℝ := max 1 M
    have hμ_pos : 0 < μ := lt_max_of_lt_left zero_lt_one
    let Wh : ℕ → H →L[ℝ] H := fun n ↦ p n • W n
    have hWh_sa : ∀ n, IsSelfAdjoint (Wh n) := fun n ↦ ((hW n).smul (hp_pos n).le).1
    have hWh_mono : ∀ n, LoewnerLE (Wh n) (Wh (n + 1)) := fun n x ↦ by
      have hu := (hup n).smul (hp_pos n).le x
      have heq : p n • ((1 + η n) • W (n + 1)) = p (n + 1) • W (n + 1) := by
        rw [smul_smul, ← hp_succ]
      simpa only [Wh, heq] using hu
    have hB_sa : IsSelfAdjoint ((E * μ) • ContinuousLinearMap.id ℝ H) :=
      (inPosSelfAdjointCone_id (H := H)).smul (mul_pos hE_pos hμ_pos).le |>.1
    have hWh_bdd : ∀ n, LoewnerLE (Wh n) ((E * μ) • ContinuousLinearMap.id ℝ H) := fun n x ↦ by
      have hWn_le : ‖W n‖ ≤ μ := (hM (mem_range_self n)).trans (le_max_right 1 M)
      have h1 := loewnerLE_opNorm_smul_id (W n) x
      simp only [Wh, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at h1 ⊢
      calc p n * ⟪W n x, x⟫_ℝ ≤ p n * (‖W n‖ * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (hp_pos n).le
        _ ≤ E * (μ * ‖x‖ ^ 2) :=
            mul_le_mul (hp_le_E n) (mul_le_mul_of_nonneg_right hWn_le (sq_nonneg ‖x‖))
              (mul_nonneg (norm_nonneg _) (sq_nonneg _)) hE_pos.le
        _ = E * μ * ‖x‖ ^ 2 := by ring
    obtain ⟨L, hL_sa, hL_lim, -, -⟩ := vigier_monotone_tendsto hWh_sa hB_sa hWh_mono hWh_bdd
    refine ⟨p_inf⁻¹ • L, ?_, fun x ↦ ?_⟩
    · change star (p_inf⁻¹ • L) = p_inf⁻¹ • L; rw [star_smul, star_trivial, hL_sa.star_eq]
    · exact ((hp_lim.inv₀ hp_inf_pos.ne').smul (hL_lim x)).congr fun n ↦ by
        simp only [Wh, smul_apply, inv_smul_smul₀ (hp_pos n).ne']
/-- **Inverse variable-metric strong convergence**: if $(U_n) \subset \mathcal{P}_\alpha(H)$
($\alpha > 0$) satisfies $\|U_n\| \le \mu$ ($\mu > 0$) and
$U_n \preccurlyeq (1 + \eta_n) U_{n+1}$ with nonnegative summable $(\eta_n)$, then
$W_n := U_n^{-1}$ belongs to $\mathcal{P}_{\mu^{-1}}(H)$ with $\|W_n\| \le \alpha^{-1}$,
satisfies $W_{n+1} \preccurlyeq (1 + \eta_n) W_n$, and converges strongly pointwise to some
$W_\infty \in \mathcal{P}_{\mu^{-1}}(H)$. -/
theorem exists_posConeInv_tendsto_of_bounds {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (hη_sum : Summable η)
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_norm : ∀ n, ‖U n‖ ≤ μ) (hstep : ∀ n, LoewnerLE (U n) ((1 + η n) • U (n + 1))) :
    (∀ n, InPosSelfAdjointCone μ⁻¹ (posConeInv (U n))) ∧
      (∀ n, ‖posConeInv (U n)‖ ≤ α⁻¹) ∧
      (∀ n, LoewnerLE (posConeInv (U (n + 1))) ((1 + η n) • posConeInv (U n))) ∧
      ∃ W_inf : H →L[ℝ] H, InPosSelfAdjointCone μ⁻¹ W_inf ∧
        ∀ x : H, Tendsto (fun n ↦ posConeInv (U n) x) atTop (𝓝 (W_inf x)) := by
  have hW_cone : ∀ n, InPosSelfAdjointCone μ⁻¹ (posConeInv (U n)) := fun n ↦
    inPosSelfAdjointCone_posConeInv hα hμ (hU n) fun x ↦ by
      have h1 := loewnerLE_opNorm_smul_id (U n) x
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right (hU_norm n) (sq_nonneg ‖x‖))
  have hW_norm : ∀ n, ‖posConeInv (U n)‖ ≤ α⁻¹ := fun n ↦ opNorm_posConeInv_le hα (hU n)
  have hW_step : ∀ n, LoewnerLE (posConeInv (U (n + 1))) ((1 + η n) • posConeInv (U n)) := by
    intro n; have hc_pos : 0 < 1 + η n := by linarith [hη n]
    have hsmul_inv : posConeInv ((1 + η n) • U (n + 1)) =
        (1 + η n)⁻¹ • posConeInv (U (n + 1)) := by
      let uc : (H →L[ℝ] H)ˣ :=
        ⟨(1 + η n) • ContinuousLinearMap.id ℝ H, (1 + η n)⁻¹ • ContinuousLinearMap.id ℝ H,
          by ext x; simp [smul_smul, hc_pos.ne'], by ext x; simp [smul_smul, hc_pos.ne']⟩
      have hmul : (1 + η n) • U (n + 1) = (uc : H →L[ℝ] H) * U (n + 1) := by
        ext x; simp [uc, ContinuousLinearMap.mul_def]
      rw [posConeInv_def, posConeInv_def, hmul, Ring.inverse_mul (.inl uc.isUnit),
        Ring.inverse_unit]
      ext x; simp [uc, ContinuousLinearMap.mul_def]
    have hinv_le := loewnerLE_posConeInv_of_loewnerLE hα (hU n)
      (((hU (n + 1)).smul hc_pos.le).1) (hstep n)
    rw [hsmul_inv] at hinv_le
    simpa only [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul] using hinv_le.smul hc_pos.le
  exact ⟨hW_cone, hW_norm, hW_step,
    exists_posSelfAdjointCone_tendsto_of_loewnerLE_one_add (inv_pos.mpr hμ) hη hη_sum hW_cone
      ⟨α⁻¹, by rintro _ ⟨n, rfl⟩; exact hW_norm n⟩ (.inl hW_step)⟩

end HilbertVigier
end VigierAndCombettesVu
/-! ### Variable-Metric $\phi$-Quasi-Fejér Monotonicity and Opial Weak Convergence -/

section VariableMetricQuasiFejer
/-- Variable-metric $\phi$-quasi-Fejér monotonicity (Combettes–Vũ 2013, Definition 3.1): there
exists a nonnegative summable sequence $(\eta_n)$ such that for every $z \in C$ there exists a
nonnegative summable sequence $(\varepsilon_n)$ satisfying
$\phi(\|x_{n+1} - z\|_{W_{n+1}}) \le (1 + \eta_n) \phi(\|x_n - z\|_{W_n}) + \varepsilon_n$ for
all $n$. -/
def IsVarMetricQuasiFejer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : ℝ → ℝ) (W : ℕ → H →L[ℝ] H) (C : Set H) (x : ℕ → H) : Prop :=
  ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Summable η ∧
    ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Summable ε ∧
      ∀ n, φ (metricNorm (W (n + 1)) (x (n + 1) - z)) ≤
        (1 + η n) * φ (metricNorm (W n) (x n - z)) + ε n
/-- Definitional unfolding of `MonotoneOperator.IsVarMetricQuasiFejer`. -/
theorem isVarMetricQuasiFejer_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : ℝ → ℝ) (W : ℕ → H →L[ℝ] H) (C : Set H) (x : ℕ → H) :
    IsVarMetricQuasiFejer φ W C x =
      (∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Summable η ∧
        ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Summable ε ∧
          ∀ n, φ (metricNorm (W (n + 1)) (x (n + 1) - z)) ≤
            (1 + η n) * φ (metricNorm (W n) (x n - z)) + ε n) := rfl
/-- Pointwise characterization of `MonotoneOperator.IsVarMetricQuasiFejer`. -/
@[simp, grind =] theorem isVarMetricQuasiFejer_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : ℝ → ℝ} {W : ℕ → H →L[ℝ] H} {C : Set H} {x : ℕ → H} :
    IsVarMetricQuasiFejer φ W C x ↔
      ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧ Summable η ∧
        ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Summable ε ∧
          ∀ n, φ (metricNorm (W (n + 1)) (x (n + 1) - z)) ≤
            (1 + η n) * φ (metricNorm (W n) (x n - z)) + ε n := Iff.rfl
/-- Weak sequential cluster point predicate: $z \in H$ is a weak sequential cluster point of
$(x_n)$ if some strictly increasing subsequence $(x_{k(n)})$ converges weakly to $z$. -/
def IsWeakSeqClusterPt {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (x : ℕ → H) (z : H) : Prop :=
  ∃ k : ℕ → ℕ, StrictMono k ∧
    Tendsto (fun n ↦ toWeakSpace ℝ H (x (k n))) atTop (𝓝 (toWeakSpace ℝ H z))
/-- Definitional unfolding of `MonotoneOperator.IsWeakSeqClusterPt`. -/
theorem isWeakSeqClusterPt_def {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (x : ℕ → H) (z : H) :
    IsWeakSeqClusterPt x z =
      (∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (k n))) atTop (𝓝 (toWeakSpace ℝ H z))) := rfl
/-- Unfolding equivalence for `MonotoneOperator.IsWeakSeqClusterPt`. -/
@[simp, grind =] theorem isWeakSeqClusterPt_iff {H : Type*} [AddCommMonoid H] [Module ℝ H]
    [TopologicalSpace H] {x : ℕ → H} {z : H} :
    IsWeakSeqClusterPt x z ↔
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x (k n))) atTop (𝓝 (toWeakSpace ℝ H z)) := Iff.rfl

section HilbertQuasiFejer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **Combettes–Vũ (2013) Proposition 3.2(i)**: if $\phi : \mathbb{R} \to \mathbb{R}$ is
nonnegative and strictly increasing on $[0, \infty)$ with $\lim_{t \to +\infty} \phi(t) = +\infty$
(without continuity assumptions on $\phi$), $(W_n) \subset \mathcal{P}_\alpha(H)$ ($\alpha > 0$),
and $(x_n)$ is $\phi$-quasi-Fejér monotone with respect to $C$ relative to $(W_n)$, then
$(\|x_n - z\|_{W_n})$ converges for every $z \in C$. -/
theorem IsVarMetricQuasiFejer.tendsto_metricNorm {α : ℝ} (_hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_top : Tendsto φ atTop atTop)
    {W : ℕ → H →L[ℝ] H} (_hW : ∀ n, InPosSelfAdjointCone α (W n))
    {C : Set H} {x : ℕ → H} (hx : IsVarMetricQuasiFejer φ W C x) {z : H} (hz : z ∈ C) :
    ∃ l ≥ 0, Tendsto (fun n ↦ metricNorm (W n) (x n - z)) atTop (𝓝 l) := by
  obtain ⟨η, hη, hη_sum, hC⟩ := hx; obtain ⟨ε, hε, hε_sum, hrec⟩ := hC z hz
  let d : ℕ → ℝ := fun n ↦ metricNorm (W n) (x n - z)
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ metricNorm_nonneg (W n) (x n - z)
  let u : ℕ → ℝ := fun n ↦ φ (d n)
  have hrec' : ∀ n, u (n + 1) ≤ (1 + η n) * u n - (0 : ℕ → ℝ) n + ε n := fun n ↦ by
    simpa using hrec n
  obtain ⟨⟨M_u, hM_u⟩, -, -, ⟨L_u, -, hu_lim⟩⟩ :=
    robbins_siegmund_deterministic (fun n ↦ hφ_nn (d n) (hd_nn n)) hη (fun _ ↦ le_rfl) hε
      hrec' hη_sum hε_sum
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hφ_top.eventually_gt_atTop M_u)
  set T : ℝ := max 0 T₀
  have hd_le_T : ∀ n, d n ≤ T := fun n ↦ by
    by_contra hgt; push Not at hgt
    linarith [hT₀ (d n) ((le_max_right 0 T₀).trans hgt.le), hM_u (mem_range_self n)]
  have hd_conv : ∃ l : ℝ, Tendsto d atTop (𝓝 l) := by
    refine tendsto_of_no_upcrossings dense_univ ?_ (isBoundedUnder_of ⟨T, hd_le_T⟩)
      (isBoundedUnder_of ⟨0, hd_nn⟩)
    rintro a - b - hab ⟨hfa, hfb⟩
    obtain ⟨n₀, hn₀⟩ := hfa.exists
    have ha_pos : 0 < a := (hd_nn n₀).trans_lt hn₀
    have hlt_ab : φ a < φ b := hφ_mono ha_pos.le (ha_pos.trans hab).le hab
    have hlt_L : L_u ≤ φ a := by
      by_contra hgt; push Not at hgt
      obtain ⟨n, hn_lt, hn_gt⟩ := (hfa.and_eventually ((tendsto_order.mp hu_lim).1 _ hgt)).exists
      exact lt_irrefl _ ((hφ_mono (hd_nn n) ha_pos.le hn_lt).trans hn_gt)
    obtain ⟨n, hn_b, hn_u⟩ :=
      (hfb.and_eventually ((tendsto_order.mp hu_lim).2 ((φ a + φ b) / 2) (by linarith))).exists
    linarith [hφ_mono (ha_pos.trans hab).le (hd_nn n) hn_b]
  obtain ⟨l, hl⟩ := hd_conv
  exact ⟨l, ge_of_tendsto' hl hd_nn, hl⟩
/-- **Combettes–Vũ (2013) Proposition 3.2(ii)**: under the hypotheses of Proposition 3.2 with
$C \ne \emptyset$, the sequence $(x_n)$ is norm bounded in $H$. -/
theorem IsVarMetricQuasiFejer.isBounded_range {α : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_top : Tendsto φ atTop atTop)
    {W : ℕ → H →L[ℝ] H} (hW : ∀ n, InPosSelfAdjointCone α (W n))
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H} (hx : IsVarMetricQuasiFejer φ W C x) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨l, -, hl⟩ := hx.tendsto_metricNorm hα hφ_nn hφ_mono hφ_top hW hz₀
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hl 1 zero_lt_one
  let finMax : ℝ := (Finset.range (N₀ + 1)).sup' Finset.nonempty_range_add_one
    (fun k ↦ metricNorm (W k) (x k - z₀))
  set M : ℝ := max finMax (|l| + 1)
  have hsp : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M / Real.sqrt α + ‖z₀‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hdn : metricNorm (W n) (x n - z₀) ≤ M := by
    by_cases hn : N₀ ≤ n
    · have hdist := hN₀ n hn; rw [Real.dist_eq] at hdist
      exact (show metricNorm (W n) (x n - z₀) ≤ |l| + 1 by
        linarith [abs_lt.mp hdist, le_abs_self l]).trans (le_max_right _ _)
    · exact (Finset.le_sup' (fun k ↦ metricNorm (W k) (x k - z₀))
        (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
  have hlo := sqrt_lower_mul_norm_le_metricNorm ((hW n).isMetricOperator hα (le_refl _)) (x n - z₀)
  calc ‖x n‖ = ‖(x n - z₀) + z₀‖ := by abel_nf
    _ ≤ ‖x n - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ M / Real.sqrt α + ‖z₀‖ := add_le_add_left ((le_div_iff₀' hsp).mpr (hlo.trans hdn)) _
/-- **Combettes–Vũ (2013) Theorem 3.3 (variable-metric Opial theorem)**: let $\alpha > 0$, let
$\phi : \mathbb{R} \to \mathbb{R}$ be nonnegative and strictly increasing on $[0, \infty)$ with
$\lim_{t \to +\infty} \phi(t) = +\infty$, let $(W_n)$ and $W_\infty$ belong to
$\mathcal{P}_\alpha(H)$ with $W_n v \to W_\infty v$ strongly for all $v \in H$, let $C \subseteq H$
be nonempty, and let $(x_n)$ be $\phi$-quasi-Fejér monotone with respect to $C$ relative to
$(W_n)$. Then $(x_n)$ converges weakly to a point in $C$ if and only if every weak sequential
cluster point of $(x_n)$ belongs to $C$. -/
theorem IsVarMetricQuasiFejer.exists_mem_tendsto_toWeakSpace_iff_forall_isWeakSeqClusterPt
    {α : ℝ} (hα : 0 < α)
    {φ : ℝ → ℝ} (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_top : Tendsto φ atTop atTop)
    {W : ℕ → H →L[ℝ] H} (hW : ∀ n, InPosSelfAdjointCone α (W n))
    {W_inf : H →L[ℝ] H} (hW_inf : InPosSelfAdjointCone α W_inf)
    (hW_lim : ∀ v : H, Tendsto (fun n ↦ W n v) atTop (𝓝 (W_inf v)))
    {C : Set H} (hC : C.Nonempty) {x : ℕ → H} (hx : IsVarMetricQuasiFejer φ W C x) :
    (∃ x_bar ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ↔
      ∀ z : H, IsWeakSeqClusterPt x z → z ∈ C := by
  refine ⟨fun ⟨x_bar, hx_mem, hx_weak⟩ z ⟨k, hk, hkz⟩ ↦ ?_, fun hcl ↦ ?_⟩
  · exact ((toWeakSpace ℝ H).injective (tendsto_nhds_unique hkz (hx_weak.comp hk.tendsto_atTop))) ▸
      hx_mem
  · have hbdd := hx.isBounded_range hα hφ_nn hφ_mono hφ_top hW hC
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
    set R : ℝ := max 0 R₀
    have hxn_le : ∀ n, ‖x n‖ ≤ R := fun n ↦ (hR₀ (x n) (mem_range_self n)).trans (le_max_right 0 R₀)
    have huniq_cl : ∀ {z₁ z₂ : H}, IsWeakSeqClusterPt x z₁ → IsWeakSeqClusterPt x z₂ → z₁ = z₂ := by
      intro z₁ z₂ hz₁ hz₂
      obtain ⟨l₁, -, hl₁⟩ := hx.tendsto_metricNorm hα hφ_nn hφ_mono hφ_top hW (hcl z₁ hz₁)
      obtain ⟨l₂, -, hl₂⟩ := hx.tendsto_metricNorm hα hφ_nn hφ_mono hφ_top hW (hcl z₂ hz₂)
      have hexp : ∀ n : ℕ, metricNorm (W n) (x n - z₁) ^ 2 - metricNorm (W n) (x n - z₂) ^ 2 =
          ⟪z₁, W n z₁⟫_ℝ - ⟪z₂, W n z₂⟫_ℝ - 2 * ⟪x n, W n (z₁ - z₂)⟫_ℝ := fun n ↦ by
        rw [metricNorm_sq ((hW n).isMetricOperator hα (le_refl _)) (x n - z₁),
          metricNorm_sq ((hW n).isMetricOperator hα (le_refl _)) (x n - z₂),
          map_sub, map_sub, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_sub_right, inner_sub_right, map_sub, inner_sub_right]
        have hs1 : ⟪z₁, W n (x n)⟫_ℝ = ⟪x n, W n z₁⟫_ℝ := by rw [real_inner_comm, (hW n).inner_symm]
        have hs2 : ⟪z₂, W n (x n)⟫_ℝ = ⟪x n, W n z₂⟫_ℝ := by rw [real_inner_comm, (hW n).inner_symm]
        linarith
      set c : ℝ := (⟪z₁, W_inf z₁⟫_ℝ - ⟪z₂, W_inf z₂⟫_ℝ - (l₁ ^ 2 - l₂ ^ 2)) / 2
      have hinner_Wn_lim : Tendsto (fun n ↦ ⟪x n, W n (z₁ - z₂)⟫_ℝ) atTop (𝓝 c) :=
        ((((tendsto_const_nhds.inner (hW_lim z₁)).sub (tendsto_const_nhds.inner (hW_lim z₂))).sub
          ((hl₁.pow 2).sub (hl₂.pow 2))).div_const 2).congr fun n ↦ by rw [hexp n]; ring
      have hw_sub := (hW_lim (z₁ - z₂)).sub_const (W_inf (z₁ - z₂)); rw [sub_self] at hw_sub
      have herr_zero : Tendsto (fun n ↦ ⟪x n, W n (z₁ - z₂) - W_inf (z₁ - z₂)⟫_ℝ) atTop (𝓝 0) :=
        squeeze_zero_norm' (a := fun n ↦ R * ‖W n (z₁ - z₂) - W_inf (z₁ - z₂)‖)
          (Eventually.of_forall fun n ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hxn_le n) (norm_nonneg _)))
          (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hw_sub).const_mul R)
      have hinner_Winf_lim : Tendsto (fun n ↦ ⟪x n, W_inf (z₁ - z₂)⟫_ℝ) atTop (𝓝 c) := by
        have hsub := hinner_Wn_lim.sub herr_zero; rw [sub_zero] at hsub
        exact hsub.congr fun n ↦ by rw [← inner_sub_right, sub_sub_cancel]
      have heval : ∀ {z : H}, IsWeakSeqClusterPt x z → ⟪z, W_inf (z₁ - z₂)⟫_ℝ = c := by
        rintro z ⟨k, hk, hlim⟩
        have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim)
          (innerSL ℝ (W_inf (z₁ - z₂)))
        have h1' : Tendsto (fun m ↦ ⟪x (k m), W_inf (z₁ - z₂)⟫_ℝ) atTop
            (𝓝 ⟪z, W_inf (z₁ - z₂)⟫_ℝ) := by
          simpa only [innerSL_apply_apply, real_inner_comm] using h1
        exact tendsto_nhds_unique h1' (hinner_Winf_lim.comp hk.tendsto_atTop)
      have hzero : ⟪W_inf (z₁ - z₂), z₁ - z₂⟫_ℝ = 0 := by
        rw [real_inner_comm, inner_sub_left, heval hz₁, heval hz₂, sub_self]
      have hlo := hW_inf.2 (z₁ - z₂); rw [hzero] at hlo
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hlo hα) (sq_nonneg _))))
    have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd
    obtain ⟨x_bar, k₀, hk₀, hlim₀⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
    have hx_bar_cl : IsWeakSeqClusterPt x x_bar := ⟨k₀, hk₀, hlim₀⟩
    refine ⟨x_bar, hcl x_bar hx_bar_cl, tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun m ↦ x (ν (σ m))) fun m ↦ mem_range_self _
    exact ⟨fun m ↦ σ (τ m), (huniq_cl ⟨fun m ↦ ν (σ (τ m)), hνσ.comp hτ, hlim_z⟩ hx_bar_cl) ▸
      hlim_z⟩

end HilbertQuasiFejer
end VariableMetricQuasiFejer
/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section CompleteWitnesses
variable [CompleteSpace H]
/-- Nontrivial non-constant variable-metric witness $W_n = (1 + 2^{-n})\mathrm{Id}$ in
$\mathcal{P}_1(H)$ with $W_0 \ne W_1$, $\|W_n\| \le 2$, $W_{n+1} \preccurlyeq W_n$, and
$W_n u \to u$ strongly for all $u \in H$. -/
theorem varMetric_witness_convergent [Nontrivial H] :
    ∃ W : ℕ → H →L[ℝ] H,
      W 0 ≠ W 1 ∧ (∀ n, InPosSelfAdjointCone 1 (W n)) ∧ (∀ n, ‖W n‖ ≤ 2) ∧
        (∀ n, LoewnerLE (W (n + 1)) (W n)) ∧
        ∀ u : H, Tendsto (fun n ↦ W n u) atTop (𝓝 u) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let W : ℕ → H →L[ℝ] H := fun n ↦ (1 + (2⁻¹ : ℝ) ^ n) • ContinuousLinearMap.id ℝ H
  refine ⟨W, ?_, fun n ↦ ?_, fun n ↦ ?_, fun n x ↦ ?_, fun u ↦ ?_⟩
  · intro heq; have hv_eq := DFunLike.congr_fun heq v
    simp only [W, pow_zero, pow_one, smul_apply, ContinuousLinearMap.id_apply] at hv_eq
    have hsub : ((1 + 1 : ℝ) - (1 + 2⁻¹ : ℝ)) • v = 0 := by rw [sub_smul, hv_eq, sub_self]
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  · refine (inPosSelfAdjointCone_id (H := H)).smul (by positivity) |>.mono ?_
    linarith [show 0 ≤ (2⁻¹ : ℝ) ^ n by positivity]
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hid_le : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ H)]
  · simp only [W, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hpow : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x‖)
  · have hcoef : Tendsto (fun n : ℕ ↦ 1 + (2⁻¹ : ℝ) ^ n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    simpa [W] using hcoef.smul_const u
/-- Discontinuous-gauge witness: $\phi(t) = t$ for $t < 1$ and $\phi(t) = t + 1$ for $t \ge 1$ is
nonnegative and strictly increasing on $[0, \infty)$ with $\lim_{t \to +\infty} \phi(t) = +\infty$
while discontinuous at $t = 1$, and $x_n = 2^{-n} v$ is $\phi$-quasi-Fejér monotone relative to
$W_n = (1 + 2^{-n})\mathrm{Id}$ and converges weakly to $0 \in \{0\}$. -/
theorem varMetric_witness_discontinuous_phi [Nontrivial H] :
    ∃ (φ : ℝ → ℝ) (W : ℕ → H →L[ℝ] H) (x : ℕ → H),
      (∀ t ≥ 0, 0 ≤ φ t) ∧ StrictMonoOn φ (Set.Ici 0) ∧ Tendsto φ atTop atTop ∧
        ¬ ContinuousAt φ 1 ∧ (∀ n, InPosSelfAdjointCone 1 (W n)) ∧ x 0 ≠ x 1 ∧
        IsVarMetricQuasiFejer φ W {0} x ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let φ : ℝ → ℝ := fun t ↦ if t < 1 then t else t + 1
  let W : ℕ → H →L[ℝ] H := fun n ↦ (1 + (2⁻¹ : ℝ) ^ n) • ContinuousLinearMap.id ℝ H
  let x : ℕ → H := fun n ↦ (2⁻¹ : ℝ) ^ n • v
  have hφ_nn : ∀ t ≥ 0, 0 ≤ φ t := fun t ht ↦ by dsimp only [φ]; split_ifs <;> linarith
  have hφ_mono : StrictMonoOn φ (Set.Ici 0) := fun a _ b _ hab ↦ by
    dsimp only [φ]; split_ifs <;> linarith
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by dsimp only [φ, id]; split_ifs <;> linarith) tendsto_id
  have hφ_discont : ¬ ContinuousAt φ 1 := by
    intro hcont
    let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have h0 : Tendsto ((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (fun a : ℕ ↦ a + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hseq_lim : Tendsto seq atTop (𝓝 1) := by
      simpa [seq] using tendsto_const_nhds.sub
        (h0.congr fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring_nf)
    have hval : ∀ n, φ (seq n) = seq n := fun n ↦ by
      have hlt : seq n < 1 := by
        dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      simp [φ, hlt]
    have hlim1 : Tendsto (φ ∘ seq) atTop (𝓝 1) := hseq_lim.congr fun n ↦ (hval n).symm
    have hlim2 : Tendsto (φ ∘ seq) atTop (𝓝 2) := by
      have h2 := hcont.tendsto.comp hseq_lim
      rwa [show φ 1 = 2 by dsimp [φ]; norm_num] at h2
    linarith [tendsto_nhds_unique hlim1 hlim2]
  have hW_cone : ∀ n, InPosSelfAdjointCone 1 (W n) := fun n ↦ by
    refine (inPosSelfAdjointCone_id (H := H)).smul (by positivity) |>.mono ?_
    linarith [show 0 ≤ (2⁻¹ : ℝ) ^ n by positivity]
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have hsub : ((1 : ℝ) - 2⁻¹) • v = 0 := by rw [sub_smul]; simpa [x] using sub_eq_zero.mpr heq
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hd_anti : ∀ n, metricNorm (W (n + 1)) (x (n + 1) - 0) ≤ metricNorm (W n) (x n - 0) :=
    fun n ↦ by
      rw [sub_zero, sub_zero, metricNorm_def, metricNorm_def]
      refine Real.sqrt_le_sqrt ?_
      have hpow_nn : ∀ k : ℕ, 0 ≤ (2⁻¹ : ℝ) ^ k := fun k ↦ by positivity
      simp only [W, x, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_smul, mul_pow]
      rw [Real.norm_of_nonneg (hpow_nn (n + 1)), Real.norm_of_nonneg (hpow_nn n)]
      have h1 : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
      have h2 : 1 + (2⁻¹ : ℝ) ^ (n + 1) ≤ 1 + (2⁻¹ : ℝ) ^ n := by linarith
      gcongr
  have hqf : IsVarMetricQuasiFejer φ W {0} x :=
    ⟨0, fun _ ↦ le_rfl, summable_zero, fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨0, fun _ ↦ le_rfl, summable_zero, fun n ↦ by
        simp only [Pi.zero_apply, add_zero, one_mul]
        exact hφ_mono.monotoneOn (metricNorm_nonneg _ _) (metricNorm_nonneg _ _) (hd_anti n)⟩⟩
  have hx_norm : Tendsto x atTop (𝓝 0) := by
    simpa [x] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).smul_const v
  exact ⟨φ, W, x, hφ_nn, hφ_mono, hφ_top, hφ_discont, hW_cone, hx01, hqf,
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hx_norm⟩

end CompleteWitnesses
/-- Hypothesis-sharpness witness for `exists_mem_tendsto_toWeakSpace_iff_forall_isWeakSeqClusterPt`:
for $C = \{0\}$, $W_n \equiv \mathrm{Id}$, $\phi(t) = t$, and $x_n = (-1)^n v$ ($v \ne 0$), $(x_n)$
is $\phi$-quasi-Fejér monotone with respect to $C$, yet $v \notin C$ is a weak sequential cluster
point of $(x_n)$ and $(x_n)$ fails to converge weakly in $H$. -/
theorem varMetric_witness_cluster_pt_sharpness [Nontrivial H] :
    ∃ x : ℕ → H,
      IsVarMetricQuasiFejer id (fun _ ↦ ContinuousLinearMap.id ℝ H) {0} x ∧
        (∃ z : H, IsWeakSeqClusterPt x z ∧ z ∉ ({0} : Set H)) ∧
        ¬ ∃ y : H, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H y)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : ℕ → H := fun n ↦ (-1 : ℝ) ^ n • v
  have hnorm_eq : ∀ n, metricNorm (ContinuousLinearMap.id ℝ H) (x n - 0) = ‖v‖ := fun n ↦ by
    rw [sub_zero, metricNorm_def, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  have hqf : IsVarMetricQuasiFejer id (fun _ ↦ ContinuousLinearMap.id ℝ H) {0} x :=
    ⟨0, fun _ ↦ le_rfl, summable_zero, fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      exact ⟨0, fun _ ↦ le_rfl, summable_zero, fun n ↦ by
        simp only [Pi.zero_apply, add_zero, one_mul, id_eq, hnorm_eq]; exact le_rfl⟩⟩
  have heven : ∀ m : ℕ, x (2 * m) = v := fun m ↦ by simp [x, pow_mul]
  have hodd : ∀ m : ℕ, x (2 * m + 1) = -v := fun m ↦ by simp [x, pow_add, pow_mul]
  have hsm_even : StrictMono (fun m : ℕ ↦ 2 * m) :=
    fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab Nat.two_pos
  have hsm_odd : StrictMono (fun m : ℕ ↦ 2 * m + 1) :=
    fun _ _ hab ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hab Nat.two_pos) 1
  have hcl_v : IsWeakSeqClusterPt x v := ⟨fun m ↦ 2 * m, hsm_even,
    (tendsto_const_nhds (x := toWeakSpace ℝ H v)).congr fun m ↦ by dsimp only; rw [heven m]⟩
  refine ⟨x, hqf, ⟨v, hcl_v, fun hmem ↦ hv (Set.mem_singleton_iff.mp hmem)⟩, ?_⟩
  rintro ⟨y, hy⟩
  have hy_even : y = v := (toWeakSpace ℝ H).injective <| tendsto_nhds_unique
    (hy.comp hsm_even.tendsto_atTop)
    ((tendsto_const_nhds (x := toWeakSpace ℝ H v)).congr
      fun m ↦ by dsimp only [Function.comp_apply]; rw [heven m])
  have hy_odd : y = -v := (toWeakSpace ℝ H).injective <| tendsto_nhds_unique
    (hy.comp hsm_odd.tendsto_atTop)
    ((tendsto_const_nhds (x := toWeakSpace ℝ H (-v))).congr
      fun m ↦ by dsimp only [Function.comp_apply]; rw [hodd m])
  have h2v : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    calc v + v = v - (-v) := by abel
      _ = y - y := by rw [← hy_odd, hy_even]
      _ = 0 := sub_self y
  exact hv ((smul_eq_zero.mp h2v).resolve_left two_ne_zero)

end Witnesses
end MonotoneOperator
