/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.C0Dual
public import TauCeti.Analysis.Normed.Operator.MetricMaps

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Operator.LinearIsometry

/-!
# Metric Surjections and Subspace Duality of $c_0$

Develops additional characterizations and quotient-descent results for metric surjections
(`ContinuousLinearMap.IsMetricSurjection`) between normed spaces and applies them to the
canonical isometric identification of the strong dual of an arbitrary submodule of $c_0$ with a
quotient of $\ell^1$.

1. **Metric surjections (`ContinuousLinearMap.IsMetricSurjection`)**: unit-ball characterization
   $B_F(0, 1) \subseteq T(B_E(0, 1))$ and $\|T\| \le 1$, surjectivity, isometric precomposition
   $T^* : F^* \to E^*$, the Banach--Schauder metric-surjection criterion on a Banach domain $E$,
   and the induced linear isometry $E / \ker T \simeq_{\mathrm{li}}[\mathbb{K}] F$ together with
   its converse.
2. **Subspace duality of $c_0$ (`NormedSpace.JohnsonSzankowski`)**: for any family
   $(G_m)_{m \in \mathbb{N}}$ of finite-dimensional real normed spaces and any submodule
   $W \le c_0((G_m^*))$, the restriction map $\ell^1((G_m)) \to_{\mathrm{L}}[\mathbb{R}] W^*$
   is a metric surjection with kernel $W^\perp$, inducing
   $\ell^1((G_m)) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$, and specializing to scalar
   $c_0(\mathbb{N}, \mathbb{R})$ gives
   $\ell^1(\mathbb{N}, \mathbb{R}) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$.

## Main declarations

- `ContinuousLinearMap.IsMetricSurjection.ball_subset`,
  `PaperLib.ContinuousLinearMap.IsMetricSurjection.surjective`,
  `PaperLib.ContinuousLinearMap.IsMetricSurjection.opNorm_le_one`,
  `ContinuousLinearMap.IsMetricSurjection.isometry_precomp`,
  `ContinuousLinearMap.isMetricSurjection_iff_ball_subset`,
  `ContinuousLinearMap.isMetricSurjection_of_opNorm_le_one_of_norm_le_precomp`,
  `ContinuousLinearMap.IsMetricSurjection.quotientIso`,
  `ContinuousLinearMap.IsMetricSurjection.quotientIso_apply_mk`,
  `ContinuousLinearMap.isMetricSurjection_of_quotientIso`,
  `ContinuousLinearMap.isMetricSurjection_iff_exists_quotientIso`.
- `NormedSpace.JohnsonSzankowski.c0SumSubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.ker_c0SumSubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.isMetricSurjection_c0SumSubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.closedSubmoduleC0SumDualEquiv`.
- `NormedSpace.JohnsonSzankowski.c0RealDualEquiv`, `NormedSpace.JohnsonSzankowski.c0Annihilator`,
  `NormedSpace.JohnsonSzankowski.c0SubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.ker_c0SubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.isMetricSurjection_c0SubmoduleDualMap`,
  `NormedSpace.JohnsonSzankowski.closedSubmoduleC0DualEquiv`,
  `NormedSpace.JohnsonSzankowski.closedSubmoduleC0DualEquiv_apply_mk`.

## References

* Luigi D'Onofrio, *A scalar $c_0$-approximation criterion and gap-coordinate preduals for
  Lipschitz-free spaces*, arXiv:2606.22577 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace ContinuousLinearMap

section MetricSurjection

section Semiring

variable {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module R E] [Module S F]

/-- A metric surjection maps the open unit ball of the domain onto the open unit ball of
the codomain. -/
theorem IsMetricSurjection.ball_subset {T : E →SL[σ] F} (hT : T.IsMetricSurjection) :
    Metric.ball (0 : F) 1 ⊆ T '' Metric.ball (0 : E) 1 := by
  intro y hy
  rw [mem_ball_zero_iff] at hy
  obtain ⟨x, rfl, hx⟩ := hT.norm_lift y (sub_pos.mpr hy)
  exact ⟨x, mem_ball_zero_iff.mpr (by linarith), rfl⟩

/-- Every metric surjection is surjective. -/
theorem _root_.PaperLib.ContinuousLinearMap.IsMetricSurjection.surjective {T : E →SL[σ] F}
  (hT : T.IsMetricSurjection) :
    Function.Surjective T := fun y ↦
  let ⟨x, hx, _⟩ := hT.norm_lift y zero_lt_one
  ⟨x, hx⟩

end Semiring

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A metric surjection has operator norm at most $1$. -/
theorem _root_.PaperLib.ContinuousLinearMap.IsMetricSurjection.opNorm_le_one {T : E →L[𝕜] F}
  (hT : T.IsMetricSurjection) :
    ‖T‖ ≤ 1 :=
  opNorm_le_bound T zero_le_one fun x ↦ by simpa using hT.norm_le x

/-- The dual (precomposition) operator $T^* : F^* \to_{\mathrm{L}}[\mathbb{K}] E^*$ of a metric
surjection $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ is a linear isometry. -/
theorem IsMetricSurjection.isometry_precomp {T : E →L[𝕜] F} (hT : T.IsMetricSurjection) :
    Isometry (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :=
  AddMonoidHomClass.isometry_of_norm _ fun g ↦ opNorm_comp_of_isMetricSurjection g hT

end NontriviallyNormedField

section QuotientIso

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A metric surjection $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ descends to a canonical linear
isometry equivalence $E / \ker T \simeq_{\mathrm{li}}[\mathbb{K}] F$. -/
noncomputable def IsMetricSurjection.quotientIso {T : E →L[𝕜] F} (hT : T.IsMetricSurjection) :
    (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≃ₗᵢ[𝕜] F := by
  have : IsClosed (LinearMap.ker (T : E →ₗ[𝕜] F) : Set E) := isClosed_ker T
  let Tq : E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F) →L[𝕜] F :=
    (LinearMap.ker (T : E →ₗ[𝕜] F)).liftQL T le_rfl
  have hTq_norm : ‖Tq‖ ≤ 1 := by
    rw [(LinearMap.ker (T : E →ₗ[𝕜] F)).norm_liftQL T le_rfl]
    exact (PaperLib.ContinuousLinearMap.IsMetricSurjection.opNorm_le_one hT)
  have hnorm_eq : ∀ q : E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F), ‖Tq q‖ = ‖q‖ := by
    intro q
    refine le_antisymm ?_ ?_
    · calc ‖Tq q‖ ≤ ‖Tq‖ * ‖q‖ := Tq.le_opNorm q
        _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right hTq_norm (norm_nonneg q)
        _ = ‖q‖ := one_mul _
    · refine le_of_forall_pos_le_add fun r hr ↦ ?_
      obtain ⟨x, hx_eq, hx_lt⟩ := hT.norm_lift (Tq q) hr
      have hmk_eq : (LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ x = q := by
        obtain ⟨x₀, rfl⟩ := (LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ_surjective q
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change T (x - x₀) = 0
        rw [map_sub, sub_eq_zero]
        exact hx_eq
      calc ‖q‖ = ‖(LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ x‖ := by rw [hmk_eq]
        _ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le (LinearMap.ker (T : E →ₗ[𝕜] F)) x
        _ ≤ ‖Tq q‖ + r := hx_lt.le
  have hsurj : Function.Surjective Tq := fun y ↦
    let ⟨x, hx⟩ := (PaperLib.ContinuousLinearMap.IsMetricSurjection.surjective hT) y
    ⟨(LinearMap.ker (T : E →ₗ[𝕜] F)).mkQ x, hx⟩
  exact LinearIsometryEquiv.ofSurjective
    ({ toLinearMap := Tq.toLinearMap
       norm_map' := hnorm_eq } : (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) →ₗᵢ[𝕜] F) fun y ↦ by
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, hx⟩

/-- Evaluation of `IsMetricSurjection.quotientIso` on a quotient class $[x]$. -/
@[simp]
theorem IsMetricSurjection.quotientIso_apply_mk {T : E →L[𝕜] F} (hT : T.IsMetricSurjection)
    (x : E) :
    hT.quotientIso (Submodule.Quotient.mk x) = T x := by
  dsimp only [IsMetricSurjection.quotientIso]
  rfl

/-- Converse to `IsMetricSurjection.quotientIso`: if $T : E \to_{\mathrm{L}}[\mathbb{K}] F$
induces a linear isometry equivalence $E / \ker T \simeq_{\mathrm{li}}[\mathbb{K}] F$, then $T$ is
a metric surjection. -/
theorem isMetricSurjection_of_quotientIso (T : E →L[𝕜] F)
    (e : (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≃ₗᵢ[𝕜] F)
    (he : ∀ x : E, e (Submodule.Quotient.mk x) = T x) :
    T.IsMetricSurjection where
  norm_le x := by
    rw [← he x, LinearIsometryEquiv.norm_map]
    exact Submodule.Quotient.norm_mk_le (LinearMap.ker (T : E →ₗ[𝕜] F)) x
  norm_lift y {r} hr := by
    obtain ⟨x, hx_mk, hx_lt⟩ := Submodule.Quotient.norm_mk_lt (e.symm y) hr
    refine ⟨x, ?_, ?_⟩
    · rw [← he x, hx_mk, LinearIsometryEquiv.apply_symm_apply]
    · rwa [LinearIsometryEquiv.norm_map] at hx_lt

/-- A continuous linear map $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ is a metric surjection if and
only if its quotient descent $E / \ker T \to F$ is a linear isometry equivalence. -/
theorem isMetricSurjection_iff_exists_quotientIso (T : E →L[𝕜] F) :
    T.IsMetricSurjection ↔
      ∃ e : (E ⧸ LinearMap.ker (T : E →ₗ[𝕜] F)) ≃ₗᵢ[𝕜] F,
        ∀ x : E, e (Submodule.Quotient.mk x) = T x :=
  ⟨fun hT ↦ ⟨hT.quotientIso, hT.quotientIso_apply_mk⟩,
    fun ⟨e, he⟩ ↦ isMetricSurjection_of_quotientIso T e he⟩

end QuotientIso

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over an `RCLike` field, a continuous linear map $T : E \to_{\mathrm{L}}[\mathbb{K}] F$ is a
metric surjection if and only if $\|T\| \le 1$ and $T$ maps the open unit ball of $E$ onto the
open unit ball of $F$. -/
theorem isMetricSurjection_iff_ball_subset (T : E →L[𝕜] F) :
    T.IsMetricSurjection ↔ Metric.ball (0 : F) 1 ⊆ T '' Metric.ball (0 : E) 1 ∧ ‖T‖ ≤ 1 := by
  refine ⟨fun hT ↦ ⟨hT.ball_subset, (PaperLib.ContinuousLinearMap.IsMetricSurjection.opNorm_le_one
    hT)⟩, ?_⟩
  rintro ⟨hball, hnorm⟩
  refine ⟨fun x ↦
    (T.le_opNorm x).trans (by simpa using mul_le_of_le_one_left (norm_nonneg x) hnorm),
    fun y {r} hr ↦ ?_⟩
  set s : ℝ := ‖y‖ + r
  have hs : 0 < s := by positivity
  have hs_ne : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs.ne'
  have hy_ball : (s : 𝕜)⁻¹ • y ∈ Metric.ball (0 : F) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hs,
      inv_mul_lt_one₀ hs]
    dsimp only [s]
    linarith
  obtain ⟨u, hu_ball, hu_eq⟩ := hball hy_ball
  rw [mem_ball_zero_iff] at hu_ball
  refine ⟨(s : 𝕜) • u, ?_, ?_⟩
  · rw [map_smul, hu_eq, smul_inv_smul₀ hs_ne]
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hs]
    calc s * ‖u‖ < s * 1 := mul_lt_mul_of_pos_left hu_ball hs
      _ = ‖y‖ + r := mul_one s

/-- **Banach--Schauder metric surjection criterion.** If $E$ is a Banach space and
$T : E \to_{\mathrm{L}}[\mathbb{K}] F$ satisfies $\|T\| \le 1$ and
$\|g\| \le \|T^* g\|$ for every $g \in F^*$, then $T$ is a metric surjection. -/
theorem isMetricSurjection_of_opNorm_le_one_of_norm_le_precomp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (hnorm : ‖T‖ ≤ 1)
    (hadj : ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ ‖ContinuousLinearMap.precomp 𝕜 T g‖) :
    T.IsMetricSurjection := by
  have hK : ∀ g : StrongDual 𝕜 F, ‖g‖ ≤ (1 : NNReal) * ‖g.comp T‖ := fun g ↦ by
    simpa using hadj g
  have hcl : ∀ z : F, z ∈ closure (T '' Metric.closedBall (0 : E) ‖z‖) := fun z ↦ by
    simpa using T.mem_closure_image_closedBall_of_norm_le_norm_comp hK z
  refine ⟨fun x ↦
    (T.le_opNorm x).trans (by simpa using mul_le_of_le_one_left (norm_nonneg x) hnorm),
    fun y {r} hr ↦ ?_⟩
  set δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  have hstep : ∀ (n : ℕ) (z : F),
      ∃ u : E, ‖u‖ ≤ ‖z‖ ∧ ‖z - T u‖ < δ * ((1 : ℝ) / 2) ^ n := fun n z ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, hzu⟩ :=
      Metric.mem_closure_iff.mp (hcl z) (δ * ((1 : ℝ) / 2) ^ n) (by positivity)
    rw [mem_closedBall_zero_iff] at hu
    rw [dist_eq_norm] at hzu
    exact ⟨u, hu, hzu⟩
  choose step hstep_norm hstep_err using hstep
  let rem : ℕ → F := Nat.rec y (fun n z ↦ z - T (step n z))
  let seq : ℕ → E := fun n ↦ step n (rem n)
  have hrem_bound : ∀ n : ℕ, ‖rem (n + 1)‖ ≤ δ * ((1 : ℝ) / 2) ^ n := fun n ↦
    (hstep_err n (rem n)).le
  have hseq_bound : ∀ n : ℕ, ‖seq (n + 1)‖ ≤ δ * ((1 : ℝ) / 2) ^ n := fun n ↦
    (hstep_norm (n + 1) (rem (n + 1))).trans (hrem_bound n)
  have hsum_shift : Summable (fun n ↦ ‖seq (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hseq_bound
      (summable_geometric_two.mul_left δ)
  have hsum_norm : Summable (fun n ↦ ‖seq n‖) := (summable_nat_add_iff 1).mp hsum_shift
  have hsum : Summable seq := hsum_norm.of_norm
  let x : E := ∑' n, seq n
  have htele : ∀ N : ℕ, T (∑ i ∈ Finset.range N, seq i) = y - rem N := by
    intro N
    induction N with
    | zero => simp [rem]
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add, ih]
      change y - rem N + T (seq N) = y - (rem N - T (seq N))
      abel
  have hlim1 : Tendsto (fun N ↦ T (∑ i ∈ Finset.range N, seq i)) atTop (𝓝 (T x)) :=
    (T.continuous.tendsto x).comp hsum.hasSum.tendsto_sum_nat
  have hrem_tendsto : Tendsto rem atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hrem_bound ?_
    rw [← mul_zero δ]
    exact tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlim2 : Tendsto (fun N ↦ y - rem N) atTop (𝓝 (y - 0)) :=
    tendsto_const_nhds.sub hrem_tendsto
  simp only [htele, sub_zero] at hlim1 hlim2
  refine ⟨x, tendsto_nhds_unique hlim1 hlim2, ?_⟩
  have hx_le : ‖x‖ ≤ ∑' n, ‖seq n‖ := norm_tsum_le_tsum_norm hsum_norm
  have hsplit : ∑' n, ‖seq n‖ = ‖seq 0‖ + ∑' n, ‖seq (n + 1)‖ :=
    (hsum_norm.sum_add_tsum_nat_add 1).symm.trans (by simp)
  have hseq0 : ‖seq 0‖ ≤ ‖y‖ := hstep_norm 0 y
  have htail : ∑' n, ‖seq (n + 1)‖ ≤ 2 * δ := by
    calc ∑' n, ‖seq (n + 1)‖
        ≤ ∑' n, δ * ((1 : ℝ) / 2) ^ n :=
          hsum_shift.tsum_le_tsum hseq_bound (summable_geometric_two.mul_left δ)
      _ = δ * ∑' n, ((1 : ℝ) / 2) ^ n := tsum_mul_left
      _ = 2 * δ := by rw [tsum_geometric_two, mul_comm]
  have hr_gt : ‖y‖ + 2 * δ < ‖y‖ + r := by dsimp only [δ]; linarith
  linarith

end RCLike

end MetricSurjection

end ContinuousLinearMap

namespace NormedSpace

namespace JohnsonSzankowski

section SubspaceDuality

/-- Restriction of a dual linear isometry equivalence `e : X ≃ₗᵢ[ℝ] StrongDual ℝ E` to a submodule
`W : Submodule ℝ E` is a metric surjection onto `StrongDual ℝ W`. -/
private theorem isMetricSurjection_precomp_subtypeL_comp
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : X ≃ₗᵢ[ℝ] StrongDual ℝ E) (W : Submodule ℝ E) :
    ((ContinuousLinearMap.precomp ℝ W.subtypeL).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap).IsMetricSurjection where
  norm_le z := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun w ↦ by
    change ‖e z w.val‖ ≤ ‖z‖ * ‖w‖
    calc ‖e z w.val‖ ≤ ‖e z‖ * ‖w.val‖ := (e z).le_opNorm w.val
      _ = ‖z‖ * ‖w‖ := by rw [e.norm_map z]; rfl
  norm_lift φ {r} hr := by
    obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq W φ
    refine ⟨e.symm ψ, ?_, ?_⟩
    · ext w
      change e (e.symm ψ) w.val = φ w
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hψ_ext w
    · rw [LinearIsometryEquiv.norm_map, hψ_norm]
      linarith

section BlockC0

variable (G : ℕ → Type) [∀ m, NormedAddCommGroup (G m)] [∀ m, NormedSpace ℝ (G m)]
  [∀ m, FiniteDimensional ℝ (G m)]

/-- Restriction operator $\ell^1((G_m)) \to_{\mathrm{L}}[\mathbb{R}] W^*$ sending
$z \in \ell^1((G_m))$ to the restriction of `c0SumDualEquiv G z` to a submodule
$W \le c_0((G_m^*))$. -/
noncomputable def c0SumSubmoduleDualMap
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    lp G 1 →L[ℝ] StrongDual ℝ W :=
  (ContinuousLinearMap.precomp ℝ W.subtypeL).comp
    (c0SumDualEquiv G).toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation of `c0SumSubmoduleDualMap G W` on $z \in \ell^1((G_m))$ and $w \in W$. -/
@[simp]
theorem c0SumSubmoduleDualMap_apply
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (z : lp G 1) (w : W) :
    c0SumSubmoduleDualMap G W z w = lpOnePairing G z w.val := by
  dsimp only [c0SumSubmoduleDualMap]
  rfl

/-- The kernel of `c0SumSubmoduleDualMap G W` is `annihilatorSubmodule G W`. -/
theorem ker_c0SumSubmoduleDualMap
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    LinearMap.ker (c0SumSubmoduleDualMap G W : lp G 1 →ₗ[ℝ] StrongDual ℝ W) =
      annihilatorSubmodule G W := by
  ext z
  rw [LinearMap.mem_ker, mem_annihilatorSubmodule]
  exact ⟨fun hz x hx ↦ DFunLike.congr_fun hz ⟨x, hx⟩, fun hz ↦ by ext w; exact hz w.val w.property⟩

/-- The restriction operator `c0SumSubmoduleDualMap G W` is a metric surjection onto $W^*$. -/
theorem isMetricSurjection_c0SumSubmoduleDualMap
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    (c0SumSubmoduleDualMap G W).IsMetricSurjection :=
  isMetricSurjection_precomp_subtypeL_comp (c0SumDualEquiv G) W

/-- Canonical linear isometry equivalence
$\ell^1((G_m)) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$ for any submodule
$W \le c_0((G_m^*))$. -/
noncomputable def closedSubmoduleC0SumDualEquiv
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m)))) :
    (lp G 1 ⧸ annihilatorSubmodule G W) ≃ₗᵢ[ℝ] StrongDual ℝ W :=
  (Submodule.quotLIEOfEq _ _ (ker_c0SumSubmoduleDualMap G W).symm).trans
    (isMetricSurjection_c0SumSubmoduleDualMap G W).quotientIso

/-- Evaluation of `closedSubmoduleC0SumDualEquiv G W` on a quotient class $[z]$. -/
@[simp]
theorem closedSubmoduleC0SumDualEquiv_apply_mk
    (W : Submodule ℝ (c0Sum (fun m ↦ StrongDual ℝ (G m))))
    (z : lp G 1) (w : W) :
    closedSubmoduleC0SumDualEquiv G W (Submodule.Quotient.mk z) w = lpOnePairing G z w.val := by
  dsimp only [closedSubmoduleC0SumDualEquiv, Submodule.quotLIEOfEq,
    ContinuousLinearMap.IsMetricSurjection.quotientIso]
  rfl

end BlockC0

section ScalarC0

/-- Coordinatewise linear isometry equivalence
`lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ StrongDual ℝ ℝ) 1`. -/
private noncomputable def lpStrongDualRealEquiv :
    lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ StrongDual ℝ ℝ) 1 where
  toFun z := ⟨fun m ↦ ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (z m), by
    rw [← memℓp_norm_iff]
    simpa only [LinearIsometryEquiv.norm_map, memℓp_norm_iff] using z.memℓp⟩
  invFun w := ⟨fun m ↦ (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm (w m), by
    rw [← memℓp_norm_iff]
    simpa only [LinearIsometryEquiv.norm_map, memℓp_norm_iff] using w.memℓp⟩
  left_inv z :=
    lp.ext (funext fun m ↦ (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm_apply_apply (z m))
  right_inv w :=
    lp.ext (funext fun m ↦ (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).apply_symm_apply (w m))
  map_add' z w := lp.ext (funext fun m ↦ by
    change ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ ((z + w) m) =
      ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (z m) +
        ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (w m)
    rw [FunLike.coe_add, Pi.add_apply, map_add])
  map_smul' c z := lp.ext (funext fun m ↦ by
    change ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ ((c • z) m) =
      c • ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (z m)
    rw [FunLike.coe_smul, Pi.smul_apply, map_smul])
  norm_map' z :=
    lp.norm_eq_of_forall_norm_eq fun m ↦
      (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).norm_map (z m)

/-- Canonical linear isometry equivalence
$\ell^1(\mathbb{N}, \mathbb{R}) \simeq_{\mathrm{li}}[\mathbb{R}] c_0(\mathbb{N}, \mathbb{R})^*$,
factored through `C0DirectSum.dualEquiv` and `c0SumEquiv`. -/
noncomputable def c0RealDualEquiv :
    lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] StrongDual ℝ (c0Sum (fun _ : ℕ ↦ ℝ)) :=
  (lpStrongDualRealEquiv.trans (C0DirectSum.dualEquiv ℝ (fun _ : ℕ ↦ ℝ))).trans
    (LinearIsometryEquiv.precomp ℝ (c0SumEquiv (fun _ : ℕ ↦ ℝ)))

/-- Evaluation of `c0RealDualEquiv z` on $x \in c_0(\mathbb{N}, \mathbb{R})$. -/
@[simp]
theorem c0RealDualEquiv_apply (z : lp (fun _ : ℕ ↦ ℝ) 1) (x : c0Sum (fun _ : ℕ ↦ ℝ)) :
    c0RealDualEquiv z x = ∑' m, x.val m * z m := by
  simp only [c0RealDualEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.precomp_apply,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometry.coe_toContinuousLinearMap, C0DirectSum.dualEquiv_apply]
  refine tsum_congr fun m ↦ ?_
  change (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (z m)) (x.val m) = x.val m * z m
  simp [ContinuousLinearMap.toSpanSingletonLIE_apply, smul_eq_mul]

/-- The annihilator submodule in $\ell^1(\mathbb{N}, \mathbb{R})$ of a submodule
$W \le c_0(\mathbb{N}, \mathbb{R})$. -/
def c0Annihilator (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1) where
  carrier := {z : lp (fun _ : ℕ ↦ ℝ) 1 | ∀ x ∈ W, c0RealDualEquiv z x = 0}
  zero_mem' x _ := by simp
  add_mem' {z w} hz hw x hx := by simp [map_add, hz x hx, hw x hx]
  smul_mem' c {z} hz x hx := by simp [map_smul, hz x hx]

/-- Membership characterization for `c0Annihilator`. -/
@[simp]
theorem mem_c0Annihilator {W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))}
    {z : lp (fun _ : ℕ ↦ ℝ) 1} :
    z ∈ c0Annihilator W ↔ ∀ x ∈ W, c0RealDualEquiv z x = 0 := by
  dsimp only [c0Annihilator]
  rfl

/-- Restriction operator $\ell^1(\mathbb{N}, \mathbb{R}) \to_{\mathrm{L}}[\mathbb{R}] W^*$ sending
$z \in \ell^1(\mathbb{N}, \mathbb{R})$ to the restriction of `c0RealDualEquiv z` to
$W \le c_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def c0SubmoduleDualMap (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] StrongDual ℝ W :=
  (ContinuousLinearMap.precomp ℝ W.subtypeL).comp
    c0RealDualEquiv.toContinuousLinearEquiv.toContinuousLinearMap

/-- Evaluation of `c0SubmoduleDualMap W` on $z \in \ell^1(\mathbb{N}, \mathbb{R})$ and $w \in W$.
-/
@[simp]
theorem c0SubmoduleDualMap_apply (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ)))
    (z : lp (fun _ : ℕ ↦ ℝ) 1) (w : W) :
    c0SubmoduleDualMap W z w = c0RealDualEquiv z w.val := by
  dsimp only [c0SubmoduleDualMap]
  rfl

/-- The kernel of `c0SubmoduleDualMap W` is `c0Annihilator W`. -/
theorem ker_c0SubmoduleDualMap (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    LinearMap.ker (c0SubmoduleDualMap W : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] StrongDual ℝ W) =
      c0Annihilator W := by
  ext z
  rw [LinearMap.mem_ker, mem_c0Annihilator]
  exact ⟨fun hz x hx ↦ DFunLike.congr_fun hz ⟨x, hx⟩, fun hz ↦ by ext w; exact hz w.val w.property⟩

/-- The restriction operator `c0SubmoduleDualMap W` is a metric surjection onto $W^*$. -/
theorem isMetricSurjection_c0SubmoduleDualMap (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    (c0SubmoduleDualMap W).IsMetricSurjection :=
  isMetricSurjection_precomp_subtypeL_comp c0RealDualEquiv W

/-- Canonical linear isometry equivalence
$\ell^1(\mathbb{N}, \mathbb{R}) / W^\perp \simeq_{\mathrm{li}}[\mathbb{R}] W^*$ for any
submodule $W \le c_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def closedSubmoduleC0DualEquiv (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ))) :
    (lp (fun _ : ℕ ↦ ℝ) 1 ⧸ c0Annihilator W) ≃ₗᵢ[ℝ] StrongDual ℝ W :=
  (Submodule.quotLIEOfEq _ _ (ker_c0SubmoduleDualMap W).symm).trans
    (isMetricSurjection_c0SubmoduleDualMap W).quotientIso

/-- Evaluation of `closedSubmoduleC0DualEquiv W` on a quotient class $[z]$. -/
@[simp]
theorem closedSubmoduleC0DualEquiv_apply_mk (W : Submodule ℝ (c0Sum (fun _ : ℕ ↦ ℝ)))
    (z : lp (fun _ : ℕ ↦ ℝ) 1) (w : W) :
    closedSubmoduleC0DualEquiv W (Submodule.Quotient.mk z) w = c0RealDualEquiv z w.val := by
  dsimp only [closedSubmoduleC0DualEquiv, Submodule.quotLIEOfEq,
    ContinuousLinearMap.IsMetricSurjection.quotientIso]
  rfl

end ScalarC0

end SubspaceDuality

end JohnsonSzankowski

end NormedSpace
