module

public import PaperLib.Analysis.BallCovering.BasisConstants
public import PaperLib.Analysis.BanachLocalTheory.ProjectionConstant
public import Mathlib.Dynamics.BirkhoffSum.Average

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.IdempotentRange

/-!
# One-Complemented Subspaces and Finite-Dimensional Operator Mean Ergodic Theory

Building on `Submodule.IsOneComplemented` from `PaperLib.Analysis.BallCovering.BasisConstants`,
this module (`PaperLib.Analysis.Normed.ProjectionRigidity.FiniteMeanErgodic`) develops idempotent
characterizations of `1`-complementation, Cesàro averages of bounded linear endomorphisms
(`PaperLib.ContinuousLinearMap.cesaroMean`), the finite-dimensional operator mean ergodic theorem
(`PaperLib.ContinuousLinearMap.tendsto_cesaroMean_of_norm_le_one`), compactness of bounded
fixed-rank projection sets
(`PaperLib.ContinuousLinearMap.isCompact_idempotent_norm_le_finrank_eq`), and uniform lower
bounds greater than `1` on projection norms onto families of non-`1`-complemented subspaces
(`PaperLib.NormedSpace.exists_one_lt_norm_projection_of_not_isOneComplemented`).

## Main declarations

- `PaperLib.Submodule.isOneComplemented_iff_exists_isIdempotentElem`,
  `PaperLib.Submodule.IsOneComplemented.relativeProjectionConstant_eq_one`,
  `PaperLib.LinearIsometryEquiv.isOneComplemented_map_iff`,
  `PaperLib.Submodule.isOneComplemented_of_finrank_eq_one`:
  idempotent characterization, relative projection constant bridge, isometric invariance, and
  Hahn–Banach `1`-complementation of `1`-dimensional subspaces.
- `PaperLib.ContinuousLinearMap.cesaroMean`, `PaperLib.ContinuousLinearMap.cesaroMean_def`,
  `PaperLib.ContinuousLinearMap.cesaroMean_apply`, `PaperLib.ContinuousLinearMap.cesaroMean_zero`,
  `PaperLib.ContinuousLinearMap.cesaroMean_one`,
  `PaperLib.ContinuousLinearMap.birkhoffAverage_eq_cesaroMean`,
  `PaperLib.ContinuousLinearMap.norm_cesaroMean_le_one`: operator Cesàro averages
  `(N : 𝕜)⁻¹ • ∑ j < N, T ^ j`, comparison with `birkhoffAverage`, and contractive norm bounds.
- `PaperLib.ContinuousLinearMap.tendsto_cesaroMean_of_norm_le_one`: finite-dimensional operator
  mean ergodic theorem establishing operator-norm convergence of `cesaroMean 𝕜 T` to a norm-`1`
  idempotent projection onto `ker (T - 1)` along `range (1 - T)`.
- `PaperLib.ContinuousLinearMap.isCompact_idempotent_norm_le_finrank_eq`: compactness of bounded
  fixed-rank idempotent continuous linear operator sets in finite dimensions via
  `TauCeti.isLocallyConstant_finrank_range`.
- `PaperLib.NormedSpace.exists_one_lt_norm_projection_of_not_isOneComplemented`: uniform lower
  bound `1 < c ≤ ‖P‖` for all retractions onto subspaces whose dimension lies in a class `S` with
  no `1`-complemented subspaces.
- `PaperLib.NormedSpace.isOneComplemented_span_ones_fin_two`,
  `PaperLib.NormedSpace.not_isOneComplemented_zeroSum_piLp_one_fin_three`,
  `PaperLib.ContinuousLinearMap.tendsto_cesaroMean_swap_fin_two`: concrete positive and negative
  witnesses.

## References

* Tomasz Kobos, *Finite-dimensional normed spaces without small-norm hyperplane projections*,
  arXiv:2610.09113 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Module Set Topology
open scoped ENNReal

namespace PaperLib

namespace Submodule

section IdempotentChar

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem isIdempotentElem_subtypeL_comp {M : Submodule 𝕜 X} {P : X →L[𝕜] M}
    (hP : ∀ y : M, P y = y) :
    IsIdempotentElem (M.subtypeL.comp P) ∧
      LinearMap.range (M.subtypeL.comp P).toLinearMap = M ∧
      ‖M.subtypeL.comp P‖ ≤ ‖P‖ := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact congrArg Subtype.val (hP (P x))
  · ext x
    rw [LinearMap.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (P z).property, fun hx ↦ ⟨x, congrArg Subtype.val (hP ⟨x, hx⟩)⟩⟩
  · refine (ContinuousLinearMap.opNorm_comp_le M.subtypeL P).trans ?_
    have hsub : ‖M.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by rw [one_mul]; exact le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsub (norm_nonneg P)

/-- A subspace `M ⊆ X` is `1`-complemented iff it is the range of an idempotent continuous linear
endomorphism `Q : X →L[𝕜] X` with `‖Q‖ ≤ 1`. -/
theorem isOneComplemented_iff_exists_isIdempotentElem {M : Submodule 𝕜 X} :
    M.IsOneComplemented ↔
      ∃ Q : X →L[𝕜] X, IsIdempotentElem Q ∧ LinearMap.range Q.toLinearMap = M ∧ ‖Q‖ ≤ 1 := by
  constructor
  · intro hM
    obtain ⟨P, hP, hPnorm⟩ := _root_.Submodule.isOneComplemented_iff.1 hM
    obtain ⟨hQ_idem, hQ_range, hQ_le⟩ := isIdempotentElem_subtypeL_comp hP
    exact ⟨M.subtypeL.comp P, hQ_idem, hQ_range, hQ_le.trans hPnorm⟩
  · rintro ⟨Q, hQ, hrange, hQnorm⟩
    let P : X →L[𝕜] M :=
      Q.codRestrict M fun x ↦ hrange ▸ LinearMap.mem_range_self Q.toLinearMap x
    refine _root_.Submodule.isOneComplemented_iff.2 ⟨P, fun y ↦ Subtype.ext ?_, ?_⟩
    · obtain ⟨z, hz⟩ := (hrange.symm ▸ y.property : (y : X) ∈ LinearMap.range Q.toLinearMap)
      change Q (y : X) = (y : X)
      rw [← hz]
      exact congrArg (fun f : X →L[𝕜] X ↦ f z) hQ.eq
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      change ‖Q x‖ ≤ ‖x‖
      exact (Q.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hQnorm)

/-- Every nontrivial `1`-complemented subspace `M ⊆ X` has relative projection constant `1`. -/
theorem IsOneComplemented.relativeProjectionConstant_eq_one {M : Submodule 𝕜 X} [Nontrivial M]
    (h : M.IsOneComplemented) : M.relativeProjectionConstant = 1 := by
  refine le_antisymm ?_ M.one_le_relativeProjectionConstant
  obtain ⟨P, hP, hPnorm⟩ := _root_.Submodule.isOneComplemented_iff.1 h
  refine (Submodule.relativeProjectionConstant_le_of_retraction P hP).trans ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hPnorm

end IdempotentChar

section OneDim

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Hahn–Banach `1`-complementation of lines.** Over `ℝ` or `ℂ`, every `1`-dimensional
subspace `M` of a normed `𝕜`-vector space `X` is `1`-complemented. -/
theorem isOneComplemented_of_finrank_eq_one {M : Submodule 𝕜 X}
    (hdim : Module.finrank 𝕜 M = 1) : M.IsOneComplemented := by
  have hnt : Nontrivial M := Module.nontrivial_of_finrank_pos (hdim ▸ zero_lt_one)
  have : FiniteDimensional 𝕜 M := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hv_pos : 0 < ‖(v : X)‖ := norm_pos_iff.2 (Subtype.coe_ne_coe.2 hv)
  let u : M := ((‖(v : X)‖ : 𝕜)⁻¹) • v
  have hu_norm : ‖(u : X)‖ = 1 := by
    change ‖((‖(v : X)‖ : 𝕜)⁻¹) • (v : X)‖ = 1
    rw [norm_smul, norm_inv, RCLike.norm_coe_norm, inv_mul_cancel₀ hv_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have : ‖(u : X)‖ = 0 := by simp [h0]
    linarith
  obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector 𝕜 (u : X) (by simp [hu_norm])
  let P : X →L[𝕜] M := g.smulRight u
  refine _root_.Submodule.isOneComplemented_iff.2 ⟨P, fun y ↦ ?_, ?_⟩
  · have hspan : Submodule.span 𝕜 ({u} : Set M) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton hu_ne, hdim]
    have hy_mem : y ∈ Submodule.span 𝕜 ({u} : Set M) := hspan ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy_mem
    change g (c • (u : X)) • u = c • u
    rw [map_smul, smul_eq_mul, hg_val, hu_norm, RCLike.ofReal_one, mul_one]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    change ‖g x • u‖ ≤ ‖x‖
    rw [norm_smul]
    change ‖g x‖ * ‖(u : X)‖ ≤ ‖x‖
    rw [hu_norm, mul_one]
    exact (g.le_opNorm x).trans_eq (by rw [hg_norm, one_mul])

end OneDim

end Submodule

namespace LinearIsometryEquiv

private theorem isOneComplemented_map {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {M : Submodule 𝕜 X} (h : M.IsOneComplemented) (U : X ≃ₗᵢ[𝕜] Y) :
    (M.map U.toLinearEquiv.toLinearMap).IsOneComplemented := by
  obtain ⟨P, hP, hPnorm⟩ := Submodule.isOneComplemented_iff.1 h
  let M' : Submodule 𝕜 Y := M.map U.toLinearEquiv.toLinearMap
  let eM : M ≃ₗᵢ[𝕜] M' :=
    { toLinearEquiv := U.toLinearEquiv.submoduleMap M
      norm_map' := fun y ↦ U.norm_map y }
  let P' : Y →L[𝕜] M' :=
    eM.toLinearIsometry.toContinuousLinearMap.comp
      (P.comp U.symm.toLinearIsometry.toContinuousLinearMap)
  refine Submodule.isOneComplemented_iff.2 ⟨P', ?_, ?_⟩
  · rintro ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    change U (P (U.symm (U y))) = U y
    rw [U.symm_apply_apply]
    exact congrArg U (congrArg Subtype.val (hP ⟨y, hy⟩))
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]
    calc ‖P' y‖ = ‖eM (P (U.symm y))‖ := rfl
      _ = ‖P (U.symm y)‖ := eM.norm_map _
      _ ≤ ‖P‖ * ‖U.symm y‖ := P.le_opNorm _
      _ = ‖P‖ * ‖y‖ := by rw [U.symm.norm_map]
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hPnorm (norm_nonneg y)
      _ = ‖y‖ := one_mul _

/-- **Isometric invariance of `1`-complementation.** A linear isometric equivalence `U : X ≃ₗᵢ[𝕜] Y`
preserves and reflects `Submodule.IsOneComplemented`. -/
theorem isOneComplemented_map_iff {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (M : Submodule 𝕜 X) (U : X ≃ₗᵢ[𝕜] Y) :
    (M.map U.toLinearEquiv.toLinearMap).IsOneComplemented ↔ M.IsOneComplemented := by
  refine ⟨fun h ↦ ?_, fun h ↦ isOneComplemented_map h U⟩
  have hback : (M.map U.toLinearEquiv.toLinearMap).map U.symm.toLinearEquiv.toLinearMap = M := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      _root_.LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      simpa only [U.symm_apply_apply] using ha
    · intro hx
      exact ⟨U x, ⟨x, hx, rfl⟩, U.symm_apply_apply x⟩
  rw [← hback]
  exact isOneComplemented_map h U.symm

end LinearIsometryEquiv

namespace ContinuousLinearMap

/-- The **`N`-th Cesàro average** of a continuous linear endomorphism `T : E →L[𝕜] E` over
`𝕜 ∈ {ℝ, ℂ}`, defined by `(N : 𝕜)⁻¹ • ∑ j ∈ Finset.range N, T ^ j` (returning `0` at `N = 0`). -/
def cesaroMean (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) (N : ℕ) : E →L[𝕜] E :=
  (N : 𝕜)⁻¹ • ∑ j ∈ Finset.range N, T ^ j

section CesaroMean

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Defining formula for `PaperLib.ContinuousLinearMap.cesaroMean`. -/
theorem cesaroMean_def (T : E →L[𝕜] E) (N : ℕ) :
    cesaroMean 𝕜 T N = (N : 𝕜)⁻¹ • ∑ j ∈ Finset.range N, T ^ j :=
  (rfl)

/-- Pointwise evaluation formula for `PaperLib.ContinuousLinearMap.cesaroMean`. -/
@[simp, grind =]
theorem cesaroMean_apply (T : E →L[𝕜] E) (N : ℕ) (x : E) :
    cesaroMean 𝕜 T N x = (N : 𝕜)⁻¹ • ∑ j ∈ Finset.range N, (T ^ j) x := by
  simp [cesaroMean_def]

/-- The `0`-th Cesàro average vanishes by totalization. -/
@[simp]
theorem cesaroMean_zero (T : E →L[𝕜] E) : cesaroMean 𝕜 T 0 = 0 := by
  simp [cesaroMean_def]

/-- The `1`-st Cesàro average equals the identity operator. -/
@[simp]
theorem cesaroMean_one (T : E →L[𝕜] E) : cesaroMean 𝕜 T 1 = 1 := by
  simp [cesaroMean_def]

/-- Pointwise agreement of `birkhoffAverage 𝕜 T id` with
`PaperLib.ContinuousLinearMap.cesaroMean 𝕜 T`. -/
theorem birkhoffAverage_eq_cesaroMean (T : E →L[𝕜] E) (N : ℕ) (x : E) :
    birkhoffAverage 𝕜 T _root_.id N x = cesaroMean 𝕜 T N x := by
  simp [birkhoffAverage, birkhoffSum, cesaroMean_apply, pow_apply_eq_iterate]

private theorem norm_pow_le_one {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) (j : ℕ) : ‖T ^ j‖ ≤ 1 := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact _root_.ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ']
    calc ‖T * T ^ j‖ = ‖T.comp (T ^ j)‖ := rfl
      _ ≤ ‖T‖ * ‖T ^ j‖ := _root_.ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hT ih (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Every Cesàro average of a contraction `T` (`‖T‖ ≤ 1`) is a contraction
(`‖cesaroMean 𝕜 T N‖ ≤ 1`) for every `N ≥ 1`. -/
theorem norm_cesaroMean_le_one {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖cesaroMean 𝕜 T N‖ ≤ 1 := by
  rw [cesaroMean_def, norm_smul, norm_inv, RCLike.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.range N, T ^ j‖ ≤ N := by
    calc ‖∑ j ∈ Finset.range N, T ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖T ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ norm_pow_le_one hT j
      _ = N := by simp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, T ^ j‖ ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN_pos.le)
    _ = 1 := inv_mul_cancel₀ hN_pos.ne'

private theorem mul_cesaroMean_sub_cesaroMean (T : E →L[𝕜] E) (N : ℕ) :
    T * cesaroMean 𝕜 T N - cesaroMean 𝕜 T N = (N : 𝕜)⁻¹ • (T ^ N - 1) := by
  rw [cesaroMean_def, mul_smul_comm, ← smul_sub, Finset.mul_sum]
  congr 1
  have hsum : ∑ j ∈ Finset.range N, T * T ^ j - ∑ j ∈ Finset.range N, T ^ j =
      ∑ j ∈ Finset.range N, (T ^ (j + 1) - T ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
  rw [hsum, Finset.sum_range_sub (fun j ↦ T ^ j) N, pow_zero]

private theorem cesaroMean_mul_sub_cesaroMean (T : E →L[𝕜] E) (N : ℕ) :
    cesaroMean 𝕜 T N * T - cesaroMean 𝕜 T N = (N : 𝕜)⁻¹ • (T ^ N - 1) := by
  rw [cesaroMean_def, smul_mul_assoc, ← smul_sub, Finset.sum_mul]
  congr 1
  have hsum : ∑ j ∈ Finset.range N, T ^ j * T - ∑ j ∈ Finset.range N, T ^ j =
      ∑ j ∈ Finset.range N, (T ^ (j + 1) - T ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
  rw [hsum, Finset.sum_range_sub (fun j ↦ T ^ j) N, pow_zero]

end CesaroMean

section MeanErgodic

private theorem tendsto_clm_of_forall_tendsto {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {f : ℕ → E →L[𝕜] E} {P : E →L[𝕜] E}
    (hf : ∀ x : E, Tendsto (fun N ↦ f N x) atTop (𝓝 (P x))) :
    Tendsto f atTop (𝓝 P) := by
  let b := Module.finBasis 𝕜 E
  obtain ⟨C, hC, hC_op⟩ := b.exists_opNorm_le (F := E)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpt : ∀ i : Fin (Module.finrank 𝕜 E),
      ∀ᶠ N in atTop, ‖(f N - P) (b i)‖ ≤ ε / (2 * C) := by
    intro i
    have hδ : 0 < ε / (2 * C) := by positivity
    filter_upwards [(hf (b i)).eventually (Metric.ball_mem_nhds _ hδ)] with N hN
    rw [sub_apply, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hN).le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Filter.eventually_all.2 hpt)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖f N - P‖ ≤ C * (ε / (2 * C)) := hC_op (by positivity) (hN₀ N hN)
    _ = ε / 2 := by
      field_simp
    _ < ε := half_lt_self hε

/-- **Finite-dimensional operator mean ergodic theorem.** For every contraction `T : E →L[𝕜] E`
(`‖T‖ ≤ 1`) on a finite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}`, the Cesàro averages
`cesaroMean 𝕜 T N` converge in operator norm as `N → ∞` to an idempotent projection `P : E →L[𝕜] E`
of norm `‖P‖ ≤ 1` with `LinearMap.range P.toLinearMap = LinearMap.ker (T - 1).toLinearMap` and
`LinearMap.ker P.toLinearMap = LinearMap.range (1 - T).toLinearMap`. -/
theorem tendsto_cesaroMean_of_norm_le_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) :
    ∃ P : E →L[𝕜] E,
      IsIdempotentElem P ∧
      ‖P‖ ≤ 1 ∧
      LinearMap.range P.toLinearMap = LinearMap.ker (T - 1).toLinearMap ∧
      LinearMap.ker P.toLinearMap = LinearMap.range (1 - T).toLinearMap ∧
      Tendsto (cesaroMean 𝕜 T) atTop (𝓝 P) := by
  have : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper_rclike 𝕜 (E →L[𝕜] E)
  have hmem : ∀ N : ℕ, cesaroMean 𝕜 T (N + 1) ∈ Metric.closedBall (0 : E →L[𝕜] E) 1 := by
    intro N
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_cesaroMean_le_one hT (Nat.succ_pos N)
  obtain ⟨P, hP_ball, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E →L[𝕜] E) 1).tendsto_subseq hmem
  have hP_norm : ‖P‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hP_ball
  have hdiff_zero : Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • (T ^ N - 1)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun N : ℕ ↦ (2 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm (fun N ↦ ?_) hbd
    rw [norm_smul, norm_inv, RCLike.norm_natCast]
    have hpow : ‖T ^ N - 1‖ ≤ 2 := by
      calc ‖T ^ N - 1‖ ≤ ‖T ^ N‖ + ‖(1 : E →L[𝕜] E)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (norm_pow_le_one hT N) _root_.ContinuousLinearMap.norm_id_le
        _ = 2 := by norm_num
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg N)
  have hTP : T * P = P := by
    have hcont : Continuous (fun Q : E →L[𝕜] E ↦ T * Q - Q) :=
      (continuous_const.mul continuous_id).sub continuous_id
    have hlim1 : Tendsto (fun k ↦ T * cesaroMean 𝕜 T (φ k + 1) - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 (T * P - P)) := hcont.continuousAt.tendsto.comp hφ_tend
    have hlim2 : Tendsto (fun k ↦ T * cesaroMean 𝕜 T (φ k + 1) - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 0) := by
      simp_rw [mul_cesaroMean_sub_cesaroMean]
      exact hdiff_zero.comp (tendsto_add_atTop_nat 1 |>.comp hφ_mono.tendsto_atTop)
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim1 hlim2)
  have hPT : P * T = P := by
    have hcont : Continuous (fun Q : E →L[𝕜] E ↦ Q * T - Q) :=
      (continuous_id.mul continuous_const).sub continuous_id
    have hlim1 : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * T - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 (P * T - P)) := hcont.continuousAt.tendsto.comp hφ_tend
    have hlim2 : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * T - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 0) := by
      simp_rw [cesaroMean_mul_sub_cesaroMean]
      exact hdiff_zero.comp (tendsto_add_atTop_nat 1 |>.comp hφ_mono.tendsto_atTop)
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim1 hlim2)
  have hpowP : ∀ j : ℕ, T ^ j * P = P := by
    intro j
    induction j with
    | zero => rw [pow_zero, one_mul]
    | succ j ih => rw [pow_succ', mul_assoc, ih, hTP]
  have hmeanP : ∀ N : ℕ, cesaroMean 𝕜 T (N + 1) * P = P := by
    intro N
    have hN0 : ((N + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    rw [cesaroMean_def, smul_mul_assoc, Finset.sum_mul]
    simp_rw [hpowP, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hP_idem : IsIdempotentElem P := by
    have hlim : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * P) atTop (𝓝 (P * P)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp hφ_tend
    have hconst : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * P) atTop (𝓝 P) := by
      simp_rw [hmeanP]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  have hrange : LinearMap.range P.toLinearMap = LinearMap.ker (T - 1).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change (T - 1) (P y) = 0
      rw [sub_apply, one_apply_eq_self]
      change (T * P) y - P y = 0
      rw [hTP, sub_self]
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      change (T - 1) x = 0 at hx
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hx
      have hpowx : ∀ j : ℕ, (T ^ j) x = x := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hx]
      have hmeanx : ∀ N : ℕ, cesaroMean 𝕜 T (N + 1) x = x := by
        intro N
        have hN0 : ((N + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
        rw [cesaroMean_apply]
        simp_rw [hpowx]
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜,
          smul_smul, inv_mul_cancel₀ hN0, one_smul]
      have hlimx : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) x) atTop (𝓝 (P x)) :=
        (_root_.ContinuousLinearMap.apply 𝕜 E x).continuous.continuousAt.tendsto.comp hφ_tend
      have hconstx : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) x) atTop (𝓝 x) := by
        simp_rw [hmeanx]
        exact tendsto_const_nhds
      exact ⟨x, tendsto_nhds_unique hlimx hconstx⟩
  have hker : LinearMap.ker P.toLinearMap = LinearMap.range (1 - T).toLinearMap := by
    have hle : LinearMap.range (1 - T).toLinearMap ≤ LinearMap.ker P.toLinearMap := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change P ((1 - T) w) = 0
      rw [sub_apply, one_apply_eq_self, map_sub]
      change P w - (P * T) w = 0
      rw [hPT, sub_self]
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hker_eq : LinearMap.ker (1 - T).toLinearMap = LinearMap.ker (T - 1).toLinearMap := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      change (1 - T) x = 0 ↔ (T - 1) x = 0
      rw [sub_apply, sub_apply, one_apply_eq_self, sub_eq_zero, sub_eq_zero, eq_comm]
    have h1 := LinearMap.finrank_range_add_finrank_ker (1 - T).toLinearMap
    have h2 := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
    rw [hker_eq, ← hrange] at h1
    omega
  have htend_pt : ∀ x : E, Tendsto (fun N ↦ cesaroMean 𝕜 T N x) atTop (𝓝 (P x)) := by
    intro x
    have hPx_fix : T (P x) = P x := by
      change (T * P) x = P x
      rw [hTP]
    have hPx_tend : Tendsto (fun N ↦ cesaroMean 𝕜 T N (P x)) atTop (𝓝 (P x)) := by
      have hev : ∀ᶠ N in atTop, cesaroMean 𝕜 T N (P x) = P x := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hN)
        have hpow_fix : ∀ j : ℕ, (T ^ j) (P x) = P x := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hPx_fix]
        rw [cesaroMean_apply]
        simp_rw [hpow_fix]
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜,
          smul_smul, inv_mul_cancel₀ hN0, one_smul]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hx_sub_mem : x - P x ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact (congrArg (fun f : E →L[𝕜] E ↦ f x) hP_idem.eq).symm
    rw [hker] at hx_sub_mem
    obtain ⟨w, hw⟩ := hx_sub_mem
    have hsub_tend : Tendsto (fun N ↦ cesaroMean 𝕜 T N (x - P x)) atTop (𝓝 0) := by
      have hrew : ∀ N : ℕ,
          cesaroMean 𝕜 T N (x - P x) = -(((N : 𝕜)⁻¹ • (T ^ N - 1)) w) := by
        intro N
        rw [← hw]
        change cesaroMean 𝕜 T N ((1 - T) w) = -(((N : 𝕜)⁻¹ • (T ^ N - 1)) w)
        rw [sub_apply, one_apply_eq_self, map_sub]
        change (cesaroMean 𝕜 T N - cesaroMean 𝕜 T N * T) w = -(((N : 𝕜)⁻¹ • (T ^ N - 1)) w)
        rw [← neg_sub (cesaroMean 𝕜 T N * T) (cesaroMean 𝕜 T N), cesaroMean_mul_sub_cesaroMean,
          neg_apply]
      simp_rw [hrew]
      have h0 : Tendsto (fun N : ℕ ↦ ((N : 𝕜)⁻¹ • (T ^ N - 1)) w) atTop (𝓝 ((0 : E →L[𝕜] E) w)) :=
        ((_root_.ContinuousLinearMap.apply 𝕜 E w).continuous.tendsto 0).comp hdiff_zero
      simpa using h0.neg
    have hadd : ∀ N : ℕ, cesaroMean 𝕜 T N x = cesaroMean 𝕜 T N (P x) + cesaroMean 𝕜 T N (x - P x) :=
      fun N ↦ by rw [← map_add, add_sub_cancel]
    simp_rw [hadd]
    simpa using hPx_tend.add hsub_tend
  exact ⟨P, hP_idem, hP_norm, hrange, hker, tendsto_clm_of_forall_tendsto htend_pt⟩

end MeanErgodic

section Compactness

/-- In a finite-dimensional normed space `E` over `𝕜 ∈ {ℝ, ℂ}`, the set of idempotent continuous
linear operators `P : E →L[𝕜] E` with `‖P‖ ≤ C` and
`Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = d` is compact. -/
theorem isCompact_idempotent_norm_le_finrank_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (C : ℝ) (d : ℕ) :
    IsCompact {P : E →L[𝕜] E |
      IsIdempotentElem P ∧ ‖P‖ ≤ C ∧ Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = d} := by
  have : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper_rclike 𝕜 (E →L[𝕜] E)
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  let Idem : Set (E →L[𝕜] E) := {P : E →L[𝕜] E | IsIdempotentElem P}
  have hIdem_closed : IsClosed Idem :=
    isClosed_eq (continuous_id.mul continuous_id) continuous_id
  have hlc : IsLocallyConstant (fun P : Idem ↦ Module.finrank 𝕜 (P.val.range)) :=
    TauCeti.isLocallyConstant_finrank_range continuous_subtypeVal fun P ↦ P.property
  have hfiber_closed : IsClosed {P : Idem | Module.finrank 𝕜 P.val.range = d} :=
    hlc.isClosed_fiber d
  have himg_closed :
      IsClosed (Subtype.val '' {P : Idem | Module.finrank 𝕜 P.val.range = d}) :=
    (hIdem_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).1 hfiber_closed
  have htarget_eq :
      {P : E →L[𝕜] E |
        IsIdempotentElem P ∧ ‖P‖ ≤ C ∧ Module.finrank 𝕜 (LinearMap.range P.toLinearMap) = d} =
        Metric.closedBall (0 : E →L[𝕜] E) C ∩
          (Subtype.val '' {P : Idem | Module.finrank 𝕜 P.val.range = d}) := by
    ext P
    simp only [Set.mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      mem_image, Subtype.exists]
    constructor
    · rintro ⟨hP, hPC, hPd⟩
      exact ⟨hPC, P, hP, hPd, rfl⟩
    · rintro ⟨hPC, Q, hQ, hQd, rfl⟩
      exact ⟨hQ, hPC, hQd⟩
  rw [htarget_eq]
  exact (isCompact_closedBall (0 : E →L[𝕜] E) C).inter_right himg_closed

end Compactness

end ContinuousLinearMap

namespace NormedSpace

open _root_.PaperLib.ContinuousLinearMap

private theorem exists_one_lt_norm_projection_of_finrank_eq {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] (d : ℕ) (hd : 1 ≤ d)
    (hdnot : ∀ M : Submodule 𝕜 X, Module.finrank 𝕜 M = d → ¬ M.IsOneComplemented) :
    ∃ c : ℝ, 1 < c ∧
      ∀ (M : Submodule 𝕜 X), Module.finrank 𝕜 M = d →
        ∀ (P : X →L[𝕜] M), (∀ y : M, P y = y) → c ≤ ‖P‖ := by
  let K : Set (X →L[𝕜] X) :=
    {Q : X →L[𝕜] X |
      IsIdempotentElem Q ∧ ‖Q‖ ≤ 2 ∧ Module.finrank 𝕜 (LinearMap.range Q.toLinearMap) = d}
  have hK_compact : IsCompact K := isCompact_idempotent_norm_le_finrank_eq 2 d
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨2, one_lt_two, fun M hMd P hP ↦ ?_⟩
    by_contra! hP_lt
    obtain ⟨hQ_idem, hQ_range, hQ_le⟩ := Submodule.isIdempotentElem_subtypeL_comp hP
    have hQ_mem : M.subtypeL.comp P ∈ K := ⟨hQ_idem, hQ_le.trans hP_lt.le, by rw [hQ_range, hMd]⟩
    rw [hK_empty] at hQ_mem
    exact hQ_mem
  · obtain ⟨Q₀, hQ₀_mem, hQ₀_min⟩ := hK_compact.exists_isMinOn hK_ne continuous_norm.continuousOn
    rcases hQ₀_mem with ⟨hQ₀_idem, _, hQ₀_dim⟩
    have hQ₀_one_lt : 1 < ‖Q₀‖ := by
      have hnt : Nontrivial (LinearMap.range Q₀.toLinearMap) :=
        Module.nontrivial_of_finrank_pos (hQ₀_dim ▸ hd)
      obtain ⟨y, hy⟩ := exists_ne (0 : LinearMap.range Q₀.toLinearMap)
      have hy_pos : 0 < ‖(y : X)‖ := norm_pos_iff.2 (Subtype.coe_ne_coe.2 hy)
      have hQ₀y : Q₀ (y : X) = (y : X) := by
        obtain ⟨z, hz⟩ := y.property
        rw [← hz]
        exact congrArg (fun f : X →L[𝕜] X ↦ f z) hQ₀_idem.eq
      have h1_le : 1 ≤ ‖Q₀‖ := by
        have hle : ‖(y : X)‖ ≤ ‖Q₀‖ * ‖(y : X)‖ := by
          calc ‖(y : X)‖ = ‖Q₀ (y : X)‖ := congrArg norm hQ₀y.symm
            _ ≤ ‖Q₀‖ * ‖(y : X)‖ := Q₀.le_opNorm _
        exact (le_mul_iff_one_le_left hy_pos).1 hle
      refine lt_of_le_of_ne h1_le ?_
      intro h_eq
      have h1comp : (LinearMap.range Q₀.toLinearMap).IsOneComplemented :=
        Submodule.isOneComplemented_iff_exists_isIdempotentElem.2
          ⟨Q₀, hQ₀_idem, rfl, h_eq.symm.le⟩
      exact hdnot (LinearMap.range Q₀.toLinearMap) hQ₀_dim h1comp
    refine ⟨min ‖Q₀‖ 2, lt_min hQ₀_one_lt one_lt_two, fun M hMd P hP ↦ ?_⟩
    by_cases hP_le : ‖P‖ ≤ 2
    · obtain ⟨hQ_idem, hQ_range, hQ_le_P⟩ := Submodule.isIdempotentElem_subtypeL_comp hP
      have hQ_mem : M.subtypeL.comp P ∈ K :=
        ⟨hQ_idem, hQ_le_P.trans hP_le, by rw [hQ_range, hMd]⟩
      exact (min_le_left _ _).trans ((hQ₀_min hQ_mem).trans hQ_le_P)
    · exact (min_le_right _ _).trans (le_of_not_ge hP_le)

/-- **Uniform projection lower bound from absence of `1`-complementation.** If `X` is a
finite-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}` and no subspace `M ⊆ X` with
`Module.finrank 𝕜 M ∈ S` is `1`-complemented, then there exists a uniform constant `c > 1` such that
every continuous linear retraction `P : X →L[𝕜] M` onto any subspace `M` with `finrank 𝕜 M ∈ S`
satisfies `c ≤ ‖P‖`. -/
theorem exists_one_lt_norm_projection_of_not_isOneComplemented {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] (S : Set ℕ)
    (hS : ∀ M : Submodule 𝕜 X, Module.finrank 𝕜 M ∈ S → ¬ M.IsOneComplemented) :
    ∃ c : ℝ, 1 < c ∧
      ∀ (M : Submodule 𝕜 X), Module.finrank 𝕜 M ∈ S →
        ∀ (P : X →L[𝕜] M), (∀ y : M, P y = y) → c ≤ ‖P‖ := by
  classical
  let D : Finset ℕ := (Finset.range (Module.finrank 𝕜 X + 1)).filter (· ∈ S)
  rcases D.eq_empty_or_nonempty with hD_empty | hD_ne
  · refine ⟨2, one_lt_two, fun M hMS P _ ↦ ?_⟩
    exfalso
    have hlt : Module.finrank 𝕜 M < Module.finrank 𝕜 X + 1 :=
      Nat.lt_succ_of_le (Submodule.finrank_le M)
    have hmem : Module.finrank 𝕜 M ∈ D := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hMS⟩
    rw [hD_empty] at hmem
    exact Finset.notMem_empty _ hmem
  · have hd_pos : ∀ d ∈ D, 1 ≤ d := by
      intro d hdD
      have hdS : d ∈ S := (Finset.mem_filter.1 hdD).2
      refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      rw [h0] at hdS
      exact hS ⊥ (by simpa using hdS) Submodule.isOneComplemented_bot
    have hchoice : ∀ d : {d : ℕ // d ∈ D},
        ∃ c : ℝ, 1 < c ∧
          ∀ (M : Submodule 𝕜 X), Module.finrank 𝕜 M = d.val →
            ∀ (P : X →L[𝕜] M), (∀ y : M, P y = y) → c ≤ ‖P‖ := by
      rintro ⟨d, hd⟩
      exact exists_one_lt_norm_projection_of_finrank_eq d (hd_pos d hd)
        fun M hMd h1c ↦ hS M (hMd ▸ (Finset.mem_filter.1 hd).2) h1c
    choose c_fun hc_gt hc_le using hchoice
    let c_map : ℕ → ℝ := fun d ↦ if hd : d ∈ D then c_fun ⟨d, hd⟩ else 2
    refine ⟨D.inf' hD_ne c_map, ?_, fun M hMS P hP ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro d hd
      simpa [c_map, hd] using hc_gt ⟨d, hd⟩
    · have hlt : Module.finrank 𝕜 M < Module.finrank 𝕜 X + 1 :=
        Nat.lt_succ_of_le (Submodule.finrank_le M)
      have hmem : Module.finrank 𝕜 M ∈ D := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hMS⟩
      have hinf : D.inf' hD_ne c_map ≤ c_map (Module.finrank 𝕜 M) := Finset.inf'_le c_map hmem
      refine hinf.trans ?_
      simpa [c_map, hmem] using hc_le ⟨Module.finrank 𝕜 M, hmem⟩ M rfl P hP

section Witnesses

/-- **Positive `1`-complementation witness.** In `Fin 2 → ℝ`, the `1`-dimensional diagonal subspace
`ℝ · (1, 1)` is `1`-complemented and has relative projection constant `1`. -/
theorem isOneComplemented_span_ones_fin_two :
    let M : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {fun _ : Fin 2 ↦ (1 : ℝ)}
    M.IsOneComplemented ∧ M.relativeProjectionConstant = 1 := by
  intro M
  have hv : (fun _ : Fin 2 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have := congrFun h 0
    norm_num at this
  have hdim : Module.finrank ℝ M = 1 := finrank_span_singleton hv
  have hnt : Nontrivial M := Module.nontrivial_of_finrank_pos (hdim ▸ zero_lt_one)
  have h1c : M.IsOneComplemented := Submodule.isOneComplemented_of_finrank_eq_one hdim
  exact ⟨h1c, PaperLib.Submodule.IsOneComplemented.relativeProjectionConstant_eq_one h1c⟩

/-- **Negative `1`-complementation witness.** In `ℓ_1^3(ℝ)` (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`), the
`2`-dimensional zero-sum hyperplane `M = ker (x₀ + x₁ + x₂)` is not `1`-complemented. -/
theorem not_isOneComplemented_zeroSum_piLp_one_fin_three :
    ∃ M : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)),
      Module.finrank ℝ M = 2 ∧ ¬ M.IsOneComplemented := by
  let φ_base : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by dsimp; ring
      map_smul' := fun r x ↦ by dsimp; ring }
  let φ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) →ₗ[ℝ] ℝ :=
    φ_base.comp (WithLp.linearEquiv 1 ℝ (Fin 3 → ℝ)).toLinearMap
  let M : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := LinearMap.ker φ
  have hmem (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : u ∈ M ↔ u.ofLp 0 + u.ofLp 1 + u.ofLp 2 = 0 :=
    Iff.rfl
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨WithLp.toLp 1 ![r, 0, 0], ?_⟩
    change r + 0 + 0 = r
    ring
  have hdim_amb : Module.finrank ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) = 3 := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin 3 → ℝ)).finrank_eq, Module.finrank_fin_fun]
  have hdim : Module.finrank ℝ M = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, hdim_amb] at hrk
    change 1 + Module.finrank ℝ M = 3 at hrk
    omega
  refine ⟨M, hdim, ?_⟩
  intro h1c
  obtain ⟨P, hP, hPnorm⟩ := Submodule.isOneComplemented_iff.1 h1c
  let e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![1, 0, 0]
  let e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![0, 1, 0]
  let e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![0, 0, 1]
  have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num [e₀]
  have he₁ : ‖e₁‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num [e₁]
  have he₂ : ‖e₂‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]; norm_num [e₂]
  have hdiff01 : e₀ - e₁ ∈ M := by rw [hmem]; norm_num [e₀, e₁]
  have hdiff02 : e₀ - e₂ ∈ M := by rw [hmem]; norm_num [e₀, e₂]
  have hP01 : (P e₀).val - (P e₁).val = e₀ - e₁ := by
    have hsub := congrArg Subtype.val (hP ⟨e₀ - e₁, hdiff01⟩)
    rwa [map_sub, Submodule.coe_sub] at hsub
  have hP02 : (P e₀).val - (P e₂).val = e₀ - e₂ := by
    have hsub := congrArg Subtype.val (hP ⟨e₀ - e₂, hdiff02⟩)
    rwa [map_sub, Submodule.coe_sub] at hsub
  set u₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₀).val
  set u₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₁).val
  set u₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₂).val
  set a := u₀.ofLp 0
  set b := u₀.ofLp 1
  set c := u₀.ofLp 2
  have habc : a + b + c = 0 := (hmem u₀).1 (P e₀).property
  have hu₁0 : u₁.ofLp 0 = a - 1 := by
    have h0 := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hP01
    change a - u₁.ofLp 0 = 1 - 0 at h0
    linarith
  have hu₁1 : u₁.ofLp 1 = b + 1 := by
    have h1 := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hP01
    change b - u₁.ofLp 1 = 0 - 1 at h1
    linarith
  have hu₁2 : u₁.ofLp 2 = c := by
    have h2 := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 2) hP01
    change c - u₁.ofLp 2 = 0 - 0 at h2
    linarith
  have hu₂0 : u₂.ofLp 0 = a - 1 := by
    have h0 := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hP02
    change a - u₂.ofLp 0 = 1 - 0 at h0
    linarith
  have hu₂1 : u₂.ofLp 1 = b := by
    have h1 := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hP02
    change b - u₂.ofLp 1 = 0 - 0 at h1
    linarith
  have hu₂2 : u₂.ofLp 2 = c + 1 := by
    have h2 := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 2) hP02
    change c - u₂.ofLp 2 = 0 - 1 at h2
    linarith
  have hnorm_sum : (4 : ℝ) ≤ ‖u₀‖ + ‖u₁‖ + ‖u₂‖ := by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, hu₁0, hu₁1, hu₁2, hu₂0, hu₂1, hu₂2]
    change 4 ≤ (|a| + |b| + |c|) + (|a - 1| + |b + 1| + |c|) + (|a - 1| + |b| + |c + 1|)
    linarith [le_abs_self a, neg_le_abs (a - 1), neg_le_abs b, le_abs_self (b + 1),
      neg_le_abs c, le_abs_self (c + 1)]
  have h0 : ‖u₀‖ ≤ 1 := by
    calc ‖u₀‖ = ‖P e₀‖ := rfl
      _ ≤ ‖P‖ * ‖e₀‖ := P.le_opNorm e₀
      _ ≤ 1 * 1 := mul_le_mul hPnorm he₀.le (norm_nonneg e₀) zero_le_one
      _ = 1 := one_mul 1
  have h1 : ‖u₁‖ ≤ 1 := by
    calc ‖u₁‖ = ‖P e₁‖ := rfl
      _ ≤ ‖P‖ * ‖e₁‖ := P.le_opNorm e₁
      _ ≤ 1 * 1 := mul_le_mul hPnorm he₁.le (norm_nonneg e₁) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ‖u₂‖ ≤ 1 := by
    calc ‖u₂‖ = ‖P e₂‖ := rfl
      _ ≤ ‖P‖ * ‖e₂‖ := P.le_opNorm e₂
      _ ≤ 1 * 1 := mul_le_mul hPnorm he₂.le (norm_nonneg e₂) zero_le_one
      _ = 1 := one_mul 1
  linarith

end Witnesses

end NormedSpace

namespace ContinuousLinearMap

/-- **Cesàro convergence witness on `Fin 2 → ℝ`.** For the coordinate-swap isometry
`T (x₀, x₁) = (x₁, x₀)` on `Fin 2 → ℝ`, we have `‖T‖ ≤ 1`, `T ≠ 1`, and
`cesaroMean ℝ T` converges in operator norm to the nontrivial norm-one projection
`P = (2 : ℝ)⁻¹ • (1 + T)` onto the diagonal. -/
theorem tendsto_cesaroMean_swap_fin_two :
    let T_lin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x i ↦ x (Equiv.swap (0 : Fin 2) 1 i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      T_lin.mkContinuous 1 fun x ↦ by
        rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
        intro i
        exact norm_le_pi_norm x (Equiv.swap (0 : Fin 2) 1 i)
    let P : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (2 : ℝ)⁻¹ • (1 + T)
    ‖T‖ ≤ 1 ∧ T ≠ 1 ∧ IsIdempotentElem P ∧ ‖P‖ ≤ 1 ∧ P ≠ 0 ∧ P ≠ 1 ∧
      Tendsto (cesaroMean ℝ T) Filter.atTop (nhds P) := by
  intro T_lin T P
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hT_apply (x : Fin 2 → ℝ) (i : Fin 2) : T x i = x (Equiv.swap (0 : Fin 2) 1 i) := rfl
  have hT_ne : T ≠ 1 := by
    intro h
    have h0 := congrFun (congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ f ![1, 0]) h) 0
    simp [hT_apply] at h0
  have hTT : T * T = 1 := by
    ext x i
    change T (T x) i = x i
    rw [hT_apply, hT_apply, Equiv.swap_apply_self]
  have hP_idem : IsIdempotentElem P := by
    change P * P = P
    dsimp [P]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + T) * (1 + T) = (2 : ℝ) • (1 + T) := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hTT, two_smul]
      abel
    rw [hmul, smul_smul]
    norm_num
  have hP_norm : ‖P‖ ≤ 1 := by
    dsimp [P]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    calc (2 : ℝ)⁻¹ * ‖(1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) + T‖
        ≤ 2⁻¹ * (‖(1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))‖ + ‖T‖) := by gcongr; exact norm_add_le _ _
      _ ≤ 2⁻¹ * (1 + 1) := by gcongr; exact _root_.ContinuousLinearMap.norm_id_le
      _ = 1 := by norm_num
  have hP_ne_zero : P ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ f ![1, 1]) h) 0
    simp [P, hT_apply] at h0
  have hP_ne_one : P ≠ 1 := by
    intro h
    have h0 := congrFun (congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ f ![1, 0]) h) 0
    simp [P, hT_apply] at h0
  obtain ⟨P', hP'_idem, _, hP'_range, hP'_ker, hP'_tend⟩ :=
    tendsto_cesaroMean_of_norm_le_one T hT_norm
  have hP_range : LinearMap.range P.toLinearMap = LinearMap.ker (T - 1).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change (T - 1) (P x) = 0
      rw [sub_apply, one_apply_eq_self, sub_eq_zero]
      change (T * P) x = P x
      have hTP : T * P = P := by
        dsimp [P]
        rw [mul_smul_comm, mul_add, mul_one, hTT, add_comm]
      rw [hTP]
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      change (T - 1) x = 0 at hx
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hx
      refine ⟨x, ?_⟩
      change ((2 : ℝ)⁻¹ • (x + T x)) = x
      rw [hx, ← two_smul ℝ x, smul_smul]
      norm_num
  have hP_ker : LinearMap.ker P.toLinearMap = LinearMap.range (1 - T).toLinearMap := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      change P x = 0 at hx
      have hx_add : x + T x = 0 := by
        have h0 : (2 : ℝ)⁻¹ • (x + T x) = 0 := hx
        exact (smul_eq_zero.1 h0).resolve_left (by norm_num)
      refine ⟨(2 : ℝ)⁻¹ • x, ?_⟩
      change (1 - T) ((2 : ℝ)⁻¹ • x) = x
      rw [sub_apply, one_apply_eq_self, map_smul, ← smul_sub]
      have hTx : T x = -x := eq_neg_of_add_eq_zero_right hx_add
      rw [hTx, sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
      norm_num
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change P ((1 - T) w) = 0
      rw [sub_apply, one_apply_eq_self, map_sub]
      change (P - P * T) w = 0
      have hPT : P * T = P := by
        dsimp [P]
        rw [smul_mul_assoc, add_mul, one_mul, hTT, add_comm]
      rw [hPT, sub_self, zero_apply]
  have hP_eq : P' = P :=
    _root_.ContinuousLinearMap.IsIdempotentElem.ext hP'_idem hP_idem
      ⟨hP'_range.trans hP_range.symm, hP'_ker.trans hP_ker.symm⟩
  exact ⟨hT_norm, hT_ne, hP_idem, hP_norm, hP_ne_zero, hP_ne_one, hP_eq ▸ hP'_tend⟩

end ContinuousLinearMap

end PaperLib
