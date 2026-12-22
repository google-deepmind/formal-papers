module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import TauCeti.Analysis.Normed.Operator.Compact.Restriction
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-!
# Osborn Spectral Perturbation Theory for Compact Operators

Abstract spectral perturbation theory of Osborn (1975) for compact linear operators on real and
complex Banach and Hilbert spaces, built on Mathlib's `ContinuousLinearMap` and TauCeti's
Riesz--Schauder decomposition for compact operators.
-/
@[expose] public section
open scoped InnerProductSpace BigOperators
namespace ContinuousLinearMap
/-! ### Section 1: Generalized eigenspaces, Riesz ascent, and compactness -/
section GeneralizedEigenspace
variable {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [TopologicalSpace X] [AddCommGroup X]
  [IsTopologicalAddGroup X] [Module 𝕜 X] [ContinuousSMul 𝕜 X]
/-- The shifted bounded linear operator `μ • 1 - T`. -/
def shiftedCLM (T : X →L[𝕜] X) (μ : 𝕜) : X →L[𝕜] X := μ • (1 : X →L[𝕜] X) - T
lemma shiftedCLM_def (T : X →L[𝕜] X) (μ : 𝕜) : shiftedCLM T μ = μ • (1 : X →L[𝕜] X) - T := rfl
@[simp] lemma shiftedCLM_apply (T : X →L[𝕜] X) (μ : 𝕜) (x : X) :
    shiftedCLM T μ x = μ • x - T x := rfl
/-- The `k`-th iterated kernel `ker ((μ • 1 - T) ^ k)` of `T` at `μ`. -/
def iteratedKernel (T : X →L[𝕜] X) (μ : 𝕜) (k : ℕ) : Submodule 𝕜 X :=
  LinearMap.ker ((shiftedCLM T μ ^ k : X →L[𝕜] X) : X →ₗ[𝕜] X)
lemma iteratedKernel_def (T : X →L[𝕜] X) (μ : 𝕜) (k : ℕ) :
    iteratedKernel T μ k = LinearMap.ker ((shiftedCLM T μ ^ k : X →L[𝕜] X) : X →ₗ[𝕜] X) := rfl
@[simp] lemma mem_iteratedKernel_iff {T : X →L[𝕜] X} {μ : 𝕜} {k : ℕ} {x : X} :
    x ∈ iteratedKernel T μ k ↔ (shiftedCLM T μ ^ k) x = 0 := Iff.rfl
@[simp] lemma iteratedKernel_zero (T : X →L[𝕜] X) (μ : 𝕜) : iteratedKernel T μ 0 = ⊥ := by
  ext x; simp [mem_iteratedKernel_iff]
lemma iteratedKernel_one (T : X →L[𝕜] X) (μ : 𝕜) :
    iteratedKernel T μ 1 = LinearMap.ker (shiftedCLM T μ : X →ₗ[𝕜] X) := by
  simp [iteratedKernel_def]
lemma iteratedKernel_mono (T : X →L[𝕜] X) (μ : 𝕜) : Monotone (iteratedKernel T μ) :=
  fun _ _ h x hx => by
    rw [mem_iteratedKernel_iff] at hx ⊢
    rw [← Nat.sub_add_cancel h, pow_add, mul_apply_eq_comp, hx, map_zero]
/-- `HasAscent T μ α` states that `α` is the least index where `iteratedKernel T μ` stabilizes. -/
def HasAscent (T : X →L[𝕜] X) (μ : 𝕜) (α : ℕ) : Prop :=
  iteratedKernel T μ (α + 1) = iteratedKernel T μ α ∧
    ∀ k < α, iteratedKernel T μ k < iteratedKernel T μ (k + 1)
lemma hasAscent_def (T : X →L[𝕜] X) (μ : 𝕜) (α : ℕ) :
    HasAscent T μ α ↔ iteratedKernel T μ (α + 1) = iteratedKernel T μ α ∧
      ∀ k < α, iteratedKernel T μ k < iteratedKernel T μ (k + 1) := Iff.rfl
lemma hasAscent_iff (T : X →L[𝕜] X) (μ : 𝕜) (α : ℕ) :
    HasAscent T μ α ↔ iteratedKernel T μ (α + 1) = iteratedKernel T μ α ∧
      ∀ k < α, iteratedKernel T μ (k + 1) ≠ iteratedKernel T μ k :=
  and_congr_right fun _ => forall₂_congr fun k _ =>
    ⟨ne_of_gt, fun h => lt_of_le_of_ne (iteratedKernel_mono T μ (Nat.le_succ k)) h.symm⟩
lemma iteratedKernel_eq_of_succ_eq {T : X →L[𝕜] X} {μ : 𝕜} {α : ℕ}
    (hstab : iteratedKernel T μ (α + 1) = iteratedKernel T μ α) {k : ℕ} (hk : α ≤ k) :
    iteratedKernel T μ k = iteratedKernel T μ α := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; induction d with | zero => simp | succ d ih =>
    refine le_antisymm (fun x hx => ?_) (iteratedKernel_mono T μ (Nat.le_add_right α (d + 1)))
    have hx' : shiftedCLM T μ x ∈ iteratedKernel T μ (α + d) := by
      rw [mem_iteratedKernel_iff] at hx ⊢; rwa [← Nat.add_assoc, pow_succ, mul_apply_eq_comp] at hx
    rw [ih (Nat.le_add_right α d)] at hx'
    exact hstab ▸ (by rw [mem_iteratedKernel_iff, pow_succ, mul_apply_eq_comp]; exact hx')
lemma HasAscent.iteratedKernel_eq_of_le {T : X →L[𝕜] X} {μ : 𝕜} {α : ℕ}
    (hα : HasAscent T μ α) {k : ℕ} (hk : α ≤ k) : iteratedKernel T μ k = iteratedKernel T μ α :=
  iteratedKernel_eq_of_succ_eq hα.1 hk
lemma HasAscent.unique {T : X →L[𝕜] X} {μ : 𝕜} {α β : ℕ}
    (hα : HasAscent T μ α) (hβ : HasAscent T μ β) : α = β := by
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · exact (hβ.2 α h).ne' hα.1
  · exact (hα.2 β h).ne' hβ.1
/-- The generalized eigenspace `ker ((μ • 1 - T) ^ α)` of `T` at `μ` of order `α`. -/
def generalizedEigenspace (T : X →L[𝕜] X) (μ : 𝕜) (α : ℕ) : Submodule 𝕜 X := iteratedKernel T μ α
lemma generalizedEigenspace_def (T : X →L[𝕜] X) (μ : 𝕜) (α : ℕ) :
    generalizedEigenspace T μ α = iteratedKernel T μ α := rfl
@[simp] lemma mem_generalizedEigenspace_iff {T : X →L[𝕜] X} {μ : 𝕜} {α : ℕ} {x : X} :
    x ∈ generalizedEigenspace T μ α ↔ (shiftedCLM T μ ^ α) x = 0 := Iff.rfl
/-- The algebraic multiplicity `dim (ker ((μ • 1 - T) ^ α))`. -/
noncomputable def algebraicMultiplicity (T : X →L[𝕜] X) (μ : 𝕜) (α : ℕ) : ℕ :=
  Module.finrank 𝕜 (iteratedKernel T μ α)
lemma algebraicMultiplicity_def (T : X →L[𝕜] X) (μ : 𝕜) (α : ℕ) :
    algebraicMultiplicity T μ α = Module.finrank 𝕜 (iteratedKernel T μ α) := rfl
lemma generalizedEigenspace_one_eq_eigenspace (T : X →L[𝕜] X) (μ : 𝕜) :
    generalizedEigenspace T μ 1 = Module.End.eigenspace (T : X →ₗ[𝕜] X) μ := by
  ext x; simp only [mem_generalizedEigenspace_iff, pow_one, shiftedCLM_apply,
    Module.End.mem_eigenspace_iff, coe_coe, sub_eq_zero]; exact eq_comm
lemma mapsTo_iteratedKernel (T : X →L[𝕜] X) (μ : 𝕜) (k : ℕ) {x : X}
    (hx : x ∈ iteratedKernel T μ k) : T x ∈ iteratedKernel T μ k := by
  have hcomm := ((Commute.one_left T).smul_left μ).sub_left (Commute.refl T)
  rw [mem_iteratedKernel_iff] at hx ⊢
  rw [show (shiftedCLM T μ ^ k) (T x) = T ((shiftedCLM T μ ^ k) x) from
    DFunLike.congr_fun (hcomm.pow_left k).eq x, hx, map_zero]
end GeneralizedEigenspace
section CompactRiesz
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
private lemma shiftedCLM_pow_eq_neg_one_pow_smul (T : X →L[𝕜] X) (μ : 𝕜) (k : ℕ) :
    shiftedCLM T μ ^ k = ((-1 : 𝕜) ^ k) • (T - μ • (1 : X →L[𝕜] X)) ^ k := by
  rw [show shiftedCLM T μ = (-1 : 𝕜) • (T - μ • (1 : X →L[𝕜] X)) by ext x; simp, smul_pow]
private lemma iteratedKernel_eq_ker_sub_smul_pow (T : X →L[𝕜] X) (μ : 𝕜) (k : ℕ) :
    iteratedKernel T μ k =
      LinearMap.ker (((T - μ • (1 : X →L[𝕜] X) : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ k) := by
  rw [iteratedKernel_def, shiftedCLM_pow_eq_neg_one_pow_smul, toLinearMap_smul, toLinearMap_pow,
    LinearMap.ker_smul _ _ (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))]
/-- Riesz finiteness: for compact `T` and `μ ≠ 0`, `iteratedKernel T μ k` is finite-dimensional. -/
theorem finiteDimensional_iteratedKernel_of_isCompactOperator [CompleteSpace 𝕜]
    {T : X →L[𝕜] X} (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) (k : ℕ) :
    FiniteDimensional 𝕜 (iteratedKernel T μ k) := by
  rw [show iteratedKernel T μ k = Module.End.genEigenspace (T : X →ₗ[𝕜] X) μ k by
    rw [iteratedKernel_eq_ker_sub_smul_pow, Module.End.genEigenspace_nat]; rfl]
  exact hT.finiteDimensional_genEigenspace_nat hμ k
/-- Every compact operator `T` has a finite Riesz ascent `α` at every nonzero scalar `μ`. -/
theorem exists_hasAscent_of_isCompactOperator {T : X →L[𝕜] X} (hT : IsCompactOperator T)
    {μ : 𝕜} (hμ : μ ≠ 0) : ∃ α : ℕ, HasAscent T μ α := by
  have hker (k : ℕ) : iteratedKernel T μ k =
      LinearMap.ker (((1 - μ⁻¹ • T : X →L[𝕜] X) : X →ₗ[𝕜] X) ^ k) := by
    rw [iteratedKernel_def, show shiftedCLM T μ = μ • (1 - μ⁻¹ • T) by
        ext x; simp [smul_sub, smul_smul, hμ],
      smul_pow, toLinearMap_smul, LinearMap.ker_smul _ _ (pow_ne_zero k hμ), toLinearMap_pow]
  obtain ⟨p, hp⟩ := (show IsCompactOperator ⇑(μ⁻¹ • T : X →L[𝕜] X) from
    hT.smul μ⁻¹).exists_ker_pow_succ_eq_one_sub
  have hex : ∃ n, iteratedKernel T μ (n + 1) = iteratedKernel T μ n := ⟨p, by simpa [hker] using hp⟩
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk =>
    lt_of_le_of_ne (iteratedKernel_mono T μ (Nat.le_succ k)) (Ne.symm (Nat.find_min hex hk))⟩
/-- For compact `T` at `μ ≠ 0`, the ascent does not exceed the algebraic multiplicity. -/
theorem HasAscent.le_algebraicMultiplicity_of_isCompactOperator [CompleteSpace 𝕜]
    {T : X →L[𝕜] X} (hT : IsCompactOperator T) {μ : 𝕜} (hμ : μ ≠ 0) {α : ℕ}
    (hα : HasAscent T μ α) : α ≤ algebraicMultiplicity T μ α := by
  suffices ∀ k ≤ α, k ≤ Module.finrank 𝕜 (iteratedKernel T μ k) from this α le_rfl
  intro k hk; induction k with | zero => exact Nat.zero_le _ | succ k ih =>
    have := finiteDimensional_iteratedKernel_of_isCompactOperator hT hμ (k + 1)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk))
      (Submodule.finrank_lt_finrank_of_lt (hα.2 k hk)))
/-- Riesz projection and spectral gap for compact `T` on a Banach space at `μ ≠ 0`, ascent `α`. -/
theorem exists_rieszProjection_and_spectralGap_of_isCompactOperator [CompleteSpace 𝕜]
    [IsRCLikeNormedField 𝕜] [CompleteSpace X] {T : X →L[𝕜] X} (hT : IsCompactOperator T)
    {μ : 𝕜} (hμ : μ ≠ 0) {α : ℕ} (hα : HasAscent T μ α) :
    ∃ (P : X →L[𝕜] X) (γ : ℝ), IsIdempotentElem P ∧ Commute P T ∧
      P.range = generalizedEigenspace T μ α ∧
      P.ker = LinearMap.range ((shiftedCLM T μ ^ α : X →L[𝕜] X) : X →ₗ[𝕜] X) ∧
      0 < γ ∧ ∀ w ∈ P.ker, γ * ‖w‖ ≤ ‖shiftedCLM T μ w‖ := by
  obtain ⟨p, hp_stable, _, hc, _, hN, _, ⟨U, hU⟩⟩ :=
    hT.exists_stable_ker_range_restrictions_sub_smul hμ
  let A : X →L[𝕜] X := T - μ • (1 : X →L[𝕜] X)
  let M := LinearMap.ker ((A : X →ₗ[𝕜] X) ^ p); let N := LinearMap.range ((A : X →ₗ[𝕜] X) ^ p)
  have hker_eq (k : ℕ) := iteratedKernel_eq_ker_sub_smul_pow T μ k; have hα_le_p : α ≤ p := by
    by_contra hlt; exact (hα.2 p (Nat.lt_of_not_ge hlt)).ne'
      (by rw [hker_eq, hker_eq]; exact (hp_stable (p + 1) (Nat.le_succ p)).1)
  have hM_eq : M = generalizedEigenspace T μ α := by
    rw [generalizedEigenspace_def, ← hα.iteratedKernel_eq_of_le hα_le_p, hker_eq]
  have hN_eq : N = LinearMap.range ((shiftedCLM T μ ^ α : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
    rw [shiftedCLM_pow_eq_neg_one_pow_smul, toLinearMap_smul, toLinearMap_pow,
      LinearMap.range_smul _ _ (pow_ne_zero α (neg_ne_zero.mpr one_ne_zero))]
    refine le_antisymm (fun _ ⟨x, hx⟩ => let ⟨d, hd⟩ := Nat.exists_eq_add_of_le hα_le_p
      ⟨((A : X →ₗ[𝕜] X) ^ d) x, by rw [← hx, hd, pow_add, mul_apply_eq_comp]⟩) fun _ ⟨x, hx⟩ => ?_
    obtain ⟨u, huM, v, hvN, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ M ⊔ N by rw [hc.isCompl.codisjoint.eq_top]; trivial)
    have hu0 : ((A : X →ₗ[𝕜] X) ^ α) u = 0 :=
      LinearMap.mem_ker.mp (by rwa [hM_eq, generalizedEigenspace_def, hker_eq] at huM)
    have hinvN : ∀ k, ∀ w ∈ N, ((A : X →ₗ[𝕜] X) ^ k) w ∈ N := fun k => by
      induction k with | zero => exact fun _ hw => by simpa using hw | succ k ih =>
      exact fun w hw => by rw [pow_succ', mul_apply_eq_comp]; exact hN _ (ih w hw)
    rw [← hx, map_add, hu0, zero_add]; exact hinvN α v hvN
  let P : X →L[𝕜] X := M.projectionL N hc; have hP := Submodule.isIdempotentElem_projectionL hc
  have hcomm : Commute P T := by
    rw [IsIdempotentElem.commute_iff hP, Submodule.range_projectionL hc, Submodule.ker_projectionL]
    refine ⟨fun x hx => by
      change x ∈ M at hx; change T x ∈ M; rw [hM_eq, generalizedEigenspace_def] at hx ⊢
      exact mapsTo_iteratedKernel T μ α hx, ?_⟩
    rintro _ ⟨y, rfl⟩; have hcommA : Commute (T : X →ₗ[𝕜] X) (A : X →ₗ[𝕜] X) := by
      simp only [A, toLinearMap_sub, toLinearMap_smul, toLinearMap_one]
      exact (Commute.refl _).sub_right ((Commute.one_right _).smul_right μ)
    exact ⟨T y, LinearMap.congr_fun (hcommA.pow_right p).eq.symm y⟩
  let Binv : N →L[𝕜] N := ↑U⁻¹; have hBinv (v : N) : Binv ((A.restrict hN) v) = v :=
    DFunLike.congr_fun (show (↑U⁻¹ : N →L[𝕜] N) * (A.restrict hN) = 1 from hU ▸ Units.inv_mul U) v
  have hpos : 0 < max 1 ‖Binv‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨P, (max 1 ‖Binv‖)⁻¹, hP, hcomm, (Submodule.range_projectionL hc).trans hM_eq,
    (Submodule.ker_projectionL hc).trans hN_eq, inv_pos.mpr hpos, fun w hw => ?_⟩
  rw [Submodule.ker_projectionL hc] at hw
  have hAw : ‖(A.restrict hN) ⟨w, hw⟩‖ = ‖shiftedCLM T μ w‖ := by
    change ‖A w‖ = _; rw [show shiftedCLM T μ w = -(A w) by simp [A], norm_neg]
  rw [← hAw, inv_mul_le_iff₀ hpos]; exact (congrArg norm (hBinv ⟨w, hw⟩).symm).trans_le <|
    (Binv.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
end CompactRiesz
section HilbertAdjoint
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
/-- The adjoint generalized eigenspace `ker ((star μ • 1 - T†) ^ α)` on a Hilbert space. -/
noncomputable def adjointGeneralizedEigenspace (T : H →L[𝕜] H) (μ : 𝕜) (α : ℕ) : Submodule 𝕜 H :=
  iteratedKernel (adjoint T) (star μ) α
lemma adjointGeneralizedEigenspace_def (T : H →L[𝕜] H) (μ : 𝕜) (α : ℕ) :
    adjointGeneralizedEigenspace T μ α = iteratedKernel (adjoint T) (star μ) α := rfl
@[simp] lemma mem_adjointGeneralizedEigenspace_iff {T : H →L[𝕜] H} {μ : 𝕜} {α : ℕ} {y : H} :
    y ∈ adjointGeneralizedEigenspace T μ α ↔ (shiftedCLM (adjoint T) (star μ) ^ α) y = 0 := Iff.rfl
@[simp] lemma adjoint_shiftedCLM (T : H →L[𝕜] H) (μ : 𝕜) :
    adjoint (shiftedCLM T μ) = shiftedCLM (adjoint T) (star μ) := by
  rw [shiftedCLM_def, shiftedCLM_def, map_sub, map_smulₛₗ, adjoint_one]; rfl
lemma adjoint_shiftedCLM_pow (T : H →L[𝕜] H) (μ : 𝕜) (k : ℕ) :
    adjoint (shiftedCLM T μ ^ k) = shiftedCLM (adjoint T) (star μ) ^ k := by
  induction k with | zero => simp [adjoint_one] | succ k ih =>
    rw [pow_succ, pow_succ', mul_def, adjoint_comp, adjoint_shiftedCLM, ih, mul_def]
lemma range_adjoint_eq_adjointGeneralizedEigenspace {T P : H →L[𝕜] H} {μ : 𝕜} {α : ℕ}
    (hP : IsIdempotentElem P)
    (hker : P.ker = LinearMap.range ((shiftedCLM T μ ^ α : H →L[𝕜] H) : H →ₗ[𝕜] H)) :
    (adjoint P).range = adjointGeneralizedEigenspace T μ α := by
  have hPadj : IsIdempotentElem (adjoint P) := by
    rw [IsIdempotentElem, mul_def, ← adjoint_comp, ← mul_def, hP.eq]
  rw [← (IsIdempotentElem.isClosed_range hPadj).submodule_topologicalClosure_eq,
    ← orthogonal_ker P, hker, orthogonal_range (shiftedCLM T μ ^ α), adjoint_shiftedCLM_pow]; rfl
private lemma shiftedCLM_injective_of_im_ne_zero {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    {μ : 𝕜} (him : RCLike.im μ ≠ 0) : Function.Injective (shiftedCLM T μ) := by
  intro x y hxy; set v := x - y; have hTv : T v = μ • v := (sub_eq_zero.mp (by
    simpa using (show shiftedCLM T μ v = 0 by rw [map_sub, hxy, sub_self]))).symm
  have hreal : RCLike.im (inner 𝕜 v (T v)) = 0 := RCLike.conj_eq_iff_im.mp <|
    (inner_conj_symm (T v) v).trans ((isSelfAdjoint_iff_isSymmetric.mp hT) v v)
  rw [hTv, inner_smul_right, inner_self_eq_norm_sq_to_K,
    show ((‖v‖ : 𝕜) ^ 2) = ((‖v‖ ^ 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.mul_im] at hreal
  simp only [RCLike.ofReal_im, mul_zero, RCLike.ofReal_re, zero_add] at hreal
  exact sub_eq_zero.mp (norm_eq_zero.mp <|
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hreal).resolve_left him))
/-- For self-adjoint `T` on a Hilbert space, `iteratedKernel T μ 2 = iteratedKernel T μ 1`. -/
theorem iteratedKernel_two_eq_one_of_isSelfAdjoint {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) (μ : 𝕜) :
    iteratedKernel T μ 2 = iteratedKernel T μ 1 := by
  refine le_antisymm (fun x hx => ?_) (iteratedKernel_mono T μ (by omega))
  rw [mem_iteratedKernel_iff, pow_two, mul_apply_eq_comp] at hx
  rw [mem_iteratedKernel_iff, pow_one]; by_cases him : RCLike.im μ = 0
  · have hA_adj : adjoint (shiftedCLM T μ) = shiftedCLM T μ := by
      rw [adjoint_shiftedCLM, show star μ = μ from RCLike.conj_eq_iff_im.mpr him, hT.adjoint_eq]
    exact inner_self_eq_zero.mp (by rw [← adjoint_inner_right, hA_adj, hx, inner_zero_right])
  · exact shiftedCLM_injective_of_im_ne_zero hT him (by simpa [map_zero] using hx)
/-- Every eigenvalue `μ` of a self-adjoint operator `T` on a Hilbert space has Riesz ascent `1`. -/
theorem hasAscent_one_of_isSelfAdjoint {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) {μ : 𝕜}
    (heig : iteratedKernel T μ 1 ≠ ⊥) : HasAscent T μ 1 :=
  ⟨iteratedKernel_two_eq_one_of_isSelfAdjoint hT μ, fun k hk => by
    obtain rfl := Nat.lt_one_iff.mp hk; rw [iteratedKernel_zero]; exact bot_lt_iff_ne_bot.mpr heig⟩
/-- For self-adjoint `T`, primal and adjoint generalized eigenspaces coincide. -/
theorem adjointGeneralizedEigenspace_eq_generalizedEigenspace_of_isSelfAdjoint
    {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) (μ : 𝕜) (α : ℕ) :
    adjointGeneralizedEigenspace T μ α = generalizedEigenspace T μ α := by
  rw [adjointGeneralizedEigenspace_def, generalizedEigenspace_def, hT.adjoint_eq]
  by_cases him : RCLike.im μ = 0
  · rw [show star μ = μ from RCLike.conj_eq_iff_im.mpr him]
  · have hker_bot : ∀ (ν : 𝕜), Function.Injective (shiftedCLM T ν) → iteratedKernel T ν α = ⊥ := by
      intro ν hν; induction α with | zero => exact iteratedKernel_zero T ν | succ n ih =>
        ext x; simp only [mem_iteratedKernel_iff, pow_succ, Submodule.mem_bot]
        exact ⟨fun hx => hν (by
          have h1 : shiftedCLM T ν x ∈ iteratedKernel T ν n := hx
          rw [ih, Submodule.mem_bot] at h1; simpa [map_zero] using h1), fun h => by simp [h]⟩
    rw [hker_bot (star μ) (shiftedCLM_injective_of_im_ne_zero hT (by simp [him])),
      hker_bot μ (shiftedCLM_injective_of_im_ne_zero hT him)]
end HilbertAdjoint
/-! ### Section 2: Osborn approximation quantities -/
section OsbornQuantities
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Osborn's dual pairing supremum `sup {‖⟪y, A x⟫‖ : x ∈ E, ‖x‖ = 1, y ∈ E_star, ‖y‖ = 1}`. -/
noncomputable def dualPairingSup (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ E, ∃ y ∈ E_star, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner 𝕜 y (A x)‖}
lemma dualPairingSup_def (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) : dualPairingSup A E E_star =
    sSup {r : ℝ | ∃ x ∈ E, ∃ y ∈ E_star, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner 𝕜 y (A x)‖} := rfl
private lemma dualPairingSet_le_opNorm_comp (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) :
    ∀ r ∈ {r : ℝ | ∃ x ∈ E, ∃ y ∈ E_star, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner 𝕜 y (A x)‖},
      r ≤ ‖A.comp E.subtypeL‖ := by
  rintro _ ⟨x, hx, y, _, hx1, hy1, rfl⟩; exact (norm_inner_le_norm y (A x)).trans
    (by rw [hy1, one_mul]; simpa [hx1] using (A.comp E.subtypeL).le_opNorm ⟨x, hx⟩)
lemma bddAbove_dualPairingSet (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) :
    BddAbove {r : ℝ | ∃ x ∈ E, ∃ y ∈ E_star, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ r = ‖inner 𝕜 y (A x)‖} :=
  ⟨‖A.comp E.subtypeL‖, dualPairingSet_le_opNorm_comp A E E_star⟩
lemma dualPairingSup_nonneg (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) :
    0 ≤ dualPairingSup A E E_star :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; exact norm_nonneg _)
@[simp] lemma dualPairingSup_zero (E E_star : Submodule 𝕜 H) :
    dualPairingSup (0 : H →L[𝕜] H) E E_star = 0 := le_antisymm
  (Real.sSup_le (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; simp) le_rfl) (dualPairingSup_nonneg _ _ _)
lemma dualPairingSup_le_opNorm_comp (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) :
    dualPairingSup A E E_star ≤ ‖A.comp E.subtypeL‖ :=
  Real.sSup_le (dualPairingSet_le_opNorm_comp A E E_star) (norm_nonneg _)
lemma dualPairingSup_le_norm (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) :
    dualPairingSup A E E_star ≤ ‖A‖ :=
  (dualPairingSup_le_opNorm_comp A E E_star).trans <| (opNorm_comp_le A E.subtypeL).trans <| by
    simpa using mul_le_mul_of_nonneg_left E.norm_subtypeL_le (norm_nonneg A)
lemma norm_inner_le_dualPairingSup_mul (A : H →L[𝕜] H) {E E_star : Submodule 𝕜 H}
    {x y : H} (hx : x ∈ E) (hy : y ∈ E_star) :
    ‖inner 𝕜 y (A x)‖ ≤ dualPairingSup A E E_star * ‖x‖ * ‖y‖ := by
  by_cases hx0 : x = 0; · simp [hx0]
  by_cases hy0 : y = 0; · simp [hy0]
  have hnx := norm_pos_iff.mpr hx0; have hny := norm_pos_iff.mpr hy0
  have hmem : ‖inner 𝕜 (((‖y‖⁻¹ : ℝ) : 𝕜) • y) (A (((‖x‖⁻¹ : ℝ) : 𝕜) • x))‖ ≤
      dualPairingSup A E E_star :=
    le_csSup (bddAbove_dualPairingSet A E E_star) ⟨_, E.smul_mem _ hx, _, E_star.smul_mem _ hy,
      by simp [norm_smul, inv_mul_cancel₀ hnx.ne'],
      by simp [norm_smul, inv_mul_cancel₀ hny.ne'], rfl⟩
  rw [show ‖inner 𝕜 (((‖y‖⁻¹ : ℝ) : 𝕜) • y) (A (((‖x‖⁻¹ : ℝ) : 𝕜) • x))‖ =
      ‖inner 𝕜 y (A x)‖ / (‖x‖ * ‖y‖) by
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, norm_mul,
      RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnx), abs_of_pos (inv_pos.mpr hny)]
    field_simp, div_le_iff₀ (mul_pos hnx hny)] at hmem; linarith
lemma dualPairingSup_eq_sSup_closedBall (A : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) :
    dualPairingSup A E E_star =
      sSup {r : ℝ | ∃ x ∈ E, ∃ y ∈ E_star, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = ‖inner 𝕜 y (A x)‖} := by
  refine le_antisymm
    (Real.sSup_le ?_ (Real.sSup_nonneg (by rintro _ ⟨_, _, _, _, _, _, rfl⟩; positivity)))
    (Real.sSup_le ?_ (dualPairingSup_nonneg A E E_star))
  · rintro _ ⟨x, hx, y, hy, hx1, hy1, rfl⟩
    refine le_csSup ⟨‖A‖, ?_⟩ ⟨x, hx, y, hy, hx1.le, hy1.le, rfl⟩
    rintro _ ⟨x', _, y', _, hx', hy', rfl⟩
    exact (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      ((A.le_opNorm x').trans (mul_le_of_le_one_right (norm_nonneg A) hx')) (norm_nonneg y')).trans
      (mul_le_of_le_one_left (norm_nonneg A) hy')
  · rintro _ ⟨x, hx, y, hy, hx1, hy1, rfl⟩; have hnn := dualPairingSup_nonneg A E E_star
    exact (norm_inner_le_dualPairingSup_mul A hx hy).trans <| (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hnn hx1) (norm_nonneg y)).trans (mul_le_of_le_one_right hnn hy1)
/-- Osborn's combined perturbation error quantity. -/
noncomputable def osbornApproximationError [CompleteSpace H] (T Tn : H →L[𝕜] H)
    (E E_star : Submodule 𝕜 H) : ℝ :=
  dualPairingSup (T - Tn) E E_star +
    ‖(T - Tn).comp E.subtypeL‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖
lemma osbornApproximationError_def [CompleteSpace H] (T Tn : H →L[𝕜] H) (E E_star : Submodule 𝕜 H) :
    osbornApproximationError T Tn E E_star = dualPairingSup (T - Tn) E E_star +
      ‖(T - Tn).comp E.subtypeL‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖ := rfl
lemma osbornApproximationError_nonneg [CompleteSpace H] (T Tn : H →L[𝕜] H)
    (E E_star : Submodule 𝕜 H) : 0 ≤ osbornApproximationError T Tn E E_star :=
  add_nonneg (dualPairingSup_nonneg _ _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
@[simp] lemma osbornApproximationError_self [CompleteSpace H] (T : H →L[𝕜] H)
    (E E_star : Submodule 𝕜 H) : osbornApproximationError T T E E_star = 0 := by
  simp [osbornApproximationError_def]
end OsbornQuantities
section MeanAndReciprocal
/-- The arithmetic mean `(|ι|)⁻¹ * ∑ i, μ i` of a finite family of eigenvalues. -/
noncomputable def eigenvalueArithmeticMean {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι]
    (μ : ι → 𝕜) : 𝕜 := ((Fintype.card ι : 𝕜))⁻¹ * ∑ i, μ i
lemma eigenvalueArithmeticMean_def {𝕜 : Type*} [Field 𝕜] {ι : Type*} [Fintype ι] (μ : ι → 𝕜) :
    eigenvalueArithmeticMean μ = ((Fintype.card ι : 𝕜))⁻¹ * ∑ i, μ i := rfl
@[simp] lemma eigenvalueArithmeticMean_const {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {ι : Type*}
    [Fintype ι] (hcard : Fintype.card ι ≠ 0) (c : 𝕜) :
    eigenvalueArithmeticMean (fun _ : ι => c) = c := by
  rw [eigenvalueArithmeticMean_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hcard)]
/-- Reciprocal eigenvalue error identity: `‖μn⁻¹ - μ⁻¹‖ = ‖μ - μn‖ / (‖μ‖ * ‖μn‖)`. -/
lemma abs_inv_sub_inv_eq {𝕜 : Type*} [NormedField 𝕜] {μ μn : 𝕜} (hμ : μ ≠ 0) (hμn : μn ≠ 0) :
    ‖μn⁻¹ - μ⁻¹‖ = ‖μ - μn‖ / (‖μ‖ * ‖μn‖) := by
  rw [show μn⁻¹ - μ⁻¹ = (μ - μn) / (μ * μn) by field_simp, norm_div, norm_mul]
end MeanAndReciprocal
/-! ### Section 3: Osborn eigenvalue perturbation bounds -/
section OsbornHelpers
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
private lemma norm_sq_eq_norm_inner (z : H) : ‖z‖ * ‖z‖ = ‖inner 𝕜 z z‖ := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z), sq]
private lemma norm_pow_apply_le {𝕜' X : Type*} [NontriviallyNormedField 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜' X] (A : X →L[𝕜'] X) {M : ℝ} (hM : ‖A‖ ≤ M)
    (k : ℕ) (x : X) : ‖(A ^ k) x‖ ≤ M ^ k * ‖x‖ := by
  have hpow : ‖A ^ k‖ ≤ ‖A‖ ^ k := match k with
    | 0 => by rw [pow_zero, pow_zero]; exact opNorm_le_bound _ zero_le_one (fun v => by simp)
    | k + 1 => norm_pow_le' A (Nat.succ_pos k)
  exact ((A ^ k).le_opNorm x).trans <|
    mul_le_mul_of_nonneg_right (hpow.trans (pow_le_pow_left₀ (norm_nonneg _) hM k)) (norm_nonneg x)
private lemma idem_apply_of_mem {P : H →L[𝕜] H} (hP : IsIdempotentElem P) {E : Submodule 𝕜 H}
    (hPrange : P.range = E) {x : H} (hx : x ∈ E) : P x = x := by
  obtain ⟨u, rfl⟩ := (hPrange ▸ hx : x ∈ P.range); exact DFunLike.congr_fun hP.eq u
private lemma sub_idem_mem_ker {P : H →L[𝕜] H} (hP : IsIdempotentElem P) (x : H) :
    x - P x ∈ P.ker := by
  rw [LinearMap.mem_ker, coe_coe, map_sub, ← mul_apply_eq_comp, hP.eq, sub_self]
private lemma commute_shifted {P T : H →L[𝕜] H} (h : Commute P T) (μ : 𝕜) :
    Commute P (shiftedCLM T μ) := ((Commute.one_right P).smul_right μ).sub_right h
private lemma pow_mapsTo_range_of_commute {P B : H →L[𝕜] H} {E : Submodule 𝕜 H}
    (hP : IsIdempotentElem P) (hPrange : P.range = E) (hcomm : Commute P B) :
    ∀ j, ∀ v ∈ E, (B ^ j) v ∈ E := fun j v hv => hPrange ▸ ⟨(B ^ j) v, by
  calc P ((B ^ j) v) = ((B ^ j) * P) v := by rw [← (hcomm.pow_right j).eq]; rfl
    _ = (B ^ j) v := by change (B ^ j) (P v) = _; rw [idem_apply_of_mem hP hPrange hv]⟩
private lemma gap_pow_on_ker {P B : H →L[𝕜] H} {c : ℝ} (hc : 0 ≤ c) (hcomm : Commute P B)
    (hgap : ∀ z ∈ P.ker, c * ‖z‖ ≤ ‖B z‖) (k : ℕ) :
    ∀ z ∈ P.ker, c ^ k * ‖z‖ ≤ ‖(B ^ k) z‖ := by
  induction k with | zero => exact fun _ _ => by simp | succ k ih =>
    intro z hz; rw [show (B ^ (k + 1)) z = B ((B ^ k) z) by rw [pow_succ', mul_apply_eq_comp]]
    have hmem : (B ^ k) z ∈ P.ker := by
      rw [LinearMap.mem_ker, coe_coe] at hz ⊢
      exact (DFunLike.congr_fun (hcomm.pow_right k).eq z).trans
        (by change (B ^ k) (P z) = 0; rw [hz, map_zero])
    exact (by ring : c ^ (k + 1) * ‖z‖ = c * (c ^ k * ‖z‖)) ▸
      (mul_le_mul_of_nonneg_left (ih z hz) hc).trans (hgap _ hmem)
private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) (k : ℕ) :
    A ^ k - B ^ k = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A - B) * B ^ j := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum : ∑ j ∈ Finset.range k, A ^ (k - j) * (A - B) * B ^ j =
        A * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A - B) * B ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [show k - j = (k - 1 - j) + 1 by have := Finset.mem_range.mp hj; omega,
        pow_succ', mul_assoc, mul_assoc, mul_assoc]
    rw [show A ^ (k + 1) - B ^ (k + 1) = A * (A ^ k - B ^ k) + (A - B) * B ^ k by
      rw [pow_succ', pow_succ']; noncomm_ring, ih, ← hsum]
private lemma norm_pow_sub_pow_apply_le {A B : H →L[𝕜] H} {E : Submodule 𝕜 H} {M : ℝ} (hM1 : 1 ≤ M)
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (hBinv : ∀ j, ∀ v ∈ E, (B ^ j) v ∈ E) (k : ℕ) {x : H}
    (y z : H) (hxyz : x = y + z) (hy : y ∈ E) : ‖(A ^ k - B ^ k) x‖ ≤
      (k : ℝ) * M ^ k * (‖(A - B).comp E.subtypeL‖ * ‖y‖ + ‖A - B‖ * ‖z‖) := by
  rw [pow_sub_pow_eq_sum, FunLike.coe_sum, Finset.sum_apply]
  set S : ℝ := ‖(A - B).comp E.subtypeL‖ * ‖y‖ + ‖A - B‖ * ‖z‖
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun _ => M ^ k * S) fun j hj => ?_
    ).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hj' : j < k := Finset.mem_range.mp hj; simp only [mul_apply_eq_comp]
  have hAB : ‖(A - B) ((B ^ j) x)‖ ≤ M ^ j * S := by
    rw [hxyz, map_add, map_add]
    have ha : ‖(A - B) ((B ^ j) y)‖ ≤ ‖(A - B).comp E.subtypeL‖ * (M ^ j * ‖y‖) :=
      (((A - B).comp E.subtypeL).le_opNorm ⟨_, hBinv j y hy⟩).trans
        (mul_le_mul_of_nonneg_left (norm_pow_apply_le B hB j y) (norm_nonneg _))
    have hb : ‖(A - B) ((B ^ j) z)‖ ≤ ‖A - B‖ * (M ^ j * ‖z‖) := ((A - B).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_pow_apply_le B hB j z) (norm_nonneg _))
    linarith [norm_add_le ((A - B) ((B ^ j) y)) ((A - B) ((B ^ j) z))]
  have h1 := (norm_pow_apply_le A hA (k - 1 - j) _).trans
    (mul_le_mul_of_nonneg_left hAB (by positivity))
  exact (by linarith : _ ≤ (M ^ (k - 1 - j) * M ^ j) * S).trans <| mul_le_mul_of_nonneg_right
    (by rw [← pow_add]; exact pow_le_pow_right₀ hM1 (by omega)) (by positivity)
private lemma norm_sub_proj_le_of_eigenvector {T Tn P : H →L[𝕜] H} {E : Submodule 𝕜 H}
    {μ μn : 𝕜} {γ : ℝ} {w : H} (hP : IsIdempotentElem P) (hcomm : Commute P T)
    (hPrange : P.range = E) (hγ : 0 < γ) (hgap : ∀ z ∈ P.ker, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖)
    (hsmall : ‖μ - μn‖ + ‖(1 : H →L[𝕜] H) - P‖ * ‖T - Tn‖ ≤ γ / 2) (hw : Tn w = μn • w) :
    ‖w - P w‖ ≤ (2 / γ) * ‖(1 : H →L[𝕜] H) - P‖ * ‖(T - Tn).comp E.subtypeL‖ * ‖P w‖ := by
  set Q : H →L[𝕜] H := (1 : H →L[𝕜] H) - P; have hQAw : shiftedCLM T μ (w - P w) =
      (μ - μn) • (w - P w) - Q ((T - Tn) (w - P w)) - Q ((T - Tn) (P w)) := by
    rw [show shiftedCLM T μ (w - P w) = Q (shiftedCLM T μ w) from
        DFunLike.congr_fun (commute_shifted ((Commute.one_left T).sub_left hcomm) μ).eq.symm w,
      show shiftedCLM T μ w = (μ - μn) • w - (T - Tn) w by
        simp only [shiftedCLM_apply, sub_apply, sub_smul, hw]; abel, map_sub, map_smul,
      show Q w = w - P w from rfl,
      show (T - Tn) w = (T - Tn) (w - P w) + (T - Tn) (P w) by rw [← map_add, sub_add_cancel],
      map_add, sub_add_eq_sub_sub]
  have hupper : ‖shiftedCLM T μ (w - P w)‖ ≤
      (‖μ - μn‖ + ‖Q‖ * ‖T - Tn‖) * ‖w - P w‖ + ‖Q‖ * ‖(T - Tn).comp E.subtypeL‖ * ‖P w‖ := by
    rw [hQAw]; have h4 := (Q.le_opNorm ((T - Tn) (w - P w))).trans
      (mul_le_mul_of_nonneg_left ((T - Tn).le_opNorm _) (norm_nonneg _))
    have h5 : ‖Q ((T - Tn) (P w))‖ ≤ ‖Q‖ * (‖(T - Tn).comp E.subtypeL‖ * ‖P w‖) :=
      (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((T - Tn).comp E.subtypeL).le_opNorm ⟨P w, hPrange ▸ ⟨w, rfl⟩⟩) (norm_nonneg _))
    linarith [norm_sub_le ((μ - μn) • (w - P w) - Q ((T - Tn) (w - P w))) (Q ((T - Tn) (P w))),
      norm_sub_le ((μ - μn) • (w - P w)) (Q ((T - Tn) (w - P w))), norm_smul (μ - μn) (w - P w)]
  have hhalf : (γ / 2) * ‖w - P w‖ ≤ ‖Q‖ * ‖(T - Tn).comp E.subtypeL‖ * ‖P w‖ := by
    linarith [hgap _ (sub_idem_mem_ker hP w),
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg (w - P w))]
  exact ((le_inv_mul_iff₀ (half_pos hγ)).mpr hhalf).trans_eq (by field_simp)
private lemma norm_sub_pow_mul_norm_proj_le {T Tn P : H →L[𝕜] H} {E : Submodule 𝕜 H}
    {μ μn : 𝕜} {α : ℕ} {w : H} (hcomm : Commute P T) (hPrange : P.range = E)
    (hE : E ≤ iteratedKernel T μ α) (hw : Tn w = μn • w) :
    ‖μ - μn‖ ^ α * ‖P w‖ ≤
      (∑ j ∈ Finset.range α, ‖μ - μn‖ ^ (α - 1 - j) * ‖shiftedCLM T μ‖ ^ j) * ‖P ((T - Tn) w)‖ := by
  set A : H →L[𝕜] H := shiftedCLM T μ; set s : 𝕜 := μ - μn
  have hstep : (s • (1 : H →L[𝕜] H) - A) (P w) = P ((T - Tn) w) := by
    have hPA : A (P w) = P (A w) := DFunLike.congr_fun (commute_shifted hcomm μ).eq.symm w
    rw [show (s • (1 : H →L[𝕜] H) - A) (P w) = s • P w - P (A w) by simp [hPA],
      ← map_smul, ← map_sub]
    congr 1; simp only [A, s, shiftedCLM_apply, sub_apply, hw, sub_smul]; abel
  have heval : (s ^ α) • P w = ∑ j ∈ Finset.range α,
      ((s • (1 : H →L[𝕜] H)) ^ (α - 1 - j) * (s • (1 : H →L[𝕜] H) - A) * A ^ j) (P w) := by
    simpa [sub_apply, smul_pow, one_pow, smul_apply, one_apply_eq_self,
      show (A ^ α) (P w) = 0 from hE (hPrange ▸ ⟨w, rfl⟩), FunLike.coe_sum, Finset.sum_apply] using
      DFunLike.congr_fun (pow_sub_pow_eq_sum (s • (1 : H →L[𝕜] H)) A α) (P w)
  have hcomm_diff : Commute (s • (1 : H →L[𝕜] H) - A) A :=
    ((Commute.one_left A).smul_left s).sub_left (Commute.refl A)
  rw [← norm_pow, ← norm_smul, heval, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [show ((s • (1 : H →L[𝕜] H)) ^ (α - 1 - j) * (s • (1 : H →L[𝕜] H) - A) * A ^ j) (P w) =
      (s ^ (α - 1 - j)) • ((A ^ j) (P ((T - Tn) w))) by
    rw [mul_assoc, (hcomm_diff.pow_right j).eq, ← mul_assoc, smul_pow, one_pow]
    simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, hstep],
    norm_smul, norm_pow, mul_assoc]; gcongr; exact norm_pow_apply_le A le_rfl j _
private lemma exists_proj_equiv_of_norm_sub_le {P Pn : H →L[𝕜] H} {E : Submodule 𝕜 H} {θ : ℝ}
    [FiniteDimensional 𝕜 E] (hP : IsIdempotentElem P) (hPn : IsIdempotentElem Pn)
    (hPrange : P.range = E) (hθ : ‖P - Pn‖ ≤ θ) (hθ1 : θ < 1) :
    ∃ (L : E ≃L[𝕜] Pn.range) (M : E ≃L[𝕜] E),
      (∀ x : E, (L x : H) = Pn x) ∧ (∀ x : E, (M x : H) = P (Pn x)) ∧
      (∀ y : Pn.range, (1 - θ) * ‖(y : H)‖ ≤ ‖P y‖) ∧ ‖(M.symm : E →L[𝕜] E)‖ ≤ (1 - θ)⁻¹ ^ 2 := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; have hL_inj (x : E) : (1 - θ) * ‖(x : H)‖ ≤ ‖Pn x‖ := by
    have hd := ((P - Pn).le_opNorm (x : H)).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
    rw [show (P - Pn) x = (x : H) - Pn x by simp [idem_apply_of_mem hP hPrange x.property]] at hd
    linarith [show ‖(x : H)‖ ≤ ‖Pn x‖ + ‖(x : H) - Pn x‖ by
      simpa [add_sub_cancel] using norm_add_le (Pn x) ((x : H) - Pn x)]
  have hP_on_En : ∀ y : Pn.range, (1 - θ) * ‖(y : H)‖ ≤ ‖P y‖ := fun y => by
    have hd := ((P - Pn).le_opNorm (y : H)).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg _))
    rw [show (P - Pn) y = P y - (y : H) by simp [idem_apply_of_mem hPn rfl y.property]] at hd
    linarith [show ‖(y : H)‖ ≤ ‖P y‖ + ‖P y - (y : H)‖ by
      simpa [sub_sub_cancel] using norm_sub_le (P y) (P y - (y : H))]
  let Lmap : E →L[𝕜] Pn.range := (Pn.comp E.subtypeL).codRestrict Pn.range (fun x => ⟨x, rfl⟩)
  let Rmap := (P.comp Pn.range.subtypeL).codRestrict E (fun y => hPrange ▸ ⟨y, rfl⟩)
  let Mmap : E →L[𝕜] E := Rmap.comp Lmap
  have hM_low (x : E) : (1 - θ) ^ 2 * ‖x‖ ≤ ‖Mmap x‖ :=
    (by ring : (1 - θ) ^ 2 * ‖(x : H)‖ = (1 - θ) * ((1 - θ) * ‖(x : H)‖)) ▸
      (mul_le_mul_of_nonneg_left (hL_inj x) h1θ.le).trans (hP_on_En (Lmap x))
  have hMinj : Function.Injective Mmap := fun x y hxy => by
    have hle := hM_low (x - y); rw [map_sub, hxy, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [sq_pos_of_pos h1θ]))
  have hMbij : Function.Bijective (Mmap : E →ₗ[𝕜] E) :=
    ⟨hMinj, LinearMap.injective_iff_surjective.mp hMinj⟩
  let Meq := (LinearEquiv.ofBijective (Mmap : E →ₗ[𝕜] E) hMbij).toContinuousLinearEquiv
  have hRinj : Function.Injective Rmap := fun y₁ y₂ hy => by
    have hle := hP_on_En (y₁ - y₂)
    have h0 : P (y₁ - y₂ : Pn.range) = 0 := by
      simpa [Rmap] using congrArg Subtype.val
        (show Rmap (y₁ - y₂) = 0 by rw [map_sub, hy, sub_self])
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (Subtype.ext (norm_le_zero_iff.mp (by nlinarith)))
  refine ⟨(LinearEquiv.ofBijective (Lmap : E →ₗ[𝕜] Pn.range) ⟨fun _ _ h => hMinj (congrArg Rmap h),
    fun y => let ⟨x, hx⟩ := hMbij.2 (Rmap y); ⟨x, hRinj hx⟩⟩).toContinuousLinearEquiv,
    Meq, fun _ => rfl, fun _ => rfl, hP_on_En, opNorm_le_bound _ (by positivity) fun x => ?_⟩
  simpa [inv_pow, show Mmap (Meq.symm x) = x from Meq.apply_symm_apply x] using
    (le_inv_mul_iff₀ (sq_pos_of_pos h1θ)).mpr (hM_low (Meq.symm x))
private lemma norm_proj_sub_comp_le {T Tn P Pn : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ : 𝕜} {α : ℕ}
    {γ θ : ℝ} (hP : IsIdempotentElem P) (hPn : IsIdempotentElem Pn) (hcomm : Commute P T)
    (hcomm_n : Commute Pn Tn) (hPrange : P.range = E) (hE : E ≤ iteratedKernel T μ α)
    (hγ : 0 < γ) (hgap : ∀ z ∈ P.ker, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖) (hθ : ‖P - Pn‖ ≤ θ)
    (hθ1 : θ < 1) (hTn_small : ‖T - Tn‖ ≤ (γ * (1 - θ)) / (2 * max 1 ‖(1 : H →L[𝕜] H) - P‖)) :
    let γ₁ : ℝ := (γ * (1 - θ)) / (2 * max 1 ‖(1 : H →L[𝕜] H) - P‖)
    let M : ℝ := max 1 (‖shiftedCLM T μ‖ + γ₁)
    ‖(P - Pn).comp E.subtypeL‖ ≤
      ((α : ℝ) * M ^ α * ‖(1 : H →L[𝕜] H) - Pn‖ / γ₁ ^ α) * ‖(T - Tn).comp E.subtypeL‖ := by
  intro γ₁ M; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hQmax : 0 < max 1 ‖(1 : H →L[𝕜] H) - P‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hγ₁ : 0 < γ₁ := div_pos (mul_pos hγ h1θ) (mul_pos two_pos hQmax)
  have hgap_n : ∀ z ∈ Pn.ker, γ₁ * ‖z‖ ≤ ‖shiftedCLM Tn μ z‖ := fun z hz => by
    have hQz : (1 - θ) * ‖z‖ ≤ ‖z - P z‖ := by
      have hPz := ((P - Pn).le_opNorm z).trans (mul_le_mul_of_nonneg_right hθ (norm_nonneg z))
      rw [show (P - Pn) z = P z by simp [show Pn z = 0 from LinearMap.mem_ker.mp hz]] at hPz
      linarith [show ‖z‖ ≤ ‖z - P z‖ + ‖P z‖ by
        simpa [sub_add_cancel] using norm_add_le (z - P z) (P z)]
    have hAz : 2 * γ₁ * ‖z‖ ≤ ‖shiftedCLM T μ z‖ := by
      have h1 : γ * (1 - θ) * ‖z‖ ≤ max 1 ‖(1 : H →L[𝕜] H) - P‖ * ‖shiftedCLM T μ z‖ := by
        rw [mul_assoc]; refine (mul_le_mul_of_nonneg_left hQz hγ.le).trans
          ((hgap _ (sub_idem_mem_ker hP z)).trans ?_)
        rw [show shiftedCLM T μ (z - P z) = ((1 : H →L[𝕜] H) - P) (shiftedCLM T μ z) from
          DFunLike.congr_fun (commute_shifted ((Commute.one_left T).sub_left hcomm) μ).eq.symm z]
        exact (((1 : H →L[𝕜] H) - P).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      rw [show 2 * γ₁ = (γ * (1 - θ)) / max 1 ‖(1 : H →L[𝕜] H) - P‖ by dsimp only [γ₁]; ring,
        div_mul_eq_mul_div, div_le_iff₀ hQmax]; linarith
    have hdiff : ‖shiftedCLM T μ z - shiftedCLM Tn μ z‖ ≤ ‖T - Tn‖ * ‖z‖ := by
      rw [show shiftedCLM T μ z - shiftedCLM Tn μ z = -((T - Tn) z) by simp, norm_neg]
      exact (T - Tn).le_opNorm z
    have htri := norm_add_le (shiftedCLM Tn μ z) (shiftedCLM T μ z - shiftedCLM Tn μ z)
    rw [add_sub_cancel] at htri; linarith [mul_le_mul_of_nonneg_right hTn_small (norm_nonneg z)]
  have hcomm_An := commute_shifted hcomm_n μ; have hAn_le_M : ‖shiftedCLM Tn μ‖ ≤ M := by
    have h1 := norm_add_le (shiftedCLM T μ) (T - Tn)
    rw [show shiftedCLM T μ + (T - Tn) = shiftedCLM Tn μ by ext v; simp] at h1
    exact (by linarith : ‖shiftedCLM Tn μ‖ ≤ ‖shiftedCLM T μ‖ + γ₁).trans (le_max_right _ _)
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  have hpow_diff : (shiftedCLM Tn μ ^ α) (((1 : H →L[𝕜] H) - Pn) x) =
      ((1 : H →L[𝕜] H) - Pn) ((shiftedCLM Tn μ ^ α - shiftedCLM T μ ^ α) (x : H)) := by
    rw [show (shiftedCLM Tn μ ^ α - shiftedCLM T μ ^ α) (x : H) = (shiftedCLM Tn μ ^ α) x by
      simp [show (shiftedCLM T μ ^ α) (x : H) = 0 from hE x.property]]
    exact DFunLike.congr_fun (((Commute.one_left _).sub_left hcomm_An).pow_right α).eq.symm (x : H)
  have hdiff := norm_pow_sub_pow_apply_le (le_max_left 1 _) hAn_le_M
    ((le_add_of_nonneg_right hγ₁.le).trans (le_max_right _ _))
    (pow_mapsTo_range_of_commute hP hPrange (commute_shifted hcomm μ)) α
    (x : H) 0 (add_zero _).symm x.property
  rw [show shiftedCLM Tn μ - shiftedCLM T μ = T - Tn by ext v; simp, norm_zero, mul_zero,
    add_zero] at hdiff
  have hupper : ‖(shiftedCLM Tn μ ^ α) (((1 : H →L[𝕜] H) - Pn) x)‖ ≤
      ((α : ℝ) * M ^ α * ‖(1 : H →L[𝕜] H) - Pn‖) * ‖(T - Tn).comp E.subtypeL‖ * ‖x‖ := by
    rw [hpow_diff]; exact ((((1 : H →L[𝕜] H) - Pn).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _))).trans_eq
      (by change _ = _ * ‖(T - Tn).comp E.subtypeL‖ * ‖(x : H)‖; dsimp only [M]; ring)
  rw [show ((P - Pn).comp E.subtypeL) x = ((1 : H →L[𝕜] H) - Pn) x by
    simp [idem_apply_of_mem hP hPrange x.property]]
  exact ((le_div_iff₀' (pow_pos hγ₁ α)).mpr
    ((gap_pow_on_ker hγ₁.le hcomm_An hgap_n α _ (sub_idem_mem_ker hPn x)).trans hupper)).trans_eq
    (by ring)
private lemma eigenval_loc_le_quarter_gap {T Tn P_E : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ μn : 𝕜}
    {α : ℕ} {γ θ : ℝ} {w : H} (hα : 1 ≤ α) (hcomm : Commute P_E T) (hPrange : P_E.range = E)
    (hE : E ≤ iteratedKernel T μ α) (hγ : 0 < γ) (hθ1 : θ < 1)
    (hT_loc : ‖T - Tn‖ ≤ (γ / 4) * (1 - θ) /
      (2 * max 1 ‖P_E‖ * (1 + (α : ℝ) * (1 + 4 * ‖shiftedCLM T μ‖ / γ) ^ α)))
    (hw_eq : Tn w = μn • w) (hw_ne : w ≠ 0) (hPw_low : (1 - θ) * ‖w‖ ≤ ‖P_E w‖) :
    ‖μ - μn‖ ≤ γ / 4 := by
  by_contra hgt; push Not at hgt; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set Pmax : ℝ := max 1 ‖P_E‖; have hPmax : 0 < Pmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set K_root : ℝ := (1 + 4 * ‖shiftedCLM T μ‖ / γ) ^ α
  set δ_loc : ℝ := (γ / 4) * (1 - θ) / (2 * Pmax * (1 + (α : ℝ) * K_root))
  set s : ℝ := ‖μ - μn‖; have hs_pos : 0 < s := lt_trans (by linarith) hgt
  have hPw_pos : 0 < ‖P_E w‖ := lt_of_lt_of_le (mul_pos h1θ (norm_pos_iff.mpr hw_ne)) hPw_low
  have hPerr : ‖P_E ((T - Tn) w)‖ ≤ (Pmax * δ_loc / (1 - θ)) * ‖P_E w‖ :=
    ((P_E.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((T - Tn).le_opNorm _) (norm_nonneg _))
      ).trans ((by gcongr; exacts [le_max_right _ _, (le_inv_mul_iff₀ h1θ).mpr hPw_low] :
        _ ≤ Pmax * (δ_loc * ((1 - θ)⁻¹ * ‖P_E w‖))).trans_eq (by ring))
  have hsum_s : ∑ j ∈ Finset.range α, s ^ (α - 1 - j) * ‖shiftedCLM T μ‖ ^ j ≤
      (α : ℝ) * K_root * s ^ (α - 1) := by
    refine (Finset.sum_le_sum (g := fun _ => K_root * s ^ (α - 1)) fun j hj => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    have hj' : j < α := Finset.mem_range.mp hj
    have hA_pow : ‖shiftedCLM T μ‖ ^ j ≤ (4 * ‖shiftedCLM T μ‖ / γ) ^ j * s ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
        ((by field_simp : ‖shiftedCLM T μ‖ = (4 * ‖shiftedCLM T μ‖ / γ) * (γ / 4)).trans_le
          (mul_le_mul_of_nonneg_left hgt.le (by positivity))) j
    have hcoef : (4 * ‖shiftedCLM T μ‖ / γ) ^ j ≤ K_root :=
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) j).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega))
    have hstep : s ^ (α - 1 - j) * ‖shiftedCLM T μ‖ ^ j ≤
        (4 * ‖shiftedCLM T μ‖ / γ) ^ j * (s ^ (α - 1 - j) * s ^ j) := by
      linarith [mul_le_mul_of_nonneg_left hA_pow (pow_nonneg hs_pos.le (α - 1 - j))]
    rw [← pow_add, Nat.sub_add_cancel (by omega)] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hs_pos.le _))
  have hcomb := (norm_sub_pow_mul_norm_proj_le hcomm hPrange hE hw_eq).trans
    (mul_le_mul hsum_s hPerr (norm_nonneg _) (by positivity))
  rw [show s ^ α = s * s ^ (α - 1) by conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ']]
    at hcomb
  have hs_le : s ≤ (α : ℝ) * K_root * (Pmax * δ_loc / (1 - θ)) :=
    le_of_mul_le_mul_right (by linarith) (mul_pos (pow_pos hs_pos (α - 1)) hPw_pos)
  have hδ_lt : (α : ℝ) * K_root * (Pmax * δ_loc / (1 - θ)) < γ / 4 := by
    rw [show Pmax * δ_loc / (1 - θ) = (γ / 4) / (2 * (1 + (α : ℝ) * K_root)) by
      dsimp only [δ_loc]; field_simp [h1θ.ne', hPmax.ne']]
    have h1 : (α : ℝ) * K_root / (2 * (1 + (α : ℝ) * K_root)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [show 0 ≤ (α : ℝ) * K_root by positivity])
    exact (by ring : _ = (γ / 4) * ((α : ℝ) * K_root / (2 * (1 + (α : ℝ) * K_root)))).trans_lt <|
      (mul_lt_mul_of_pos_left h1 (by linarith)).trans_eq (mul_one _)
  linarith
private lemma trace_restrict_eq_finrank_mul {T : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ : 𝕜} {α : ℕ}
    [FiniteDimensional 𝕜 E] (hT_inv : ∀ x ∈ E, T x ∈ E) (hE : E ≤ iteratedKernel T μ α) :
    LinearMap.trace 𝕜 E ((T.restrict hT_inv : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      (Module.finrank 𝕜 E : 𝕜) * μ := by
  let T_E : E →ₗ[𝕜] E := (T.restrict hT_inv : E →L[𝕜] E)
  have hnilp : IsNilpotent ((μ • (1 : E →ₗ[𝕜] E) - T_E) : Module.End 𝕜 E) := by
    refine ⟨α, ?_⟩; ext x; have hpow (k : ℕ) : ∀ v : E,
        (((μ • (1 : E →ₗ[𝕜] E) - T_E) ^ k) v : H) = (shiftedCLM T μ ^ k) v := by
      induction k with | zero => exact fun _ => by simp | succ k ih =>
        intro v; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change μ • (((μ • (1 : E →ₗ[𝕜] E) - T_E) ^ k) v : H) -
          T (((μ • (1 : E →ₗ[𝕜] E) - T_E) ^ k) v : H) = shiftedCLM T μ ((shiftedCLM T μ ^ k) v)
        rw [ih v]; rfl
    exact (hpow α x).trans (hE x.property)
  have hcp := IsNilpotent.charpoly_eq_X_pow_finrank hnilp
  have htr0 : LinearMap.trace 𝕜 E (μ • (1 : E →ₗ[𝕜] E) - T_E) = 0 := by
    rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (hcp ▸ Polynomial.Splits.X_pow _), hcp,
      Polynomial.roots_X_pow]; simp only [Multiset.sum_nsmul, Multiset.sum_singleton, smul_zero]
  rw [map_sub, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm, sub_eq_zero] at htr0
  exact htr0.symm
end OsbornHelpers
section OsbornEigenvalue
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
private lemma norm_inner_proj_sub_le {T Tn P : H →L[𝕜] H} {E E_star : Submodule 𝕜 H}
    (hPadj : (adjoint P).range ≤ E_star) {x y : H} (hx : x ∈ E) :
    ‖inner 𝕜 y (P ((T - Tn) x))‖ ≤ ‖P‖ * dualPairingSup (T - Tn) E E_star * ‖x‖ * ‖y‖ := by
  rw [← adjoint_inner_left P]
  exact ((norm_inner_le_dualPairingSup_mul (T - Tn) hx (hPadj ⟨y, rfl⟩)).trans
    (mul_le_mul_of_nonneg_left ((adjoint P).le_opNorm y)
      (mul_nonneg (dualPairingSup_nonneg _ _ _) (norm_nonneg x)))).trans_eq
    (by rw [LinearIsometryEquiv.norm_map]; ring)
private lemma norm_proj_sub_apply_le_adj {T Tn P : H →L[𝕜] H} {E_star : Submodule 𝕜 H}
    (hPadj : (adjoint P).range ≤ E_star) (v : H) :
    ‖P ((T - Tn) v)‖ ≤ ‖P‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖ * ‖v‖ := by
  by_cases h0 : P ((T - Tn) v) = 0; · rw [h0, norm_zero]; positivity
  set z := P ((T - Tn) v); refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr h0)
  rw [norm_sq_eq_norm_inner (𝕜 := 𝕜), ← adjoint_inner_left P, ← adjoint_inner_left (T - Tn),
    map_sub]
  have hPz : ‖adjoint P z‖ ≤ ‖P‖ * ‖z‖ := by
    simpa [LinearIsometryEquiv.norm_map] using (adjoint P).le_opNorm z
  have hsub := (((adjoint T - adjoint Tn).comp E_star.subtypeL).le_opNorm
    ⟨adjoint P z, hPadj ⟨z, rfl⟩⟩).trans (mul_le_mul_of_nonneg_left hPz (norm_nonneg _))
  exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsub (norm_nonneg v))).trans_eq
    (by ring)
private lemma norm_proj_sub_eigenvector_osborn {T Tn P : H →L[𝕜] H} {E E_star : Submodule 𝕜 H}
    {μ μn : 𝕜} {γ : ℝ} {w : H} (hP : IsIdempotentElem P) (hcomm : Commute P T)
    (hPrange : P.range = E) (hPadj : (adjoint P).range ≤ E_star) (hγ : 0 < γ)
    (hgap : ∀ z ∈ P.ker, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖)
    (hsmall : ‖μ - μn‖ + ‖(1 : H →L[𝕜] H) - P‖ * ‖T - Tn‖ ≤ γ / 2) (hw : Tn w = μn • w) :
    ‖P ((T - Tn) w)‖ ≤ ‖P‖ * max 1 ((2 / γ) * ‖(1 : H →L[𝕜] H) - P‖) *
      osbornApproximationError T Tn E E_star * ‖P w‖ := by
  have h1 : ‖P ((T - Tn) w)‖ ≤ ‖P‖ * dualPairingSup (T - Tn) E E_star * ‖P w‖ +
      ‖P‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖ * ‖w - P w‖ := by
    rw [show P ((T - Tn) w) = P ((T - Tn) (P w)) + P ((T - Tn) (w - P w)) by
      rw [← map_add, ← map_add, add_sub_cancel]]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_proj_sub_apply_le_adj hPadj (w - P w)))
    by_cases h0 : P ((T - Tn) (P w)) = 0
    · rw [h0, norm_zero]; have := dualPairingSup_nonneg (T - Tn) E E_star; positivity
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr h0)
    rw [norm_sq_eq_norm_inner (𝕜 := 𝕜)]; exact norm_inner_proj_sub_le hPadj (hPrange ▸ ⟨w, rfl⟩)
  have h2 := mul_le_mul_of_nonneg_left (norm_sub_proj_le_of_eigenvector hP hcomm hPrange hγ hgap
    hsmall hw) (show 0 ≤ ‖P‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖ by positivity)
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (norm_nonneg P) (le_max_left 1 ((2 / γ) * ‖(1 : H →L[𝕜] H) - P‖)))
    (dualPairingSup_nonneg (T - Tn) E E_star)) (norm_nonneg (P w))
  have hb := mul_le_mul_of_nonneg_right (le_max_right 1 ((2 / γ) * ‖(1 : H →L[𝕜] H) - P‖))
    (show 0 ≤ ‖P‖ * ‖(T - Tn).comp E.subtypeL‖ *
      ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖ * ‖P w‖ by positivity)
  rw [osbornApproximationError_def]; linarith
private lemma osborn_diag_inner_bound {T Tn P_E Pn : H →L[𝕜] H} {E E_star : Submodule 𝕜 H}
    {θ C_proj : ℝ} (hP : IsIdempotentElem P_E) (hPrange : P_E.range = E)
    (hPadj : (adjoint P_E).range ≤ E_star) (hPdiff : ‖P_E - Pn‖ ≤ θ) (hθ1 : θ < 1)
    (hproj_E : ‖(P_E - Pn).comp E.subtypeL‖ ≤ C_proj * ‖(T - Tn).comp E.subtypeL‖)
    {M : E ≃L[𝕜] E} (hM : ∀ x : E, (M x : H) = P_E (Pn x))
    (hMinv : ‖(M.symm : E →L[𝕜] E)‖ ≤ (1 - θ)⁻¹ ^ 2) {x : E} (hnx : ‖(x : H)‖ = 1) :
    let π_E : H →L[𝕜] E := P_E.codRestrict E (fun u => hPrange ▸ ⟨u, rfl⟩)
    ‖inner 𝕜 x (M.symm (π_E ((T - Tn) (Pn x))))‖ ≤
      max ‖P_E‖ (‖P_E‖ * C_proj * (1 + (1 - θ)⁻¹ ^ 2 * ‖P_E‖ * (1 + θ))) *
        osbornApproximationError T Tn E E_star := by
  intro π_E; have hPx := idem_apply_of_mem hP hPrange x.property; set u : E := π_E ((T - Tn) (Pn x))
  have hC_nn : 0 ≤ C_proj * ‖(T - Tn).comp E.subtypeL‖ := (norm_nonneg _).trans hproj_E
  have hMeq_diff : ‖u - M u‖ ≤ ‖P_E‖ * C_proj * ‖(T - Tn).comp E.subtypeL‖ * ‖u‖ := by
    change ‖(u : H) - (M u : H)‖ ≤ _
    rw [show (u : H) - (M u : H) = P_E (((P_E - Pn).comp E.subtypeL) u) by
      rw [hM, comp_apply, sub_apply, map_sub]; simp [idem_apply_of_mem hP hPrange u.property]]
    have h1 := (((P_E - Pn).comp E.subtypeL).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hproj_E (norm_nonneg u))
    exact ((P_E.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))).trans_eq (by ring)
  have hPnx_norm : ‖Pn x‖ ≤ 1 + θ := by
    rw [show Pn x = (x : H) - (P_E - Pn) x by simp [hPx]]; have h2 : ‖(P_E - Pn) x‖ ≤ θ * 1 := by
      simpa [hnx] using ((P_E - Pn).le_opNorm (x : H)).trans
        (mul_le_mul_of_nonneg_right hPdiff (norm_nonneg _))
    linarith [norm_sub_le (x : H) ((P_E - Pn) x)]
  have hu_bound : ‖u‖ ≤ ‖P_E‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖ * (1 + θ) :=
    (norm_proj_sub_apply_le_adj hPadj (Pn x)).trans (by gcongr)
  have hterm1 : ‖inner 𝕜 x u‖ ≤ ‖P_E‖ * dualPairingSup (T - Tn) E E_star + ‖P_E‖ * C_proj *
      (‖(T - Tn).comp E.subtypeL‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖) := by
    change ‖inner 𝕜 (x : H) (P_E ((T - Tn) (Pn x)))‖ ≤ _
    rw [show Pn x = (x : H) - ((P_E - Pn).comp E.subtypeL) x by simp [hPx],
      map_sub, map_sub, inner_sub_right]
    refine (norm_sub_le _ _).trans (add_le_add
      (by simpa [hnx] using norm_inner_proj_sub_le (T := T) (Tn := Tn) hPadj x.property (y :=
        (x : H))) ?_)
    have hdiff_x : ‖((P_E - Pn).comp E.subtypeL) x‖ ≤ C_proj * ‖(T - Tn).comp E.subtypeL‖ := by
      simpa [show ‖x‖ = 1 from hnx] using (((P_E - Pn).comp E.subtypeL).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hproj_E (norm_nonneg x))
    have hproj_sub := (norm_proj_sub_apply_le_adj (T := T) (Tn := Tn) hPadj
      (((P_E - Pn).comp E.subtypeL) x)).trans (mul_le_mul_of_nonneg_left hdiff_x (by positivity))
    have hinner : ‖inner 𝕜 (x : H) (P_E ((T - Tn) (((P_E - Pn).comp E.subtypeL) x)))‖ ≤
        ‖P_E ((T - Tn) (((P_E - Pn).comp E.subtypeL) x))‖ := by
      simpa [hnx] using
        norm_inner_le_norm (x : H) (P_E ((T - Tn) (((P_E - Pn).comp E.subtypeL) x)))
    exact (hinner.trans hproj_sub).trans_eq (by ring)
  have hterm2 : ‖inner 𝕜 x (M.symm (u - M u))‖ ≤
      (1 - θ)⁻¹ ^ 2 * ‖P_E‖ * ‖P_E‖ * C_proj * (1 + θ) *
        (‖(T - Tn).comp E.subtypeL‖ * ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖) := by
    have h1 : ‖inner 𝕜 x (M.symm (u - M u))‖ ≤ (1 - θ)⁻¹ ^ 2 * ‖u - M u‖ :=
      (norm_inner_le_norm _ _).trans <| by
        rw [show ‖x‖ = 1 from hnx, one_mul]; exact ((M.symm : E →L[𝕜] E).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hMinv (norm_nonneg _))
    have h2 := (hMeq_diff.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hu_bound (mul_nonneg (norm_nonneg _) hC_nn))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  have hsplit : M.symm u = u + M.symm (u - M u) := by
    conv_lhs => rw [show u = M u + (u - M u) by abel]; rw [map_add, M.symm_apply_apply]
  change ‖inner 𝕜 x (M.symm u)‖ ≤ _
  rw [hsplit, inner_add_right, osbornApproximationError_def, mul_add]
  have h1' := le_max_left ‖P_E‖ (‖P_E‖ * C_proj * (1 + (1 - θ)⁻¹ ^ 2 * ‖P_E‖ * (1 + θ)))
  have h2' := le_max_right ‖P_E‖ (‖P_E‖ * C_proj * (1 + (1 - θ)⁻¹ ^ 2 * ‖P_E‖ * (1 + θ)))
  have hprod_nn : 0 ≤ ‖(T - Tn).comp E.subtypeL‖ *
      ‖(adjoint T - adjoint Tn).comp E_star.subtypeL‖ := by positivity
  exact (norm_add_le _ _).trans (by nlinarith [dualPairingSup_nonneg (T - Tn) E E_star])
/-- **Osborn's Eigenvalue Perturbation Theorem**: for a finite-dimensional generalized eigenspace
`E ≤ ker ((μ • 1 - T)^α)` (`1 ≤ α`, `finrank E ≠ 0`) with commuting Riesz projection `P_E`
(`range P_E = E`, `range P_E† ≤ E_star`) and spectral gap `γ > 0` on `ker P_E`, and any `θ < 1`,
there exist `δ₀, C > 0` independent of `Tn` and `Pn` bounding both the arithmetic mean
`‖μ - eigenvalueArithmeticMean μn‖` and each individual eigenvalue `‖μ - μn i‖ ^ α` by
`C * osbornApproximationError T Tn E E_star`. -/
theorem osborn_eigenvalue_cluster_bound
    {T P_E : H →L[𝕜] H} {E E_star : Submodule 𝕜 H} {μ : 𝕜} {α : ℕ} {γ θ : ℝ}
    [FiniteDimensional 𝕜 E]
    (hα : 1 ≤ α) (hdim : Module.finrank 𝕜 E ≠ 0) (hP : IsIdempotentElem P_E) (hcomm : Commute P_E T)
    (hPrange : P_E.range = E) (hPadj : (adjoint P_E).range ≤ E_star)
    (hE : E ≤ iteratedKernel T μ α) (hγ : 0 < γ)
    (hgap : ∀ z ∈ P_E.ker, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖) (hθ1 : θ < 1) :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
      ∀ (Tn Pn : H →L[𝕜] H), IsIdempotentElem Pn → ∀ (hcomm_n : Commute Pn Tn)
        [FiniteDimensional 𝕜 Pn.range],
        ‖P_E - Pn‖ ≤ θ → ‖T - Tn‖ ≤ δ₀ →
        let f : Pn.range →ₗ[𝕜] Pn.range :=
          (Tn.restrict fun _ ⟨v, hv⟩ =>
            ⟨Tn v, hv ▸ DFunLike.congr_fun hcomm_n.eq v⟩ : Pn.range →L[𝕜] Pn.range).toLinearMap
        ∀ (μn : Fin (Module.finrank 𝕜 E) → 𝕜),
          (∀ i, f.charpoly.IsRoot (μn i)) → LinearMap.trace 𝕜 Pn.range f = ∑ i, μn i →
          ‖μ - eigenvalueArithmeticMean μn‖ ≤ C * osbornApproximationError T Tn E E_star ∧
          ∀ i, ‖μ - μn i‖ ^ α ≤ C * osbornApproximationError T Tn E E_star := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1; set Q : H →L[𝕜] H := (1 : H →L[𝕜] H) - P_E
  set Qmax : ℝ := max 1 ‖Q‖; have hQmax : 0 < Qmax := zero_lt_one.trans_le (le_max_left _ _)
  set γ₁ : ℝ := (γ * (1 - θ)) / (2 * Qmax)
  have hγ₁ : 0 < γ₁ := div_pos (mul_pos hγ h1θ) (by positivity); set A : H →L[𝕜] H := shiftedCLM T μ
  set R_pow : ℝ := ∑ j ∈ Finset.range α, (γ / 4) ^ (α - 1 - j) * ‖A‖ ^ j
  have hR_nn : 0 ≤ R_pow := Finset.sum_nonneg fun _ _ => by positivity
  set δ_loc : ℝ := (γ / 4) * (1 - θ) / (2 * max 1 ‖P_E‖ * (1 + (α : ℝ) * (1 + 4 * ‖A‖ / γ) ^ α))
  set δ₀ : ℝ := min γ₁ (min (γ / (4 * Qmax)) δ_loc)
  set C_proj : ℝ := (α : ℝ) * (max 1 (‖A‖ + γ₁)) ^ α * (‖Q‖ + θ) / γ₁ ^ α
  set C_mean : ℝ := max ‖P_E‖ (‖P_E‖ * C_proj * (1 + (1 - θ)⁻¹ ^ 2 * ‖P_E‖ * (1 + θ)))
  set C_ind : ℝ := R_pow * ‖P_E‖ * max 1 ((2 / γ) * ‖Q‖); set C : ℝ := max 1 (max C_mean C_ind)
  refine ⟨δ₀, C, lt_min hγ₁ (lt_min (by positivity) (by positivity)), zero_lt_one.trans_le
    (le_max_left _ _), fun Tn Pn hPn hcomm_n hfin_n hPdiff hTdiff μn hroots htrace => ?_⟩
  let hinv : ∀ x ∈ Pn.range, Tn x ∈ Pn.range :=
    fun _ ⟨v, hv⟩ => ⟨Tn v, hv ▸ DFunLike.congr_fun hcomm_n.eq v⟩
  let f : Pn.range →ₗ[𝕜] Pn.range := (Tn.restrict hinv : Pn.range →L[𝕜] Pn.range).toLinearMap
  obtain ⟨Leq, Meq, hLeq, hMeq, hP_on_En, hMinv_norm⟩ :=
    exists_proj_equiv_of_norm_sub_le hP hPn hPrange hPdiff hθ1
  have hproj_E : ‖(P_E - Pn).comp E.subtypeL‖ ≤ C_proj * ‖(T - Tn).comp E.subtypeL‖ := by
    have hQn : ‖(1 : H →L[𝕜] H) - Pn‖ ≤ ‖Q‖ + θ := by
      rw [show (1 : H →L[𝕜] H) - Pn = Q + (P_E - Pn) by simp [Q]]
      exact (norm_add_le _ _).trans (by gcongr)
    exact (norm_proj_sub_comp_le hP hPn hcomm hcomm_n hPrange hE hγ hgap hPdiff hθ1
      (hTdiff.trans (min_le_left _ _))).trans (by dsimp only [C_proj, γ₁, Qmax, A, Q]; gcongr)
  have hT_inv : ∀ x ∈ E, T x ∈ E := fun x hx => let ⟨u, hu⟩ := hPrange ▸ hx
    hPrange ▸ ⟨T u, hu ▸ DFunLike.congr_fun hcomm.eq u⟩
  let T_E : E →L[𝕜] E := T.restrict hT_inv; let Tn_En := Tn.restrict hinv
  let Tn_hat : E →L[𝕜] E :=
    (Leq.symm.toContinuousLinearMap.comp Tn_En).comp Leq.toContinuousLinearMap
  let π_E : H →L[𝕜] E := P_E.codRestrict E (fun u => hPrange ▸ ⟨u, rfl⟩); let D_E : E →L[𝕜] E :=
    Meq.symm.toContinuousLinearMap.comp ((π_E.comp (T - Tn)).comp (Pn.comp E.subtypeL))
  have hdiff_id :
      (Meq.symm.toContinuousLinearMap.comp T_E).comp Meq.toContinuousLinearMap - Tn_hat = D_E := by
    apply ext fun x => Meq.injective (Subtype.ext ?_)
    have hb : (Meq (Tn_hat x) : H) = P_E (Tn (Pn x)) := by
      rw [hMeq, (hLeq (Tn_hat x)).symm]; change P_E (Leq (Leq.symm (Tn_En (Leq x))) : H) = _
      rw [Leq.apply_symm_apply]; change P_E (Tn (Leq x : H)) = _; rw [hLeq]
    change (Meq ((Meq.symm (T_E (Meq x))) - Tn_hat x) : H) =
      (Meq (Meq.symm (π_E ((T - Tn) (Pn x)))) : H)
    rw [map_sub, Meq.apply_symm_apply, Meq.apply_symm_apply]
    change T (Meq x) - (Meq (Tn_hat x) : H) = P_E ((T - Tn) (Pn x))
    have hcomm_PE : T (P_E (Pn x)) = P_E (T (Pn x)) := DFunLike.congr_fun hcomm.eq.symm (Pn x)
    rw [hMeq, hcomm_PE, hb, sub_apply, map_sub]
  let b := stdOrthonormalBasis 𝕜 E; have hmean_bound :
      ‖μ - eigenvalueArithmeticMean μn‖ ≤ C_mean * osbornApproximationError T Tn E E_star := by
    have htr : LinearMap.trace 𝕜 E (D_E : E →ₗ[𝕜] E) = ∑ i, inner 𝕜 (b i) (D_E (b i)) := by
      classical
      rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis (D_E : E →ₗ[𝕜] E), Matrix.trace]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.diag_apply, LinearMap.toMatrix_apply]; exact b.repr_apply_apply (D_E (b i)) i
    have htrace_diff : (Module.finrank 𝕜 E : 𝕜) * (μ - eigenvalueArithmeticMean μn) =
        ∑ i : Fin (Module.finrank 𝕜 E), inner 𝕜 (b i) (D_E (b i)) := by
      rw [← htr, ← hdiff_id, toLinearMap_sub, map_sub,
        show LinearMap.trace 𝕜 E (((Meq.symm.toContinuousLinearMap.comp T_E).comp
            Meq.toContinuousLinearMap : E →L[𝕜] E) : E →ₗ[𝕜] E) =
          LinearMap.trace 𝕜 E (T_E : E →ₗ[𝕜] E) from
          LinearMap.trace_conj' (T_E : E →ₗ[𝕜] E) Meq.toLinearEquiv.symm,
        trace_restrict_eq_finrank_mul hT_inv hE,
        show LinearMap.trace 𝕜 E (Tn_hat : E →ₗ[𝕜] E) = ∑ i, μn i from
          (LinearMap.trace_conj' f Leq.toLinearEquiv.symm).trans htrace,
        eigenvalueArithmeticMean_def]
      have : (Module.finrank 𝕜 E : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hdim
      simp only [Fintype.card_fin]; field_simp
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdim))
    rw [show (Module.finrank 𝕜 E : ℝ) * ‖μ - eigenvalueArithmeticMean μn‖ =
        ‖(Module.finrank 𝕜 E : 𝕜) * (μ - eigenvalueArithmeticMean μn)‖ by
      rw [norm_mul, RCLike.norm_natCast], htrace_diff]
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      osborn_diag_inner_bound hP hPrange hPadj hPdiff hθ1 hproj_E hMeq hMinv_norm
        (b.orthonormal.1 i))).trans_eq (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hind_bound (i) : ‖μ - μn i‖ ^ α ≤ C_ind * osbornApproximationError T Tn E E_star := by
    obtain ⟨w_sub, hw_eig, hw_ne⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly f _).mpr (hroots i)).exists_hasEigenvector
    have hw_eq : Tn (w_sub : H) = μn i • (w_sub : H) :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_eig)
    have hPw_low := hP_on_En w_sub; have hPw_pos : 0 < ‖P_E w_sub‖ :=
      lt_of_lt_of_le (mul_pos h1θ (norm_pos_iff.mpr fun h => hw_ne (Subtype.ext h))) hPw_low
    have hloc : ‖μ - μn i‖ ≤ γ / 4 := eigenval_loc_le_quarter_gap hα hcomm hPrange hE hγ hθ1
      (hTdiff.trans ((min_le_right _ _).trans (min_le_right _ _))) hw_eq
      (fun h => hw_ne (Subtype.ext h)) hPw_low
    have hsmall : ‖μ - μn i‖ + ‖Q‖ * ‖T - Tn‖ ≤ γ / 2 := by
      have : ‖Q‖ * ‖T - Tn‖ ≤ γ / 4 := (mul_le_mul (show ‖Q‖ ≤ Qmax from le_max_right 1 ‖Q‖)
        (hTdiff.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (norm_nonneg _) hQmax.le).trans_eq (by field_simp [hQmax.ne'])
      linarith
    have hPerr := norm_proj_sub_eigenvector_osborn hP hcomm hPrange hPadj hγ hgap hsmall hw_eq
    refine le_of_mul_le_mul_right ?_ hPw_pos
    exact ((norm_sub_pow_mul_norm_proj_le hcomm hPrange hE hw_eq).trans
      (mul_le_mul (Finset.sum_le_sum fun j _ => by gcongr) hPerr (norm_nonneg _) hR_nn)).trans_eq
      (by dsimp only [C_ind]; ring)
  have hosb_nn := osbornApproximationError_nonneg T Tn E E_star
  exact ⟨hmean_bound.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)),
    fun i => (hind_bound i).trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))⟩
/-- Splitting corollary of Osborn's eigenvalue theorem (automatic over `ℂ` or self-adjoint `Tn`). -/
theorem osborn_eigenvalue_cluster_bound_of_splits
    {T P_E : H →L[𝕜] H} {E E_star : Submodule 𝕜 H} {μ : 𝕜} {α : ℕ} {γ θ : ℝ}
    [FiniteDimensional 𝕜 E]
    (hα : 1 ≤ α) (hdim : Module.finrank 𝕜 E ≠ 0) (hP : IsIdempotentElem P_E) (hcomm : Commute P_E T)
    (hPrange : P_E.range = E) (hPadj : (adjoint P_E).range ≤ E_star)
    (hE : E ≤ iteratedKernel T μ α) (hγ : 0 < γ)
    (hgap : ∀ z ∈ P_E.ker, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖) (hθ1 : θ < 1) :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
      ∀ (Tn Pn : H →L[𝕜] H), IsIdempotentElem Pn → ∀ (hcomm_n : Commute Pn Tn)
        [FiniteDimensional 𝕜 Pn.range],
        ‖P_E - Pn‖ ≤ θ → ‖T - Tn‖ ≤ δ₀ →
        (Tn.restrict fun _ ⟨v, hv⟩ =>
          ⟨Tn v, hv ▸ DFunLike.congr_fun hcomm_n.eq v⟩ :
            Pn.range →L[𝕜] Pn.range).toLinearMap.charpoly.Splits →
        ∃ μn : Fin (Module.finrank 𝕜 E) → 𝕜,
          (∀ i, Module.End.HasEigenvalue (Tn : H →ₗ[𝕜] H) (μn i)) ∧
          ‖μ - eigenvalueArithmeticMean μn‖ ≤ C * osbornApproximationError T Tn E E_star ∧
          ∀ i, ‖μ - μn i‖ ^ α ≤ C * osbornApproximationError T Tn E E_star := by
  obtain ⟨δ₀, C, hδ₀, hC, hmain⟩ :=
    osborn_eigenvalue_cluster_bound hα hdim hP hcomm hPrange hPadj hE hγ hgap hθ1
  refine ⟨δ₀, C, hδ₀, hC, fun Tn Pn hPn hcomm_n hfin_n hPdiff hTdiff hsplits => ?_⟩
  obtain ⟨Leq, -, -, -, -, -⟩ := exists_proj_equiv_of_norm_sub_le hP hPn hPrange hPdiff hθ1
  let f : Pn.range →ₗ[𝕜] Pn.range := (Tn.restrict fun _ ⟨v, hv⟩ =>
    ⟨Tn v, hv ▸ DFunLike.congr_fun hcomm_n.eq v⟩ : Pn.range →L[𝕜] Pn.range).toLinearMap
  let l : List 𝕜 := f.charpoly.roots.toList; have hl_len : l.length = Module.finrank 𝕜 E := by
    rw [Multiset.length_toList, ← hsplits.natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      Leq.toLinearEquiv.finrank_eq]
  let μn : Fin (Module.finrank 𝕜 E) → 𝕜 := fun i => l.get (i.cast hl_len.symm)
  have hroots : ∀ i, f.charpoly.IsRoot (μn i) := fun i =>
    (Polynomial.mem_roots f.charpoly_monic.ne_zero).mp ((Multiset.mem_toList).mp (List.get_mem l _))
  have htrace : LinearMap.trace 𝕜 Pn.range f = ∑ i, μn i := by
    rw [Module.End.trace_eq_sum_roots_charpoly_of_splits hsplits,
      show f.charpoly.roots.sum = l.sum by rw [← Multiset.sum_coe, Multiset.coe_toList],
      show ∑ i : Fin (Module.finrank 𝕜 E), μn i = ∑ j : Fin l.length, l.get j from
        Fintype.sum_equiv (finCongr hl_len.symm) _ _ fun _ => rfl, ← List.sum_ofFn, List.ofFn_get]
  obtain ⟨hmean, hind⟩ := hmain Tn Pn hPn hcomm_n hPdiff hTdiff μn hroots htrace
  refine ⟨μn, fun i => ?_, hmean, hind⟩; obtain ⟨v, hv, hv0⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f _).mpr (hroots i)).exists_hasEigenvector
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := (v : H))
    ⟨by rw [Module.End.mem_eigenspace_iff]
        exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv),
      fun h => hv0 (Subtype.ext h)⟩
private lemma starProjection_commute_and_norms {T : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ : 𝕜}
    [FiniteDimensional 𝕜 E] (hT : IsSelfAdjoint T) (hE : E = iteratedKernel T μ 1) :
    have := FiniteDimensional.completeSpace 𝕜 E
    Commute E.starProjection T ∧ ‖E.starProjection‖ ≤ 1 ∧
      ‖(1 : H →L[𝕜] H) - E.starProjection‖ ≤ 1 := by
  have := FiniteDimensional.completeSpace 𝕜 E; refine ⟨?_, E.starProjection_norm_le,
    by rw [← Submodule.starProjection_orthogonal' E]; exact Eᗮ.starProjection_norm_le⟩
  rw [IsIdempotentElem.commute_iff E.isIdempotentElem_starProjection, E.range_starProjection,
    E.ker_starProjection]
  refine ⟨fun x hx => by rw [hE] at hx ⊢; exact mapsTo_iteratedKernel T μ 1 hx, fun x hx y hy => ?_⟩
  rw [← (isSelfAdjoint_iff_isSymmetric.mp hT) y x]
  exact hx (T y) (by rw [hE] at hy ⊢; exact mapsTo_iteratedKernel T μ 1 hy)
omit [CompleteSpace H] in
/-- A nonzero eigenvector of a nearby operator `Tn` cannot lie in `Eᗮ` under the spectral gap. -/
lemma starProjection_ne_zero_of_isSelfAdjoint_eigenvector
    {T Tn : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ μn : 𝕜} {γ : ℝ} {w : H} [FiniteDimensional 𝕜 E]
    (hγ : 0 < γ) (hgap : ∀ z ∈ Eᗮ, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖)
    (hsmall : ‖μ - μn‖ + ‖T - Tn‖ ≤ γ / 2) (hw : Tn w = μn • w) (hw_ne : w ≠ 0) :
    have := FiniteDimensional.completeSpace 𝕜 E
    E.starProjection w ≠ 0 := by
  have := FiniteDimensional.completeSpace 𝕜 E; refine fun hPw => ?_
  have hw_orth : w ∈ Eᗮ := by rw [← E.ker_starProjection, LinearMap.mem_ker]; exact hPw
  have hup : ‖shiftedCLM T μ w‖ ≤ (‖μ - μn‖ + ‖T - Tn‖) * ‖w‖ := by
    rw [show shiftedCLM T μ w = (μ - μn) • w - (T - Tn) w by
      simp only [shiftedCLM_apply, sub_apply, sub_smul, hw]; abel, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_smul]) ((T - Tn).le_opNorm w))
  nlinarith [hgap w hw_orth, mul_le_mul_of_nonneg_right hsmall (norm_pos_iff.mpr hw_ne).le,
    norm_pos_iff.mpr hw_ne]
/-- Self-adjoint `α = 1` sharpening of Osborn's eigenvalue error bound. -/
theorem osborn_eigenvalue_bound_of_isSelfAdjoint
    {T Tn : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ μn : 𝕜} {γ : ℝ} {w : H} [FiniteDimensional 𝕜 E]
    (hT : IsSelfAdjoint T) (hE : E = iteratedKernel T μ 1)
    (hγ : 0 < γ) (hgap : ∀ z ∈ Eᗮ, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖)
    (hsmall : ‖μ - μn‖ + ‖T - Tn‖ ≤ γ / 2) (hw : Tn w = μn • w) (hw_ne : w ≠ 0) :
    ‖μ - μn‖ ≤ max 1 (2 / γ) * osbornApproximationError T Tn E E := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have hPw := starProjection_ne_zero_of_isSelfAdjoint_eigenvector hγ hgap hsmall hw hw_ne
  obtain ⟨hcomm, hP_norm, hQ_norm⟩ := starProjection_commute_and_norms hT hE
  let P : H →L[𝕜] H := E.starProjection; have hP_adj_range : (adjoint P).range ≤ E := by
    rw [E.starProjection_isSymmetric.clm_adjoint_eq, E.range_starProjection]
  have hpoly := norm_sub_pow_mul_norm_proj_le (α := 1) hcomm E.range_starProjection hE.le hw
  simp only [pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
    one_mul] at hpoly
  have hPerr := norm_proj_sub_eigenvector_osborn E.isIdempotentElem_starProjection hcomm
    E.range_starProjection hP_adj_range hγ (by simpa [E.ker_starProjection] using hgap)
    (by linarith [mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg (T - Tn))]) hw
  have hPQ : ‖P‖ * ((2 / γ) * ‖(1 : H →L[𝕜] H) - P‖) ≤ 2 / γ :=
    (by ring : _ = (2 / γ) * (‖P‖ * ‖(1 : H →L[𝕜] H) - P‖)).trans_le (mul_le_of_le_one_right
      (by positivity) (by simpa using mul_le_mul hP_norm hQ_norm (norm_nonneg _) zero_le_one))
  have hmul : ‖P‖ * max 1 ((2 / γ) * ‖(1 : H →L[𝕜] H) - P‖) ≤ max 1 (2 / γ) := by
    rcases max_cases (1 : ℝ) ((2 / γ) * ‖(1 : H →L[𝕜] H) - P‖) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_one]; exact hP_norm.trans (le_max_left _ _)
    · rw [h]; exact hPQ.trans (le_max_right _ _)
  exact le_of_mul_le_mul_right (hpoly.trans <| hPerr.trans <| by
    gcongr; exact osbornApproximationError_nonneg _ _ _ _) (norm_pos_iff.mpr hPw)
/-- For `α ≥ 2` and `0 < ε < 1`, the arithmetic-mean rate `ε` beats `ε ^ (1 / α)`. -/
theorem osborn_arithmeticMean_faster_of_two_le_ascent {α : ℕ} (hα : 2 ≤ α) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : ε < ε ^ ((1 : ℝ) / α) :=
  (Real.rpow_one ε).symm.trans_lt <| Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 <|
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < α by omega))
end OsbornEigenvalue
/-! ### Section 4: Osborn generalized eigenfunction perturbation bounds -/
section OsbornEigenfunction
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
private lemma exists_coercivity_pow_on_orthogonal {T : H →L[𝕜] H} {E : Submodule 𝕜 H}
    {μ : 𝕜} {r : ℕ} [FiniteDimensional 𝕜 E] :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ E ⊓ (iteratedKernel T μ r)ᗮ, c * ‖z‖ ≤ ‖(shiftedCLM T μ ^ r) z‖ := by
  let W : Submodule 𝕜 H := E ⊓ (iteratedKernel T μ r)ᗮ
  have := Submodule.finiteDimensional_of_le (inf_le_left : W ≤ E)
  have := FiniteDimensional.proper 𝕜 W; by_cases hbot : W = ⊥
  · exact ⟨1, zero_lt_one, fun z hz => by
      change z ∈ W at hz; rw [hbot, Submodule.mem_bot] at hz; simp [hz]⟩
  obtain ⟨v₀, hv₀W, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨z₀, hz₀S, hz₀min⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
    ⟨((‖v₀‖⁻¹ : ℝ) : 𝕜) • ⟨v₀, hv₀W⟩, by
      simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv₀ne).ne']⟩
    ((shiftedCLM T μ ^ r).continuous.comp continuous_subtypeVal).norm.continuousOn
  have hz₀_norm : ‖(z₀ : H)‖ = 1 := by simpa using hz₀S
  refine ⟨‖(shiftedCLM T μ ^ r) (z₀ : H)‖, norm_pos_iff.mpr fun h0 => by
    have hz0 : (z₀ : H) = 0 := inner_self_eq_zero.mp (z₀.property.2 (z₀ : H) h0)
    rw [hz0, norm_zero] at hz₀_norm; exact zero_ne_one hz₀_norm, fun z hz => ?_⟩
  by_cases hz0 : z = 0; · simp [hz0]
  have hnz : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
  have hmin := hz₀min (show ((‖z‖⁻¹ : ℝ) : 𝕜) • ⟨z, hz⟩ ∈ Metric.sphere (0 : W) 1 by
    simp [norm_smul, inv_mul_cancel₀ hnz.ne'])
  refine (le_div_iff₀ hnz).mp (hmin.trans_eq ?_)
  change ‖(shiftedCLM T μ ^ r) (((‖z‖⁻¹ : ℝ) : 𝕜) • z)‖ = _
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnz), inv_mul_eq_div]
private lemma exists_eigenvector_of_mem_iteratedKernel {Tn : H →L[𝕜] H} {μn : 𝕜} {ℓ : ℕ} {w : H}
    (hw : w ∈ iteratedKernel Tn μn ℓ) (hw0 : w ≠ 0) : ∃ v : H, v ≠ 0 ∧ Tn v = μn • v := by
  induction ℓ generalizing w with
  | zero => exact absurd (by simpa using hw) hw0
  | succ k ih =>
    by_cases h1 : shiftedCLM Tn μn w = 0
    · exact ⟨w, hw0, (sub_eq_zero.mp (by simpa using h1)).symm⟩
    · exact ih (by rw [mem_iteratedKernel_iff] at hw ⊢; rwa [pow_succ, mul_apply_eq_comp] at hw) h1
private lemma exists_pow_bound_of_shifted_pow (A : H →L[𝕜] H) (γ : ℝ) (ℓ m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : 𝕜) (u : H), ‖s‖ ≤ γ / 4 →
      ‖(A ^ (ℓ + m)) u‖ ≤ K * (‖((A + s • (1 : H →L[𝕜] H)) ^ ℓ) u‖ + ‖s‖ ^ (m + 1) * ‖u‖) := by
  induction m using Nat.strong_induction_on with | ind m ih =>
    choose K_lt hK_lt_nn hK_lt using ih; let M_s : ℝ := max 1 (γ / 4)
    have hMs_ge1 : 1 ≤ M_s := le_max_left _ _
    let termK : ℕ → ℝ := fun t => if ht : t < ℓ then (Nat.choose ℓ t : ℝ) * M_s ^ ℓ *
      (if hle : ℓ ≤ m + t then K_lt (m + t - ℓ) (by omega) else ‖A‖ ^ (m + t)) else 0
    refine ⟨‖A‖ ^ m + ∑ t ∈ Finset.range ℓ, termK t, add_nonneg (by positivity) (Finset.sum_nonneg
      fun t _ => by dsimp only [termK]; split_ifs
                    · exact mul_nonneg (by positivity) (hK_lt_nn _ _)
                    · positivity
                    · exact le_rfl), fun s u hs => ?_⟩
    have hbinom := ((Commute.one_right A).smul_right s).add_pow ℓ
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
      mul_one] at hbinom
    have hA_ell : A ^ (ℓ + m) = A ^ m * (A + s • (1 : H →L[𝕜] H)) ^ ℓ -
        ∑ t ∈ Finset.range ℓ, (Nat.choose ℓ t : 𝕜) • (s ^ (ℓ - t) • (A ^ (m + t))) := by
      rw [add_comm, pow_add, eq_sub_of_add_eq' hbinom.symm, mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_; ext v
      have hnat : ((Nat.choose ℓ t : H →L[𝕜] H) v) = (Nat.choose ℓ t : 𝕜) • v := by
        rw [← nsmul_one, smul_apply, one_apply_eq_self, Nat.cast_smul_eq_nsmul]
      simp only [smul_pow, one_pow, mul_apply_eq_comp, smul_apply, one_apply_eq_self, hnat,
        pow_add, map_smul]
    have hfu : (A ^ (ℓ + m)) u = (A ^ m) (((A + s • (1 : H →L[𝕜] H)) ^ ℓ) u) -
        ∑ t ∈ Finset.range ℓ, (Nat.choose ℓ t : 𝕜) • (s ^ (ℓ - t) • ((A ^ (m + t)) u)) := by
      simpa [sub_apply, mul_apply_eq_comp, FunLike.coe_sum, Finset.sum_apply] using
        DFunLike.congr_fun hA_ell u
    rw [hfu, add_mul]; set F : ℝ := ‖((A + s • (1 : H →L[𝕜] H)) ^ ℓ) u‖
    have hs_le_Ms : ‖s‖ ≤ M_s := hs.trans (le_max_right _ _)
    refine (norm_sub_le _ _).trans (add_le_add ((norm_pow_apply_le A le_rfl m _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))) ?_)
    rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    have ht_lt : t < ℓ := Finset.mem_range.mp ht
    rw [norm_smul, norm_smul, RCLike.norm_natCast, norm_pow]; by_cases hle : ℓ ≤ m + t
    · simp only [termK, ht_lt, hle, ↓reduceDIte]; set m' := m + t - ℓ
      have hih : ‖(A ^ (m + t)) u‖ ≤ K_lt m' (by omega) * (F + ‖s‖ ^ (m' + 1) * ‖u‖) := by
        simpa only [show ℓ + m' = m + t by omega] using hK_lt m' (by omega) s u hs
      have hs_pow_le := (pow_le_pow_left₀ (norm_nonneg _) hs_le_Ms (ℓ - t)).trans
        (pow_le_pow_right₀ hMs_ge1 (Nat.sub_le _ _))
      have h1 : ‖s‖ ^ (ℓ - t) * (K_lt m' (by omega) * (F + ‖s‖ ^ (m' + 1) * ‖u‖)) ≤
          M_s ^ ℓ * K_lt m' (by omega) * (F + ‖s‖ ^ (m + 1) * ‖u‖) := by
        have hb : ‖s‖ ^ (ℓ - t) * (‖s‖ ^ (m' + 1) * ‖u‖) ≤ M_s ^ ℓ * (‖s‖ ^ (m + 1) * ‖u‖) := by
          rw [← mul_assoc, ← pow_add, show ℓ - t + (m' + 1) = m + 1 by omega]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hMs_ge1)
        nlinarith [mul_le_mul_of_nonneg_right hs_pow_le (show 0 ≤ F by positivity),
          hK_lt_nn m' (by omega)]
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hih (by positivity)).trans h1)
        (Nat.cast_nonneg _)).trans_eq (by ring)
    · simp only [termK, ht_lt, hle, ↓reduceDIte]
      have hs_split : ‖s‖ ^ (ℓ - t) ≤ M_s ^ ℓ * ‖s‖ ^ (m + 1) := by
        rw [show ℓ - t = (ℓ - t - (m + 1)) + (m + 1) by omega, pow_add]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hs_le_Ms _).trans
          (pow_le_pow_right₀ hMs_ge1 (by omega))) (by positivity)
      have hAu := norm_pow_apply_le A le_rfl (m + t) u
      exact ((by gcongr : _ ≤ (Nat.choose ℓ t : ℝ) *
        ((M_s ^ ℓ * ‖s‖ ^ (m + 1)) * (‖A‖ ^ (m + t) * ‖u‖))).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity))
/-- **Osborn's Generalized Eigenfunction Perturbation Theorem** (general `(ℓ, r, α)` bound):
for a finite-dimensional generalized eigenspace `E = iteratedKernel T μ α` with commuting Riesz
projection `P_E` and spectral gap `γ > 0` on `ker P_E`, and `1 ≤ ℓ ≤ r ≤ α`, there exist `δ₀, C > 0`
independent of `Tn, μn, w_n` such that every unit vector `w_n ∈ iteratedKernel Tn μn ℓ` with
`‖T - Tn‖ ≤ δ₀` and `‖μ - μn‖ ≤ γ / 4` admits `w ∈ iteratedKernel T μ r` satisfying
`‖w - w_n‖ ≤ C * ‖(T - Tn).comp E.subtypeL‖ ^ ((r - ℓ + 1 : ℝ) / α)`. -/
theorem osborn_eigenfunction_bound
    {T P_E : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ : 𝕜} {α ℓ r : ℕ} {γ : ℝ} [FiniteDimensional 𝕜 E]
    (hℓ : 1 ≤ ℓ) (hℓr : ℓ ≤ r) (hrα : r ≤ α) (hP : IsIdempotentElem P_E) (hcomm : Commute P_E T)
    (hPrange : P_E.range = E) (hE : E = iteratedKernel T μ α) (hγ : 0 < γ)
    (hgap : ∀ z ∈ P_E.ker, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖) :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
      ∀ (Tn : H →L[𝕜] H) (μn : 𝕜) (w_n : H),
        ‖T - Tn‖ ≤ δ₀ → ‖μ - μn‖ ≤ γ / 4 → w_n ∈ iteratedKernel Tn μn ℓ → ‖w_n‖ = 1 →
        ∃ w ∈ iteratedKernel T μ r,
          ‖w - w_n‖ ≤ C * ‖(T - Tn).comp E.subtypeL‖ ^ (((r - ℓ + 1 : ℕ) : ℝ) / (α : ℝ)) := by
  have hα_pos : 1 ≤ α := hℓ.trans (hℓr.trans hrα); have hα_real : (0 : ℝ) < α := by positivity
  set Q : H →L[𝕜] H := (1 : H →L[𝕜] H) - P_E; set A : H →L[𝕜] H := shiftedCLM T μ
  obtain ⟨c_r, hc_r_pos, hc_r⟩ :=
    exists_coercivity_pow_on_orthogonal (T := T) (E := E) (μ := μ) (r := r)
  obtain ⟨K_r, hK_r_nn, hK_r⟩ := exists_pow_bound_of_shifted_pow A γ ℓ (r - ℓ)
  set M₀ : ℝ := max 1 (‖A‖ + γ / 4 + 1); set Qmax : ℝ := max 1 ‖Q‖
  have hQmax : 0 < Qmax := zero_lt_one.trans_le (le_max_left _ _); set γ_ell : ℝ := (γ / 2) ^ ℓ
  have hγ_ell : 0 < γ_ell := pow_pos (half_pos hγ) ℓ
  set K_ell : ℝ := (ℓ : ℝ) * M₀ ^ ℓ * Qmax
  set δ₀ : ℝ := min 1 (min (γ / (4 * Qmax)) (γ_ell / (2 * K_ell)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  set C_out : ℝ := 2 * (ℓ : ℝ) * M₀ ^ ℓ * Qmax * ‖P_E‖ / γ_ell
  set R_pow : ℝ := ∑ j ∈ Finset.range α, (γ / 4) ^ (α - 1 - j) * ‖A‖ ^ j
  set C_eig : ℝ := max 1 (R_pow * ‖P_E‖ * (1 + δ₀ * (2 / γ) * ‖Q‖))
  set C_base : ℝ := (ℓ : ℝ) * M₀ ^ ℓ * ‖P_E‖ * (‖P_E‖ + δ₀ * C_out)
  set exp_r : ℝ := ((r - ℓ + 1 : ℕ) : ℝ) / (α : ℝ); have hR_nn : 0 ≤ R_pow := by positivity
  set C_final : ℝ := C_out + c_r⁻¹ * K_r * (C_base + C_eig ^ exp_r * ‖P_E‖) + 1
  refine ⟨δ₀, C_final, hδ₀_pos, by positivity, fun Tn μn w_n hTdiff hμdiff hw_mem hw_norm => ?_⟩
  set δ : ℝ := ‖(T - Tn).comp E.subtypeL‖; have hδ_le1 : δ ≤ 1 := ((opNorm_comp_le _ _).trans <| by
    simpa using mul_le_mul_of_nonneg_left E.norm_subtypeL_le (norm_nonneg (T - Tn))).trans
    (hTdiff.trans (min_le_left _ _))
  set B₀ : H →L[𝕜] H := shiftedCLM T μn; set An : H →L[𝕜] H := shiftedCLM Tn μn
  have hB₀_le : ‖B₀‖ ≤ ‖A‖ + γ / 4 := by
    have h1 := norm_add_le A ((μn - μ) • (1 : H →L[𝕜] H))
    rw [show A + (μn - μ) • (1 : H →L[𝕜] H) = B₀ by ext v; simp [A, B₀, sub_smul], norm_smul,
      norm_sub_rev] at h1
    have h11 : ‖(1 : H →L[𝕜] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun _ => by simp)
    nlinarith [norm_nonneg (μ - μn)]
  have hB₀_norm : ‖B₀‖ ≤ M₀ := (by linarith : ‖B₀‖ ≤ ‖A‖ + γ / 4 + 1).trans (le_max_right _ _)
  have hAn_norm : ‖An‖ ≤ M₀ := by
    have h1 := norm_add_le B₀ (T - Tn); rw [show B₀ + (T - Tn) = An by ext v; simp [An, B₀]] at h1
    exact (by linarith [hTdiff.trans (min_le_left _ _)] : ‖An‖ ≤ _).trans (le_max_right _ _)
  have hcomm_B₀ := commute_shifted hcomm μn
  have hdiff_pow : ‖(B₀ ^ ℓ) w_n‖ ≤ (ℓ : ℝ) * M₀ ^ ℓ * (δ * ‖P_E w_n‖ + ‖T - Tn‖ * ‖Q w_n‖) := by
    have h1 := norm_pow_sub_pow_apply_le (le_max_left 1 _) hAn_norm hB₀_norm
      (pow_mapsTo_range_of_commute hP hPrange hcomm_B₀) ℓ (x := w_n)
      (P_E w_n) (Q w_n) (by simp [Q]) (hPrange ▸ ⟨w_n, rfl⟩)
    rw [show An - B₀ = T - Tn by ext v; simp [An, B₀],
      show (An ^ ℓ - B₀ ^ ℓ) w_n = -(B₀ ^ ℓ) w_n by simp [show (An ^ ℓ) w_n = 0 from hw_mem],
      norm_neg] at h1; exact h1
  have hB₀_gap : ∀ z ∈ P_E.ker, (γ / 2) * ‖z‖ ≤ ‖B₀ z‖ := fun z hz => by
    have htri : ‖A z‖ ≤ ‖B₀ z‖ + ‖μ - μn‖ * ‖z‖ := by
      rw [show A z = B₀ z + (μ - μn) • z by simp [A, B₀, sub_smul]]
      exact (norm_add_le _ _).trans (by rw [norm_smul])
    have := mul_le_mul_of_nonneg_right hμdiff (norm_nonneg z); nlinarith [hgap z hz, norm_nonneg z]
  have hPwn : ‖P_E w_n‖ ≤ ‖P_E‖ := by simpa [hw_norm] using P_E.le_opNorm w_n
  have hQ_wn_bound : ‖Q w_n‖ ≤ C_out * δ := by
    have hlow : γ_ell * ‖Q w_n‖ ≤ ‖Q ((B₀ ^ ℓ) w_n)‖ :=
      DFunLike.congr_fun (((Commute.one_left B₀).sub_left hcomm_B₀).pow_right ℓ).eq.symm w_n ▸
        gap_pow_on_ker (half_pos hγ).le hcomm_B₀ hB₀_gap ℓ _ (sub_idem_mem_ker hP w_n)
    have hdiff_wn : ‖(B₀ ^ ℓ) w_n‖ ≤ (ℓ : ℝ) * M₀ ^ ℓ * (δ * ‖P_E‖ + ‖T - Tn‖ * ‖Q w_n‖) :=
      hdiff_pow.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hPwn (norm_nonneg _)) _) (by positivity))
    have hup : ‖Q ((B₀ ^ ℓ) w_n)‖ ≤ K_ell * (δ * ‖P_E‖ + ‖T - Tn‖ * ‖Q w_n‖) :=
      (Q.le_opNorm _).trans <| (mul_le_mul (le_max_right 1 ‖Q‖) hdiff_wn (norm_nonneg _)
        hQmax.le).trans_eq (by dsimp only [K_ell]; ring)
    have hT_half : K_ell * ‖T - Tn‖ ≤ γ_ell / 2 := by
      have hKpos : 0 < K_ell := by positivity
      exact (mul_le_mul_of_nonneg_left (hTdiff.trans ((min_le_right _ _).trans (min_le_right _ _)))
        hKpos.le).trans_eq (by field_simp [hKpos.ne'])
    have hhalf : (γ_ell / 2) * ‖Q w_n‖ ≤ K_ell * (δ * ‖P_E‖) := by
      linarith [mul_le_mul_of_nonneg_right hT_half (norm_nonneg (Q w_n))]
    exact ((le_inv_mul_iff₀ (half_pos hγ_ell)).mpr hhalf).trans_eq
      (by dsimp only [C_out, K_ell]; field_simp [hγ_ell.ne'])
  have heig_bound : ‖μ - μn‖ ^ α ≤ C_eig * δ := by
    obtain ⟨v, hv0, hv_eq⟩ := exists_eigenvector_of_mem_iteratedKernel hw_mem
      (fun h => by rw [h, norm_zero] at hw_norm; exact zero_ne_one hw_norm)
    have hsmall : ‖μ - μn‖ + ‖Q‖ * ‖T - Tn‖ ≤ γ / 2 := by
      have : ‖Q‖ * ‖T - Tn‖ ≤ γ / 4 := (mul_le_mul (show ‖Q‖ ≤ Qmax from le_max_right 1 ‖Q‖)
        (hTdiff.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (norm_nonneg _) hQmax.le).trans_eq (by field_simp [hQmax.ne'])
      linarith
    have hv_out := norm_sub_proj_le_of_eigenvector hP hcomm hPrange hγ hgap hsmall hv_eq
    have hPv_pos : 0 < ‖P_E v‖ := norm_pos_iff.mpr fun h0 => by
      rw [h0, norm_zero, mul_zero, sub_zero] at hv_out; exact hv0 (norm_le_zero_iff.mp hv_out)
    have hPerr : ‖P_E ((T - Tn) v)‖ ≤ (‖P_E‖ * (1 + δ₀ * (2 / γ) * ‖Q‖) * δ) * ‖P_E v‖ := by
      have h1 : ‖(T - Tn) v‖ ≤ δ * ‖P_E v‖ + ‖T - Tn‖ * ‖v - P_E v‖ := by
        rw [show (T - Tn) v = (T - Tn) (P_E v) + (T - Tn) (v - P_E v) by
          rw [← map_add, add_sub_cancel]]
        exact (norm_add_le _ _).trans (add_le_add
          (((T - Tn).comp E.subtypeL).le_opNorm ⟨P_E v, hPrange ▸ ⟨v, rfl⟩⟩) ((T - Tn).le_opNorm _))
      have h12 : ‖(T - Tn) v‖ ≤ ((1 + δ₀ * (2 / γ) * ‖Q‖) * δ) * ‖P_E v‖ := by
        linarith [mul_le_mul hTdiff hv_out (norm_nonneg _) hδ₀_pos.le]
      exact ((P_E.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h12 (norm_nonneg _))).trans_eq (by ring)
    refine le_of_mul_le_mul_right ?_ hPv_pos
    have hcomb := (norm_sub_pow_mul_norm_proj_le hcomm hPrange hE.le hv_eq).trans
      (mul_le_mul (Finset.sum_le_sum fun j _ => by gcongr) hPerr (norm_nonneg _) hR_nn)
    exact (hcomb.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hPv_pos.le)
  have hB₀_u : ‖((A + (μn - μ) • (1 : H →L[𝕜] H)) ^ ℓ) (P_E w_n)‖ ≤ C_base * δ := by
    rw [show (A + (μn - μ) • (1 : H →L[𝕜] H)) = B₀ by ext v; simp [A, B₀, sub_smul],
      show (B₀ ^ ℓ) (P_E w_n) = P_E ((B₀ ^ ℓ) w_n) from
        DFunLike.congr_fun (hcomm_B₀.pow_right ℓ).eq.symm w_n]
    have h2 : δ * ‖P_E w_n‖ + ‖T - Tn‖ * ‖Q w_n‖ ≤ (‖P_E‖ + δ₀ * C_out) * δ := by
      linarith [mul_le_mul_of_nonneg_left hPwn (show 0 ≤ δ from norm_nonneg _),
        mul_le_mul hTdiff hQ_wn_bound (norm_nonneg _) hδ₀_pos.le]
    exact ((P_E.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hdiff_pow.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (norm_nonneg _))).trans_eq
      (by dsimp only [C_base]; ring)
  have hδ_pow : δ ≤ δ ^ exp_r := (Real.rpow_one δ).symm.trans_le <|
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hδ_le1 (by positivity)
      ((div_le_one hα_real).mpr (by exact_mod_cast (show r - ℓ + 1 ≤ α by omega)))
  have hAr_bound : ‖(A ^ r) (P_E w_n)‖ ≤ K_r * (C_base + C_eig ^ exp_r * ‖P_E‖) * δ ^ exp_r := by
    have h1 := hK_r (μn - μ) (P_E w_n) (by rwa [norm_sub_rev])
    rw [Nat.add_sub_of_le hℓr, norm_sub_rev] at h1
    have hμ_pow : ‖μ - μn‖ ^ (r - ℓ + 1) ≤ C_eig ^ exp_r * δ ^ exp_r := by
      have hmul : (‖μ - μn‖ ^ α) ^ exp_r = ‖μ - μn‖ ^ (r - ℓ + 1) := by
        rw [← Real.rpow_natCast ‖μ - μn‖ α, ← Real.rpow_mul (norm_nonneg _),
          show (α : ℝ) * exp_r = ((r - ℓ + 1 : ℕ) : ℝ) by
            dsimp only [exp_r]; field_simp [hα_real.ne'], Real.rpow_natCast]
      rw [← hmul, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) heig_bound (by positivity)
    have hsum : ‖((A + (μn - μ) • (1 : H →L[𝕜] H)) ^ ℓ) (P_E w_n)‖ +
        ‖μ - μn‖ ^ (r - ℓ + 1) * ‖P_E w_n‖ ≤ (C_base + C_eig ^ exp_r * ‖P_E‖) * δ ^ exp_r := by
      linarith [mul_le_mul_of_nonneg_left hδ_pow (show 0 ≤ C_base by positivity),
        mul_le_mul hμ_pow hPwn (norm_nonneg _) (by positivity)]
    exact (h1.trans (mul_le_mul_of_nonneg_left hsum hK_r_nn)).trans_eq (by ring)
  let Kr : Submodule 𝕜 H := iteratedKernel T μ r; have := Submodule.finiteDimensional_of_le
    (show Kr ≤ E by rw [hE]; exact iteratedKernel_mono T μ hrα)
  have := FiniteDimensional.completeSpace 𝕜 Kr; let w : H := Kr.starProjection (P_E w_n)
  refine ⟨w, Kr.starProjection_apply_mem (P_E w_n), ?_⟩
  have hz_bound : ‖P_E w_n - w‖ ≤ c_r⁻¹ * K_r * (C_base + C_eig ^ exp_r * ‖P_E‖) * δ ^ exp_r := by
    have hlow := hc_r (P_E w_n - w) ⟨E.sub_mem (hPrange ▸ ⟨w_n, rfl⟩)
      (by rw [hE]; exact iteratedKernel_mono T μ hrα (Kr.starProjection_apply_mem _)),
      Kr.sub_starProjection_mem_orthogonal (P_E w_n)⟩
    rw [map_sub, show (A ^ r) w = 0 from Kr.starProjection_apply_mem (P_E w_n), sub_zero] at hlow
    linarith [(le_inv_mul_iff₀ hc_r_pos).mpr (hlow.trans hAr_bound)]
  have htri : ‖w - w_n‖ ≤ ‖P_E w_n - w‖ + ‖Q w_n‖ := by
    rw [show w - w_n = -(P_E w_n - w) - Q w_n by simp [Q]]
    exact (norm_sub_le _ _).trans (by rw [norm_neg])
  have hrp : 0 ≤ δ ^ exp_r := by positivity
  have hcout : C_out * δ ≤ C_out * δ ^ exp_r := by gcongr
  dsimp only [C_final]; nlinarith
/-- Explicit-constant `r = α, ℓ = 1` corollary of Osborn's eigenfunction theorem. -/
theorem osborn_eigenfunction_bound_full_ascent
    {T Tn P_E : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ μn : 𝕜} {α : ℕ} {γ : ℝ} {w_n : H}
    (hP : IsIdempotentElem P_E) (hcomm : Commute P_E T) (hPrange : P_E.range = E)
    (hE : E = iteratedKernel T μ α) (hγ : 0 < γ)
    (hgap : ∀ z ∈ P_E.ker, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖)
    (hsmall : ‖μ - μn‖ + ‖(1 : H →L[𝕜] H) - P_E‖ * ‖T - Tn‖ ≤ γ / 2)
    (hw : Tn w_n = μn • w_n) (hnorm : ‖w_n‖ = 1) :
    ∃ w ∈ iteratedKernel T μ α,
      ‖w - w_n‖ ≤ (2 / γ) * ‖(1 : H →L[𝕜] H) - P_E‖ * ‖P_E‖ * ‖(T - Tn).comp E.subtypeL‖ := by
  refine ⟨P_E w_n, hE ▸ hPrange ▸ ⟨w_n, rfl⟩, ?_⟩; rw [norm_sub_rev]
  have hPwn : ‖P_E w_n‖ ≤ ‖P_E‖ := by simpa [hnorm] using P_E.le_opNorm w_n
  exact ((norm_sub_proj_le_of_eigenvector hP hcomm hPrange hγ hgap hsmall hw).trans
    (mul_le_mul_of_nonneg_left hPwn (by positivity))).trans_eq (by ring)
/-- Self-adjoint `α = 1` unit-norm eigenfunction corollary (`‖w‖ = 1` with constant `4 / γ`). -/
theorem osborn_eigenfunction_bound_of_isSelfAdjoint [CompleteSpace H]
    {T Tn : H →L[𝕜] H} {E : Submodule 𝕜 H} {μ μn : 𝕜} {γ : ℝ} {w_n : H} [FiniteDimensional 𝕜 E]
    (hT : IsSelfAdjoint T) (hE : E = iteratedKernel T μ 1)
    (hγ : 0 < γ) (hgap : ∀ z ∈ Eᗮ, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖)
    (hsmall : ‖μ - μn‖ + ‖T - Tn‖ ≤ γ / 2) (hw : Tn w_n = μn • w_n) (hnorm : ‖w_n‖ = 1) :
    ∃ w ∈ iteratedKernel T μ 1, ‖w‖ = 1 ∧ ‖w - w_n‖ ≤ (4 / γ) * ‖(T - Tn).comp E.subtypeL‖ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have hPw := starProjection_ne_zero_of_isSelfAdjoint_eigenvector hγ hgap hsmall hw
    (fun h => by rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm)
  obtain ⟨hcomm, hP_norm, hQ_norm⟩ := starProjection_commute_and_norms hT hE
  let P : H →L[𝕜] H := E.starProjection
  have hdist : ‖P w_n - w_n‖ ≤ (2 / γ) * ‖(T - Tn).comp E.subtypeL‖ := by
    have h1 := norm_sub_proj_le_of_eigenvector E.isIdempotentElem_starProjection hcomm
      E.range_starProjection hγ (by simpa [E.ker_starProjection] using hgap)
      (by linarith [mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg (T - Tn))]) hw
    have hPwn : ‖P w_n‖ ≤ 1 := by
      simpa [hnorm] using
        (P.le_opNorm w_n).trans (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _))
    rw [norm_sub_rev]
    exact (h1.trans (by gcongr : _ ≤ (2 / γ) * 1 * ‖(T - Tn).comp E.subtypeL‖ * 1)).trans_eq
      (by ring)
  have hPw_pos : 0 < ‖P w_n‖ := norm_pos_iff.mpr hPw; let w : H := ((‖P w_n‖⁻¹ : ℝ) : 𝕜) • P w_n
  have hw_sub : ‖w - P w_n‖ = |1 - ‖P w_n‖| := by
    rw [show w - P w_n = (((‖P w_n‖⁻¹ - 1 : ℝ) : 𝕜)) • P w_n by simp [w, sub_smul],
      norm_smul, RCLike.norm_ofReal, show |‖P w_n‖⁻¹ - 1| * ‖P w_n‖ = |(‖P w_n‖⁻¹ - 1) * ‖P w_n‖| by
        rw [abs_mul, abs_of_pos hPw_pos]]
    congr 1; field_simp [hPw_pos.ne']
  have habs_le : |1 - ‖P w_n‖| ≤ ‖P w_n - w_n‖ := by
    rw [← hnorm, abs_sub_comm]; exact abs_norm_sub_norm_le _ _
  refine ⟨w, (iteratedKernel T μ 1).smul_mem _ (hE ▸ E.starProjection_apply_mem w_n),
    by simp [w, norm_smul, inv_mul_cancel₀ hPw_pos.ne'], ?_⟩
  have htri : ‖w - w_n‖ ≤ ‖w - P w_n‖ + ‖P w_n - w_n‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (w - P w_n) (P w_n - w_n)
  linarith [show (2 / γ) * ‖(T - Tn).comp E.subtypeL‖ + (2 / γ) * ‖(T - Tn).comp E.subtypeL‖ =
    (4 / γ) * ‖(T - Tn).comp E.subtypeL‖ by ring]
end OsbornEigenfunction
section SelfAdjointFiniteRank
/-- Self-adjoint finite-rank perturbed eigenpair existence: near an isolated eigenvalue `μ` of
`T` with spectral gap `γ > 0` on `Eᗮ`, `γ / 2 ≤ |μ|`, and `‖T - Th‖ < γ / 2`, a self-adjoint
finite-rank operator `Th` admits `Module.finrank ℝ E` orthonormal eigenpairs `(μh j, uh j)` with
`|μ - μh j| ≤ ‖T - Th‖` (and exact multiplicity in `(μ - γ / 2, μ + γ / 2)`). -/
theorem exists_orthonormal_eigenpairs_near_of_isSelfAdjoint_finiteRank
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T Th : H →L[ℝ] H} {E : Submodule ℝ H} {μ γ : ℝ}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Th.range]
    (hTh : IsSelfAdjoint Th) (hE : E = iteratedKernel T μ 1) (hγ : 0 < γ)
    (hgap : ∀ z ∈ Eᗮ, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖) (hμ : γ / 2 ≤ |μ|) (hTdiff : ‖T - Th‖ < γ / 2) :
    ∃ (μh : Fin (Module.finrank ℝ E) → ℝ) (uh : Fin (Module.finrank ℝ E) → H),
      Orthonormal ℝ uh ∧ (∀ j, Th (uh j) = μh j • uh j) ∧ (∀ j, |μ - μh j| ≤ ‖T - Th‖) := by
  classical
  let R : Submodule ℝ H := Th.range; have := FiniteDimensional.completeSpace ℝ R
  have hTh_sym := isSelfAdjoint_iff_isSymmetric.mp hTh
  have hThR_sym := hTh_sym.restrict_invariant (fun x (_ : x ∈ R) => ⟨x, rfl⟩)
  let b := hThR_sym.eigenvectorBasis rfl; let ev := hThR_sym.eigenvalues rfl
  have hbeig (i) : Th (b i) = ev i • (b i : H) :=
    congrArg Subtype.val (LinearMap.IsSymmetric.apply_eigenvectorBasis hThR_sym rfl i)
  have hker_orth : ∀ z ∈ Rᗮ, Th z = 0 := fun z hz => (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
    rw [show inner ℝ (Th z) (Th z) = inner ℝ z (Th (Th z)) from hTh_sym z (Th z), real_inner_comm]
    exact hz (Th (Th z)) ⟨Th z, rfl⟩
  have hAuR_val (v : R) : shiftedCLM Th μ (v : H) =
      ((∑ i, ((μ - ev i) * b.repr v i) • b i : R) : H) := by
    rw [show (v : H) = ∑ i, b.repr v i • (b i : H) by
        simpa [Submodule.coe_sum] using congrArg Subtype.val (b.sum_repr v).symm,
      shiftedCLM_apply, Finset.smul_sum, map_sum, ← Finset.sum_sub_distrib, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, hbeig i, smul_smul, smul_smul, ← sub_smul, SetLike.val_smul]; congr 1; ring
  have hAuR_sq (v : R) : ‖shiftedCLM Th μ (v : H)‖ ^ 2 =
      ∑ i, (μ - ev i) ^ 2 * (b.repr v i) ^ 2 := by
    rw [hAuR_val v]; change ‖(∑ i, ((μ - ev i) * b.repr v i) • b i : R)‖ ^ 2 = _
    rw [← b.sum_sq_inner_right]; exact Finset.sum_congr rfl fun i _ => by
      rw [inner_sum]; simp [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_pow]
  have hv_sq (v : R) : ‖(v : H)‖ ^ 2 = ∑ i, (b.repr v i) ^ 2 := by
    change ‖v‖ ^ 2 = _; rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun i _ => by rw [← b.repr_apply_apply]
  let S₀ := Finset.univ.filter fun i => |μ - ev i| ≤ ‖T - Th‖
  let S := Finset.univ.filter fun i => |μ - ev i| < γ / 2
  have horth_sub (A : Finset _) : Orthonormal ℝ (fun i : A => (b i.val : H)) :=
    ⟨fun i => b.orthonormal.1 i.val, fun i j hij => b.orthonormal.2 (fun h => hij (Subtype.ext h))⟩
  have hfin_span (A : Finset (Fin (Module.finrank ℝ R))) :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : A => (b i.val : H))) = A.card := by
    rw [finrank_span_eq_card (horth_sub A).linearIndependent, Fintype.card_coe]
  have hfin_of_orth : ∀ (U V : Submodule ℝ H) [FiniteDimensional ℝ V],
      (∀ v ∈ U, v ∈ Vᗮ → v = 0) → Module.finrank ℝ U ≤ Module.finrank ℝ V := fun U V _ h0 => by
    have := FiniteDimensional.completeSpace ℝ V; exact LinearMap.finrank_le_finrank_of_injective
      (f := (V.orthogonalProjectionOnto.comp U.subtypeL : U →L[ℝ] V).toLinearMap) fun x y hxy =>
      Subtype.ext <| sub_eq_zero.mp <| h0 _ (U.sub_mem x.property y.property) <| by
        rw [← V.ker_orthogonalProjectionOnto, LinearMap.mem_ker]; simpa using sub_eq_zero.mpr hxy
  let W₀ := Submodule.span ℝ (Set.range fun i : S₀ => (b i.val : H))
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range fun i : S₀ => (b i.val : H))
  have hE_le_S₀ : Module.finrank ℝ E ≤ S₀.card := by
    rw [← hfin_span S₀]; refine hfin_of_orth E W₀ fun u huE huW₀ => ?_; by_contra hu0
    let uR : R := R.orthogonalProjectionOnto u; let uK : H := u - (uR : H)
    have huK_orth : uK ∈ Rᗮ := R.sub_starProjection_mem_orthogonal u
    have hcoeff0 : ∀ i ∈ S₀, b.repr uR i = 0 := fun i hi => by
      rw [b.repr_apply_apply]; change inner ℝ (b i : H) (uR : H) = 0
      rw [show (uR : H) = u - uK by simp [uK], inner_sub_right,
        huW₀ (b i : H) (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩), huK_orth (b i : H) (b i).property,
          sub_self]
    have hAu_sq : ‖shiftedCLM Th μ u‖ ^ 2 =
        μ ^ 2 * ‖uK‖ ^ 2 + ∑ i, (μ - ev i) ^ 2 * (b.repr uR i) ^ 2 := by
      have horth_ku : inner ℝ (μ • uK) (shiftedCLM Th μ (uR : H)) = 0 := by
        rw [hAuR_val uR, inner_smul_left, real_inner_comm, huK_orth _ (SetLike.coe_mem _), mul_zero]
      rw [show shiftedCLM Th μ u = μ • uK + shiftedCLM Th μ (uR : H) by
          rw [show u = uK + (uR : H) by simp [uK], map_add,
            show shiftedCLM Th μ uK = μ • uK by simp [hker_orth uK huK_orth]],
        sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth_ku, ← sq, ← sq, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, hAuR_sq uR]
    have hu_sq : ‖u‖ ^ 2 = ‖uK‖ ^ 2 + ∑ i, (b.repr uR i) ^ 2 := by
      rw [show u = uK + (uR : H) by simp [uK], sq, norm_add_sq_eq_norm_sq_add_norm_sq_real
        ((real_inner_comm _ _).trans (huK_orth (uR : H) uR.property)), ← sq, ← sq, hv_sq uR]
    have hterm_le (i) : ‖T - Th‖ ^ 2 * (b.repr uR i) ^ 2 ≤ (μ - ev i) ^ 2 * (b.repr uR i) ^ 2 := by
      by_cases hi : i ∈ S₀; · simp [hcoeff0 i hi]
      have hlt : ‖T - Th‖ < |μ - ev i| := not_le.mp (by simpa [S₀] using hi)
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (μ - ev i), norm_nonneg (T - Th)])
        (sq_nonneg _)
    have hgt : ‖T - Th‖ ^ 2 * ‖u‖ ^ 2 < ‖shiftedCLM Th μ u‖ ^ 2 := by
      rw [hAu_sq, hu_sq, mul_add, Finset.mul_sum]; by_cases huK0 : ‖uK‖ = 0
      · have hex : ∃ j ∈ Finset.univ, 0 < (b.repr uR j) ^ 2 := by
          by_contra hall; push Not at hall; simp [huK0] at hu_sq
          linarith [sq_pos_of_pos (norm_pos_iff.mpr hu0), Finset.sum_nonpos hall]
        obtain ⟨j, -, hj_pos⟩ := hex; have hj_lt : ‖T - Th‖ < |μ - ev j| := not_le.mp <| by
          simpa [S₀] using show j ∉ S₀ from fun hj => by simp [hcoeff0 j hj] at hj_pos
        simp only [huK0, zero_pow two_ne_zero, mul_zero, zero_add]
        exact Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨j, Finset.mem_univ j,
          mul_lt_mul_of_pos_right (by nlinarith [sq_abs (μ - ev j), norm_nonneg (T - Th)]) hj_pos⟩
      · have hμ_gt : ‖T - Th‖ ^ 2 < μ ^ 2 := by nlinarith [sq_abs μ, norm_nonneg (T - Th)]
        linarith [mul_lt_mul_of_pos_right hμ_gt (by positivity : 0 < ‖uK‖ ^ 2),
          Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_le i]
    have hTu : T u = μ • u := (sub_eq_zero.mp (by simpa [hE] using huE)).symm
    have hAu_le : ‖shiftedCLM Th μ u‖ ^ 2 ≤ ‖T - Th‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [show shiftedCLM Th μ u = (T - Th) u by simp [hTu], ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((T - Th).le_opNorm u) 2
    linarith
  have hS_le_E : S.card ≤ Module.finrank ℝ E := by
    rw [← hfin_span S]; refine hfin_of_orth _ E fun w hwW hwE => ?_; by_contra hw0
    let wR : R := ⟨w, Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i.val).property) hwW⟩
    have hcoeff0 : ∀ i, i ∉ S → b.repr wR i = 0 := fun i hi => by
      rw [b.repr_apply_apply]; change inner ℝ (b i : H) w = 0
      refine Submodule.span_induction (fun v hv => ?_) (by simp)
        (fun _ _ _ _ ha hc => by rw [inner_add_right, ha, hc, add_zero])
        (fun _ _ _ ha => by rw [inner_smul_right, ha, mul_zero]) hwW
      rcases hv with ⟨j, rfl⟩; have hne : i ≠ j.val := fun h => hi (h ▸ j.property)
      exact (orthonormal_iff_ite.mp b.orthonormal i j.val).trans (ite_eq_right_iff.mpr
        (absurd · hne))
    have hAw_le : ‖shiftedCLM Th μ w‖ ≤ (γ / 2) * ‖w‖ := by
      refine le_of_sq_le_sq ?_ (by positivity); rw [hAuR_sq wR, mul_pow, hv_sq wR, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_; by_cases hi : i ∈ S
      · have hlt : |μ - ev i| < γ / 2 := (Finset.mem_filter.mp hi).2
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (μ - ev i), abs_nonneg (μ - ev i)])
          (sq_nonneg _)
      · simp [hcoeff0 i hi]
    have htri : ‖shiftedCLM T μ w‖ ≤ ‖shiftedCLM Th μ w‖ + ‖T - Th‖ * ‖w‖ := by
      rw [show shiftedCLM T μ w = shiftedCLM Th μ w - (T - Th) w by simp]
      exact (norm_sub_le _ _).trans (add_le_add_right ((T - Th).le_opNorm w) _)
    nlinarith [hgap w hwE, mul_lt_mul_of_pos_right hTdiff (norm_pos_iff.mpr hw0)]
  have hcard_eq : S₀.card = Module.finrank ℝ E := le_antisymm ((Finset.card_le_card fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_lt hTdiff⟩).trans
      hS_le_E) hE_le_S₀
  let e : Fin (Module.finrank ℝ E) ≃ S₀ := Fintype.equivOfCardEq (by simp [hcard_eq])
  exact ⟨fun j => ev (e j).val, fun j => (b (e j).val : H), (horth_sub S₀).comp e e.injective,
    fun j => hbeig (e j).val, fun j => (Finset.mem_filter.mp (e j).property).2⟩
/-- Combined self-adjoint finite-rank Osborn theorem (`‖T - Th‖ ≤ γ / 4`): produces `finrank ℝ E`
orthonormal eigenpairs of `Th` obeying rough, quadratic Osborn, and eigenfunction error bounds. -/
theorem osborn_selfAdjoint_finiteRank_exists_bounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T Th : H →L[ℝ] H} {E : Submodule ℝ H} {μ γ : ℝ}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Th.range]
    (hT : IsSelfAdjoint T) (hTh : IsSelfAdjoint Th) (hE : E = iteratedKernel T μ 1)
    (hγ : 0 < γ) (hgap : ∀ z ∈ Eᗮ, γ * ‖z‖ ≤ ‖shiftedCLM T μ z‖)
    (hμ : γ / 2 ≤ |μ|) (hTdiff : ‖T - Th‖ ≤ γ / 4) :
    ∃ (μh : Fin (Module.finrank ℝ E) → ℝ) (uh : Fin (Module.finrank ℝ E) → H),
      Orthonormal ℝ uh ∧ (∀ j, Th (uh j) = μh j • uh j) ∧ (∀ j, |μ - μh j| ≤ ‖T - Th‖) ∧
      (∀ j, |μ - μh j| ≤ max 1 (2 / γ) * osbornApproximationError T Th E E) ∧
      (∀ j, ∃ u ∈ iteratedKernel T μ 1, ‖u‖ = 1 ∧
        ‖u - uh j‖ ≤ (4 / γ) * ‖(T - Th).comp E.subtypeL‖) := by
  obtain ⟨μh, uh, horth, heig, hrough⟩ :=
    exists_orthonormal_eigenpairs_near_of_isSelfAdjoint_finiteRank hTh hE hγ hgap hμ (by linarith)
  have hsmall (j) : ‖μ - μh j‖ + ‖T - Th‖ ≤ γ / 2 := by rw [Real.norm_eq_abs]; linarith [hrough j]
  refine ⟨μh, uh, horth, heig, hrough, fun j => by
    simpa [Real.norm_eq_abs] using osborn_eigenvalue_bound_of_isSelfAdjoint hT hE hγ hgap (hsmall j)
      (heig j) (fun h => by have := horth.1 j; rw [h, norm_zero] at this; exact zero_ne_one this),
    fun j => osborn_eigenfunction_bound_of_isSelfAdjoint hT hE hγ hgap (hsmall j) (heig j)
      (horth.1 j)⟩
end SelfAdjointFiniteRank
/-! ### Section 5: Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/
section Witnesses
/-- Diagonal operator `(x₀, x₁) ↦ (a x₀, b x₁)` on `EuclideanSpace ℝ (Fin 2)` (self-adjoint). -/
noncomputable def diagOpFin2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (a • PiLp.proj (p := 2) (fun _ : Fin 2 => ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
    (b • PiLp.proj (p := 2) (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single 1 1)
lemma diagOpFin2_def (a b : ℝ) : diagOpFin2 a b =
    (a • PiLp.proj (p := 2) (fun _ : Fin 2 => ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
      (b • PiLp.proj (p := 2) (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single 1 1) := rfl
@[simp] lemma diagOpFin2_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    diagOpFin2 a b x i = if i = 0 then a * x 0 else b * x 1 := by fin_cases i <;> simp [diagOpFin2]
lemma isSelfAdjoint_diagOpFin2 (a b : ℝ) : IsSelfAdjoint (diagOpFin2 a b) := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro x y; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
lemma isCompactOperator_diagOpFin2 (a b : ℝ) : IsCompactOperator (diagOpFin2 a b) :=
  (isCompactOperator_id (E := EuclideanSpace ℝ (Fin 2))).clm_comp _
lemma hasAscent_diagOpFin2_left {a b : ℝ} : HasAscent (diagOpFin2 a b) a 1 :=
  hasAscent_one_of_isSelfAdjoint (isSelfAdjoint_diagOpFin2 a b) fun hbot => by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ iteratedKernel (diagOpFin2 a b) a 1 :=
      by rw [mem_iteratedKernel_iff, pow_one]; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hmem
/-- Upper-triangular Jordan block `(x₀, x₁) ↦ (μ x₀ + x₁, μ x₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def jordanOpFin2 (μ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  μ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
    (PiLp.proj (p := 2) (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single 0 1)
lemma jordanOpFin2_def (μ : ℝ) : jordanOpFin2 μ =
    μ • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) +
      (PiLp.proj (p := 2) (fun _ : Fin 2 => ℝ) 1).smulRight (EuclideanSpace.single 0 1) := rfl
@[simp] lemma jordanOpFin2_apply (μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    jordanOpFin2 μ x i = if i = 0 then μ * x 0 + x 1 else μ * x 1 := by
  fin_cases i <;> simp [jordanOpFin2, EuclideanSpace.single]
lemma isCompactOperator_jordanOpFin2 (μ : ℝ) : IsCompactOperator (jordanOpFin2 μ) :=
  (isCompactOperator_id (E := EuclideanSpace ℝ (Fin 2))).clm_comp _
lemma shiftedCLM_jordanOpFin2_sq (μ : ℝ) : shiftedCLM (jordanOpFin2 μ) μ ^ 2 = 0 := by
  ext x i; rw [pow_two, mul_apply_eq_comp]; fin_cases i <;> simp
/-- The `2 × 2` Jordan block `jordanOpFin2 μ` has exact Riesz ascent `2` at `μ`. -/
theorem hasAscent_jordanOpFin2 (μ : ℝ) : HasAscent (jordanOpFin2 μ) μ 2 := by
  have hker2 : iteratedKernel (jordanOpFin2 μ) μ 2 = ⊤ := by
    ext x; simp [mem_iteratedKernel_iff, shiftedCLM_jordanOpFin2_sq]
  have hker3 : iteratedKernel (jordanOpFin2 μ) μ 3 = ⊤ :=
    eq_top_iff.mpr (hker2 ▸ iteratedKernel_mono (jordanOpFin2 μ) μ (by omega : 2 ≤ 3))
  refine ⟨by rw [hker2, hker3],
    fun k hk => ?_⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [iteratedKernel_zero, bot_lt_iff_ne_bot]; intro hbot
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ iteratedKernel (jordanOpFin2 μ) μ 1 :=
      by rw [mem_iteratedKernel_iff, pow_one]; ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hmem
  · rw [hker2, lt_top_iff_ne_top]; intro htop
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ iteratedKernel (jordanOpFin2 μ) μ 1 :=
      htop.symm ▸ trivial
    rw [mem_iteratedKernel_iff, pow_one] at hmem
    simpa [EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hmem
lemma not_hasAscent_one_jordanOpFin2 (μ : ℝ) : ¬ HasAscent (jordanOpFin2 μ) μ 1 := fun h => by
  have := (hasAscent_jordanOpFin2 μ).unique h; omega
lemma not_isSelfAdjoint_jordanOpFin2 (μ : ℝ) : ¬ IsSelfAdjoint (jordanOpFin2 μ) := fun h => by
  simpa [PiLp.inner_apply, EuclideanSpace.single] using
    (isSelfAdjoint_iff_isSymmetric.mp h) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
end Witnesses
end ContinuousLinearMap
