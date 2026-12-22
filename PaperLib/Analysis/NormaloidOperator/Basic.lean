module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Tactic.TFAE

/-!
# Normaloid, Completely Normaloid, and Reducing-Subspace Operator Theory

Reducing-subspace calculus, nilpotent/involution/quasinormal/symmetry operator classes,
Fuglede–Putnam unitary rigidity, the normaloid operator hierarchy, spectral- and numerical-radius
characterizations, Istrăţescu's compact and finite-dimensional normality theorems, and 2D
Hilbert-space witnesses on `WithLp 2 (ℂ × ℂ)`.

## Main declarations

- Reducing calculus: `Submodule.IsNontrivial`, `Submodule.IsReducing.pow`,
  `Submodule.IsReducing.map_subtype`, `ContinuousLinearMap.restrict_pow`,
  `ContinuousLinearMap.norm_eq_max_norm_restrict_of_isReducing`,
  `ContinuousLinearMap.isStarNormal_iff_restrict_of_isReducing`,
  `ContinuousLinearMap.IsReducibleOperator`, `ContinuousLinearMap.IsIrreducibleOperator`.
- Operator classes & rigidity: `ContinuousLinearMap.IsNilpotentOfIndex`,
  `ContinuousLinearMap.IsInvolutionOperator`, `ContinuousLinearMap.isInvolutionOperator_tfae`,
  `ContinuousLinearMap.IsQuasinormal`, `ContinuousLinearMap.IsSymmetryOperator`,
  `ContinuousLinearMap.isSymmetryOperator_tfae`, `ContinuousLinearMap.IsScalarOperator`,
  `ContinuousLinearMap.IsScalarMultipleOfUnitary`, `ContinuousLinearMap.mem_unitary_of_norm_le_one`,
  `IsStarNormal.mem_unitary_of_mul_isUnit_eq`, `IsStarNormal.mem_unitary_of_isUnit_mul_eq`.
- Normaloid hierarchy & normality: `ContinuousLinearMap.IsHyponormal`,
  `ContinuousLinearMap.IsParanormal`, `ContinuousLinearMap.IsKParanormal`,
  `ContinuousLinearMap.IsNormaloid`, `ContinuousLinearMap.IsHereditarilyNormaloid`,
  `ContinuousLinearMap.IsCompletelyNormaloid`, `ContinuousLinearMap.isNormaloid_hilbert_tfae`,
  `ContinuousLinearMap.IsCompletelyNormaloid.isStarNormal_of_isCompactOperator`,
  `ContinuousLinearMap.isNormaloid_iff_isStarNormal_of_finrank_le_two`,
  `ContinuousLinearMap.shift2Op`, `ContinuousLinearMap.reflection2Op`.

## References

* Abderrahim Baghdad, Mohamed Chraibi Kaadoud, *An application of normaloid operators*,
  arXiv:1805.09939 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal
open Filter Topology

private lemma norm_add_sq_of_inner_eq_zero {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {x y : E} (h : ⟪x, y⟫_𝕜 = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

private lemma norm_sub_smul_sq_of_inner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {u v : E} {c : 𝕜} (h : ⟪v, u⟫_𝕜 = c * (‖v‖ : 𝕜) ^ 2) :
    ‖u - c • v‖ ^ 2 = ‖u‖ ^ 2 - ‖c‖ ^ 2 * ‖v‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜); push_cast
  rw [← inner_self_eq_norm_sq_to_K, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← inner_conj_symm u v, h]
  simp only [map_mul, map_pow, RCLike.conj_ofReal, ← mul_assoc, RCLike.conj_mul, RCLike.mul_conj]
  ring

/-! ### Section 1: Nontrivial Subspaces and Reducing-Subspace Calculus -/

namespace Submodule

section Nontrivial
variable {R X : Type*} [Semiring R] [AddCommMonoid X] [Module R X]

/-- A submodule is *nontrivial* if it is neither `⊥` nor `⊤`. -/
def IsNontrivial (M : Submodule R X) : Prop := ⊥ ≠ M ∧ M ≠ ⊤

@[simp, grind =]
theorem isNontrivial_iff (M : Submodule R X) : M.IsNontrivial ↔ ⊥ ≠ M ∧ M ≠ ⊤ := Iff.rfl

theorem IsNontrivial.ne_bot {M : Submodule R X} (h : M.IsNontrivial) : M ≠ ⊥ := h.1.symm

theorem IsNontrivial.ne_top {M : Submodule R X} (h : M.IsNontrivial) : M ≠ ⊤ := h.2

theorem not_isNontrivial_bot : ¬ (⊥ : Submodule R X).IsNontrivial := fun h ↦ h.1 rfl

theorem not_isNontrivial_top : ¬ (⊤ : Submodule R X).IsNontrivial := fun h ↦ h.2 rfl
end Nontrivial

section InnerProduct
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

theorem isNontrivial_orthogonal_iff (M : Submodule 𝕜 E) [M.HasOrthogonalProjection] :
    Mᗮ.IsNontrivial ↔ M.IsNontrivial := by
  simp only [isNontrivial_iff, ne_eq, eq_comm (a := (⊥ : Submodule 𝕜 E))]
  rw [orthogonal_eq_bot_iff, orthogonal_eq_top_iff]; exact and_comm

lemma IsReducing.mapsTo {U : Submodule 𝕜 E} {T : E →L[𝕜] E}
    (hU : U.IsReducing (T : Module.End 𝕜 E)) : ∀ x ∈ U, T x ∈ U :=
  fun _ hx ↦ hU.mem_invtSubmodule hx

lemma IsReducing.orthogonal_mapsTo {U : Submodule 𝕜 E} {T : E →L[𝕜] E}
    (hU : U.IsReducing (T : Module.End 𝕜 E)) : ∀ x ∈ Uᗮ, T x ∈ Uᗮ :=
  fun _ hx ↦ hU.orthogonal_mem_invtSubmodule hx

/-- If a subspace `U` reduces a bounded operator `T`, then `U` reduces every power `T ^ n`. -/
theorem IsReducing.pow {U : Submodule 𝕜 E} {T : E →L[𝕜] E}
    (hU : U.IsReducing (T : Module.End 𝕜 E)) :
    ∀ n : ℕ, U.IsReducing ((T ^ n : E →L[𝕜] E) : Module.End 𝕜 E)
  | 0 => (isReducing_iff U _).mpr ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  | n + 1 => (isReducing_iff U _).mpr
      ⟨fun _ hx ↦ by rw [pow_succ']; exact hU.mapsTo _ ((hU.pow n).mapsTo _ hx),
       fun _ hx ↦ by
         rw [pow_succ']; exact hU.orthogonal_mapsTo _ ((hU.pow n).orthogonal_mapsTo _ hx)⟩

/-- Transitivity of reducing subspaces: if `M` reduces `T` and `N ≤ M` reduces `T|_M`, then
`N.map M.subtype` reduces `T`. -/
theorem IsReducing.map_subtype {M : Submodule 𝕜 E} [M.HasOrthogonalProjection]
    {T : E →L[𝕜] E} (hM : M.IsReducing (T : Module.End 𝕜 E)) {N : Submodule 𝕜 M}
    (hN : N.IsReducing ((T.restrict hM.mapsTo : M →L[𝕜] M) : Module.End 𝕜 M)) :
    (N.map M.subtype).IsReducing (T : Module.End 𝕜 E) := by
  refine (isReducing_iff _ _).mpr ⟨by rintro _ ⟨y, hy, rfl⟩; exact ⟨_, hN.mapsTo _ hy, rfl⟩,
    fun x hx ↦ ?_⟩
  rw [mem_comap, mem_orthogonal]; rintro _ ⟨y, hy, rfl⟩
  let p : M := ⟨M.starProjection x, M.starProjection_apply_mem x⟩
  let q : E := x - M.starProjection x
  have hq : q ∈ Mᗮ := M.sub_starProjection_mem_orthogonal x
  have hp : p ∈ Nᗮ := fun u hu ↦ by
    have h1 : ⟪(u : E), x⟫_𝕜 = 0 := hx _ ⟨u, hu, rfl⟩
    rw [Submodule.coe_inner, show (p : E) =
        x - q by simp [p, q], inner_sub_right, h1, hq _ u.property,
      sub_zero]
  change ⟪(y : E), T x⟫_𝕜 = 0
  rw [show x = (p : E) + q by simp [p, q], map_add, inner_add_right,
    show ⟪(y : E), T (p : E)⟫_𝕜 = ⟪y, (T.restrict hM.mapsTo) p⟫_𝕜 from rfl,
    hN.orthogonal_mapsTo _ hp y hy, hM.orthogonal_mapsTo _ hq (y : E) y.property, add_zero]
end InnerProduct
end Submodule

namespace ContinuousLinearMap

section RestrictPow
variable {R X : Type*} [Ring R] [TopologicalSpace X] [AddCommGroup X] [Module R X]

/-- Invariance of a submodule under `T` passes to all powers `T ^ n`. -/
lemma mapsTo_pow_of_mapsTo {T : X →L[R] X} {M : Submodule R X} (hM : ∀ x ∈ M, T x ∈ M) :
    ∀ n : ℕ, ∀ x ∈ M, (T ^ n) x ∈ M
  | 0, _, hx => by simpa using hx
  | n + 1, x, hx => by rw [pow_succ']; exact hM _ (mapsTo_pow_of_mapsTo hM n x hx)

/-- Restricting `T ^ n` to a `T`-invariant submodule equals the `n`-th power of `T.restrict`. -/
theorem restrict_pow {T : X →L[R] X} {M : Submodule R X} (hM : ∀ x ∈ M, T x ∈ M) (n : ℕ) :
    (T ^ n).restrict (mapsTo_pow_of_mapsTo hM n) = (T.restrict hM) ^ n := by
  induction n with | zero => ext x; simp | succ n ih => ext x; simp [pow_succ', ← ih]
end RestrictPow

section ReducingCalculus
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `T` is *reducible* if it admits a closed nontrivial reducing subspace. -/
def IsReducibleOperator (T : H →L[𝕜] H) : Prop :=
  ∃ M : Submodule 𝕜 H, IsClosed (M : Set H) ∧ M.IsNontrivial ∧ M.IsReducing (T : Module.End 𝕜 H)

@[simp, grind =]
theorem isReducibleOperator_iff (T : H →L[𝕜] H) :
    T.IsReducibleOperator ↔ ∃ M : Submodule 𝕜 H,
      IsClosed (M : Set H) ∧ M.IsNontrivial ∧ M.IsReducing (T : Module.End 𝕜 H) := Iff.rfl

/-- `T` is *irreducible* if it is not reducible. -/
def IsIrreducibleOperator (T : H →L[𝕜] H) : Prop := ¬ T.IsReducibleOperator

@[simp, grind =]
theorem isIrreducibleOperator_iff (T : H →L[𝕜] H) :
    T.IsIrreducibleOperator ↔ ¬ T.IsReducibleOperator := Iff.rfl

private lemma norm_restrict_le {𝕜' E : Type*} [NontriviallyNormedField 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜' E] {T : E →L[𝕜'] E} {M : Submodule 𝕜' E}
    (hM : ∀ x ∈ M, T x ∈ M) : ‖T.restrict hM‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg T) fun x ↦ T.le_opNorm (x : E)

/-- For a reducing subspace `M` with orthogonal projection, `‖T‖ = max ‖T|_M‖ ‖T|_{Mᗮ}‖`. -/
theorem norm_eq_max_norm_restrict_of_isReducing {T : H →L[𝕜] H} {M : Submodule 𝕜 H}
    [M.HasOrthogonalProjection] (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    ‖T‖ = max ‖T.restrict hM.mapsTo‖ ‖T.restrict hM.orthogonal_mapsTo‖ := by
  refine le_antisymm ?_ (max_le (norm_restrict_le _) (norm_restrict_le _))
  set C := max ‖T.restrict hM.mapsTo‖ ‖T.restrict hM.orthogonal_mapsTo‖
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (le_max_left _ _)
  refine opNorm_le_bound _ hC fun x ↦ ?_
  let x₁ : M := ⟨M.starProjection x, M.starProjection_apply_mem x⟩
  let x₂ : Mᗮ := ⟨x - M.starProjection x, M.sub_starProjection_mem_orthogonal x⟩
  have hx : x = (x₁ : H) + (x₂ : H) := by simp [x₁, x₂]
  have hnx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [hx, norm_add_sq_of_inner_eq_zero (x₂.property _ x₁.property)]; rfl
  have hnTx : ‖T x‖ ^ 2 =
      ‖(T.restrict hM.mapsTo) x₁‖ ^ 2 + ‖(T.restrict hM.orthogonal_mapsTo) x₂‖ ^ 2 := by
    rw [hx, map_add,
      norm_add_sq_of_inner_eq_zero ((hM.orthogonal_mapsTo _ x₂.property) _
          (hM.mapsTo _ x₁.property))]; rfl
  have hb1 : ‖(T.restrict hM.mapsTo) x₁‖ ≤ C * ‖x₁‖ := ((T.restrict hM.mapsTo).le_opNorm x₁).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x₁))
  have hb2 : ‖(T.restrict hM.orthogonal_mapsTo) x₂‖ ≤ C * ‖x₂‖ :=
    ((T.restrict hM.orthogonal_mapsTo).le_opNorm x₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x₂))
  have hCsq : (C * ‖x‖) ^ 2 = (C * ‖x₁‖) ^ 2 + (C * ‖x₂‖) ^ 2 := by
    rw [mul_pow, hnx, mul_add, mul_pow, mul_pow]
  nlinarith [norm_nonneg (T x), mul_nonneg hC (norm_nonneg x),
    norm_nonneg ((T.restrict hM.mapsTo) x₁), norm_nonneg ((T.restrict hM.orthogonal_mapsTo) x₂),
    mul_nonneg hC (norm_nonneg x₁), mul_nonneg hC (norm_nonneg x₂)]

/-- `T` is normal iff its restrictions to a complete reducing subspace `M` and `Mᗮ` are normal. -/
theorem isStarNormal_iff_restrict_of_isReducing [CompleteSpace H] {T : H →L[𝕜] H}
    {M : Submodule 𝕜 H} [CompleteSpace M] (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    IsStarNormal T ↔
      IsStarNormal (T.restrict hM.mapsTo) ∧ IsStarNormal (T.restrict hM.orthogonal_mapsTo) := by
  have hM' : ∀ x ∈ M, T.adjoint x ∈ M :=
    fun _ hx ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hM).2 hx
  have hMo' : ∀ x ∈ Mᗮ, T.adjoint x ∈ Mᗮ := fun _ hx ↦
    (isReducing_iff_mem_invtSubmodule_adjoint.mp
      ((Submodule.isReducing_orthogonal_iff M _).mpr hM)).2 hx
  refine ⟨fun hT ↦ ⟨hT.restrict hM.mapsTo hM', hT.restrict hM.orthogonal_mapsTo hMo'⟩,
    fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [isStarNormal_iff_norm_eq_adjoint] at h1 h2 ⊢
  rw [adjoint_restrict hM.mapsTo hM'] at h1; rw [adjoint_restrict hM.orthogonal_mapsTo hMo'] at h2
  intro x
  let x₁ : M := ⟨M.starProjection x, M.starProjection_apply_mem x⟩
  let x₂ : Mᗮ := ⟨x - M.starProjection x, M.sub_starProjection_mem_orthogonal x⟩
  have e1 : ‖T (x₁ : H)‖ = ‖T.adjoint (x₁ : H)‖ := h1 x₁
  have e2 : ‖T (x₂ : H)‖ = ‖T.adjoint (x₂ : H)‖ := h2 x₂
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show x = (x₁ : H) + (x₂ : H) by simp [x₁, x₂], map_add, map_add,
    norm_add_sq_of_inner_eq_zero ((hM.orthogonal_mapsTo _ x₂.property) _ (hM.mapsTo _ x₁.property)),
    norm_add_sq_of_inner_eq_zero ((hMo' _ x₂.property) _ (hM' _ x₁.property)), e1, e2]
end ReducingCalculus

/-! ### Section 2: Nilpotent Operators, Involutions, Quasinormal, Symmetries, and Rigidity -/

section AlgebraicClasses
variable {R X : Type*} [Ring R] [TopologicalSpace X] [AddCommGroup X] [Module R X]

/-- `T` is *nilpotent of index `j`* if `1 < j`, `T ^ j = 0`, and `T ^ i ≠ 0` for `1 ≤ i < j`. -/
def IsNilpotentOfIndex (T : X →L[R] X) (j : ℕ) : Prop :=
  1 < j ∧ T ^ j = 0 ∧ ∀ i, 1 ≤ i → i < j → T ^ i ≠ 0

@[simp, grind =]
theorem isNilpotentOfIndex_iff (T : X →L[R] X) (j : ℕ) :
    T.IsNilpotentOfIndex j ↔ 1 < j ∧ T ^ j = 0 ∧ ∀ i, 1 ≤ i → i < j → T ^ i ≠ 0 := Iff.rfl

theorem IsNilpotentOfIndex.ne_zero {T : X →L[R] X} {j : ℕ}
    (h : T.IsNilpotentOfIndex j) : T ≠ 0 := by simpa using h.2.2 1 le_rfl h.1

/-- `T` is *nilpotent of index `2`*, i.e., `T ≠ 0` and `T ^ 2 = 0`. -/
def IsNilpotentOfIndexTwo (T : X →L[R] X) : Prop := T.IsNilpotentOfIndex 2

theorem isNilpotentOfIndexTwo_def (T : X →L[R] X) :
    T.IsNilpotentOfIndexTwo ↔ T.IsNilpotentOfIndex 2 := Iff.rfl

@[simp, grind =]
theorem isNilpotentOfIndexTwo_iff_ne_zero_and_sq_eq_zero (T : X →L[R] X) :
    T.IsNilpotentOfIndexTwo ↔ T ≠ 0 ∧ T ^ 2 = 0 :=
  ⟨fun h ↦ ⟨h.ne_zero, h.2.1⟩,
    fun ⟨hne, hsq⟩ ↦ ⟨by omega, hsq, fun i hi1 hi2 ↦ by simpa [show i = 1 by omega] using hne⟩⟩

/-- `T` is an *involution* if `T ^ 2 = 1`. -/
def IsInvolutionOperator (T : X →L[R] X) : Prop := T ^ 2 = 1

@[simp, grind =]
theorem isInvolutionOperator_iff (T : X →L[R] X) : T.IsInvolutionOperator ↔ T ^ 2 = 1 := Iff.rfl

/-- Four equivalent characterizations of an involution operator. -/
theorem isInvolutionOperator_tfae (T : X →L[R] X) :
    [T.IsInvolutionOperator, T ^ 2 = 1, T * T = 1,
     ∃ u : (X →L[R] X)ˣ, (u : X →L[R] X) = T ∧ ((u⁻¹ : (X →L[R] X)ˣ) : X →L[R] X) = T].TFAE := by
  tfae_have 1 ↔ 2 := Iff.rfl
  tfae_have 2 ↔ 3 := by rw [sq]
  tfae_have 3 → 4 := fun h ↦ ⟨⟨T, T, h, h⟩, rfl, rfl⟩
  tfae_have 4 → 3 := fun ⟨u, hu, huinv⟩ ↦
    calc T * T = (u : X →L[R] X) * ((u⁻¹ : (X →L[R] X)ˣ) : X →L[R] X) := by rw [hu, huinv]
      _ = 1 := u.mul_inv
  tfae_finish

theorem IsInvolutionOperator.isUnit {T : X →L[R] X} (h : T.IsInvolutionOperator) : IsUnit T := by
  obtain ⟨u, hu, -⟩ := ((isInvolutionOperator_tfae T).out 1 4).mp h; exact ⟨u, hu⟩
end AlgebraicClasses

section ScalarClass
variable {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [ContinuousConstSMul 𝕜 X]

/-- `T` is a *scalar operator* if `T = c • 1` for some scalar `c : 𝕜`. -/
def IsScalarOperator (T : X →L[𝕜] X) : Prop := ∃ c : 𝕜, T = c • (1 : X →L[𝕜] X)

@[simp, grind =]
theorem isScalarOperator_iff (T : X →L[𝕜] X) :
    T.IsScalarOperator ↔ ∃ c : 𝕜, T = c • (1 : X →L[𝕜] X) := Iff.rfl
end ScalarClass

section NilpotentSpectralRadius
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Every nilpotent operator of index `j` on a complex normed space has spectral radius `0`. -/
theorem spectralRadius_eq_zero_of_isNilpotentOfIndex {T : X →L[ℂ] X} {j : ℕ}
    (h : T.IsNilpotentOfIndex j) : spectralRadius ℂ T = 0 := by
  have hle : (spectralRadius ℂ T) ^ j ≤ spectralRadius ℂ (T ^ j) :=
    spectralRadius_pow_le T j (by have := h.1; omega)
  rw [h.2.1, spectralRadius_zero, nonpos_iff_eq_zero] at hle
  exact eq_zero_of_pow_eq_zero hle
end NilpotentSpectralRadius

section HilbertClasses
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- `T` is *quasinormal* if `T` commutes with `T.adjoint * T`. -/
def IsQuasinormal (T : H →L[𝕜] H) : Prop := Commute T (T.adjoint * T)

@[simp, grind =]
theorem isQuasinormal_iff (T : H →L[𝕜] H) : T.IsQuasinormal ↔ Commute T (T.adjoint * T) := Iff.rfl

theorem isQuasinormal_iff_sub_mul_eq_zero (T : H →L[𝕜] H) :
    T.IsQuasinormal ↔ (T * T.adjoint - T.adjoint * T) * T = 0 := by
  rw [isQuasinormal_iff, Commute, SemiconjBy, sub_mul, sub_eq_zero, mul_assoc, mul_assoc]

/-- Every normal operator is quasinormal. -/
theorem _root_.IsStarNormal.isQuasinormal {T : H →L[𝕜] H} (hT : IsStarNormal T) :
    T.IsQuasinormal := by
  rw [isQuasinormal_iff_sub_mul_eq_zero,
    show T * T.adjoint = T.adjoint * T by simpa [star_eq_adjoint] using hT.star_comm_self.symm.eq,
    sub_self, zero_mul]

/-- Every invertible quasinormal operator is normal. -/
theorem IsQuasinormal.isStarNormal_of_isUnit {T : H →L[𝕜] H} (hT : T.IsQuasinormal)
    (hu : IsUnit T) : IsStarNormal T := by
  obtain ⟨u, rfl⟩ := hu
  have h1 := congrArg (fun f : H →L[𝕜] H ↦ f * ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H))
    ((isQuasinormal_iff_sub_mul_eq_zero (u : H →L[𝕜] H)).mp hT)
  simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at h1
  exact ⟨by simpa [Commute, SemiconjBy, star_eq_adjoint] using (sub_eq_zero.mp h1).symm⟩

/-- `T` is a *symmetry operator* if it is both self-adjoint and unitary. -/
def IsSymmetryOperator (T : H →L[𝕜] H) : Prop := IsSelfAdjoint T ∧ T ∈ unitary (H →L[𝕜] H)

@[simp, grind =]
theorem isSymmetryOperator_iff (T : H →L[𝕜] H) :
    T.IsSymmetryOperator ↔ IsSelfAdjoint T ∧ T ∈ unitary (H →L[𝕜] H) := Iff.rfl

private lemma isSelfAdjoint_of_isStarNormal_of_sq_eq {P : H →L[𝕜] H} (hN : IsStarNormal P)
    (hP : P * P = P) : IsSelfAdjoint P := by
  have hcomm : star P * P = P * star P := hN.star_comm_self.eq
  have hPs : star P * star P = star P := by rw [← star_mul, hP]
  have h1 : star P * (star P * P) = star P * P := by rw [← mul_assoc, hPs]
  have h2 : star P * P * P = star P * P := by rw [mul_assoc, hP]
  have h3 : star P * P * (star P * P) = star P * P := by
    rw [← mul_assoc, show star P * P * star P = star P * P by rw [hcomm, mul_assoc, hPs, ← hcomm],
      h2]
  set D := P - star P * P
  have hDsq : star D * D = 0 := by
    rw [show star D = star P - star P * P by simp [D, star_mul]]
    calc (star P - star P * P) * (P - star P * P)
        = star P * P - star P * (star P * P) -
            (star P * P * P - star P * P * (star P * P)) := by noncomm_ring
      _ = 0 := by rw [h1, h2, h3]; abel
  have hPeq : P = star P * P := sub_eq_zero.mp <| by
    ext x; refine inner_self_eq_zero (𝕜 := 𝕜).mp ?_
    rw [← adjoint_inner_right, ← star_eq_adjoint]
    change ⟪x, (star D * D) x⟫_𝕜 = 0; rw [hDsq, zero_apply, inner_zero_right]
  change star P = P
  calc star P = star (star P * P) := by nth_rw 1 [hPeq]
    _ = P := by rw [star_mul, star_star, ← hPeq]

/-- Five equivalent characterizations of a symmetry operator on a Hilbert space. -/
theorem isSymmetryOperator_tfae (T : H →L[𝕜] H) :
    [T.IsSymmetryOperator, T ∈ unitary (H →L[𝕜] H) ∧ T.IsInvolutionOperator,
     IsSelfAdjoint T ∧ T.IsInvolutionOperator, IsStarNormal T ∧ T.IsInvolutionOperator,
     T.IsQuasinormal ∧ T.IsInvolutionOperator].TFAE := by
  tfae_have 1 → 2 := fun ⟨hsa, hu⟩ ↦
    ⟨hu, by rw [isInvolutionOperator_iff, sq]; simpa [hsa.star_eq] using (Unitary.mem_iff.mp hu).1⟩
  tfae_have 2 → 3 := fun ⟨hu, hinv⟩ ↦ ⟨by
    change star T = T
    calc star T = star T * (T * T) := by rw [show T * T = 1 by simpa [sq] using hinv, mul_one]
      _ = T := by rw [← mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul], hinv⟩
  tfae_have 3 → 4 := fun ⟨hsa, hinv⟩ ↦ ⟨hsa.isStarNormal, hinv⟩
  tfae_have 4 → 5 := fun ⟨hN, hinv⟩ ↦ ⟨hN.isQuasinormal, hinv⟩
  tfae_have 5 → 4 := fun ⟨hQ, hinv⟩ ↦ ⟨hQ.isStarNormal_of_isUnit hinv.isUnit, hinv⟩
  tfae_have 4 → 3 := fun ⟨hN, hinv⟩ ↦ by
    refine ⟨?_, hinv⟩
    set P : H →L[𝕜] H := ((2 : 𝕜)⁻¹) • (1 + T)
    have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
    have hPnorm : IsStarNormal P := ⟨by
      rw [show star P = star ((2 : 𝕜)⁻¹) • (1 + star T) by simp [P, star_smul]]
      exact Commute.smul_left (Commute.smul_right
        ((Commute.one_left _).add_left ((Commute.one_right _).add_right hN.star_comm_self)) _) _⟩
    have hPidem : P * P = P := by
      have hadd : (1 + T) * (1 + T) = (2 : 𝕜) • (1 + T) := by
        rw [← Nat.cast_two, Nat.cast_smul_eq_nsmul, two_nsmul]
        simp only [add_mul, mul_add, one_mul, mul_one, show T * T = 1 by simpa [sq] using hinv]
        abel
      calc P * P = ((2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹) • ((1 + T) * (1 + T)) := by
            simp only [P, smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = P := by rw [hadd, smul_smul, inv_mul_cancel_right₀ htwo]
    have hPsa := isSelfAdjoint_of_isStarNormal_of_sq_eq hPnorm hPidem
    rw [show T = (2 : 𝕜) • P - 1 by
      simp only [P, smul_smul, mul_inv_cancel₀ htwo, one_smul, add_sub_cancel_left]]
    change star ((2 : 𝕜) • P - 1) = (2 : 𝕜) • P - 1; simp [star_smul, hPsa.star_eq]
  tfae_have 3 → 1 := fun ⟨hsa, hinv⟩ ↦ ⟨hsa, Unitary.mem_iff.mpr
    ⟨by simpa [hsa.star_eq, sq] using hinv, by simpa [hsa.star_eq, sq] using hinv⟩⟩
  tfae_finish

/-- `T` is a *scalar multiple of a unitary operator* if `T = c • U` with `U` unitary. -/
def IsScalarMultipleOfUnitary (T : H →L[𝕜] H) : Prop :=
  ∃ (c : 𝕜) (U : unitary (H →L[𝕜] H)), T = c • (U : H →L[𝕜] H)

@[simp, grind =]
theorem isScalarMultipleOfUnitary_iff (T : H →L[𝕜] H) :
    T.IsScalarMultipleOfUnitary ↔ ∃ (c : 𝕜) (U : unitary (H →L[𝕜] H)), T = c • (U : H →L[𝕜] H) :=
  Iff.rfl

theorem IsScalarOperator.isScalarMultipleOfUnitary {T : H →L[𝕜] H} (h : T.IsScalarOperator) :
    T.IsScalarMultipleOfUnitary := let ⟨c, hc⟩ := h; ⟨c, 1, hc⟩

theorem IsScalarMultipleOfUnitary.isStarNormal {T : H →L[𝕜] H} (h : T.IsScalarMultipleOfUnitary) :
    IsStarNormal T := by
  obtain ⟨c, U, rfl⟩ := h
  exact ⟨by rw [Commute, SemiconjBy, star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, (Unitary.mem_iff.mp U.property).1,
        (Unitary.mem_iff.mp U.property).2, smul_smul, smul_smul,
    mul_comm]⟩

/-- Any invertible bi-contraction (`S * B = 1`, `B * S = 1`, `‖S‖ ≤ 1`, `‖B‖ ≤ 1`) is unitary. -/
theorem mem_unitary_of_norm_le_one {S B : H →L[𝕜] H} (hSB : S * B = 1) (hBS : B * S = 1)
    (hS : ‖S‖ ≤ 1) (hB : ‖B‖ ≤ 1) : S ∈ unitary (H →L[𝕜] H) := by
  let f : H →ₗᵢ[𝕜] H := ⟨S.toLinearMap, fun x ↦ le_antisymm
    ((S.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hS (norm_nonneg x)))
    (calc ‖x‖ = ‖B (S x)‖ := by simpa using congrArg (fun g : H →L[𝕜] H ↦ ‖g x‖) hBS.symm
      _ ≤ ‖B‖ * ‖S x‖ := B.le_opNorm (S x)
      _ ≤ ‖S x‖ := by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg (S x)))⟩
  refine IsUnit.mem_unitary_of_star_mul_self ⟨⟨S, B, hSB, hBS⟩, rfl⟩ ?_
  rw [star_eq_adjoint]; ext x; refine ext_inner_right 𝕜 fun y ↦ ?_
  change ⟪S.adjoint (S x), y⟫_𝕜 = ⟪x, y⟫_𝕜; rw [adjoint_inner_left]; exact f.inner_map_map x y
end HilbertClasses

end ContinuousLinearMap

namespace IsStarNormal

section FugledeUnitaryRigidity
variable {A : Type*} [CStarAlgebra A]

/-- **Fuglede–Putnam unitary rigidity (left)**: normal `N`, unitary `U`, unit `X`, `X * N = U * X`
implies `N ∈ unitary A`. -/
theorem mem_unitary_of_isUnit_mul_eq {N U X : A} (hN : IsStarNormal N) (hU : U ∈ unitary A)
    (hX : IsUnit X) (h : X * N = U * X) : N ∈ unitary A := by
  have hUnorm : IsStarNormal U :=
    ⟨by rw [Commute, SemiconjBy, (Unitary.mem_iff.mp hU).1, (Unitary.mem_iff.mp hU).2]⟩
  have hstar : X * star N = star U * X := (SemiconjBy.star_right hN hUnorm h).eq
  have h1 : star N * N = 1 := hX.mul_left_cancel <| calc
    X * (star N * N) = (X * star N) * N := (mul_assoc _ _ _).symm
    _ = (star U * U) * X := by rw [hstar, mul_assoc, h, mul_assoc]
    _ = X * 1 := by rw [(Unitary.mem_iff.mp hU).1, one_mul, mul_one]
  exact Unitary.mem_iff.mpr ⟨h1, by rw [← hN.star_comm_self.eq, h1]⟩

/-- **Fuglede–Putnam unitary rigidity (right)**: normal `N`, unitary `U`, unit `X`, `N * X = X * U`
implies `N ∈ unitary A`. -/
theorem mem_unitary_of_mul_isUnit_eq {N U X : A} (hN : IsStarNormal N) (hU : U ∈ unitary A)
    (hX : IsUnit X) (h : N * X = X * U) : N ∈ unitary A := by
  obtain ⟨u, rfl⟩ := hX
  exact hN.mem_unitary_of_isUnit_mul_eq hU u⁻¹.isUnit <| calc
    (u⁻¹ : Aˣ) * N = (u⁻¹ : Aˣ) * (N * (u : A)) * (u⁻¹ : Aˣ) := by simp [mul_assoc]
    _ = U * (u⁻¹ : Aˣ) := by rw [h]; simp [← mul_assoc]
end FugledeUnitaryRigidity

end IsStarNormal

/-! ### Section 3: The Normaloid Operator Hierarchy and Characterizations -/

namespace ContinuousLinearMap

section HierarchyDefs
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `T` is *paranormal* if `‖T x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖` for every `x`. -/
def IsParanormal (T : X →L[𝕜] X) : Prop := ∀ x : X, ‖T x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖

@[simp, grind =]
theorem isParanormal_iff (T : X →L[𝕜] X) :
    T.IsParanormal ↔ ∀ x : X, ‖T x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖ := Iff.rfl

/-- The inverse of an invertible paranormal operator is paranormal. -/
theorem IsParanormal.inv_units {u : (X →L[𝕜] X)ˣ} (h : (u : X →L[𝕜] X).IsParanormal) :
    ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X).IsParanormal := fun x ↦ by
  set v : X →L[𝕜] X := ((u⁻¹ : (X →L[𝕜] X)ˣ) : X →L[𝕜] X)
  have h1 : (u : X →L[𝕜] X) ((v ^ 2) x) = v x := by
    change ((u : X →L[𝕜] X) * (v * v)) x = v x; rw [← mul_assoc, u.mul_inv, one_mul]
  have h2 : ((u : X →L[𝕜] X) ^ 2) ((v ^ 2) x) = x := by
    change (((u : X →L[𝕜] X) * (u : X →L[𝕜] X)) * (v * v)) x = x
    rw [mul_assoc, ← mul_assoc (u : X →L[𝕜] X) v v, u.mul_inv, one_mul, u.mul_inv]; rfl
  have hx := h ((v ^ 2) x); rwa [h1, h2, mul_comm] at hx

/-- `T` is *`k`-paranormal* if `1 ≤ k` and `‖T x‖ ^ (k + 1) ≤ ‖(T ^ (k + 1)) x‖ * ‖x‖ ^ k`. -/
def IsKParanormal (T : X →L[𝕜] X) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ x : X, ‖T x‖ ^ (k + 1) ≤ ‖(T ^ (k + 1)) x‖ * ‖x‖ ^ k

@[simp, grind =]
theorem isKParanormal_iff (T : X →L[𝕜] X) (k : ℕ) :
    T.IsKParanormal k ↔ 1 ≤ k ∧ ∀ x : X, ‖T x‖ ^ (k + 1) ≤ ‖(T ^ (k + 1)) x‖ * ‖x‖ ^ k := Iff.rfl

theorem isKParanormal_one_iff (T : X →L[𝕜] X) : T.IsKParanormal 1 ↔ T.IsParanormal := by
  simp [isKParanormal_iff, isParanormal_iff]

/-- `T` is *normaloid* if `‖T ^ k‖ = ‖T‖ ^ k` for every integer `k ≥ 1`. -/
def IsNormaloid (T : X →L[𝕜] X) : Prop := ∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ = ‖T‖ ^ k

@[simp, grind =]
theorem isNormaloid_iff (T : X →L[𝕜] X) :
    T.IsNormaloid ↔ ∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ = ‖T‖ ^ k := Iff.rfl

/-- `T` is *hereditarily normaloid* if every closed invariant restriction is normaloid. -/
def IsHereditarilyNormaloid (T : X →L[𝕜] X) : Prop :=
  ∀ (M : Submodule 𝕜 X), IsClosed (M : Set X) → ∀ (hM : ∀ x ∈ M, T x ∈ M),
    (T.restrict hM).IsNormaloid

@[simp, grind =]
theorem isHereditarilyNormaloid_iff (T : X →L[𝕜] X) :
    T.IsHereditarilyNormaloid ↔ ∀ (M : Submodule 𝕜 X), IsClosed (M : Set X) →
      ∀ (hM : ∀ x ∈ M, T x ∈ M), (T.restrict hM).IsNormaloid := Iff.rfl

/-- Every paranormal operator is `k`-paranormal for every `k ≥ 1`. -/
theorem IsParanormal.isKParanormal {T : X →L[𝕜] X} (hT : T.IsParanormal) {k : ℕ} (hk : 1 ≤ k) :
    T.IsKParanormal k := by
  refine ⟨hk, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simpa using hT
  | succ m ih =>
    intro x; by_cases hTx : ‖T x‖ = 0
    · rw [hTx, zero_pow (by omega)]; positivity
    · have h1 : ‖T x‖ ^ (2 * (m + 2)) ≤ ‖(T ^ 2) x‖ ^ (m + 2) * ‖x‖ ^ (m + 2) := by
        rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (sq_nonneg _) (hT x) _
      have h2 : ‖(T ^ 2) x‖ ^ (m + 2) ≤ ‖(T ^ (m + 3)) x‖ * ‖T x‖ ^ (m + 1) := by
        simpa only [show T (T x) = (T ^ 2) x by rw [sq]; rfl,
          show (T ^ (m + 2)) (T x) = (T ^ (m + 3)) x by rw [pow_succ]; rfl] using ih (T x)
      refine le_of_mul_le_mul_right (a := ‖T x‖ ^ (m + 1)) ?_
        (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTx)) _)
      calc ‖T x‖ ^ (m + 3) * ‖T x‖ ^ (m + 1) = ‖T x‖ ^ (2 * (m + 2)) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ (‖(T ^ (m + 3)) x‖ * ‖T x‖ ^ (m + 1)) * ‖x‖ ^ (m + 2) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg x) _))
        _ = (‖(T ^ (m + 3)) x‖ * ‖x‖ ^ (m + 2)) * ‖T x‖ ^ (m + 1) := by ring

/-- Every `k`-paranormal operator is normaloid. -/
theorem IsKParanormal.isNormaloid {T : X →L[𝕜] X} {k : ℕ} (hT : T.IsKParanormal k) :
    T.IsNormaloid := by
  obtain ⟨hk, hineq⟩ := hT
  intro n hn; refine le_antisymm (norm_pow_le' T (by omega)) ?_
  by_cases hnorm : ‖T‖ = 0
  · rw [hnorm, zero_pow (by omega)]; exact norm_nonneg _
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hnorm)
    have hex : ∀ m : ℕ, ∃ x : X, 0 < ‖x‖ ∧ max 0 (‖T‖ - 1 / ((m : ℝ) + 1)) < ‖T x‖ / ‖x‖ := by
      intro m; by_contra hnot; push Not at hnot
      have hle : ‖T‖ ≤ max 0 (‖T‖ - 1 / ((m : ℝ) + 1)) :=
        opNorm_le_bound T (le_max_left _ _) fun x ↦ by
          by_cases hx : ‖x‖ = 0
          · simp [hx, le_antisymm (by simpa [hx] using T.le_opNorm x) (norm_nonneg _)]
          · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))).mp
              (hnot x (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)))
      exact not_lt_of_ge hle (max_lt hpos (sub_lt_self ‖T‖ (by positivity)))
    choose x hxpos hxlb using hex
    let r : ℕ → ℕ → ℝ := fun j m ↦ ‖(T ^ j) (x m)‖ / ‖x m‖
    have hr_le : ∀ j m, r j m ≤ ‖T ^ j‖ := fun j m ↦
      (div_le_iff₀ (hxpos m)).mpr ((T ^ j).le_opNorm (x m))
    have hr_le_pow : ∀ j m, 1 ≤ j → r j m ≤ ‖T‖ ^ j := fun j m hj ↦
      (hr_le j m).trans (norm_pow_le' T (by omega))
    have hstep : ∀ a m, r (a + 1) m ^ (k + 1) ≤ r (a + k + 1) m * r a m ^ k := fun a m ↦ by
      have hxm := hineq ((T ^ a) (x m))
      rw [show T ((T ^ a) (x m)) = (T ^ (a + 1)) (x m) by rw [pow_succ']; rfl,
        show (T ^ (k + 1)) ((T ^ a) (x m)) = (T ^ (a + k + 1)) (x m) by
          change (T ^ (k + 1) * T ^ a) (x m) = _
          rw [← pow_add, show k + 1 + a = a + k + 1 by omega]] at hxm
      calc r (a + 1) m ^ (k + 1) = ‖(T ^ (a + 1)) (x m)‖ ^ (k + 1) / ‖x m‖ ^ (k + 1) := by
            simp [r, div_pow]
        _ ≤ ‖(T ^ (a + k + 1)) (x m)‖ * ‖(T ^ a) (x m)‖ ^ k / ‖x m‖ ^ (k + 1) :=
            div_le_div_of_nonneg_right hxm (pow_nonneg (hxpos m).le (k + 1))
        _ = r (a + k + 1) m * r a m ^ k := by rw [pow_succ' ‖x m‖ k, div_pow, div_mul_div_comm]
    have hr1 : Tendsto (r 1) atTop (nhds ‖T‖) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun m : ℕ ↦ max 0 (‖T‖ - 1 / ((m : ℝ) + 1))) (h := fun _ ↦ ‖T‖)
        (by
          simpa only [max_eq_right hpos.le, sub_zero] using (tendsto_const_nhds (x := (0 : ℝ))).max
            ((tendsto_const_nhds (x := ‖T‖)).sub tendsto_one_div_add_atTop_nhds_zero_nat))
        tendsto_const_nhds (fun m ↦ (hxlb m).le) (fun m ↦ by simpa [r] using hr_le_pow 1 m le_rfl)
    have hmain : ∀ j : ℕ, 1 ≤ j → Tendsto (r j) atTop (nhds (‖T‖ ^ j)) := by
      intro j; induction j using Nat.strongRecOn with | ind j ih =>
        intro hj; by_cases hjk : j ≤ k + 1
        · refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (g := fun m ↦ r 1 m ^ (k + 1) / ‖T‖ ^ (k + 1 - j)) (h := fun _ ↦ ‖T‖ ^ j)
            (by
              have hlim := (hr1.pow (k + 1)).div_const (‖T‖ ^ (k + 1 - j))
              rwa [show ‖T‖ ^ (k + 1) / ‖T‖ ^ (k + 1 - j) = ‖T‖ ^ j by
                rw [div_eq_iff (pow_ne_zero _ hnorm), ← pow_add, Nat.add_sub_of_le hjk]] at hlim)
            tendsto_const_nhds ?_ (fun m ↦ hr_le_pow j m hj)
          intro m; rw [div_le_iff₀ (pow_pos hpos _)]
          refine (show r 1 m ^ (k + 1) ≤ r (k + 1) m by
            simpa [r, div_self (hxpos m).ne'] using hstep 0 m).trans ?_
          by_cases hkj : k + 1 - j = 0
          · simp [show j = k + 1 by omega]
          · have hnle : ‖(T ^ (k + 1)) (x m)‖ ≤ ‖T‖ ^ (k + 1 - j) * ‖(T ^ j) (x m)‖ := by
              rw [show (T ^ (k + 1)) (x m) = (T ^ (k + 1 - j)) ((T ^ j) (x m)) by
                change _ = (T ^ (k + 1 - j) * T ^ j) (x m); rw [← pow_add, Nat.sub_add_cancel hjk]]
              exact ((T ^ (k + 1 - j)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (norm_pow_le' T (by omega)) (norm_nonneg _))
            calc r (k + 1) m ≤ (‖T‖ ^ (k + 1 - j) * ‖(T ^ j) (x m)‖) / ‖x m‖ :=
                  div_le_div_of_nonneg_right hnle (hxpos m).le
              _ = r j m * ‖T‖ ^ (k + 1 - j) := by simp [r, mul_div_assoc, mul_comm]
        · push Not at hjk; set a := j - k - 1
          have hta := ih a (by omega) (by omega); have hta1 := ih (a + 1) (by omega) (by omega)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (g := fun m ↦ r (a + 1) m ^ (k + 1) / r a m ^ k) (h := fun _ ↦ ‖T‖ ^ j)
            (by
              have hlim := (hta1.pow (k + 1)).div (hta.pow k) (pow_ne_zero _ (pow_ne_zero _ hnorm))
              rwa [show (‖T‖ ^ (a + 1)) ^ (k + 1) / (‖T‖ ^ a) ^ k = ‖T‖ ^ j by
                rw [← pow_mul, ← pow_mul, div_eq_iff (pow_ne_zero _ hnorm), ← pow_add]
                congr 1; calc (a + 1) * (k + 1) = (a + k + 1) + a * k := by ring
                  _ = j + a * k := by omega] at hlim)
            tendsto_const_nhds
            (by
              filter_upwards [hta.eventually (lt_mem_nhds (pow_pos hpos a))] with m hm
              rw [div_le_iff₀ (pow_pos hm k), show j = a + k + 1 by omega]; exact hstep a m)
            (Eventually.of_forall fun m ↦ hr_le_pow j m hj)
    exact le_of_tendsto (hmain n hn) (Eventually.of_forall (hr_le n))

theorem IsParanormal.restrict {T : X →L[𝕜] X} (hT : T.IsParanormal) {M : Submodule 𝕜 X}
    (hM : ∀ x ∈ M, T x ∈ M) : (T.restrict hM).IsParanormal := fun x ↦ by
  rw [← restrict_pow hM 2]; exact hT (x : X)

theorem IsKParanormal.restrict {T : X →L[𝕜] X} {k : ℕ} (hT : T.IsKParanormal k)
    {M : Submodule 𝕜 X} (hM : ∀ x ∈ M, T x ∈ M) : (T.restrict hM).IsKParanormal k :=
  ⟨hT.1, fun x ↦ by rw [← restrict_pow hM (k + 1)]; exact hT.2 (x : X)⟩

/-- Every `k`-paranormal operator is hereditarily normaloid. -/
theorem IsKParanormal.isHereditarilyNormaloid {T : X →L[𝕜] X} {k : ℕ} (hT : T.IsKParanormal k) :
    T.IsHereditarilyNormaloid := fun _ _ hM ↦ (hT.restrict hM).isNormaloid

/-- Every power of a normaloid operator is normaloid. -/
theorem IsNormaloid.pow {T : X →L[𝕜] X} (hT : T.IsNormaloid) (m : ℕ) : (T ^ m).IsNormaloid := by
  intro k hk; rcases m with _ | m
  · rw [pow_zero, one_pow]; by_cases h1 : ‖(1 : X →L[𝕜] X)‖ = 0
    · rw [h1, zero_pow (by omega)]
    · have hpos : 0 < ‖(1 : X →L[𝕜] X)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1)
      have h1le : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by simp
      have hsq : ‖(1 : X →L[𝕜] X)‖ ≤ ‖(1 : X →L[𝕜] X)‖ * ‖(1 : X →L[𝕜] X)‖ := by
        simpa using norm_mul_le (1 : X →L[𝕜] X) 1
      rw [le_antisymm h1le (by nlinarith), one_pow]
  · rw [← pow_mul, hT ((m + 1) * k) (Nat.mul_pos (Nat.succ_pos m) hk), pow_mul,
      hT (m + 1) (Nat.succ_pos m)]
end HierarchyDefs

section NormedHierarchy
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- A normaloid operator whose power `T ^ n` vanishes (`n ≥ 1`) is zero. -/
theorem eq_zero_of_isNormaloid_of_pow_eq_zero {T : X →L[𝕜] X} (hT : T.IsNormaloid)
    {n : ℕ} (hn : 1 ≤ n) (hpow : T ^ n = 0) : T = 0 :=
  norm_eq_zero.mp (eq_zero_of_pow_eq_zero (show ‖T‖ ^ n = 0 by rw [← hT n hn, hpow, norm_zero]))

/-- No nilpotent operator of index `j` is normaloid. -/
theorem not_isNormaloid_of_isNilpotentOfIndex {T : X →L[𝕜] X} {j : ℕ}
    (h : T.IsNilpotentOfIndex j) : ¬ T.IsNormaloid :=
  fun hN ↦ h.ne_zero (eq_zero_of_isNormaloid_of_pow_eq_zero hN (by have := h.1; omega) h.2.1)
end NormedHierarchy

section HilbertHierarchy
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- `T` is *completely normaloid* if every closed reducing restriction is normaloid. -/
def IsCompletelyNormaloid (T : H →L[𝕜] H) : Prop :=
  ∀ (M : Submodule 𝕜 H), IsClosed (M : Set H) → ∀ (hM : M.IsReducing (T : Module.End 𝕜 H)),
    (T.restrict hM.mapsTo).IsNormaloid

@[simp, grind =]
theorem isCompletelyNormaloid_iff (T : H →L[𝕜] H) :
    T.IsCompletelyNormaloid ↔ ∀ (M : Submodule 𝕜 H), IsClosed (M : Set H) →
      ∀ (hM : M.IsReducing (T : Module.End 𝕜 H)), (T.restrict hM.mapsTo).IsNormaloid := Iff.rfl

/-- Every hereditarily normaloid operator is completely normaloid. -/
theorem IsHereditarilyNormaloid.isCompletelyNormaloid {T : H →L[𝕜] H}
    (hT : T.IsHereditarilyNormaloid) : T.IsCompletelyNormaloid :=
  fun M hM_cl hM ↦ hT M hM_cl hM.mapsTo

private lemma norm_restrict_top (T : H →L[𝕜] H)
    (h : ∀ x ∈ (⊤ : Submodule 𝕜 H), T x ∈ (⊤ : Submodule 𝕜 H)) : ‖T.restrict h‖ = ‖T‖ :=
  le_antisymm (norm_restrict_le _) (opNorm_le_bound _ (norm_nonneg _) fun x ↦
    (T.restrict h).le_opNorm ⟨x, Submodule.mem_top⟩)

/-- Every completely normaloid operator is normaloid. -/
theorem IsCompletelyNormaloid.isNormaloid {T : H →L[𝕜] H} (hT : T.IsCompletelyNormaloid) :
    T.IsNormaloid := fun k hk ↦ by
  have h1 := hT ⊤ isClosed_univ Submodule.isReducing_top k hk
  rwa [← restrict_pow _ k, norm_restrict_top (T ^ k), norm_restrict_top T] at h1

/-- Every irreducible normaloid operator is completely normaloid. -/
theorem IsNormaloid.isCompletelyNormaloid_of_isIrreducibleOperator {T : H →L[𝕜] H}
    (hN : T.IsNormaloid) (hIrr : T.IsIrreducibleOperator) : T.IsCompletelyNormaloid := by
  intro M hM_cl hM
  have hnot : ¬ M.IsNontrivial := fun hnt ↦ hIrr ⟨M, hM_cl, hnt, hM⟩
  rw [Submodule.isNontrivial_iff, not_and_or, not_ne_iff, not_ne_iff] at hnot
  rcases hnot with rfl | rfl
  · exact fun k hk ↦ by
      rw [show T.restrict hM.mapsTo = 0 from Subsingleton.elim _ _, zero_pow (by omega), norm_zero,
        zero_pow (by omega)]
  · exact fun k hk ↦ by
      rw [← restrict_pow _ k, norm_restrict_top (T ^ k), norm_restrict_top T]; exact hN k hk

/-- The restriction of a completely normaloid operator to a closed reducing subspace is completely
normaloid. -/
theorem IsCompletelyNormaloid.restrict [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : T.IsCompletelyNormaloid) {M : Submodule 𝕜 H} (hM_cl : IsClosed (M : Set H))
    (hM : M.IsReducing (T : Module.End 𝕜 H)) : (T.restrict hM.mapsTo).IsCompletelyNormaloid := by
  have : CompleteSpace M := hM_cl.completeSpace_coe
  intro N hN_cl hN
  have hmap_red := hM.map_subtype hN
  have hmap_cl := hM_cl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hN_cl
  let e : N ≃ₗᵢ[𝕜] (N.map M.subtype) :=
    ⟨Submodule.equivMapOfInjective M.subtype M.injective_subtype N, fun _ ↦ rfl⟩
  have hnorm_eq : ∀ (S : H →L[𝕜] H) (hSM : ∀ x ∈ M, S x ∈ M)
      (hSN : ∀ x ∈ N, (S.restrict hSM) x ∈ N)
      (hSmap : ∀ x ∈ N.map M.subtype, S x ∈ N.map M.subtype),
      ‖(S.restrict hSM).restrict hSN‖ = ‖S.restrict hSmap‖ := fun S hSM hSN hSmap ↦
    le_antisymm
      (opNorm_le_bound _ (norm_nonneg _) fun x ↦ (S.restrict hSmap).le_opNorm (e x))
      (opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        have hy : ((e.symm y : N) : H) = (y : H) := congrArg Subtype.val (e.apply_symm_apply y)
        rw [show ‖(S.restrict hSmap) y‖ = ‖((S.restrict hSM).restrict hSN) (e.symm y)‖ by
          change ‖S (y : H)‖ = ‖S ((e.symm y : N) : H)‖; rw [hy], ← e.symm.norm_map y]
        exact ((S.restrict hSM).restrict hSN).le_opNorm (e.symm y))
  intro k hk
  have hpow_eq : ((T.restrict hM.mapsTo).restrict hN.mapsTo) ^ k =
      ((T ^ k).restrict (mapsTo_pow_of_mapsTo hM.mapsTo k)).restrict (fun y hy ↦ by
        have h := mapsTo_pow_of_mapsTo hN.mapsTo k y hy
        rwa [← ContinuousLinearMap.restrict_pow hM.mapsTo k] at h) := by
    ext x
    exact (congrArg (fun f : N →L[𝕜] N ↦ ((f x : M) : H))
      (ContinuousLinearMap.restrict_pow hN.mapsTo k)).symm.trans
      (congrArg (fun f : M →L[𝕜] M ↦ (f (x : M) : H))
        (ContinuousLinearMap.restrict_pow hM.mapsTo k)).symm
  rw [hpow_eq, hnorm_eq (T ^ k) _ _ (mapsTo_pow_of_mapsTo hmap_red.mapsTo k),
    hnorm_eq T hM.mapsTo hN.mapsTo hmap_red.mapsTo,
    ContinuousLinearMap.restrict_pow hmap_red.mapsTo k]
  exact hT (N.map M.subtype) hmap_cl hmap_red k hk

/-- For completely normaloid `T` and closed `M` reducing `T`, `(T ^ n)|_M` is normaloid. -/
theorem IsCompletelyNormaloid.restrict_pow {T : H →L[𝕜] H} (hT : T.IsCompletelyNormaloid)
    {M : Submodule 𝕜 H} (hM_cl : IsClosed (M : Set H))
    (hM : M.IsReducing (T : Module.End 𝕜 H)) (n : ℕ) :
    ((T ^ n).restrict (hM.pow n).mapsTo).IsNormaloid := by
  have heq : (T ^ n).restrict (hM.pow n).mapsTo = (T.restrict hM.mapsTo) ^ n := by
    ext x; exact congrArg (fun f : M →L[𝕜] M ↦ (f x : H))
      (ContinuousLinearMap.restrict_pow hM.mapsTo n)
  rw [heq]; exact (hT M hM_cl hM).pow n
end HilbertHierarchy

section Hyponormal
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- `T` is *hyponormal* if `T * T.adjoint ≤ T.adjoint * T` in the Loewner order. -/
def IsHyponormal (T : H →L[𝕜] H) : Prop := T * T.adjoint ≤ T.adjoint * T

@[simp, grind =]
theorem isHyponormal_iff (T : H →L[𝕜] H) : T.IsHyponormal ↔ T * T.adjoint ≤ T.adjoint * T := Iff.rfl

/-- `T` is hyponormal if and only if `‖T.adjoint x‖ ≤ ‖T x‖` for every `x`. -/
theorem isHyponormal_iff_norm_adjoint_le (T : H →L[𝕜] H) :
    T.IsHyponormal ↔ ∀ x : H, ‖T.adjoint x‖ ≤ ‖T x‖ := by
  rw [isHyponormal_iff, le_def, isPositive_iff',
    and_iff_right (show IsSelfAdjoint (T.adjoint * T - T * T.adjoint) by
      change star (star T * T - T * star T) = star T * T - T * star T; simp [star_mul])]
  refine forall_congr' fun x ↦ ?_
  have hinner : ⟪(T.adjoint * T - T * T.adjoint) x, x⟫_𝕜 =
      ((‖T x‖ ^ 2 - ‖T.adjoint x‖ ^ 2 : ℝ) : 𝕜) := by
    change ⟪T.adjoint (T x) - T (T.adjoint x), x⟫_𝕜 = _
    rw [inner_sub_left, adjoint_inner_left T x (T x), ← adjoint_inner_right T (T.adjoint x) x,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hinner, RCLike.ofReal_nonneg, sub_nonneg, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Every quasinormal operator is hyponormal. -/
theorem IsQuasinormal.isHyponormal {T : H →L[𝕜] H} (hT : T.IsQuasinormal) : T.IsHyponormal := by
  rw [isHyponormal_iff_norm_adjoint_le]
  have hcomm : ∀ w : H, T (T.adjoint (T w)) = T.adjoint (T (T w)) := fun w ↦
    congrArg (fun f : H →L[𝕜] H ↦ f w) hT.eq
  have hrange_norm : ∀ y ∈ LinearMap.range T.toLinearMap, ‖T.adjoint y‖ = ‖T y‖ := by
    rintro _ ⟨w, rfl⟩; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    apply RCLike.ofReal_injective (K := 𝕜); push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K, adjoint_inner_left,
      hcomm w, adjoint_inner_right]
  let M : Submodule 𝕜 H := (LinearMap.range T.toLinearMap).topologicalClosure
  have hM_cl : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hM_norm : ∀ u ∈ M, ‖T.adjoint u‖ = ‖T u‖ := fun u hu ↦
    closure_minimal (fun y hy ↦ hrange_norm y hy)
      (isClosed_eq (continuous_norm.comp T.adjoint.continuous)
        (continuous_norm.comp T.continuous)) hu
  have hM_inv : ∀ u ∈ M, T.adjoint (T u) ∈ M := fun u hu ↦
    closure_minimal (by
        rintro _ ⟨w, rfl⟩; change T.adjoint (T (T w)) ∈ M; rw [← hcomm w]
        exact Submodule.le_topologicalClosure _ ⟨T.adjoint (T w), rfl⟩)
      (hM_cl.preimage (T.adjoint.continuous.comp T.continuous)) hu
  intro x
  let u : H := M.starProjection x; let v : H := x - u
  have huM : u ∈ M := M.starProjection_apply_mem x
  have hvMo : v ∈ Mᗮ := M.sub_starProjection_mem_orthogonal x
  have hAv : T.adjoint v = 0 := inner_self_eq_zero (𝕜 := 𝕜).mp <| by
    rw [adjoint_inner_right]; exact hvMo _ (Submodule.le_topologicalClosure _ ⟨T.adjoint v, rfl⟩)
  have hxv : x = u + v := by simp [v]
  have horth : ⟪T u, T v⟫_𝕜 = 0 := by rw [← adjoint_inner_left]; exact hvMo _ (hM_inv u huM)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show T.adjoint x = T.adjoint u by rw [hxv, map_add, hAv, add_zero], hM_norm u huM,
    hxv, map_add, norm_add_sq_of_inner_eq_zero horth]
  linarith [sq_nonneg ‖T v‖]

/-- Every hyponormal operator is paranormal. -/
theorem IsHyponormal.isParanormal {T : H →L[𝕜] H} (hT : T.IsHyponormal) : T.IsParanormal := by
  rw [isHyponormal_iff_norm_adjoint_le] at hT; intro x
  calc ‖T x‖ ^ 2 = ‖⟪T x, T x⟫_𝕜‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    _ = ‖⟪x, T.adjoint (T x)⟫_𝕜‖ := by rw [adjoint_inner_right]
    _ ≤ ‖x‖ * ‖T.adjoint (T x)‖ := norm_inner_le_norm x _
    _ ≤ ‖x‖ * ‖T (T x)‖ := mul_le_mul_of_nonneg_left (hT (T x)) (norm_nonneg x)
    _ = ‖(T ^ 2) x‖ * ‖x‖ := by rw [sq, mul_comm]; rfl

/-- The restriction of a hyponormal operator to any closed invariant subspace is hyponormal. -/
theorem IsHyponormal.restrict {T : H →L[𝕜] H} (hT : T.IsHyponormal) {M : Submodule 𝕜 H}
    [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M) : (T.restrict hM).IsHyponormal := by
  rw [isHyponormal_iff_norm_adjoint_le] at hT ⊢; intro x
  have hadj : ((T.restrict hM).adjoint x : H) = M.starProjection (T.adjoint (x : H)) := by
    refine Subtype.ext_iff.mp (ext_inner_right 𝕜 (x := (T.restrict hM).adjoint x)
      (y := ⟨M.starProjection (T.adjoint (x : H)), M.starProjection_apply_mem _⟩) fun y ↦ ?_)
    rw [adjoint_inner_left, Submodule.coe_inner, Submodule.coe_inner, coe_restrict_apply,
      ← adjoint_inner_left]
    have h0 : ⟪T.adjoint (x : H) - M.starProjection (T.adjoint (x : H)), (y : H)⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, M.sub_starProjection_mem_orthogonal _ (y : H) y.property, map_zero]
    exact sub_eq_zero.mp (by rwa [inner_sub_left] at h0)
  rw [← Submodule.norm_coe, hadj]; exact (M.norm_starProjection_apply_le _).trans (hT (x : H))
end Hyponormal

section ComplexBanachNormaloid
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- On a complex Banach space, `T` is normaloid iff `spectralRadius ℂ T = (‖T‖₊ : ℝ≥0∞)`. -/
theorem isNormaloid_iff_spectralRadius_eq_nnnorm (T : X →L[ℂ] X) :
    T.IsNormaloid ↔ spectralRadius ℂ T = (‖T‖₊ : ℝ≥0∞) := by
  by_cases hsub : Subsingleton X
  · rw [show T = 0 from Subsingleton.elim _ _]
    simp only [isNormaloid_iff, spectralRadius_zero, nnNorm_zero, ENNReal.coe_zero,
      iff_true]; exact fun k hk ↦ by simp [zero_pow (by omega : k ≠ 0)]
  · have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    refine ⟨fun hT ↦ ?_, fun hsr k hk ↦ le_antisymm (norm_pow_le' T (by omega)) ?_⟩
    · have hconst : ∀ᶠ n : ℕ in atTop, (‖T ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)) = (‖T‖₊ : ℝ≥0∞) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [show ‖T ^ n‖₊ = ‖T‖₊ ^ n by ext; simpa using hT n hn, ENNReal.coe_pow,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), ENNReal.rpow_one]
      exact tendsto_nhds_unique (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius T)
        (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
    · have hle : (‖T‖₊ : ℝ≥0∞) ^ k ≤ (‖T ^ k‖₊ : ℝ≥0∞) := by
        rw [← hsr, ← eNorm_eq_nnNorm]
        exact (spectralRadius_pow_le T k (by omega)).trans (spectralRadius_le_eNorm ℂ (T ^ k))
      rw [← ENNReal.coe_pow, ENNReal.coe_le_coe] at hle; exact_mod_cast hle

/-- On a complex Banach space, `T` is normaloid iff `(spectralRadius ℂ T).toReal = ‖T‖`. -/
theorem isNormaloid_iff_spectralRadius_toReal_eq_norm (T : X →L[ℂ] X) :
    T.IsNormaloid ↔ (spectralRadius ℂ T).toReal = ‖T‖ := by
  rw [isNormaloid_iff_spectralRadius_eq_nnnorm]
  have hfin : spectralRadius ℂ T ≠ ⊤ :=
    ne_top_of_le_ne_top eNorm_ne_top (spectralRadius_le_eNorm ℂ T)
  exact ⟨fun h ↦ by rw [h, ENNReal.coe_toReal, coe_nnNorm], fun h ↦ by
    rw [← ENNReal.ofReal_toReal hfin, h, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]⟩

/-- A quasinilpotent (`spectralRadius ℂ T = 0`) normaloid operator on a complex Banach space is
zero. -/
theorem eq_zero_of_isNormaloid_of_spectralRadius_eq_zero {T : X →L[ℂ] X} (hT : T.IsNormaloid)
    (hsr : spectralRadius ℂ T = 0) : T = 0 := by
  have h := (isNormaloid_iff_spectralRadius_eq_nnnorm T).mp hT
  rw [hsr] at h; exact nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp h.symm)
end ComplexBanachNormaloid

section ComplexHilbertNormaloid
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a complex Hilbert space, `T` is normaloid iff `T.numericalRadius = ‖T‖`. -/
theorem isNormaloid_iff_numericalRadius_eq_norm (T : H →L[ℂ] H) :
    T.IsNormaloid ↔ T.numericalRadius = ‖T‖ := by
  refine ⟨fun hT ↦ le_antisymm T.numericalRadius_le_opNorm
    ((isNormaloid_iff_spectralRadius_toReal_eq_norm T).mp hT ▸
      T.toReal_spectralRadius_le_numericalRadius), fun hw k hk ↦ ?_⟩
  refine le_antisymm (norm_pow_le' T (by omega)) ?_
  by_cases hnorm : ‖T‖ = 0
  · rw [hnorm, zero_pow (by omega)]; exact norm_nonneg _
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hnorm)
    have hne : (norm '' T.numericalRange).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hw0 : T.numericalRadius = 0 := by rw [numericalRadius_def, hempty, Real.sSup_empty]
      linarith
    have hex : ∀ m : ℕ, ∃ x : H, ‖x‖ = 1 ∧ ‖T‖ - 1 / ((m : ℝ) + 1) < ‖⟪x, T x⟫_ℂ‖ := fun m ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hzl⟩ := exists_lt_of_lt_csSup hne (b := ‖T‖ - 1 / ((m : ℝ) + 1))
        (by rw [← numericalRadius_def, hw]; exact sub_lt_self ‖T‖ (by positivity))
      obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz; exact ⟨x, hx, hzl⟩
    choose x hx_norm hx_lb using hex
    let lam : ℕ → ℂ := fun m ↦ ⟪x m, T (x m)⟫_ℂ
    have hlam_le : ∀ m, ‖lam m‖ ≤ ‖T‖ := fun m ↦
      norm_le_opNorm_of_mem_numericalRange (T.inner_apply_self_mem_numericalRange (hx_norm m))
    have hlam_lim : Tendsto (fun m ↦ ‖lam m‖) atTop (nhds ‖T‖) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using
          (tendsto_const_nhds (x := ‖T‖)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun m ↦ (hx_lb m).le) hlam_le
    have hres1 : Tendsto (fun m ↦ ‖T (x m) - lam m • x m‖) atTop (nhds 0) := by
      have hsq_lim : Tendsto (fun m ↦ ‖T (x m) - lam m • x m‖ ^ 2) atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by convert (tendsto_const_nhds (x := ‖T‖ ^ 2)).sub (hlam_lim.pow 2); ring)
          (fun _ ↦ sq_nonneg _) fun m ↦ by
            have hid := norm_sub_smul_sq_of_inner (u := T (x m)) (v := x m) (c := lam m)
              (by simp [lam, hx_norm m])
            have hTx : ‖T (x m)‖ ≤ ‖T‖ := by simpa [hx_norm m] using T.le_opNorm (x m)
            rw [hid, hx_norm m, one_pow, mul_one]; nlinarith [norm_nonneg (T (x m)), norm_nonneg T]
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    have hresk : ∀ j : ℕ, Tendsto (fun m ↦ ‖(T ^ j) (x m) - lam m ^ j • x m‖) atTop (nhds 0) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by
            simpa using ((tendsto_const_nhds (x := ‖T‖)).mul ih).add
              ((tendsto_const_nhds (x := ‖T‖ ^ j)).mul hres1))
          (fun _ ↦ norm_nonneg _) fun m ↦ ?_
        have hdecomp : (T ^ (j + 1)) (x m) - lam m ^ (j + 1) • x m =
            T ((T ^ j) (x m) - lam m ^ j • x m) + lam m ^ j • (T (x m) - lam m • x m) := by
          rw [show (T ^ (j + 1)) (x m) = T ((T ^ j) (x m)) by rw [pow_succ']; rfl,
            map_sub, map_smul, smul_sub, smul_smul, pow_succ]; abel
        rw [hdecomp]; refine (norm_add_le _ _).trans (add_le_add (T.le_opNorm _) ?_)
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hlam_le m) j)
          (norm_nonneg _)
    refine le_of_tendsto (by simpa using (hlam_lim.pow k).sub (hresk k))
      (Eventually.of_forall fun m ↦ ?_)
    have h1 : ‖lam m‖ ^ k = ‖lam m ^ k • x m‖ := by rw [norm_smul, norm_pow, hx_norm m, mul_one]
    have h2 := norm_sub_le ((T ^ k) (x m)) ((T ^ k) (x m) - lam m ^ k • x m)
    have h3 : ‖(T ^ k) (x m)‖ ≤ ‖T ^ k‖ := by simpa [hx_norm m] using (T ^ k).le_opNorm (x m)
    simp only [sub_sub_cancel] at h2; linarith

/-- Four-way equivalence characterizing normaloid operators on a complex Hilbert space. -/
theorem isNormaloid_hilbert_tfae (T : H →L[ℂ] H) :
    [T.IsNormaloid, ∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ = ‖T‖ ^ k,
     spectralRadius ℂ T = (‖T‖₊ : ℝ≥0∞), T.numericalRadius = ‖T‖].TFAE := by
  tfae_have 1 ↔ 2 := Iff.rfl
  tfae_have 1 ↔ 3 := isNormaloid_iff_spectralRadius_eq_nnnorm T
  tfae_have 1 ↔ 4 := isNormaloid_iff_numericalRadius_eq_norm T
  tfae_finish
end ComplexHilbertNormaloid

/-! ### Section 4: Istrăţescu's Compact and Finite-Dimensional Normality Theorems -/

section CompactAndFiniteDim

/-- If `T v = μ • v` and `‖T‖ ≤ ‖μ‖`, then `T.adjoint v = star μ • v`. -/
theorem adjoint_apply_eq_star_smul_of_apply_eq_smul {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {T : H →L[𝕜] H} {v : H} {μ : 𝕜} (hv : T v = μ • v) (hnorm : ‖T‖ ≤ ‖μ‖) :
    T.adjoint v = star μ • v := by
  have hid := norm_sub_smul_sq_of_inner (u := T.adjoint v) (v := v) (c := star μ) (by
    rw [adjoint_inner_right, hv, inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.star_def])
  have h1 : ‖T.adjoint v‖ ≤ ‖μ‖ * ‖v‖ := (T.adjoint.le_opNorm v).trans <| by
    rw [adjoint.norm_map]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg v)
  have hsq : ‖T.adjoint v - star μ • v‖ ^ 2 ≤ 0 := by
    rw [hid, norm_star]
    nlinarith [norm_nonneg (T.adjoint v), mul_nonneg (norm_nonneg μ) (norm_nonneg v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- A nonzero compact normaloid operator has a unit eigenvector with eigenvalue modulus `‖T‖`. -/
theorem _root_.IsCompactOperator.exists_unit_eigenvector_of_isNormaloid {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hc : IsCompactOperator T) (hN : T.IsNormaloid) (hT : T ≠ 0) :
    ∃ (μ : ℂ) (v : H), ‖μ‖ = ‖T‖ ∧ ‖v‖ = 1 ∧ T v = μ • v := by
  have : Nontrivial H := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hT (Subsingleton.elim _ _)
  obtain ⟨μ, hμ_spec, hμ_norm⟩ := spectrum.exists_eNorm_eq_spectralRadius T
  have hμ_eq : ‖μ‖ = ‖T‖ := by
    rw [← toReal_eNorm, hμ_norm, (isNormaloid_iff_spectralRadius_toReal_eq_norm T).mp hN]
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (hμ_eq.symm ▸ norm_ne_zero_iff.mpr hT)
  obtain ⟨w, hw⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hμ_ne).mpr hμ_spec).exists_hasEigenvector
  have hw_eq : T w = μ • w := Module.End.mem_eigenspace_iff.mp hw.1
  refine ⟨μ, ((‖w‖ : ℂ)⁻¹) • w, hμ_eq, ?_, by rw [map_smul, hw_eq, smul_comm]⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw.2)]

/-- **Istrăţescu's theorem**: every compact completely normaloid operator is normal. -/
theorem IsCompletelyNormaloid.isStarNormal_of_isCompactOperator {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hCN : T.IsCompletelyNormaloid) (hc : IsCompactOperator T) : IsStarNormal T := by
  let E : ℂ → Submodule ℂ H := fun μ ↦
    Module.End.eigenspace (T : Module.End ℂ H) μ ⊓
      Module.End.eigenspace (T.adjoint : Module.End ℂ H) (star μ)
  let M : Submodule ℂ H := (⨆ μ, E μ).topologicalClosure
  have hM_cl : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hcl : ∀ (S : H →L[ℂ] H), (∀ μ v, v ∈ E μ → S v ∈ E μ) →
      M ∈ Module.End.invtSubmodule (S : Module.End ℂ H) := fun S hS ↦
    Submodule.topologicalClosure_minimal (s := ⨆ μ, E μ) (t := M.comap (S : Module.End ℂ H))
      (iSup_le fun μ v hv ↦ Submodule.le_topologicalClosure _ (le_iSup E μ (hS μ v hv)))
      (hM_cl.preimage S.continuous)
  have hM_T := hcl T fun μ v hv ↦ by
    rw [show T v = μ • v from Module.End.mem_eigenspace_iff.mp hv.1]; exact (E μ).smul_mem μ hv
  have hM_A := hcl T.adjoint fun μ v hv ↦ by
    rw [show T.adjoint v = star μ • v from Module.End.mem_eigenspace_iff.mp hv.2]
    exact (E μ).smul_mem (star μ) hv
  have hM_red : M.IsReducing (T : Module.End ℂ H) :=
    isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hM_T, hM_A⟩
  have hM_norm : IsStarNormal (T.restrict hM_red.mapsTo) := by
    have hle : M ≤ (T.adjoint * T - T * T.adjoint).ker :=
      Submodule.topologicalClosure_minimal (s := ⨆ μ, E μ) (iSup_le fun μ v hv ↦ by
        have h1 : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
        have h2 : T.adjoint v = star μ • v := Module.End.mem_eigenspace_iff.mp hv.2
        change T.adjoint (T v) - T (T.adjoint v) = 0
        rw [h1, h2, map_smul, map_smul, h1, h2, smul_smul, smul_smul, mul_comm, sub_self])
        (T.adjoint * T - T * T.adjoint).isClosed_ker
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, star_eq_adjoint, adjoint_restrict hM_red.mapsTo (fun _ hx ↦ hM_A hx)]
    ext x; exact sub_eq_zero.mp (hle x.property)
  have hMo_red := (Submodule.isReducing_orthogonal_iff M _).mpr hM_red
  have hMo_zero : T.restrict hM_red.orthogonal_mapsTo = 0 := by
    by_contra hne
    obtain ⟨μ, v, hμ_norm, hv_norm, hv_eq⟩ :=
      (hc.restrict' hM_red.orthogonal_mapsTo).exists_unit_eigenvector_of_isNormaloid
        (hCN Mᗮ M.isClosed_orthogonal hMo_red) hne
    have hv_adj := adjoint_apply_eq_star_smul_of_apply_eq_smul hv_eq hμ_norm.ge
    rw [adjoint_restrict hM_red.orthogonal_mapsTo
      (fun _ hx ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hMo_red).2 hx)] at hv_adj
    have hvE : (v : H) ∈ E μ := ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv_eq),
      Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv_adj)⟩
    have hv0 : (v : H) = 0 := inner_self_eq_zero (𝕜 := ℂ).mp
      (v.property (v : H) (Submodule.le_topologicalClosure _ (le_iSup E μ hvE)))
    have : ‖v‖ = 0 := by rw [← Submodule.norm_coe, hv0, norm_zero]
    linarith
  exact (isStarNormal_iff_restrict_of_isReducing hM_red).mpr
    ⟨hM_norm, by rw [hMo_zero]; infer_instance⟩

/-- Every completely normaloid operator on a finite-dimensional complex Hilbert space is normal. -/
theorem IsCompletelyNormaloid.isStarNormal_of_finiteDimensional {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hCN : T.IsCompletelyNormaloid) : IsStarNormal T :=
  hCN.isStarNormal_of_isCompactOperator <| by
    simpa using
      ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance).comp_clm T

/-- On a complex Hilbert space of dimension `≤ 2`, an operator is normaloid iff it is normal. -/
theorem isNormaloid_iff_isStarNormal_of_finrank_le_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : Module.finrank ℂ H ≤ 2) (T : H →L[ℂ] H) : T.IsNormaloid ↔ IsStarNormal T := by
  refine ⟨fun hN ↦ ?_, fun hNorm ↦
    (hNorm.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid⟩
  have hCN : T.IsCompletelyNormaloid := fun M _ hM ↦ by
    have hle : Module.finrank ℂ M ≤ Module.finrank ℂ H := Submodule.finrank_le M
    by_cases hM0 : Module.finrank ℂ M = 0
    · have : Subsingleton M := Module.finrank_zero_iff.mp hM0
      rw [show T.restrict hM.mapsTo = 0 from Subsingleton.elim _ _]
      exact fun k hk ↦ by simp [zero_pow (by omega : k ≠ 0)]
    · by_cases hM1 : Module.finrank ℂ M = 1
      · have : CompleteSpace M := (Submodule.isClosed_of_finiteDimensional M).completeSpace_coe
        have : Nontrivial M := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ M)
        obtain ⟨v, hv⟩ := exists_ne (0 : M)
        have hspan : Submodule.span ℂ {v} = ⊤ :=
          Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hM1.symm)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (hspan.symm ▸ Submodule.mem_top : (T.restrict hM.mapsTo) v ∈ _)
        have hsc : T.restrict hM.mapsTo = c • (1 : M →L[ℂ] M) := by
          ext x
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
            (hspan.symm ▸ Submodule.mem_top : x ∈ _)
          rw [map_smul, ← hc, smul_apply, one_apply_eq_self, smul_comm]
        exact ((IsScalarOperator.isScalarMultipleOfUnitary
          ⟨c, hsc⟩).isStarNormal.isQuasinormal.isHyponormal.isParanormal.isKParanormal
            le_rfl).isNormaloid
      · have hMtop : M = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
        subst hMtop; exact fun k hk ↦ by
          rw [← restrict_pow _ k, norm_restrict_top (T ^ k), norm_restrict_top T]; exact hN k hk
  exact hCN.isStarNormal_of_finiteDimensional

/-- On a complex Hilbert space of dimension `2`, an operator is normaloid iff it is normal. -/
theorem isNormaloid_iff_isStarNormal_of_finrank_eq_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : Module.finrank ℂ H = 2) (T : H →L[ℂ] H) : T.IsNormaloid ↔ IsStarNormal T :=
  isNormaloid_iff_isStarNormal_of_finrank_le_two hdim.le T
end CompactAndFiniteDim

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses on `WithLp 2 (ℂ × ℂ)` -/

section Witnesses

private noncomputable def e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)

private noncomputable def e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)

/-- The 2D nilpotent shift `(z₁, z₂) ↦ (z₂, 0)` on `WithLp 2 (ℂ × ℂ)`. -/
noncomputable def shift2Op : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ((WithLp.ofLp x).2, 0)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp) }

@[simp]
theorem shift2Op_apply (x : WithLp 2 (ℂ × ℂ)) :
    shift2Op x = WithLp.toLp 2 ((WithLp.ofLp x).2, 0) := rfl

theorem shift2Op_ne_zero : shift2Op ≠ 0 := fun h ↦ by
  simpa [e2] using congrArg (fun f : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
    (WithLp.ofLp (f e2)).1) h

theorem shift2Op_sq : shift2Op ^ 2 = 0 := by
  ext x; exact WithLp.ofLp_injective 2
    (by change WithLp.ofLp (shift2Op (shift2Op x)) = (0, 0); simp)

/-- `shift2Op` is nilpotent of index `2`. -/
theorem isNilpotentOfIndexTwo_shift2Op : shift2Op.IsNilpotentOfIndexTwo :=
  (isNilpotentOfIndexTwo_iff_ne_zero_and_sq_eq_zero _).mpr ⟨shift2Op_ne_zero, shift2Op_sq⟩

/-- `shift2Op` is not normaloid. -/
theorem not_isNormaloid_shift2Op : ¬ shift2Op.IsNormaloid :=
  not_isNormaloid_of_isNilpotentOfIndex isNilpotentOfIndexTwo_shift2Op

/-- `shift2Op` is irreducible on `WithLp 2 (ℂ × ℂ)`. -/
theorem isIrreducibleOperator_shift2Op : shift2Op.IsIrreducibleOperator := by
  rintro ⟨M, hM_cl, hnt, hM⟩
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hM_A : ∀ x ∈ M, shift2Op.adjoint x ∈ M :=
    fun _ hx ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hM).2 hx
  obtain ⟨v, hvM, hv0⟩ : ∃ v ∈ M, v ≠ 0 := by
    by_contra h; push Not at h; exact hnt.ne_bot ((Submodule.eq_bot_iff M).mpr h)
  have he1 : e1 ∈ M := by
    by_cases hv2 : (WithLp.ofLp v).2 = 0
    · have hv1 : (WithLp.ofLp v).1 ≠ 0 := fun h1 ↦ hv0 (WithLp.ofLp_injective 2 (Prod.ext h1 hv2))
      exact (WithLp.ofLp_injective 2 (Prod.ext (inv_mul_cancel₀ hv1)
        (by rw [WithLp.ofLp_smul, Prod.smul_snd, smul_eq_mul, hv2, mul_zero]; rfl)) :
        ((WithLp.ofLp v).1)⁻¹ • v = e1) ▸ M.smul_mem _ hvM
    · exact (WithLp.ofLp_injective 2 (Prod.ext (inv_mul_cancel₀ hv2) (by simp [e1])) :
        ((WithLp.ofLp v).2)⁻¹ • shift2Op v = e1) ▸ M.smul_mem _ (hM.mapsTo _ hvM)
  have hadj : shift2Op.adjoint e1 = e2 := ext_inner_right ℂ fun y ↦ by
    rw [adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [shift2Op_apply, e1, e2]
  have he2 : e2 ∈ M := hadj ▸ hM_A _ he1
  refine hnt.ne_top (eq_top_iff.mpr fun x _ ↦ ?_)
  exact (WithLp.ofLp_injective 2 (Prod.ext (by simp [e1, e2]) (by simp [e1, e2])) :
    x = (WithLp.ofLp x).1 • e1 + (WithLp.ofLp x).2 • e2) ▸
    M.add_mem (M.smul_mem _ he1) (M.smul_mem _ he2)

/-- The 2D reflection `(z₁, z₂) ↦ (z₁, -z₂)` on `WithLp 2 (ℂ × ℂ)`. -/
noncomputable def reflection2Op : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ((WithLp.ofLp x).1, -(WithLp.ofLp x).2)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by simp; ring))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by simp) }

@[simp]
theorem reflection2Op_apply (x : WithLp 2 (ℂ × ℂ)) :
    reflection2Op x = WithLp.toLp 2 ((WithLp.ofLp x).1, -(WithLp.ofLp x).2) := rfl

/-- `reflection2Op` is a symmetry operator (self-adjoint and unitary). -/
theorem isSymmetryOperator_reflection2Op : reflection2Op.IsSymmetryOperator := by
  have htfae : reflection2Op.IsSymmetryOperator ↔
      IsSelfAdjoint reflection2Op ∧ reflection2Op.IsInvolutionOperator :=
    (isSymmetryOperator_tfae reflection2Op).out 1 3
  rw [htfae]
  refine ⟨isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [reflection2Op_apply], ?_⟩
  rw [isInvolutionOperator_iff]; ext x
  exact WithLp.ofLp_injective 2 (Prod.ext
    (by change (WithLp.ofLp (reflection2Op (reflection2Op x))).1 = _; simp)
    (by change (WithLp.ofLp (reflection2Op (reflection2Op x))).2 = _; simp))

/-- `reflection2Op` is not a scalar operator. -/
theorem not_isScalarOperator_reflection2Op : ¬ reflection2Op.IsScalarOperator := by
  rintro ⟨c, hc⟩
  have h1 := congrArg (fun f : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp (f e1)).1) hc
  have h2 := congrArg (fun f : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp (f e2)).2) hc
  simp [e1, e2] at h1 h2; norm_num [← h1] at h2

/-- `reflection2Op` is reducible on `WithLp 2 (ℂ × ℂ)`. -/
theorem isReducibleOperator_reflection2Op : reflection2Op.IsReducibleOperator := by
  let M : Submodule ℂ (WithLp 2 (ℂ × ℂ)) := Submodule.span ℂ {e1}
  refine ⟨M, Submodule.isClosed_of_finiteDimensional M, ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩, ?_⟩
  · have he10 : e1 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span rfl)
    simpa [e1] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) he10
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : e2 ∈ M)
    simpa [e1, e2] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).2) hc
  · rw [(isSelfAdjoint_iff_isSymmetric.mp
      isSymmetryOperator_reflection2Op.1).isReducing_iff_mem_invtSubmodule]
    intro x hx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hre1 : reflection2Op e1 = e1 := WithLp.ofLp_injective 2 (by simp [e1])
    exact Submodule.mem_span_singleton.mpr ⟨c, by simp [hre1]⟩

/-- `reflection2Op` is completely normaloid. -/
theorem isCompletelyNormaloid_reflection2Op : reflection2Op.IsCompletelyNormaloid := by
  have hN := isSymmetryOperator_reflection2Op.1.isStarNormal
  exact ((hN.isQuasinormal.isHyponormal.isParanormal.isKParanormal
    le_rfl).isHereditarilyNormaloid).isCompletelyNormaloid
end Witnesses

end ContinuousLinearMap
