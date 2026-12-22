module

public import Mathlib.Analysis.CStarAlgebra.Projection
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.NoncommutativeGeometry.FredholmModule.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.SelfAdjoint

/-!
# Abstract Toeplitz Compression and Odd Fredholm Module Index Pairings

Abstract Toeplitz compression $T_Q(U) = \mathrm{proj}_Q \circ U \circ \iota_Q$ onto the closed
range of an orthogonal projection $Q$ on a complex Hilbert space, establishing Atkinson
Fredholmness, multiplicative index additivity, adjoint negation, compact-perturbation stability,
and connectedness invariance, together with the odd Fredholm module Toeplitz and unitary index
pairings for `TauCeti.FredholmModule`.

## Main declarations
- `ContinuousLinearMap.toeplitzCompress`, `ContinuousLinearMap.isFredholm_toeplitzCompress`,
  `ContinuousLinearMap.index_toeplitzCompress_mul`,
  `ContinuousLinearMap.adjoint_toeplitzCompress`,
  `ContinuousLinearMap.index_toeplitzCompress_star`,
  `ContinuousLinearMap.index_toeplitzCompress_add_of_isCompactOperator`,
  `ContinuousLinearMap.index_toeplitzCompress_eq_of_preconnectedSpace`
- `TauCeti.FredholmModule.oddToeplitz`, `TauCeti.FredholmModule.oddIndexPairing`,
  `TauCeti.FredholmModule.oddIndexPairing_eq_zero`, `TauCeti.FredholmModule.posSymmetryProj`,
  `TauCeti.FredholmModule.unitaryToeplitz`, `TauCeti.FredholmModule.unitaryIndexPairing`,
  `TauCeti.FredholmModule.unitaryIndexPairingHom`
-/

public section
noncomputable section

open scoped InnerProduct InnerProductSpace

/-! ### 1. Orthogonal Projection Range Subspaces and Abstract Toeplitz Compression -/

namespace ContinuousLinearMap

section Normed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The algebraic range of an idempotent bounded operator $Q$ on $H$ equals $\ker(1 - Q)$. -/
theorem range_eq_ker_one_sub (Q : H →L[ℂ] H) (hQ : IsIdempotentElem Q) :
    LinearMap.range (Q : H →ₗ[ℂ] H) = LinearMap.ker ((1 - Q : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
  LinearMap.IsIdempotentElem.range_eq_ker_one_sub (IsIdempotentElem.toLinearMap hQ)

/-- Abstract Toeplitz compression $T_Q(U) = \mathrm{proj}_Q \circ U \circ \iota_Q$. -/
def toeplitzCompress (Q U : H →L[ℂ] H) : LinearMap.range (Q : H →ₗ[ℂ] H) →L[ℂ] LinearMap.range (Q :
  H →ₗ[ℂ] H) := (Q.codRestrict (LinearMap.range (Q : H →ₗ[ℂ] H)) (fun x ↦ ⟨x, rfl⟩)).comp (U.comp
  (LinearMap.range (Q : H →ₗ[ℂ] H)).subtypeL)

theorem toeplitzCompress_def (Q U : H →L[ℂ] H) : toeplitzCompress Q U = (Q.codRestrict
  (LinearMap.range (Q : H →ₗ[ℂ] H)) (fun x ↦ ⟨x, rfl⟩)).comp (U.comp (LinearMap.range (Q : H →ₗ[ℂ]
  H)).subtypeL) := (rfl)

@[simp, grind =] theorem coe_toeplitzCompress_apply (Q U : H →L[ℂ] H) (x : LinearMap.range (Q : H
  →ₗ[ℂ] H)) : (toeplitzCompress Q U x : H) = Q (U x) := (rfl)

@[simp] theorem toeplitzCompress_zero (Q : H →L[ℂ] H) : toeplitzCompress Q 0 = 0 := by ext; simp

@[simp] theorem toeplitzCompress_add (Q U₁ U₂ : H →L[ℂ] H) : toeplitzCompress Q (U₁ + U₂) =
    toeplitzCompress Q U₁ + toeplitzCompress Q U₂ := by ext; simp

@[simp] theorem toeplitzCompress_sub (Q U₁ U₂ : H →L[ℂ] H) : toeplitzCompress Q (U₁ - U₂) =
    toeplitzCompress Q U₁ - toeplitzCompress Q U₂ := by ext; simp

@[simp] theorem toeplitzCompress_smul (Q : H →L[ℂ] H) (c : ℂ) (U : H →L[ℂ] H) : toeplitzCompress Q
    (c • U) = c • toeplitzCompress Q U := by ext; simp

@[simp] theorem toeplitzCompress_one_of_isIdempotentElem {Q : H →L[ℂ] H} (hQ : IsIdempotentElem Q) :
    toeplitzCompress Q 1 = 1 := by ext x; simpa using IsIdempotentElem.apply_coe_range hQ x

/-- Operator norm bound `‖toeplitzCompress Q U‖ ≤ ‖Q‖ * ‖U‖`. -/
theorem norm_toeplitzCompress_le (Q U : H →L[ℂ] H) : ‖toeplitzCompress Q U‖ ≤ ‖Q‖ * ‖U‖ :=
  opNorm_le_bound _ (by positivity) fun x ↦ ((Q.le_opNorm (U x)).trans
    (mul_le_mul_of_nonneg_left (U.le_opNorm (x : H)) (norm_nonneg Q))).trans_eq
    (by rw [Submodule.norm_coe, mul_assoc])

/-- Toeplitz compression `U ↦ toeplitzCompress Q U` is continuous in operator norm. -/
@[fun_prop] theorem continuous_toeplitzCompress (Q : H →L[ℂ] H) : Continuous (toeplitzCompress Q) :=
  AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' (toeplitzCompress Q) (toeplitzCompress_add
  Q)) ‖Q‖ (norm_toeplitzCompress_le Q)

private theorem isCompactOperator_proj_sandwich (U : Submodule ℂ H) {Q K : H →L[ℂ] H}
    (hQ : IsIdempotentElem Q) (hK : IsCompactOperator ⇑K) :
    IsCompactOperator ⇑((Q.codRestrict (LinearMap.range (Q : H →ₗ[ℂ] H)) (fun x ↦ ⟨x, rfl⟩)).comp
      (K.comp U.subtypeL)) :=
  ((hK.comp_clm U.subtypeL).clm_comp Q).codRestrict _ (IsIdempotentElem.isClosed_range hQ)

/-- Toeplitz compression preserves compact operators for any idempotent `Q`. -/
theorem isCompactOperator_toeplitzCompress {Q K : H →L[ℂ] H} (hQ : IsIdempotentElem Q)
    (hK : IsCompactOperator ⇑K) : IsCompactOperator ⇑(toeplitzCompress Q K) :=
  isCompactOperator_proj_sandwich _ hQ hK

/-- If $Q^2 = Q$ and $[Q, U], (V U - 1) Q$ are compact, $T_Q(V) \circ T_Q(U) - 1$ is compact. -/
theorem isCompactOperator_toeplitzCompress_comp_sub_one {Q U V : H →L[ℂ] H}
    (hQ : IsIdempotentElem Q) (hQU : IsCompactOperator ⇑(Q * U - U * Q))
    (hVUQ : IsCompactOperator ⇑((V * U - 1) * Q)) : IsCompactOperator
      ⇑(toeplitzCompress Q V ∘L toeplitzCompress Q U - (1 : LinearMap.range (Q : H →ₗ[ℂ] H) →L[ℂ]
        LinearMap.range (Q : H →ₗ[ℂ] H))) := by
  have heq : toeplitzCompress Q V ∘L toeplitzCompress Q U - 1 =
      toeplitzCompress Q (V * (Q * U - U * Q) + (V * U - 1) * Q) := by
    ext x; simp only [sub_apply, comp_apply, one_apply_eq_self, Submodule.coe_sub,
      coe_toeplitzCompress_apply, add_apply, mul_apply_eq_comp, map_sub, map_add,
      IsIdempotentElem.apply_coe_range hQ x]; abel
  rw [heq]; exact isCompactOperator_toeplitzCompress hQ ((hQU.mul_left V).add hVUQ)

/-- If `Q² = Q` and `[Q, U₂]` is compact, then `T_Q(U₁ U₂) - T_Q(U₁) ∘ T_Q(U₂)` is compact. -/
theorem isCompactOperator_toeplitzCompress_mul_sub_comp {Q U₁ U₂ : H →L[ℂ] H}
    (hQ : IsIdempotentElem Q) (hQU₂ : IsCompactOperator ⇑(Q * U₂ - U₂ * Q)) :
    IsCompactOperator ⇑(toeplitzCompress Q (U₁ * U₂) -
      toeplitzCompress Q U₁ ∘L toeplitzCompress Q U₂) := by
  have heq : toeplitzCompress Q (U₁ * U₂) - toeplitzCompress Q U₁ ∘L toeplitzCompress Q U₂ =
      toeplitzCompress Q (-(U₁ * (Q * U₂ - U₂ * Q))) := by
    ext x; simp only [sub_apply, comp_apply, Submodule.coe_sub, coe_toeplitzCompress_apply,
      mul_apply_eq_comp, neg_apply, map_neg, map_sub, IsIdempotentElem.apply_coe_range hQ x]; abel
  rw [heq]; exact isCompactOperator_toeplitzCompress hQ (hQU₂.mul_left U₁).neg

end Normed

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For every self-adjoint projection $Q \in \mathcal{B}(H)$, $\mathrm{ran}\,Q$ is closed in $H$. -/
theorem isClosed_range_of_isStarProjection (Q : H →L[ℂ] H) (hQ : IsStarProjection Q) :
    IsClosed (LinearMap.range (Q : H →ₗ[ℂ] H) : Set H) :=
  IsIdempotentElem.isClosed_range hQ.isIdempotentElem

/-- On a complete Hilbert space $H$, $\mathrm{ran}\,Q$ is complete for any projection $Q = Q^*$. -/
theorem completeSpace_range_of_isStarProjection (Q : H →L[ℂ] H) (hQ : IsStarProjection Q) :
    CompleteSpace (LinearMap.range (Q : H →ₗ[ℂ] H)) :=
  (isClosed_range_of_isStarProjection Q hQ).completeSpace_coe

/-- Projection $Q = Q^*$ with $[Q, U], [Q, V], (V U - 1)Q, (U V - 1)Q$ compact gives Fredholm. -/
theorem isFredholm_toeplitzCompress {Q U V : H →L[ℂ] H} (hQ : IsStarProjection Q) (hQU :
    IsCompactOperator ⇑(Q * U - U * Q)) (hQV : IsCompactOperator ⇑(Q * V - V * Q)) (hVUQ :
    IsCompactOperator ⇑((V * U - 1) * Q)) (hUVQ : IsCompactOperator ⇑((U * V - 1) * Q)) : IsFredholm
    (toeplitzCompress Q U) := by
  let _ := completeSpace_range_of_isStarProjection Q hQ
  exact .of_isCompactOperator_comp_sub_one (isCompactOperator_toeplitzCompress_comp_sub_one
    hQ.isIdempotentElem hQU hVUQ) (isCompactOperator_toeplitzCompress_comp_sub_one
    hQ.isIdempotentElem hQV hUVQ)

/-- Multiplicative index additivity of $T_Q(U_1 U_2)$ when $[Q, U_2]$ is compact. -/
theorem index_toeplitzCompress_mul {Q U₁ U₂ : H →L[ℂ] H} (hQ : IsStarProjection Q) (hF₁ : IsFredholm
    (toeplitzCompress Q U₁)) (hF₂ : IsFredholm (toeplitzCompress Q U₂)) (hQU₂ : IsCompactOperator
    ⇑(Q * U₂ - U₂ * Q)) : index (toeplitzCompress Q (U₁ * U₂)) = index (toeplitzCompress Q U₁) +
    index (toeplitzCompress Q U₂) := by
  let _ := completeSpace_range_of_isStarProjection Q hQ
  have hrw : toeplitzCompress Q (U₁ * U₂) = (toeplitzCompress Q U₁ ∘L toeplitzCompress Q U₂) +
    (toeplitzCompress Q (U₁ * U₂) - toeplitzCompress Q U₁ ∘L toeplitzCompress Q U₂) := by abel
  rw [hrw, index_add_of_isCompactOperator (hF₁.comp hF₂)
    (isCompactOperator_toeplitzCompress_mul_sub_comp hQ.isIdempotentElem hQU₂)]
  simpa only [index_def, toLinearMap_comp] using hF₁.index_comp hF₂

/-- For an orthogonal projection $Q$, the Hilbert-space adjoint of $T_Q(U)$ is $T_Q(U^*)$. -/
theorem adjoint_toeplitzCompress (Q U : H →L[ℂ] H) (hQ : IsStarProjection Q) :
    let _ : CompleteSpace (LinearMap.range (Q : H →ₗ[ℂ] H)) :=
      completeSpace_range_of_isStarProjection Q hQ;
    (toeplitzCompress Q U)† = toeplitzCompress Q (star U) := by
  intro _; symm; rw [eq_adjoint_iff]; intro x y
  simp only [Submodule.coe_inner, coe_toeplitzCompress_apply]
  rw [← adjoint_inner_right Q, ← adjoint_inner_left Q, hQ.isSelfAdjoint.adjoint_eq,
    IsIdempotentElem.apply_coe_range hQ.isIdempotentElem x,
    IsIdempotentElem.apply_coe_range hQ.isIdempotentElem y, star_eq_adjoint, adjoint_inner_left]

/-- Adjoint negation $\mathrm{ind}(T_Q(U^*)) = -\mathrm{ind}(T_Q(U))$ for projection $Q = Q^*$. -/
theorem index_toeplitzCompress_star {Q U : H →L[ℂ] H} (hQ : IsStarProjection Q)
    (hF : IsFredholm (toeplitzCompress Q U)) :
    index (toeplitzCompress Q (star U)) = -index (toeplitzCompress Q U) := by
  let _ := completeSpace_range_of_isStarProjection Q hQ
  rw [← adjoint_toeplitzCompress Q U hQ]; exact index_adjoint (toeplitzCompress Q U) hF

/-- Perturbing $U$ by a compact operator $K$ leaves $\mathrm{ind}(T_Q(U))$ unchanged. -/
theorem index_toeplitzCompress_add_of_isCompactOperator {Q U K : H →L[ℂ] H} (hQ : IsStarProjection
    Q) (hF : IsFredholm (toeplitzCompress Q U)) (hK : IsCompactOperator ⇑K) : index
    (toeplitzCompress Q (U + K)) = index (toeplitzCompress Q U) := by
  let _ := completeSpace_range_of_isStarProjection Q hQ; rw [toeplitzCompress_add]
  exact index_add_of_isCompactOperator hF (isCompactOperator_toeplitzCompress hQ.isIdempotentElem
    hK)

/-- Connectedness invariance of $\mathrm{ind}(T_Q(U_x))$ for continuous families over $X$. -/
theorem index_toeplitzCompress_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) {U : X → H →L[ℂ] H} (hcont :
    Continuous U) (hFred : ∀ x, IsFredholm (toeplitzCompress Q (U x))) (x y : X) : index
    (toeplitzCompress Q (U x)) = index (toeplitzCompress Q (U y)) := by
  let _ := completeSpace_range_of_isStarProjection Q hQ
  exact Continuous.index_eq_of_preconnectedSpace ((continuous_toeplitzCompress Q).comp hcont) hFred
    x y

end Complete

end ContinuousLinearMap

/-! ### 2. Odd Fredholm Module Toeplitz and Unitary Index Pairings -/

namespace TauCeti.FredholmModule

section NonUnital

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The representation of a Fredholm module maps self-adjoint projections to projections. -/
theorem isStarProjection_rep (M : FredholmModule A H) {p : A} (hp : IsStarProjection p) :
    IsStarProjection (M.rep p) := hp.map M.rep

/-- Odd Toeplitz operator $T_p(\pi, F) = T_{\pi(p)}\bigl(\frac{1}{2}(F + 1)\bigr)$. -/
def oddToeplitz (M : FredholmModule A H) (p : A) : LinearMap.range (M.rep p : H →ₗ[ℂ] H) →L[ℂ]
  LinearMap.range (M.rep p : H →ₗ[ℂ] H) := ContinuousLinearMap.toeplitzCompress (M.rep p) ((2 : ℂ)⁻¹
  • (M.operator + 1))

theorem oddToeplitz_def (M : FredholmModule A H) (p : A) : M.oddToeplitz p =
  ContinuousLinearMap.toeplitzCompress (M.rep p) ((2 : ℂ)⁻¹ • (M.operator + 1)) := (rfl)

@[simp, grind =] theorem coe_oddToeplitz_apply (M : FredholmModule A H) (p : A)
    (x : LinearMap.range (M.rep p : H →ₗ[ℂ] H)) :
    (M.oddToeplitz p x : H) = M.rep p ((2 : ℂ)⁻¹ • (M.operator x + x)) := by simp [oddToeplitz_def]

/-- Odd projection index pairing $\mathrm{ind}(T_p(\pi, F)) \in \mathbb{Z}$. -/
def oddIndexPairing (M : FredholmModule A H) (p : A) : ℤ :=
  ContinuousLinearMap.index (M.oddToeplitz p)

theorem oddIndexPairing_def (M : FredholmModule A H) (p : A) :
    M.oddIndexPairing p = ContinuousLinearMap.index (M.oddToeplitz p) := (rfl)

/-- The odd Toeplitz operator at a self-adjoint projection `p` is self-adjoint. -/
theorem isSelfAdjoint_oddToeplitz (M : FredholmModule A H) {p : A} (hp : IsStarProjection p) :
    let _ : CompleteSpace (LinearMap.range (M.rep p : H →ₗ[ℂ] H)) :=
      ContinuousLinearMap.completeSpace_range_of_isStarProjection _ (M.isStarProjection_rep hp);
    IsSelfAdjoint (M.oddToeplitz p) := by
  intro _
  rw [ContinuousLinearMap.isSelfAdjoint_iff', oddToeplitz_def,
    ContinuousLinearMap.adjoint_toeplitzCompress _ _ (M.isStarProjection_rep hp)]
  congr 1; simp [star_smul, M.star_operator]

/-- Whenever $T_p(\pi, F)$ at a self-adjoint projection $p \in A$ is Fredholm, its index is $0$. -/
theorem oddIndexPairing_eq_zero (M : FredholmModule A H) {p : A} (hp : IsStarProjection p) (hFred :
    ContinuousLinearMap.IsFredholm (M.oddToeplitz p)) : M.oddIndexPairing p = 0 := by
  let _ := ContinuousLinearMap.completeSpace_range_of_isStarProjection _ (M.isStarProjection_rep hp)
  exact ContinuousLinearMap.index_eq_zero_of_isSelfAdjoint hFred (M.isSelfAdjoint_oddToeplitz hp)

/-- Positive spectral projection $Q_+ = \frac{1}{2}(F + 1)$ of an odd Fredholm module. -/
def posSymmetryProj (M : FredholmModule A H) : H →L[ℂ] H := (2 : ℂ)⁻¹ • (M.operator + 1)

theorem posSymmetryProj_def (M : FredholmModule A H) :
    M.posSymmetryProj = (2 : ℂ)⁻¹ • (M.operator + 1) := (rfl)

@[simp, grind =] theorem posSymmetryProj_apply (M : FredholmModule A H) (x : H) : M.posSymmetryProj
    x = (2 : ℂ)⁻¹ • (M.operator x + x) := by simp [posSymmetryProj_def]

private lemma isStarProjection_half_add {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) (hsq : T * T = 1) :
    IsStarProjection ((2 : ℂ)⁻¹ • (T + 1)) := by
  refine ⟨?_, by simp [IsSelfAdjoint, star_smul, hsa.star_eq]⟩
  have hmul : (T + 1) * (T + 1) = (2 : ℂ) • (T + 1) := by
    rw [show (T + 1) * (T + 1) = T * T + T + T + 1 by noncomm_ring, hsq]; ext; simp [two_smul]; abel
  simp only [IsIdempotentElem, smul_mul_smul_comm, hmul, smul_smul]; norm_num

/-- When `M.operator` is an involution (`F² = 1`), `posSymmetryProj` is a projection. -/
theorem isStarProjection_posSymmetryProj (M : FredholmModule A H) (hF : M.operator * M.operator = 1)
  : IsStarProjection M.posSymmetryProj := isStarProjection_half_add M.isSelfAdjoint_operator hF

/-- Commutators `[Q_+, π(a)]` with the positive spectral projection are compact. -/
theorem isCompactOperator_posSymmetryProj_commutator (M : FredholmModule A H) (a : A) :
    IsCompactOperator ⇑(M.posSymmetryProj * M.rep a - M.rep a * M.posSymmetryProj) := by
  rw [show M.posSymmetryProj * M.rep a - M.rep a * M.posSymmetryProj =
      (2 : ℂ)⁻¹ • (M.operator * M.rep a - M.rep a * M.operator) by
    simp only [posSymmetryProj_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1; ext; simp [add_mul, mul_add], FunLike.coe_smul]
  exact (M.isCompactOperator_commutator a).smul _

end NonUnital

section Unital

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Odd unitary Toeplitz operator $T_u^{\mathrm{unit}}(\pi, F) = T_{Q_+}(\pi(u))$. -/
def unitaryToeplitz (M : FredholmModule A H) (u : A) : LinearMap.range (M.posSymmetryProj : H →ₗ[ℂ]
  H) →L[ℂ] LinearMap.range (M.posSymmetryProj : H →ₗ[ℂ] H) := ContinuousLinearMap.toeplitzCompress
  M.posSymmetryProj (M.rep u)

theorem unitaryToeplitz_def (M : FredholmModule A H) (u : A) : M.unitaryToeplitz u =
  ContinuousLinearMap.toeplitzCompress M.posSymmetryProj (M.rep u) := (rfl)

@[simp, grind =] theorem coe_unitaryToeplitz_apply (M : FredholmModule A H) (u : A) (x :
  LinearMap.range (M.posSymmetryProj : H →ₗ[ℂ] H)) : (M.unitaryToeplitz u x : H) = M.posSymmetryProj
  (M.rep u x) := (rfl)

/-- Odd unitary Fredholm index pairing $\mathrm{ind}(T_u^{\mathrm{unit}}(\pi, F))$. -/
def unitaryIndexPairing (M : FredholmModule A H) (u : A) : ℤ := ContinuousLinearMap.index
  (M.unitaryToeplitz u)

theorem unitaryIndexPairing_def (M : FredholmModule A H) (u : A) : M.unitaryIndexPairing u =
  ContinuousLinearMap.index (M.unitaryToeplitz u) := (rfl)

/-- Unitary Toeplitz Fredholmness for $u \in \mathcal{U}(A)$ when $F^2 = 1$ and $\pi(1) = 1$. -/
theorem isFredholm_unitaryToeplitz (M : FredholmModule A H) (hF : M.operator * M.operator = 1) (h1 :
    M.rep 1 = 1) (u : unitary A) : ContinuousLinearMap.IsFredholm (M.unitaryToeplitz (u : A)) := by
  refine ContinuousLinearMap.isFredholm_toeplitzCompress (V := M.rep (star (u : A)))
    (M.isStarProjection_posSymmetryProj hF) (M.isCompactOperator_posSymmetryProj_commutator _)
    (M.isCompactOperator_posSymmetryProj_commutator _) ?_ ?_
  · rw [← map_mul, Unitary.star_mul_self_of_mem u.property, h1, sub_self, zero_mul]
    exact isCompactOperator_zero
  · rw [← map_mul, Unitary.mul_star_self_of_mem u.property, h1, sub_self, zero_mul]
    exact isCompactOperator_zero

/-- Multiplicativity of the odd unitary index pairing on $\mathcal{U}(A)$. -/
theorem unitaryIndexPairing_mul (M : FredholmModule A H) (hF : M.operator * M.operator = 1) (h1 :
    M.rep 1 = 1) (u v : unitary A) : M.unitaryIndexPairing ((u * v : unitary A) : A) =
    M.unitaryIndexPairing (u : A) + M.unitaryIndexPairing (v : A) := by
  simp only [unitaryIndexPairing_def, unitaryToeplitz_def, Submonoid.coe_mul, map_mul]
  exact ContinuousLinearMap.index_toeplitzCompress_mul (M.isStarProjection_posSymmetryProj hF)
    (M.isFredholm_unitaryToeplitz hF h1 u) (M.isFredholm_unitaryToeplitz hF h1 v)
    (M.isCompactOperator_posSymmetryProj_commutator (v : A))

/-- Vanishing of the odd unitary index pairing at $1 \in A$. -/
@[simp] theorem unitaryIndexPairing_one (M : FredholmModule A H) (hF : M.operator * M.operator = 1)
    (h1 : M.rep 1 = 1) : M.unitaryIndexPairing 1 = 0 := by
  let _ := ContinuousLinearMap.completeSpace_range_of_isStarProjection M.posSymmetryProj
    (M.isStarProjection_posSymmetryProj hF)
  rw [unitaryIndexPairing_def, unitaryToeplitz_def, h1,
    ContinuousLinearMap.toeplitzCompress_one_of_isIdempotentElem (M.isStarProjection_posSymmetryProj
    hF).isIdempotentElem]
  exact ContinuousLinearMap.index_id

/-- Inversion/adjoint negation of the odd unitary index pairing on $\mathcal{U}(A)$. -/
theorem unitaryIndexPairing_star (M : FredholmModule A H) (hF : M.operator * M.operator = 1) (h1 :
    M.rep 1 = 1) (u : unitary A) : M.unitaryIndexPairing (star (u : A)) = -M.unitaryIndexPairing (u
    : A) := by
  rw [unitaryIndexPairing_def, unitaryIndexPairing_def, unitaryToeplitz_def, unitaryToeplitz_def,
    map_star]
  exact ContinuousLinearMap.index_toeplitzCompress_star (M.isStarProjection_posSymmetryProj hF)
    (M.isFredholm_unitaryToeplitz hF h1 u)

/-- Group homomorphism $\mathrm{Additive}(\mathcal{U}(A)) \to+ \mathbb{Z}$ from unitary Toeplitz. -/
def unitaryIndexPairingHom (M : FredholmModule A H) (hF : M.operator * M.operator = 1) (h1 : M.rep 1
    = 1) : Additive (unitary A) →+ ℤ where
  toFun u := M.unitaryIndexPairing (u.toMul : A)
  map_zero' := M.unitaryIndexPairing_one hF h1
  map_add' u v := M.unitaryIndexPairing_mul hF h1 u.toMul v.toMul

@[simp, grind =] theorem unitaryIndexPairingHom_apply (M : FredholmModule A H) (hF : M.operator *
  M.operator = 1) (h1 : M.rep 1 = 1) (u : unitary A) : M.unitaryIndexPairingHom hF h1
  (Additive.ofMul u) = M.unitaryIndexPairing (u : A) := (rfl)

/-- Connectedness invariance of the odd unitary index pairing along maps into $\mathcal{U}(A)$. -/
theorem unitaryIndexPairing_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [TopologicalSpace A] (M : FredholmModule A H)
    (hF : M.operator * M.operator = 1) (h1 : M.rep 1 = 1) (hπ : Continuous M.rep)
    {u : X → unitary A} (hu : Continuous u) (x y : X) :
    M.unitaryIndexPairing (u x : A) = M.unitaryIndexPairing (u y : A) :=
  ContinuousLinearMap.index_toeplitzCompress_eq_of_preconnectedSpace
    (M.isStarProjection_posSymmetryProj hF) (hπ.comp (continuous_subtypeVal.comp hu))
    (fun z ↦ M.isFredholm_unitaryToeplitz hF h1 (u z)) x y

/-- Connected-component constancy of the odd unitary index pairing on $\mathcal{U}(A)$. -/
theorem unitaryIndexPairing_eq_of_mem_connectedComponent [TopologicalSpace A]
    (M : FredholmModule A H) (hF : M.operator * M.operator = 1) (h1 : M.rep 1 = 1)
    (hπ : Continuous M.rep) {u v : unitary A} (hv : v ∈ connectedComponent u) :
    M.unitaryIndexPairing (v : A) = M.unitaryIndexPairing (u : A) := by
  let _ : PreconnectedSpace (connectedComponent u) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponent
  exact M.unitaryIndexPairing_eq_of_preconnectedSpace hF h1 hπ continuous_subtypeVal
    ⟨v, hv⟩ ⟨u, mem_connectedComponent⟩

end Unital

end TauCeti.FredholmModule
