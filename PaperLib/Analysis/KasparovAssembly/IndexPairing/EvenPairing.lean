module

public import Mathlib.Analysis.CStarAlgebra.Projection
public import TauCeti.Algebra.Star.PartialIsometry
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.NoncommutativeGeometry.FredholmModule.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Even Chiral Off-Diagonal Fredholm Index Pairing

Even chiral off-diagonal Fredholm index pairing $D_p^+(\pi, F, \gamma)$ for Connes' even Fredholm
modules (`TauCeti.EvenFredholmModule`), establishing adjoint duality $(D_p^+)^\dagger = D_p^-$,
two-sided compact parametrices and Fredholmness, degenerate invertibility and vanishing, unitary
conjugation and grading-odd compact perturbation invariance, orthogonal projection additivity,
partial-isometry and Sz.-Nagy close-projection invariance, and norm-path homotopy invariance.

## Main declarations
- `TauCeti.EvenFredholmModule.posGradingProj`, `TauCeti.EvenFredholmModule.negGradingProj`,
  `TauCeti.EvenFredholmModule.repPosProj`, `TauCeti.EvenFredholmModule.repNegProj`,
  `TauCeti.EvenFredholmModule.posSubspace`, `TauCeti.EvenFredholmModule.negSubspace`,
  `TauCeti.EvenFredholmModule.chiralPlus`, `TauCeti.EvenFredholmModule.chiralMinus`,
  `TauCeti.EvenFredholmModule.evenIndexPairing`
- `TauCeti.EvenFredholmModule.adjoint_chiralPlus`,
  `TauCeti.EvenFredholmModule.isFredholm_chiralPlus`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_eq_zero_of_degenerate`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_conj`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_perturb`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_add_of_mul_eq_zero`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_eq_of_partialIsometry`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_eq_of_isPartialIsometry`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_eq_of_norm_rep_sub_lt_one`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_eq_of_norm_sub_lt_one`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_eq_of_preconnectedSpace`,
  `TauCeti.EvenFredholmModule.evenIndexPairing_path_eq`
-/

public section
noncomputable section

open scoped InnerProduct InnerProductSpace CStarAlgebra

namespace TauCeti.EvenFredholmModule

open ContinuousLinearMap

private theorem isCompactOperator_proj_sandwich {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : Submodule ℂ H) {Q K : H →L[ℂ] H}
    (hQ : IsIdempotentElem Q) (hK : IsCompactOperator ⇑K) :
    IsCompactOperator ⇑((Q.codRestrict (LinearMap.range (Q : H →ₗ[ℂ] H)) (fun x ↦ ⟨x, rfl⟩)).comp
      (K.comp U.subtypeL)) :=
  ((hK.comp_clm U.subtypeL).clm_comp Q).codRestrict _ (IsIdempotentElem.isClosed_range hQ)

private lemma isStarProjection_half_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hsa : IsSelfAdjoint T) (hsq : T * T = 1) :
    IsStarProjection ((2 : ℂ)⁻¹ • (T + 1)) := by
  refine ⟨?_, by simp [IsSelfAdjoint, star_smul, hsa.star_eq]⟩
  have hmul : (T + 1) * (T + 1) = (2 : ℂ) • (T + 1) := by
    rw [show (T + 1) * (T + 1) = T * T + T + T + 1 by noncomm_ring, hsq]; ext; simp [two_smul]; abel
  simp only [IsIdempotentElem, smul_mul_smul_comm, hmul, smul_smul]; norm_num

private def orthoRangeEquiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {R P Q : H →L[ℂ] H}
    (hR : R = P + Q) (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hPQ : P * Q = 0)
    (hQP : Q * P = 0) : LinearMap.range (R : H →ₗ[ℂ] H) ≃L[ℂ]
      LinearMap.range (P : H →ₗ[ℂ] H) × LinearMap.range (Q : H →ₗ[ℂ] H) :=
  let RP := LinearMap.range (P : H →ₗ[ℂ] H); let RQ := LinearMap.range (Q : H →ₗ[ℂ] H)
  let RR := LinearMap.range (R : H →ₗ[ℂ] H)
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((P.codRestrict RP (fun x ↦ ⟨x, rfl⟩)).comp RR.subtypeL).prod
      ((Q.codRestrict RQ (fun x ↦ ⟨x, rfl⟩)).comp RR.subtypeL))
    ((R.codRestrict RR (fun x ↦ ⟨x, rfl⟩)).comp (RP.subtypeL.coprod RQ.subtypeL))
    (ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
      have hPx := IsIdempotentElem.apply_coe_range hP x
      have hQy := IsIdempotentElem.apply_coe_range hQ y
      have hPy : P (y : H) = 0 := by rw [← hQy, ← mul_apply_eq_comp, hPQ, zero_apply]
      have hQx : Q (x : H) = 0 := by rw [← hPx, ← mul_apply_eq_comp, hQP, zero_apply]
      have hsum : R ((x : H) + (y : H)) = (x : H) + (y : H) := by
        rw [hR]; simp only [map_add, add_apply, hPx, hQx, hPy, hQy, add_zero, zero_add]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change P (R ((x : H) + (y : H))) = (x : H); rw [hsum, map_add, hPx, hPy, add_zero]
      · change Q (R ((x : H) + (y : H))) = (y : H); rw [hsum, map_add, hQx, hQy, zero_add])
    (ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
      have hR_idem : IsIdempotentElem R := hR ▸ hP.add hQ (by rw [hPQ, hQP, add_zero])
      have hRz : P (z : H) + Q (z : H) = (z : H) := by
        simpa only [hR, add_apply] using IsIdempotentElem.apply_coe_range hR_idem z
      change R (P (z : H) + Q (z : H)) = (z : H)
      rw [hRz, IsIdempotentElem.apply_coe_range hR_idem z])

private lemma coe_orthoRangeEquiv_fst {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R P Q : H →L[ℂ] H} (hR : R = P + Q) (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (z : LinearMap.range (R : H →ₗ[ℂ] H)) :
    ((orthoRangeEquiv hR hP hQ hPQ hQP z).1 : H) = P z := (rfl)

private lemma coe_orthoRangeEquiv_snd {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {R P Q : H →L[ℂ] H} (hR : R = P + Q) (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (z : LinearMap.range (R : H →ₗ[ℂ] H)) :
    ((orthoRangeEquiv hR hP hQ hPQ hQP z).2 : H) = Q z := (rfl)

private def rangeEquivOfMutualInverse {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] (P : H →L[ℂ] H) (Q : H' →L[ℂ] H') (W : H →L[ℂ] H')
    (W' : H' →L[ℂ] H) (hWP : ∀ x : LinearMap.range (P : H →ₗ[ℂ] H), W x ∈
      LinearMap.range (Q : H' →ₗ[ℂ] H')) (hW'Q : ∀ y : LinearMap.range (Q : H' →ₗ[ℂ] H'), W' y ∈
      LinearMap.range (P : H →ₗ[ℂ] H)) (hleft : ∀ x : LinearMap.range (P : H →ₗ[ℂ] H), W' (W x) = x)
    (hright : ∀ y : LinearMap.range (Q : H' →ₗ[ℂ] H'), W (W' y) = y) :
    LinearMap.range (P : H →ₗ[ℂ] H) ≃L[ℂ] LinearMap.range (Q : H' →ₗ[ℂ] H') :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((W.comp (LinearMap.range (P : H →ₗ[ℂ] H)).subtypeL).codRestrict _ hWP)
    ((W'.comp (LinearMap.range (Q : H' →ₗ[ℂ] H')).subtypeL).codRestrict _ hW'Q)
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (hright y))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (hleft x))

@[local simp] private lemma coe_rangeEquivOfMutualInverse_apply {H H' : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H'] [NormedSpace ℂ H']
    {P : H →L[ℂ] H} {Q : H' →L[ℂ] H'}
    {W : H →L[ℂ] H'} {W' : H' →L[ℂ] H} {hWP hW'Q hleft hright}
    (x : LinearMap.range (P : H →ₗ[ℂ] H)) :
    (rangeEquivOfMutualInverse P Q W W' hWP hW'Q hleft hright x : H') = W x := (rfl)

private def rangeEquivOfIntertwining {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P Q W W' : H →L[ℂ] H} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hW : Q * W = W * P) (hW' : P * W' = W' * Q)
    (hleft : W' * W * P = P) (hright : W * W' * Q = Q) :
    LinearMap.range (P : H →ₗ[ℂ] H) ≃L[ℂ] LinearMap.range (Q : H →ₗ[ℂ] H) :=
  rangeEquivOfMutualInverse P Q W W' (fun x ↦ ⟨W x, by
      simpa only [coe_coe, ← mul_apply_eq_comp, hW] using
        congrArg W (IsIdempotentElem.apply_coe_range hP x)⟩)
    (fun y ↦ ⟨W' y, by
      simpa only [coe_coe, ← mul_apply_eq_comp, hW'] using
        congrArg W' (IsIdempotentElem.apply_coe_range hQ y)⟩)
    (fun x ↦ by
      have hx := IsIdempotentElem.apply_coe_range hP x
      simpa only [mul_apply_eq_comp, hx] using DFunLike.congr_fun hleft (x : H))
    (fun y ↦ by
      have hy := IsIdempotentElem.apply_coe_range hQ y
      simpa only [mul_apply_eq_comp, hy] using DFunLike.congr_fun hright (y : H))

private lemma coe_rangeEquivOfIntertwining_apply {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℂ H] {P Q W W' : H →L[ℂ] H} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) (hW :
  Q * W = W * P) (hW' : P * W' = W' * Q) (hleft : W' * W * P = P) (hright : W * W' * Q = Q) (x :
  LinearMap.range (P : H →ₗ[ℂ] H)) : (rangeEquivOfIntertwining hP hQ hW hW' hleft hright x : H) = W
  x := (rfl)

private lemma index_eq_of_intertwining {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    [CompleteSpace F₂] {T₁ : E₁ →L[ℂ] F₁} {T₂ : E₂ →L[ℂ] F₂} (hT₁ : IsFredholm T₁)
    (e₁ : E₁ ≃L[ℂ] E₂) (e₂ : F₁ ≃L[ℂ] F₂)
    (hK : IsCompactOperator ⇑(T₂.comp (e₁ : E₁ →L[ℂ] E₂) - (e₂ : F₁ →L[ℂ] F₂).comp T₁)) :
    index T₁ = index T₂ := by
  have hrw : T₂.comp (e₁ : E₁ →L[ℂ] E₂) = (e₂ : F₁ →L[ℂ] F₂).comp T₁ + (T₂.comp (e₁ : E₁ →L[ℂ] E₂) -
    (e₂ : F₁ →L[ℂ] F₂).comp T₁) := by abel
  have hidx := index_add_of_isCompactOperator (hT₁.equiv_comp e₂) hK
  rw [← hrw, index_comp_equiv, index_equiv_comp] at hidx; exact hidx.symm

private lemma chiral_defect_identity {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P F G₁ G₂ : H →L[ℂ] H} (hP : P * P = P) (hG₁ : G₁ * G₁ = G₁) (hc₁ : G₁ * P = P * G₁)
    (hFG : G₂ * F = F * G₁) : (P * G₁) * F * (P * G₂) * F * (P * G₁) - P * G₁ =
      (P * G₁) * (-(F * (F * P - P * F) * P) + (F * F - 1) * P) * G₁ := by
  have hstep1 : (P * G₂) * F * (P * G₁) = P * F * P * G₁ := by
    calc (P * G₂) * F * (P * G₁) = P * F * (G₁ * P) * G₁ := by
          rw [mul_assoc P G₂ F, hFG]; simp only [mul_assoc]
      _ = P * F * P * G₁ := by rw [hc₁, mul_assoc, mul_assoc P G₁ G₁, hG₁]; simp only [mul_assoc]
  have hstep2 : (P * G₁) * P * G₁ = P * G₁ := by
    rw [mul_assoc P G₁ P, hc₁, ← mul_assoc P P, hP, mul_assoc, hG₁]
  have hcore : F * P * F * P - P = -(F * (F * P - P * F) * P) + (F * F - 1) * P := by
    rw [show F * P * F * P - P = -(F * (F * P - P * F) * P) + F * F * (P * P) - P by noncomm_ring,
      hP]; noncomm_ring
  calc (P * G₁) * F * (P * G₂) * F * (P * G₁) - P * G₁
      = (P * G₁) * F * ((P * G₂) * F * (P * G₁)) - (P * G₁) * P * G₁ := by
        rw [hstep2]; simp only [mul_assoc]
    _ = (P * G₁) * (-(F * (F * P - P * F) * P) + (F * F - 1) * P) * G₁ := by
        rw [hstep1, ← hcore]; noncomm_ring

section Basic

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive grading eigenprojection $\Gamma_+ = \frac{1}{2}(1 + \gamma)$ on $H$. -/
def posGradingProj (M : EvenFredholmModule A H) : H →L[ℂ] H := (2 : ℂ)⁻¹ • (1 + M.grading)

theorem posGradingProj_def (M : EvenFredholmModule A H) :
    M.posGradingProj = (2 : ℂ)⁻¹ • (1 + M.grading) := (rfl)

@[simp, grind =] theorem posGradingProj_apply (M : EvenFredholmModule A H) (x : H) :
    M.posGradingProj x = (2 : ℂ)⁻¹ • (x + M.grading x) := by simp [posGradingProj_def]

/-- Negative grading eigenprojection $\Gamma_- = \frac{1}{2}(1 - \gamma)$ on $H$. -/
def negGradingProj (M : EvenFredholmModule A H) : H →L[ℂ] H := (2 : ℂ)⁻¹ • (1 - M.grading)

theorem negGradingProj_def (M : EvenFredholmModule A H) :
    M.negGradingProj = (2 : ℂ)⁻¹ • (1 - M.grading) := (rfl)

@[simp, grind =] theorem negGradingProj_apply (M : EvenFredholmModule A H) (x : H) :
    M.negGradingProj x = (2 : ℂ)⁻¹ • (x - M.grading x) := by simp [negGradingProj_def]

/-- The positive grading eigenprojection `M.posGradingProj` is a self-adjoint projection. -/
theorem isStarProjection_posGradingProj (M : EvenFredholmModule A H) :
    IsStarProjection M.posGradingProj := by
  rw [posGradingProj_def, add_comm]
  exact isStarProjection_half_add M.isSelfAdjoint_grading M.grading_mul_grading

/-- The negative grading eigenprojection `M.negGradingProj` is a self-adjoint projection. -/
theorem isStarProjection_negGradingProj (M : EvenFredholmModule A H) :
    IsStarProjection M.negGradingProj := by
  rw [negGradingProj_def, sub_eq_neg_add]; exact isStarProjection_half_add
    M.isSelfAdjoint_grading.neg (by rw [neg_mul_neg, M.grading_mul_grading])

/-- `M.posGradingProj` commutes with the representation `M.rep a`. -/
theorem commute_posGradingProj_rep (M : EvenFredholmModule A H) (a : A) : Commute M.posGradingProj
  (M.rep a) := ((Commute.one_left (M.rep a)).add_left (M.commute_grading_rep a)).smul_left _

/-- `M.negGradingProj` commutes with the representation `M.rep a`. -/
theorem commute_negGradingProj_rep (M : EvenFredholmModule A H) (a : A) : Commute M.negGradingProj
  (M.rep a) := ((Commute.one_left (M.rep a)).sub_left (M.commute_grading_rep a)).smul_left _

/-- Any grading-odd operator intertwines `M.posGradingProj` and `M.negGradingProj`. -/
theorem negGradingProj_mul_of_anticommute (M : EvenFredholmModule A H) {T : H →L[ℂ] H} (hT :
    M.grading * T = -(T * M.grading)) : M.negGradingProj * T = T * M.posGradingProj := by
  simp only [negGradingProj_def, posGradingProj_def, smul_mul_assoc, mul_smul_comm, sub_mul,
    mul_add, one_mul, mul_one, hT, sub_neg_eq_add]

/-- Any grading-odd operator intertwines `M.negGradingProj` and `M.posGradingProj`. -/
theorem posGradingProj_mul_of_anticommute (M : EvenFredholmModule A H) {T : H →L[ℂ] H} (hT :
    M.grading * T = -(T * M.grading)) : M.posGradingProj * T = T * M.negGradingProj := by
  simp only [negGradingProj_def, posGradingProj_def, smul_mul_assoc, mul_smul_comm, add_mul,
    mul_sub, one_mul, mul_one, hT, ← sub_eq_add_neg]

/-- `M.operator` intertwines `M.posGradingProj` and `M.negGradingProj`. -/
theorem negGradingProj_mul_operator (M : EvenFredholmModule A H) : M.negGradingProj * M.operator =
  M.operator * M.posGradingProj := M.negGradingProj_mul_of_anticommute M.grading_mul_operator

/-- `M.operator` intertwines `M.negGradingProj` and `M.posGradingProj`. -/
theorem posGradingProj_mul_operator (M : EvenFredholmModule A H) : M.posGradingProj * M.operator =
  M.operator * M.negGradingProj := M.posGradingProj_mul_of_anticommute M.grading_mul_operator

/-- Positive graded projection $P_+ = \pi(p) \Gamma_+$ on $H$ for $p \in A$. -/
def repPosProj (M : EvenFredholmModule A H) (p : A) : H →L[ℂ] H := M.rep p * M.posGradingProj

theorem repPosProj_def (M : EvenFredholmModule A H) (p : A) :
    M.repPosProj p = M.rep p * M.posGradingProj := (rfl)

@[simp, grind =] theorem repPosProj_apply (M : EvenFredholmModule A H) (p : A) (x : H) :
    M.repPosProj p x = M.rep p (M.posGradingProj x) := (rfl)

/-- Negative graded projection $P_- = \pi(p) \Gamma_-$ on $H$ for $p \in A$. -/
def repNegProj (M : EvenFredholmModule A H) (p : A) : H →L[ℂ] H := M.rep p * M.negGradingProj

theorem repNegProj_def (M : EvenFredholmModule A H) (p : A) :
    M.repNegProj p = M.rep p * M.negGradingProj := (rfl)

@[simp, grind =] theorem repNegProj_apply (M : EvenFredholmModule A H) (p : A) (x : H) :
    M.repNegProj p x = M.rep p (M.negGradingProj x) := (rfl)

/-- Positive graded subspace $\mathcal{H}_{p, +} = \mathrm{ran}\,P_+ \subseteq H$. -/
abbrev posSubspace (M : EvenFredholmModule A H) (p : A) : Submodule ℂ H :=
  LinearMap.range (M.repPosProj p : H →ₗ[ℂ] H)

/-- Negative graded subspace $\mathcal{H}_{p, -} = \mathrm{ran}\,P_- \subseteq H$. -/
abbrev negSubspace (M : EvenFredholmModule A H) (p : A) : Submodule ℂ H :=
  LinearMap.range (M.repNegProj p : H →ₗ[ℂ] H)

/-- Positive chiral operator $D_p^+(\pi, F, \gamma) : \mathcal{H}_{p, +} \to \mathcal{H}_{p, -}$. -/
def chiralPlus (M : EvenFredholmModule A H) (p : A) : M.posSubspace p →L[ℂ] M.negSubspace p :=
  ((M.repNegProj p).codRestrict (M.negSubspace p) (fun x ↦ ⟨x, rfl⟩)).comp (M.operator.comp
  (M.posSubspace p).subtypeL)

theorem chiralPlus_def (M : EvenFredholmModule A H) (p : A) : M.chiralPlus p = ((M.repNegProj
  p).codRestrict (M.negSubspace p) (fun x ↦ ⟨x, rfl⟩)).comp (M.operator.comp (M.posSubspace
  p).subtypeL) := (rfl)

@[simp, grind =] theorem coe_chiralPlus_apply (M : EvenFredholmModule A H) (p : A) (x :
  M.posSubspace p) : (M.chiralPlus p x : H) = M.repNegProj p (M.operator x) := (rfl)

/-- Negative chiral parametrix $D_p^- : \mathcal{H}_{p, -} \to \mathcal{H}_{p, +}$. -/
def chiralMinus (M : EvenFredholmModule A H) (p : A) : M.negSubspace p →L[ℂ] M.posSubspace p :=
  ((M.repPosProj p).codRestrict (M.posSubspace p) (fun x ↦ ⟨x, rfl⟩)).comp (M.operator.comp
  (M.negSubspace p).subtypeL)

theorem chiralMinus_def (M : EvenFredholmModule A H) (p : A) : M.chiralMinus p = ((M.repPosProj
  p).codRestrict (M.posSubspace p) (fun x ↦ ⟨x, rfl⟩)).comp (M.operator.comp (M.negSubspace
  p).subtypeL) := (rfl)

@[simp, grind =] theorem coe_chiralMinus_apply (M : EvenFredholmModule A H) (p : A) (x :
  M.negSubspace p) : (M.chiralMinus p x : H) = M.repPosProj p (M.operator x) := (rfl)

/-- Even chiral index pairing $\mathrm{ind}(D_p^+(\pi, F, \gamma)) \in \mathbb{Z}$. -/
def evenIndexPairing (M : EvenFredholmModule A H) (p : A) : ℤ := index (M.chiralPlus p)

theorem evenIndexPairing_def (M : EvenFredholmModule A H) (p : A) :
    M.evenIndexPairing p = index (M.chiralPlus p) := (rfl)

/-- For a self-adjoint projection `p`, `M.repPosProj p` is a self-adjoint projection. -/
theorem isStarProjection_repPosProj (M : EvenFredholmModule A H) {p : A} (hp : IsStarProjection p) :
    IsStarProjection (M.repPosProj p) :=
  (hp.map M.rep).mul M.isStarProjection_posGradingProj
    (M.commute_posGradingProj_rep p).symm

/-- For a self-adjoint projection `p`, `M.repNegProj p` is a self-adjoint projection. -/
theorem isStarProjection_repNegProj (M : EvenFredholmModule A H) {p : A} (hp : IsStarProjection p) :
    IsStarProjection (M.repNegProj p) :=
  (hp.map M.rep).mul M.isStarProjection_negGradingProj
    (M.commute_negGradingProj_rep p).symm

/-- The positive graded subspace `M.posSubspace p` is complete for any projection `p`. -/
theorem completeSpace_posSubspace (M : EvenFredholmModule A H) {p : A} (hp : IsStarProjection p) :
    CompleteSpace (M.posSubspace p) :=
  (M.isStarProjection_repPosProj hp).isIdempotentElem.completeSpace_range

/-- The negative graded subspace `M.negSubspace p` is complete for any projection `p`. -/
theorem completeSpace_negSubspace (M : EvenFredholmModule A H) {p : A} (hp : IsStarProjection p) :
    CompleteSpace (M.negSubspace p) :=
  (M.isStarProjection_repNegProj hp).isIdempotentElem.completeSpace_range

/-- Adjoint duality $(D_p^+)^\dagger = D_p^-$ for any self-adjoint projection $p \in A$. -/
theorem adjoint_chiralPlus (M : EvenFredholmModule A H) {p : A} (hp : IsStarProjection p) :
    let _ : CompleteSpace (M.posSubspace p) := M.completeSpace_posSubspace hp;
    let _ : CompleteSpace (M.negSubspace p) := M.completeSpace_negSubspace hp;
    (M.chiralPlus p)† = M.chiralMinus p := by
  intro _ _; symm; rw [eq_adjoint_iff]; intro y x
  simp only [Submodule.coe_inner, coe_chiralMinus_apply, coe_chiralPlus_apply]
  rw [← adjoint_inner_right (M.repPosProj p),
    (M.isStarProjection_repPosProj hp).isSelfAdjoint.adjoint_eq,
    ← adjoint_inner_left (M.repNegProj p),
    (M.isStarProjection_repNegProj hp).isSelfAdjoint.adjoint_eq,
    IsIdempotentElem.apply_coe_range (M.isStarProjection_repPosProj hp).isIdempotentElem x,
    IsIdempotentElem.apply_coe_range (M.isStarProjection_repNegProj hp).isIdempotentElem y,
    ← adjoint_inner_right M.operator, M.isSelfAdjoint_operator.adjoint_eq]

private lemma isCompactOperator_chiral_comp_sub_one (M : EvenFredholmModule A H) {p : A} (hp :
    IsStarProjection p) {G₁ G₂ : H →L[ℂ] H} (hG₁ : G₁ * G₁ = G₁) (hc₁ : G₁ * M.rep p = M.rep p * G₁)
    (hFG : G₂ * M.operator = M.operator * G₁) (hP₁ : IsIdempotentElem (M.rep p * G₁))
    {T : LinearMap.range ((M.rep p * G₁ : H →L[ℂ] H) : H →ₗ[ℂ] H) →L[ℂ]
      LinearMap.range ((M.rep p * G₁ : H →L[ℂ] H) : H →ₗ[ℂ] H)}
    (hT : ∀ x, (T x : H) = (M.rep p * G₁) (M.operator ((M.rep p * G₂) (M.operator x)))) :
    IsCompactOperator ⇑(T - 1) := by
  let U := LinearMap.range ((M.rep p * G₁ : H →L[ℂ] H) : H →ₗ[ℂ] H)
  set K : H →L[ℂ] H := (-(M.operator * (M.operator * M.rep p - M.rep p * M.operator) * M.rep p) +
    (M.operator * M.operator - 1) * M.rep p) * G₁
  have heq : T - 1 =
      ((M.rep p * G₁).codRestrict U (fun x ↦ ⟨x, rfl⟩)).comp (K.comp U.subtypeL) := by
    ext x
    have hid := DFunLike.congr_fun
      (chiral_defect_identity (by rw [← map_mul, hp.isIdempotentElem.eq]) hG₁ hc₁ hFG) (x : H)
    have hx : M.rep p (G₁ x) = (x : H) := IsIdempotentElem.apply_coe_range hP₁ x
    simp only [sub_apply, mul_apply_eq_comp] at hid; rw [hx] at hid
    change (T x : H) - (x : H) = (M.rep p * G₁) (K (x : H))
    simpa only [hT, K, mul_apply_eq_comp] using hid
  rw [heq]
  exact isCompactOperator_proj_sandwich U hP₁ ((((((M.isCompactOperator_commutator p).mul_left
    M.operator).mul_right (M.rep p)).neg).add (M.isCompactOperator_mul_self_sub_one_mul
    p)).mul_right _)

/-- Left parametrix remainder $D_p^- \circ D_p^+ - 1$ is compact for projection $p \in A$. -/
theorem isCompactOperator_chiralMinus_comp_chiralPlus_sub_one (M : EvenFredholmModule A H) {p : A}
  (hp : IsStarProjection p) : IsCompactOperator ⇑(M.chiralMinus p ∘L M.chiralPlus p - (1 :
  M.posSubspace p →L[ℂ] M.posSubspace p)) := isCompactOperator_chiral_comp_sub_one M hp
  M.isStarProjection_posGradingProj.isIdempotentElem.eq (M.commute_posGradingProj_rep p).eq
  M.negGradingProj_mul_operator (M.isStarProjection_repPosProj hp).isIdempotentElem (fun _ ↦ rfl)

/-- Right parametrix remainder $D_p^+ \circ D_p^- - 1$ is compact for projection $p \in A$. -/
theorem isCompactOperator_chiralPlus_comp_chiralMinus_sub_one (M : EvenFredholmModule A H) {p : A}
  (hp : IsStarProjection p) : IsCompactOperator ⇑(M.chiralPlus p ∘L M.chiralMinus p - (1 :
  M.negSubspace p →L[ℂ] M.negSubspace p)) := isCompactOperator_chiral_comp_sub_one M hp
  M.isStarProjection_negGradingProj.isIdempotentElem.eq (M.commute_negGradingProj_rep p).eq
  M.posGradingProj_mul_operator (M.isStarProjection_repNegProj hp).isIdempotentElem (fun _ ↦ rfl)

/-- Chiral operator $D_p^+$ is Fredholm for every self-adjoint projection $p \in A$. -/
theorem isFredholm_chiralPlus (M : EvenFredholmModule A H) {p : A} (hp : IsStarProjection p) :
    IsFredholm (M.chiralPlus p) := by
  let _ := M.completeSpace_posSubspace hp; let _ := M.completeSpace_negSubspace hp
  exact .of_isCompactOperator_comp_sub_one (M.isCompactOperator_chiralMinus_comp_chiralPlus_sub_one
    hp) (M.isCompactOperator_chiralPlus_comp_chiralMinus_sub_one hp)

/-- If $[F, \pi(p)] = 0$ and $(F^2 - 1)\pi(p) = 0$ for projection $p$, then $D_p^+$ is bijective. -/
theorem bijective_chiralPlus_of_degenerate (M : EvenFredholmModule A H) {p : A} (hp :
    IsStarProjection p) (hcomm : M.operator * M.rep p = M.rep p * M.operator) (hsq : (M.operator *
    M.operator - 1) * M.rep p = 0) : Function.Bijective (M.chiralPlus p) := by
  have hzero {G₁ G₂ : H →L[ℂ] H} (hG₁ : G₁ * G₁ = G₁) (hc₁ : G₁ * M.rep p = M.rep p * G₁) (hFG : G₂
    * M.operator = M.operator * G₁) (x : H) (hx : (M.rep p * G₁) x = x) : (M.rep p * G₁) (M.operator
    ((M.rep p * G₂) (M.operator x))) = x := by
    have hid := DFunLike.congr_fun (chiral_defect_identity
      (by rw [← map_mul, hp.isIdempotentElem.eq]) hG₁ hc₁ hFG) x
    rw [sub_eq_zero.mpr hcomm, mul_zero, zero_mul, neg_zero, hsq, zero_add, mul_zero, zero_mul,
      zero_apply] at hid
    simp only [sub_apply, mul_apply_eq_comp, sub_eq_zero] at hid
    have hx' : M.rep p (G₁ x) = x := hx; rwa [hx'] at hid
  exact ⟨Function.LeftInverse.injective (g := M.chiralMinus p) (fun x ↦ Subtype.ext <|
      hzero M.isStarProjection_posGradingProj.isIdempotentElem.eq
        (M.commute_posGradingProj_rep p).eq M.negGradingProj_mul_operator x
        (IsIdempotentElem.apply_coe_range (M.isStarProjection_repPosProj hp).isIdempotentElem x)),
    Function.RightInverse.surjective (g := M.chiralMinus p) (fun y ↦ Subtype.ext <|
      hzero M.isStarProjection_negGradingProj.isIdempotentElem.eq
        (M.commute_negGradingProj_rep p).eq M.posGradingProj_mul_operator y
        (IsIdempotentElem.apply_coe_range (M.isStarProjection_repNegProj hp).isIdempotentElem y))⟩

/-- Degenerate invertibility of $D_p^+$ when $[F, \pi(p)] = 0$ and $(F^2 - 1)\pi(p) = 0$. -/
theorem isInvertible_chiralPlus_of_degenerate (M : EvenFredholmModule A H) {p : A} (hp :
  IsStarProjection p) (hcomm : M.operator * M.rep p = M.rep p * M.operator) (hsq : (M.operator *
  M.operator - 1) * M.rep p = 0) : (M.chiralPlus p).IsInvertible :=
  isInvertible_iff_isFredholm_and_bijective.mpr ⟨M.isFredholm_chiralPlus hp,
  M.bijective_chiralPlus_of_degenerate hp hcomm hsq⟩

/-- Degenerate vanishing of the even index pairing when $[F, \pi(p)] = 0 = (F^2 - 1)\pi(p)$. -/
theorem evenIndexPairing_eq_zero_of_degenerate (M : EvenFredholmModule A H) {p : A} (hp :
  IsStarProjection p) (hcomm : M.operator * M.rep p = M.rep p * M.operator) (hsq : (M.operator *
  M.operator - 1) * M.rep p = 0) : M.evenIndexPairing p = 0 := index_eq_zero_of_bijective _
  (M.bijective_chiralPlus_of_degenerate hp hcomm hsq)

/-- Unitary conjugation $W : H \simeq_{\mathbb{C}} H'$ preserves the even chiral index pairing. -/
theorem evenIndexPairing_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (M : EvenFredholmModule A H) (W : H ≃ₗᵢ[ℂ] H') (p : A) : (M.conj
    W).evenIndexPairing p = M.evenIndexPairing p := by
  have hWpos : (M.conj W).repPosProj p = W.conjStarAlgEquiv (M.repPosProj p) := by
    simp [repPosProj_def, posGradingProj_def, map_mul, map_smul, map_add]
  have hWneg : (M.conj W).repNegProj p = W.conjStarAlgEquiv (M.repNegProj p) := by
    simp [repNegProj_def, negGradingProj_def, map_mul, map_smul, map_sub]
  have hmem {P : H →L[ℂ] H} {P' : H' →L[ℂ] H'} (hP : P' = W.conjStarAlgEquiv P) :
      (∀ x : LinearMap.range (P : H →ₗ[ℂ] H),
        (W : H →L[ℂ] H') x ∈ LinearMap.range (P' : H' →ₗ[ℂ] H')) ∧
      (∀ y : LinearMap.range (P' : H' →ₗ[ℂ] H'),
        (W.symm : H' →L[ℂ] H) y ∈ LinearMap.range (P : H →ₗ[ℂ] H)) :=
    ⟨fun ⟨_, u, hu⟩ ↦ ⟨W u, by
        rw [coe_coe, hP, LinearIsometryEquiv.conjStarAlgEquiv_apply]; simp [← hu]⟩,
      fun ⟨_, v, hv⟩ ↦ ⟨W.symm v, by
        rw [coe_coe, hP, LinearIsometryEquiv.conjStarAlgEquiv_apply] at hv
        simpa using congrArg W.symm hv⟩⟩
  let ePos := rangeEquivOfMutualInverse (M.repPosProj p) ((M.conj W).repPosProj p) (W : H →L[ℂ] H')
    (W.symm : H' →L[ℂ] H) (hmem hWpos).1 (hmem hWpos).2 (fun x ↦ W.symm_apply_apply x) (fun y ↦
    W.apply_symm_apply y)
  let eNeg := rangeEquivOfMutualInverse (M.repNegProj p) ((M.conj W).repNegProj p) (W : H →L[ℂ] H')
    (W.symm : H' →L[ℂ] H) (hmem hWneg).1 (hmem hWneg).2 (fun x ↦ W.symm_apply_apply x) (fun y ↦
    W.apply_symm_apply y)
  have hconj : ((M.conj W).chiralPlus p).comp (ePos : M.posSubspace p →L[ℂ] (M.conj W).posSubspace
    p) = (eNeg : M.negSubspace p →L[ℂ] (M.conj W).negSubspace p).comp (M.chiralPlus p) := by
    ext x; simp [ePos, eNeg, hWneg, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  have hidx := congrArg index hconj; rwa [index_comp_equiv, index_equiv_comp] at hidx

/-- Grading-odd self-adjoint perturbations $K$ with $K\pi(a)$ compact preserve even pairings. -/
theorem evenIndexPairing_perturb (M : EvenFredholmModule A H) (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKc : ∀ a, IsCompactOperator ⇑(K * M.rep a)) (hγK : M.grading * K = -(K * M.grading)) {p : A}
    (hp : IsStarProjection p) : (M.perturb K hK hKc hγK).evenIndexPairing p = M.evenIndexPairing p
    := by
  let M' := M.perturb K hK hKc hγK
  let _ := M.completeSpace_posSubspace hp; let _ := M'.completeSpace_negSubspace hp
  have hpos_eq : M'.repPosProj p = M.repPosProj p := by
    simp [M', repPosProj_def, posGradingProj_def]
  have hneg_eq : M'.repNegProj p = M.repNegProj p := by
    simp [M', repNegProj_def, negGradingProj_def]
  let ePos : M.posSubspace p ≃L[ℂ] M'.posSubspace p :=
    ContinuousLinearEquiv.ofEq _ _
      (congrArg (fun P : H →L[ℂ] H ↦ LinearMap.range (P : H →ₗ[ℂ] H)) hpos_eq.symm)
  let eNeg : M.negSubspace p ≃L[ℂ] M'.negSubspace p :=
    ContinuousLinearEquiv.ofEq _ _
      (congrArg (fun P : H →L[ℂ] H ↦ LinearMap.range (P : H →ₗ[ℂ] H)) hneg_eq.symm)
  set C : M.posSubspace p →L[ℂ] M'.negSubspace p :=
    ((M'.repNegProj p).codRestrict (M'.negSubspace p) (fun x ↦ ⟨x, rfl⟩)).comp
      (((K * M.rep p) * M.posGradingProj).comp (M.posSubspace p).subtypeL)
  have hsplit : (M'.chiralPlus p).comp (ePos : M.posSubspace p →L[ℂ] M'.posSubspace p) - (eNeg :
    M.negSubspace p →L[ℂ] M'.negSubspace p).comp (M.chiralPlus p) = C := by
    ext x; have hKpx : ((K * M.rep p) * M.posGradingProj) (x : H) = K (x : H) := by
      rw [mul_assoc, ← repPosProj_def, mul_apply_eq_comp, IsIdempotentElem.apply_coe_range
        (M.isStarProjection_repPosProj hp).isIdempotentElem x]
    have hM'op : M'.operator = M.operator + K := by simp [M']
    have hx1 : ((ePos x : M'.posSubspace p) : H) = x := rfl
    have hx2 : ((eNeg (M.chiralPlus p x) : M'.negSubspace p) : H) = M.chiralPlus p x := rfl
    simp only [sub_apply, comp_apply, Submodule.coe_sub, coe_chiralPlus_apply,
      ContinuousLinearEquiv.coe_coe, hx1, hx2, C, coe_codRestrict_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, hM'op, hneg_eq, hKpx, add_apply, map_add]; abel
  exact (index_eq_of_intertwining (M.isFredholm_chiralPlus hp) ePos eNeg (hsplit.symm ▸
    isCompactOperator_proj_sandwich (M.posSubspace p) (M'.isStarProjection_repNegProj
    hp).isIdempotentElem ((hKc p).mul_right M.posGradingProj))).symm

end Basic

/-- Orthogonal self-adjoint projections $p, q$ ($p q = q p = 0$) have projection sum $p + q$. -/
theorem isStarProjection_add_of_mul_eq_zero {R : Type*} [NonUnitalRing R] [StarRing R] {p q : R} (hp
  : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) (hqp : q * p = 0) :
  IsStarProjection (p + q) :=
  ⟨hp.isIdempotentElem.add hq.isIdempotentElem (by rw [hpq, hqp, add_zero]),
    hp.isSelfAdjoint.add hq.isSelfAdjoint⟩

section Ring

variable {A H : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma cross_chiral_identity (M : EvenFredholmModule A H) {p q : A} (hpq : p * q = 0) :
    M.repNegProj p * M.operator * M.repPosProj q =
      M.repNegProj p * (M.operator * M.rep q - M.rep q * M.operator) * M.posGradingProj := by
  have h0 : M.rep p * M.rep q = 0 := by rw [← map_mul, hpq, map_zero]
  have hΓp := M.isStarProjection_posGradingProj.isIdempotentElem.eq
  have h1 : M.negGradingProj * M.operator * M.rep q * M.posGradingProj = M.operator * M.rep q *
    M.posGradingProj := by
    rw [M.negGradingProj_mul_operator, mul_assoc M.operator, (M.commute_posGradingProj_rep q).eq,
      mul_assoc, mul_assoc, hΓp, ← mul_assoc]
  have h2 : M.negGradingProj * (M.rep q * M.operator) * M.posGradingProj = M.rep q * M.operator *
    M.posGradingProj := by
    rw [← mul_assoc M.negGradingProj, (M.commute_negGradingProj_rep q).eq, mul_assoc (M.rep q),
      M.negGradingProj_mul_operator, mul_assoc, mul_assoc, hΓp, ← mul_assoc]
  have hsub : M.negGradingProj * (M.operator * M.rep q - M.rep q * M.operator) * M.posGradingProj =
    (M.operator * M.rep q - M.rep q * M.operator) * M.posGradingProj := by
    rw [mul_sub, sub_mul, ← mul_assoc, h1, h2, sub_mul]
  calc M.repNegProj p * M.operator * M.repPosProj q
      = M.rep p * (M.operator * M.rep q * M.posGradingProj) := by
        rw [← h1]; simp only [repNegProj_def, repPosProj_def, mul_assoc]
    _ = M.rep p * ((M.operator * M.rep q - M.rep q * M.operator) * M.posGradingProj) := by
        rw [sub_mul, mul_sub, ← mul_assoc (M.rep p) (M.rep q * M.operator), ← mul_assoc (M.rep p)
          (M.rep q), h0, zero_mul, zero_mul, sub_zero]
    _ = M.repNegProj p * (M.operator * M.rep q - M.rep q * M.operator) * M.posGradingProj := by
        rw [← hsub, repNegProj_def]; simp only [mul_assoc]

private lemma cross_chiral_component_eq (M : EvenFredholmModule A H) {a b : A} (hb :
    IsStarProjection b) (hab : a * b = 0) {z₀ : H} (hz : z₀ = M.repPosProj a z₀ + M.repPosProj b z₀)
    (hNa : M.repNegProj a (M.repNegProj (a + b) (M.operator z₀)) = M.repNegProj a (M.operator z₀)) :
    M.repNegProj a (M.operator (M.repPosProj a z₀)) -
      M.repNegProj a (M.repNegProj (a + b) (M.operator z₀)) = -M.repNegProj a
      ((M.operator * M.rep b - M.rep b * M.operator) (M.posGradingProj (M.repPosProj b z₀))) := by
  have hPb_idem : M.repPosProj b (M.repPosProj b z₀) = M.repPosProj b z₀ := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (M.isStarProjection_repPosProj
      hb).isIdempotentElem.eq z₀
  have hc := DFunLike.congr_fun (M.cross_chiral_identity hab) (M.repPosProj b z₀)
  simp only [mul_apply_eq_comp, hPb_idem] at hc
  have hsplit :
      M.operator z₀ = M.operator (M.repPosProj a z₀) + M.operator (M.repPosProj b z₀) := by
    conv_lhs => rw [hz, map_add]
  rw [hNa, ← hc, hsplit, map_add]; abel

/-- Orthogonal additivity of the even index pairing for $p q = q p = 0$. -/
theorem evenIndexPairing_add_of_mul_eq_zero (M : EvenFredholmModule A H) {p q : A} (hp :
    IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) (hqp : q * p = 0) :
    M.evenIndexPairing (p + q) = M.evenIndexPairing p + M.evenIndexPairing q := by
  have hpq_proj := isStarProjection_add_of_mul_eq_zero hp hq hpq hqp
  let _ := M.completeSpace_negSubspace hp; let _ := M.completeSpace_negSubspace hq
  let _ := M.completeSpace_posSubspace hpq_proj
  have hPpos_add : M.repPosProj (p + q) = M.repPosProj p + M.repPosProj q := by
    simp [repPosProj_def, map_add, add_mul]
  have hPneg_add : M.repNegProj (p + q) = M.repNegProj p + M.repNegProj q := by
    simp [repNegProj_def, map_add, add_mul]
  have hortho_pos {a b : A} (hab : a * b = 0) : M.repPosProj a * M.repPosProj b = 0 := by
    rw [repPosProj_def, repPosProj_def, (M.commute_posGradingProj_rep b).mul_mul_mul_comm,
      ← map_mul, hab, map_zero, zero_mul]
  have hortho_neg {a b : A} (hab : a * b = 0) : M.repNegProj a * M.repNegProj b = 0 := by
    rw [repNegProj_def, repNegProj_def, (M.commute_negGradingProj_rep b).mul_mul_mul_comm,
      ← map_mul, hab, map_zero, zero_mul]
  let ePos := orthoRangeEquiv hPpos_add (M.isStarProjection_repPosProj hp).isIdempotentElem
    (M.isStarProjection_repPosProj hq).isIdempotentElem (hortho_pos hpq) (hortho_pos hqp)
  let eNeg := orthoRangeEquiv hPneg_add (M.isStarProjection_repNegProj hp).isIdempotentElem
    (M.isStarProjection_repNegProj hq).isIdempotentElem (hortho_neg hpq) (hortho_neg hqp)
  let C₁₂ : M.posSubspace q →L[ℂ] M.negSubspace p :=
    ((M.repNegProj p).codRestrict (M.negSubspace p) (fun x ↦ ⟨x, rfl⟩)).comp
      (((M.operator * M.rep q - M.rep q * M.operator) * M.posGradingProj).comp
        (M.posSubspace q).subtypeL)
  let C₂₁ : M.posSubspace p →L[ℂ] M.negSubspace q :=
    ((M.repNegProj q).codRestrict (M.negSubspace q) (fun x ↦ ⟨x, rfl⟩)).comp
      (((M.operator * M.rep p - M.rep p * M.operator) * M.posGradingProj).comp
        (M.posSubspace p).subtypeL)
  have hC₁₂ := isCompactOperator_proj_sandwich (M.posSubspace q) (M.isStarProjection_repNegProj
    hp).isIdempotentElem ((M.isCompactOperator_commutator q).mul_right M.posGradingProj)
  have hC₂₁ := isCompactOperator_proj_sandwich (M.posSubspace p) (M.isStarProjection_repNegProj
    hq).isIdempotentElem ((M.isCompactOperator_commutator p).mul_right M.posGradingProj)
  let inlN := inl ℂ (M.negSubspace p) (M.negSubspace q)
  let inrN := inr ℂ (M.negSubspace p) (M.negSubspace q)
  let fstP := fst ℂ (M.posSubspace p) (M.posSubspace q)
  let sndP := snd ℂ (M.posSubspace p) (M.posSubspace q)
  let L₁ := inlN.comp (C₁₂.comp sndP); let L₂ := inrN.comp (C₂₁.comp fstP)
  have hLdiff : IsCompactOperator ⇑((-(L₁ + L₂)).comp
      (ePos : M.posSubspace (p + q) →L[ℂ] M.posSubspace p × M.posSubspace q)) :=
    (((hC₁₂.comp_clm sndP).clm_comp inlN).add
      ((hC₂₁.comp_clm fstP).clm_comp inrN)).neg.comp_clm _
  have hdiff_eq : ((M.chiralPlus p).prodMap (M.chiralPlus q)).comp (ePos : M.posSubspace (p + q)
      →L[ℂ] M.posSubspace p × M.posSubspace q) - (eNeg : M.negSubspace (p + q) →L[ℂ] M.negSubspace p
      × M.negSubspace q).comp (M.chiralPlus (p + q)) = (-(L₁ + L₂)).comp (ePos :
      M.posSubspace (p + q) →L[ℂ] M.posSubspace p × M.posSubspace q) := by
    refine ext fun z ↦ ?_
    have hz : (z : H) = M.repPosProj p z + M.repPosProj q z := (IsIdempotentElem.apply_coe_range
        (M.isStarProjection_repPosProj hpq_proj).isIdempotentElem z).symm.trans
        (by simpa only [add_apply] using DFunLike.congr_fun hPpos_add (z : H))
    have hNabsorb {a b : A} (ha : IsStarProjection a) (hab : a * b = 0) :
        M.repNegProj a (M.repNegProj (a + b) (M.operator z)) = M.repNegProj a (M.operator z) := by
      have h0 : M.repNegProj (a + b) (M.operator z) = M.repNegProj a (M.operator z) +
          M.repNegProj b (M.operator z) := by simp [repNegProj_def, map_add, add_mul, add_apply]
      have h1 := DFunLike.congr_fun (M.isStarProjection_repNegProj ha).isIdempotentElem.eq
        (M.operator z)
      have h2 := DFunLike.congr_fun (hortho_neg hab) (M.operator z)
      simp only [mul_apply_eq_comp, zero_apply] at h1 h2; rw [h0, map_add, h1, h2, add_zero]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [sub_apply, comp_apply, coe_prodMap', Prod.map_fst, ContinuousLinearEquiv.coe_coe,
        ePos, eNeg, L₁, L₂, inlN, inrN, fstP, sndP, C₁₂, neg_apply, add_apply, Prod.fst_sub,
        Prod.fst_neg, Prod.fst_add, Submodule.coe_sub, Submodule.coe_neg, coe_chiralPlus_apply,
        coe_orthoRangeEquiv_fst, coe_orthoRangeEquiv_snd, inl_apply, inr_apply, coe_snd',
        Submodule.coe_subtypeL, Submodule.coe_subtype, mul_apply_eq_comp, add_zero]
      exact M.cross_chiral_component_eq hq hpq hz (hNabsorb hp hpq)
    · simp only [sub_apply, comp_apply, coe_prodMap', Prod.map_snd, ContinuousLinearEquiv.coe_coe,
        ePos, eNeg, L₁, L₂, inlN, inrN, fstP, sndP, C₂₁, neg_apply, add_apply, Prod.snd_sub,
        Prod.snd_neg, Prod.snd_add, Submodule.coe_sub, Submodule.coe_neg, coe_chiralPlus_apply,
        coe_orthoRangeEquiv_fst, coe_orthoRangeEquiv_snd, inl_apply, inr_apply, coe_fst',
        Submodule.coe_subtypeL, Submodule.coe_subtype, mul_apply_eq_comp, zero_add]
      rw [show M.repNegProj (p + q) = M.repNegProj (q + p) by rw [add_comm]]
      exact M.cross_chiral_component_eq hp hqp (hz.trans (add_comm _ _)) (hNabsorb hq hqp)
  have hFp := M.isFredholm_chiralPlus hp; have hFq := M.isFredholm_chiralPlus hq
  let _ := hFp.finite_ker; let _ := hFq.finite_ker
  let _ := hFp.finite_coker; let _ := hFq.finite_coker
  rw [evenIndexPairing_def, evenIndexPairing_def, evenIndexPairing_def, index_eq_of_intertwining
    (M.isFredholm_chiralPlus hpq_proj) ePos eNeg (hdiff_eq.symm ▸ hLdiff), index_prodMap]

/-- Partial-isometry invariance: if $p^2 = p$, $v^* v = p$, $v v^* = q$, the even pairing agrees. -/
theorem evenIndexPairing_eq_of_partialIsometry (M : EvenFredholmModule A H) {v p q : A} (hp_idem :
    IsIdempotentElem p) (hvp : star v * v = p) (hvq : v * star v = q) : M.evenIndexPairing p =
    M.evenIndexPairing q := by
  have hp : IsStarProjection p := ⟨hp_idem, hvp ▸ IsSelfAdjoint.star_mul_self v⟩
  set W : H →L[ℂ] H := M.rep v; set W' : H →L[ℂ] H := star W
  have hWP : W' * W = M.rep p := by simp only [W', W, ← map_star, ← map_mul, hvp]
  have hWQ : W * W' = M.rep q := by simp only [W', W, ← map_star, ← map_mul, hvq]
  have hW_pi : W.IsPartialIsometry := by
    rw [isPartialIsometry_iff_isStarProjection_adjoint_comp_self, ← star_eq_adjoint, ← mul_def]
    exact hWP ▸ hp.map M.rep
  have hQ_proj : IsStarProjection (M.rep q) := by
    rw [← hWQ]; simpa only [W', mul_def, star_eq_adjoint] using hW_pi.isStarProjection_comp_adjoint
  have hQ_pos : IsStarProjection (M.repPosProj q) := repPosProj_def M q ▸
    hQ_proj.mul M.isStarProjection_posGradingProj (M.commute_posGradingProj_rep q).symm
  have hQ_neg : IsStarProjection (M.repNegProj q) := repNegProj_def M q ▸
    hQ_proj.mul M.isStarProjection_negGradingProj (M.commute_negGradingProj_rep q).symm
  let _ := M.completeSpace_posSubspace hp
  let _ := hQ_neg.isIdempotentElem.completeSpace_range
  have hW_starpi := isPartialIsometry_iff_isStarPartialIsometry.mp hW_pi
  have hWWW : W * W' * W = W := hW_starpi.mul_star_mul_self
  have hW'WW' : W' * W * W' = W' := by simpa [star_star] using hW_starpi.star.mul_star_mul_self
  have hint {G : H →L[ℂ] H} (hc : ∀ a, G * M.rep a = M.rep a * G) : (M.rep q * G) * W = W * (M.rep p
    * G) ∧ (M.rep p * G) * W' = W' * (M.rep q * G) := by
    have hcW' : G * W' = W' * G := by simp only [W', W, ← map_star, hc (star v)]
    exact ⟨by rw [mul_assoc (M.rep q), hc v, ← mul_assoc, ← hWQ, hWWW,
        ← mul_assoc W (M.rep p), ← hWP, ← mul_assoc, hWWW],
      by rw [mul_assoc (M.rep p), hcW', ← mul_assoc, ← hWP, hW'WW',
        ← mul_assoc W' (M.rep q), ← hWQ, ← mul_assoc, hW'WW']⟩
  have hpos_int :
      M.repPosProj q * W = W * M.repPosProj p ∧ M.repPosProj p * W' = W' * M.repPosProj q :=
    hint fun a ↦ (M.commute_posGradingProj_rep a).eq
  have hneg_int :
      M.repNegProj q * W = W * M.repNegProj p ∧ M.repNegProj p * W' = W' * M.repNegProj q :=
    hint fun a ↦ (M.commute_negGradingProj_rep a).eq
  let ePos := rangeEquivOfIntertwining (M.isStarProjection_repPosProj hp).isIdempotentElem
    hQ_pos.isIdempotentElem hpos_int.1 hpos_int.2
    (by rw [hWP, repPosProj_def, ← mul_assoc, ← map_mul, hp_idem.eq])
    (by rw [hWQ, repPosProj_def, ← mul_assoc, hQ_proj.isIdempotentElem.eq])
  let eNeg := rangeEquivOfIntertwining (M.isStarProjection_repNegProj hp).isIdempotentElem
    hQ_neg.isIdempotentElem hneg_int.1 hneg_int.2
    (by rw [hWP, repNegProj_def, ← mul_assoc, ← map_mul, hp_idem.eq])
    (by rw [hWQ, repNegProj_def, ← mul_assoc, hQ_proj.isIdempotentElem.eq])
  have heq : (M.chiralPlus q).comp (ePos : M.posSubspace p →L[ℂ] M.posSubspace q) -
      (eNeg : M.negSubspace p →L[ℂ] M.negSubspace q).comp (M.chiralPlus p) =
      ((M.repNegProj q).codRestrict (M.negSubspace q) (fun x ↦ ⟨x, rfl⟩)).comp
        ((M.operator * W - W * M.operator).comp (M.posSubspace p).subtypeL) := by
    ext x
    have hNx : W (M.repNegProj p (M.operator x)) = M.repNegProj q (W (M.operator x)) := by
      simpa only [mul_apply_eq_comp] using (DFunLike.congr_fun hneg_int.1 (M.operator x)).symm
    simp only [sub_apply, comp_apply, Submodule.coe_sub, coe_chiralPlus_apply,
      ContinuousLinearEquiv.coe_coe, ePos, eNeg, coe_rangeEquivOfIntertwining_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype]
    change M.repNegProj q (M.operator (W x)) - W (M.repNegProj p (M.operator x)) =
      M.repNegProj q (M.operator (W x) - W (M.operator x))
    rw [hNx, map_sub]
  exact index_eq_of_intertwining (M.isFredholm_chiralPlus hp) ePos eNeg (heq.symm ▸
    isCompactOperator_proj_sandwich (M.posSubspace p) hQ_neg.isIdempotentElem
    (M.isCompactOperator_commutator v))

/-- Partial-isometry invariance (`IsStarPartialIsometry` form) for $v^* v = p, v v^* = q$. -/
theorem evenIndexPairing_eq_of_isPartialIsometry (M : EvenFredholmModule A H) {v p q : A} (hv :
  IsStarPartialIsometry v) (hvp : star v * v = p) (hvq : v * star v = q) : M.evenIndexPairing p
  = M.evenIndexPairing q := M.evenIndexPairing_eq_of_partialIsometry (hvp ▸
  hv.isStarProjection_star_mul_self.isIdempotentElem) hvp hvq

/-- Sz.-Nagy invariance: projections $p, q$ with $\|\pi(p - q)\| < 1$ have equal even pairing. -/
theorem evenIndexPairing_eq_of_norm_rep_sub_lt_one (M : EvenFredholmModule A H) {p q : A} (hp :
    IsStarProjection p) (hq : IsStarProjection q) (hnorm : ‖M.rep (p - q)‖ < 1) : M.evenIndexPairing
    p = M.evenIndexPairing q := by
  let _ := M.completeSpace_posSubspace hp; let _ := M.completeSpace_negSubspace hq
  set P : H →L[ℂ] H := M.rep p; set Q : H →L[ℂ] H := M.rep q
  have hP : IsIdempotentElem P := hp.isIdempotentElem.map M.rep
  have hQ : IsIdempotentElem Q := hq.isIdempotentElem.map M.rep
  set a₁ : A := (2 : ℕ) • (q * p) - p - q
  set Z₁ : H →L[ℂ] H := 1 + M.rep a₁; set Z₂ : H →L[ℂ] H := P * Q + (1 - P) * (1 - Q)
  have hZ₁_alt : Z₁ = Q * P + (1 - Q) * (1 - P) := by
    simp only [Z₁, a₁, map_sub, map_nsmul, map_mul, P, Q]; noncomm_ring
  have hZ₁P : Z₁ * P = Q * P := by
    rw [hZ₁_alt, show (Q * P + (1 - Q) * (1 - P)) * P = Q * (P * P) + (1 - Q) * (P - P * P) by
      noncomm_ring, hP.eq, sub_self, mul_zero, add_zero]
  have hQZ₁ : Q * Z₁ = Q * P := by
    rw [hZ₁_alt, show Q * (Q * P + (1 - Q) * (1 - P)) = (Q * Q) * P + (Q - Q * Q) * (1 - P) by
      noncomm_ring, hQ.eq, sub_self, zero_mul, add_zero]
  have hprod {X Y : H →L[ℂ] H} (hX : IsIdempotentElem X) (hY : IsIdempotentElem Y) :
      (X * Y + (1 - X) * (1 - Y)) * (Y * X + (1 - Y) * (1 - X)) = 1 - (X - Y) * (X - Y) := by
    calc (X * Y + (1 - X) * (1 - Y)) * (Y * X + (1 - Y) * (1 - X))
        = X * (Y * Y) * X + X * (Y * (1 - Y)) * (1 - X) + (1 - X) * ((1 - Y) * Y) * X +
            (1 - X) * ((1 - Y) * (1 - Y)) * (1 - X) := by noncomm_ring
      _ = X * Y * X + ((1 - X) * (1 - X) - (1 - X) * Y * (1 - X)) := by
          rw [hY.eq, hY.mul_one_sub_self, hY.one_sub_mul_self, hY.one_sub.eq]; noncomm_ring
      _ = 1 - X * X - Y * Y + X * Y + Y * X := by
          rw [hX.one_sub.eq, hX.eq, hY.eq]; noncomm_ring
      _ = 1 - (X - Y) * (X - Y) := by noncomm_ring
  have hU_prod : IsUnit (1 - (P - Q) * (P - Q)) := (Units.oneSub _ <| by
    rw [show P - Q = M.rep (p - q) from (map_sub M.rep p q).symm]
    exact (norm_mul_le _ _).trans_lt (by
      simpa using mul_lt_mul'' hnorm hnorm (norm_nonneg _) (norm_nonneg _))).isUnit
  have hZ₁Z₂ : Z₁ * Z₂ = 1 - (P - Q) * (P - Q) := by rw [hZ₁_alt, hprod hQ hP]; noncomm_ring
  have hZ₂Z₁ : Z₂ * Z₁ = 1 - (P - Q) * (P - Q) := by rw [hZ₁_alt, hprod hP hQ]
  have hZ₁_unit : IsUnit Z₁ :=
    ((Commute.isUnit_mul_iff (hZ₁Z₂.trans hZ₂Z₁.symm)).mp (hZ₁Z₂.symm ▸ hU_prod)).1
  obtain ⟨uZ, huZ⟩ := hZ₁_unit; set Z₁_inv : H →L[ℂ] H := ↑uZ⁻¹
  have hZ_inv_mul : Z₁_inv * Z₁ = 1 := by simp [Z₁_inv, ← huZ]
  have hmul_Z_inv : Z₁ * Z₁_inv = 1 := by simp [Z₁_inv, ← huZ]
  have hint {G : H →L[ℂ] H} (hcG : Commute G (M.rep a₁)) :
      (Q * G) * Z₁ = Z₁ * (P * G) ∧ (P * G) * Z₁_inv = Z₁_inv * (Q * G) := by
    have h1 : (Q * G) * Z₁ = Z₁ * (P * G) := by
      rw [mul_assoc Q G Z₁, ← ((Commute.one_left G).add_left hcG.symm).eq, ← mul_assoc, hQZ₁,
        ← hZ₁P, mul_assoc]
    refine ⟨h1, ?_⟩
    calc (P * G) * Z₁_inv = (Z₁_inv * Z₁) * (P * G) * Z₁_inv := by rw [hZ_inv_mul, one_mul]
      _ = Z₁_inv * (Q * G) * (Z₁ * Z₁_inv) := by rw [mul_assoc Z₁_inv, ← h1]; simp only [mul_assoc]
      _ = Z₁_inv * (Q * G) := by rw [hmul_Z_inv, mul_one]
  have hpos_int :
      M.repPosProj q * Z₁ = Z₁ * M.repPosProj p ∧ M.repPosProj p * Z₁_inv = Z₁_inv * M.repPosProj q
    := hint (M.commute_posGradingProj_rep a₁)
  have hneg_int :
      M.repNegProj q * Z₁ = Z₁ * M.repNegProj p ∧ M.repNegProj p * Z₁_inv = Z₁_inv * M.repNegProj q
    := hint (M.commute_negGradingProj_rep a₁)
  let ePos := rangeEquivOfIntertwining (M.isStarProjection_repPosProj hp).isIdempotentElem
    (M.isStarProjection_repPosProj hq).isIdempotentElem hpos_int.1 hpos_int.2
    (by rw [hZ_inv_mul, one_mul]) (by rw [hmul_Z_inv, one_mul])
  let eNeg := rangeEquivOfIntertwining (M.isStarProjection_repNegProj hp).isIdempotentElem
    (M.isStarProjection_repNegProj hq).isIdempotentElem hneg_int.1 hneg_int.2
    (by rw [hZ_inv_mul, one_mul]) (by rw [hmul_Z_inv, one_mul])
  have heq : (M.chiralPlus q).comp (ePos : M.posSubspace p →L[ℂ] M.posSubspace q) -
      (eNeg : M.negSubspace p →L[ℂ] M.negSubspace q).comp (M.chiralPlus p) =
      ((M.repNegProj q).codRestrict (M.negSubspace q) (fun x ↦ ⟨x, rfl⟩)).comp
        ((M.operator * M.rep a₁ - M.rep a₁ * M.operator).comp (M.posSubspace p).subtypeL) := by
    ext x
    have hFZ₁ : (M.operator * M.rep a₁ - M.rep a₁ * M.operator) x = M.operator (Z₁ x) - Z₁
      (M.operator x) := by
      have h : M.operator * M.rep a₁ - M.rep a₁ * M.operator = M.operator * Z₁ - Z₁ * M.operator :=
        by simp only [Z₁]; noncomm_ring
      simpa only [sub_apply, mul_apply_eq_comp] using DFunLike.congr_fun h (x : H)
    have hNx : Z₁ (M.repNegProj p (M.operator x)) = M.repNegProj q (Z₁ (M.operator x)) := by
      simpa only [mul_apply_eq_comp] using (DFunLike.congr_fun hneg_int.1 (M.operator x)).symm
    simp only [sub_apply, comp_apply, Submodule.coe_sub, coe_chiralPlus_apply,
      ContinuousLinearEquiv.coe_coe, ePos, eNeg, coe_rangeEquivOfIntertwining_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype]
    change M.repNegProj q (M.operator (Z₁ x)) - Z₁ (M.repNegProj p (M.operator x)) = M.repNegProj q
      ((M.operator * M.rep a₁ - M.rep a₁ * M.operator) x)
    rw [hFZ₁, hNx, map_sub]
  exact index_eq_of_intertwining (M.isFredholm_chiralPlus hp) ePos eNeg (heq.symm ▸
    isCompactOperator_proj_sandwich (M.posSubspace p) (M.isStarProjection_repNegProj
    hq).isIdempotentElem (M.isCompactOperator_commutator a₁))

end Ring

section CStarAlgebra

variable {A H : Type*} [NonUnitalCStarAlgebra A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Close projections ($\|p - q\| < 1$) over a $C^*$-algebra have equal even index pairing. -/
theorem evenIndexPairing_eq_of_norm_sub_lt_one (M : EvenFredholmModule A H) {p q : A} (hp :
  IsStarProjection p) (hq : IsStarProjection q) (hnorm : ‖p - q‖ < 1) : M.evenIndexPairing p =
  M.evenIndexPairing q := M.evenIndexPairing_eq_of_norm_rep_sub_lt_one hp hq
  ((NonUnitalStarAlgHom.norm_apply_le M.rep (p - q)).trans_lt hnorm)

/-- Connectedness invariance of the even pairing along continuous projection families on $X$. -/
theorem evenIndexPairing_eq_of_preconnectedSpace {X : Type*} [TopologicalSpace X] [PreconnectedSpace
    X] (M : EvenFredholmModule A H) {γ_proj : X → A} (hcont : Continuous γ_proj) (hproj : ∀ x,
    IsStarProjection (γ_proj x)) (x y : X) : M.evenIndexPairing (γ_proj x) = M.evenIndexPairing
    (γ_proj y) := by
  have hloc : IsLocallyConstant (fun z ↦ M.evenIndexPairing (γ_proj z)) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro z₀
    have hopen : IsOpen {z : X | ‖γ_proj z - γ_proj z₀‖ < (1 : ℝ)} := isOpen_lt
      (continuous_norm.comp (hcont.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds (by simp)] with z hz
    exact M.evenIndexPairing_eq_of_norm_sub_lt_one (hproj z) (hproj z₀) hz
  exact hloc.apply_eq_of_preconnectedSpace x y

/-- Norm-path homotopy invariance of the even pairing along $\gamma_{\mathrm{path}} \in C(X, A)$. -/
theorem evenIndexPairing_path_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (M :
  EvenFredholmModule A H) (γ_path : C(X, A)) (hproj : ∀ x, IsStarProjection (γ_path x)) (x y : X) :
  M.evenIndexPairing (γ_path x) = M.evenIndexPairing (γ_path y) :=
  M.evenIndexPairing_eq_of_preconnectedSpace γ_path.continuous hproj x y

end CStarAlgebra

end TauCeti.EvenFredholmModule
