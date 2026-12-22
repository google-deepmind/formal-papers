module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.Compactification.OnePoint.Map

/-!
# Split Real Rational Maps and Real Dessins d'Enfants: Core Foundations

Core foundations for split real rational maps
$\varphi(z) = c \prod_{k \in \iota} (a_k + b_k z)^{\lambda_k}$ with $\sum_k \lambda_k = 0$ on
$\mathbb{CP}^1 = \mathrm{OnePoint}\,\mathbb{C}$: real projective geometry (embedding, conjugation,
real Möbius action, inversion, half-planes, Cayley homeomorphism, local connectedness), projective
extension $\widehat{\varphi} : \mathbb{CP}^1 \to \mathbb{CP}^1$, the real dessin
$\Gamma = \widehat{\varphi}^{-1}(\mathbb{RP}^1)$, zeros/poles/$1$-points with conjugation and
Möbius covariance, logarithmic derivative numerator $H \in \mathbb{R}[X]$, critical-point degree
bound $\deg H \le |\iota| - 2$, and real critical-point saturation. (Open mapping, complement
components, harmonic polar decomposition, and witnesses live in `RealDessin.Harmonic`.)

## Main declarations

* Projective geometry: `embedRealProj`, `realProjLine`, `conjProj`, `conjProjHomeomorph`,
  `mem_realProjLine_iff_conjProj_eq`, `IsPosDet`, `mobiusAction`, `mobiusActionReal`,
  `mobiusHomeomorph`, `mobiusRealHomeomorph`, `swapMatrix`, `invProjComplex`,
  `invProjComplexHomeomorph`, `upperHalfSet`, `lowerHalfSet`, `upperHalfProj`, `lowerHalfProj`,
  `compl_realProjLine_eq`, `cayleyHomeomorph`, `locallyConnectedSpace_onePointComplex`
* Split rational maps: `SplitRatMap`, `SplitRatMap.IsRegular`, `SplitRatMap.evalReal`,
  `SplitRatMap.evalComplex`, `SplitRatMap.evalProj`, `SplitRatMap.dessinSet`,
  `SplitRatMap.IsZeroPoint`, `SplitRatMap.IsPolePoint`, `SplitRatMap.IsOnePoint`,
  `SplitRatMap.continuous_evalProj`, `SplitRatMap.evalProj_mobiusPullback`,
  `SplitRatMap.conjProj_evalProj`, `SplitRatMap.realProjLine_subset_dessinSet`
* Critical points: `SplitRatMap.logDerivNumPoly`, `SplitRatMap.IsNonSpecialCritPoint`,
  `SplitRatMap.logDerivNumPoly_ne_zero`, `SplitRatMap.natDegree_logDerivNumPoly_le`,
  `SplitRatMap.ncard_nonSpecialCritPoint_le`, `SplitRatMap.all_crit_real_of_ncard_real_crit_eq`,
  `SplitRatMap.deriv_deriv_evalReal_ne_zero_of_ncard_real_crit_eq`
-/

public section

open Filter Set Topology
open scoped ComplexConjugate OnePoint Polynomial

namespace RealDessin

/-! ### Projective line, conjugation, real Möbius action, half-planes, and Cayley map -/

section ProjectiveGeometry

/-- Canonical embedding $\iota_{\mathbb{R}} : \mathbb{RP}^1 \hookrightarrow \mathbb{CP}^1$. -/
def embedRealProj : OnePoint ℝ → OnePoint ℂ := OnePoint.map ((↑) : ℝ → ℂ)

lemma embedRealProj_def : embedRealProj = OnePoint.map ((↑) : ℝ → ℂ) := (rfl)

@[simp, grind =] lemma embedRealProj_infty : embedRealProj ∞ = ∞ := (rfl)

@[simp, grind =] lemma embedRealProj_coe (x : ℝ) :
    embedRealProj (x : OnePoint ℝ) = ((x : ℂ) : OnePoint ℂ) := (rfl)

/-- The real projective embedding $\mathbb{RP}^1 \hookrightarrow \mathbb{CP}^1$ is injective. -/
theorem embedRealProj_injective : Function.Injective embedRealProj :=
  TauCeti.onePointMap_injective_iff.mpr Complex.ofReal_injective

/-- The inclusion $\mathbb{RP}^1 \hookrightarrow \mathbb{CP}^1$ is a closed embedding. -/
theorem isClosedEmbedding_embedRealProj : Topology.IsClosedEmbedding embedRealProj :=
  TauCeti.isClosedEmbedding_onePointMap_iff.mpr Complex.isometry_ofReal.isClosedEmbedding

/-- The real projective line $\mathbb{RP}^1 \subseteq \mathbb{CP}^1$. -/
def realProjLine : Set (OnePoint ℂ) := range embedRealProj

lemma realProjLine_def : realProjLine = range embedRealProj := (rfl)

/-- The real projective line $\mathbb{RP}^1 \subseteq \mathbb{CP}^1$ is closed. -/
theorem isClosed_realProjLine : IsClosed realProjLine :=
  isClosedEmbedding_embedRealProj.isClosed_range

@[simp] lemma infty_mem_realProjLine : (∞ : OnePoint ℂ) ∈ realProjLine := ⟨∞, rfl⟩

lemma embedRealProj_mem_realProjLine (p : OnePoint ℝ) : embedRealProj p ∈ realProjLine := ⟨p, rfl⟩

@[simp, grind =] lemma coe_mem_realProjLine_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ realProjLine ↔ z.im = 0 := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hz ↦ ⟨(z.re : OnePoint ℝ), by
    rw [embedRealProj_coe, OnePoint.coe_eq_coe]; exact Complex.ext rfl (by simp [hz])⟩⟩
  induction p using OnePoint.rec with
  | infty => exact (OnePoint.infty_ne_coe z hp).elim
  | coe x => rw [← OnePoint.coe_injective hp, Complex.ofReal_im]

/-- Projective complex conjugation $\sigma : \mathbb{CP}^1 \to \mathbb{CP}^1$. -/
def conjProj : OnePoint ℂ → OnePoint ℂ := OnePoint.map (starRingEnd ℂ)

lemma conjProj_def : conjProj = OnePoint.map (starRingEnd ℂ) := (rfl)

@[simp, grind =] lemma conjProj_infty : conjProj ∞ = ∞ := (rfl)

@[simp, grind =] lemma conjProj_coe (z : ℂ) :
    conjProj (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) := (rfl)

@[simp] lemma conjProj_conjProj (p : OnePoint ℂ) : conjProj (conjProj p) = p :=
  TauCeti.onePointMap_involutive Complex.conj_conj p

@[simp] lemma conjProj_embedRealProj (p : OnePoint ℝ) :
    conjProj (embedRealProj p) = embedRealProj p := by induction p using OnePoint.rec <;> simp

@[simp, grind =] lemma conjProj_mem_realProjLine_iff (p : OnePoint ℂ) :
    conjProj p ∈ realProjLine ↔ p ∈ realProjLine := by
  induction p using OnePoint.rec <;> simp [Complex.conj_im]

lemma mem_realProjLine_iff_conjProj_eq (p : OnePoint ℂ) :
    p ∈ realProjLine ↔ conjProj p = p := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    simp only [coe_mem_realProjLine_iff, conjProj_coe, OnePoint.coe_eq_coe]
    exact ⟨fun hz ↦ Complex.ext rfl (by simp [hz]), fun h ↦ by
      have him := congr_arg Complex.im h; rw [Complex.conj_im] at him; linarith⟩

/-- Projective complex conjugation as an involutive homeomorphism of $\mathbb{CP}^1$. -/
noncomputable def conjProjHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjCLE.toHomeomorph.onePointCongr

@[simp] lemma conjProjHomeomorph_apply (p : OnePoint ℂ) : conjProjHomeomorph p = conjProj p := by
  induction p using OnePoint.rec <;> rfl

@[simp] lemma conjProjHomeomorph_symm : conjProjHomeomorph.symm = conjProjHomeomorph := by
  ext p; rw [Homeomorph.symm_apply_eq]; simp

private def swapMat (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swapMat_mul_self (R : Type*) [CommRing R] : swapMat R * swapMat R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The anti-diagonal swap matrix in $\mathrm{GL}_2(R)$, inducing $z \mapsto z^{-1}$. -/
def swapMatrix (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨swapMat R, swapMat R, swapMat_mul_self R, swapMat_mul_self R⟩

@[simp] lemma swapMatrix_mul_self (R : Type*) [CommRing R] :
    swapMatrix R * swapMatrix R = 1 := Units.ext (swapMat_mul_self R)

private lemma gl2_00_ne_zero {M : GL (Fin 2) ℝ} (hc : M.val 1 0 = 0) : M.val 0 0 ≠ 0 := fun h0 ↦ by
  have hdet := M.det_ne_zero; rw [Matrix.det_fin_two, hc, h0] at hdet; simp at hdet

private lemma gl2_num_ne_zero_real {M : GL (Fin 2) ℝ} {x : ℝ} (hden : M.val 1 0 * x + M.val 1 1 =
    0) :
    M.val 0 0 * x + M.val 0 1 ≠ 0 := fun hnum ↦ M.det_ne_zero <| by
  rw [Matrix.det_fin_two]; linear_combination M.val 0 0 * hden - M.val 1 0 * hnum

private lemma gl2_num_ne_zero_complex {M : GL (Fin 2) ℝ} {z : ℂ}
    (hden : (M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ) = 0) :
    (M.val 0 0 : ℂ) * z + (M.val 0 1 : ℂ) ≠ 0 := fun hnum ↦
  Complex.ofReal_ne_zero.mpr M.det_ne_zero <| by
    rw [Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination (M.val 0 0 : ℂ) * hden - (M.val 1 0 : ℂ) * hnum

/-- Positive-determinant condition $\det M > 0$ on $M \in \mathrm{GL}_2(\mathbb{R})$. -/
def IsPosDet (M : GL (Fin 2) ℝ) : Prop := 0 < M.val.det

@[simp, grind =] lemma isPosDet_iff (M : GL (Fin 2) ℝ) : IsPosDet M ↔ 0 < M.val.det := Iff.rfl

/-- Canonical Möbius action of $M \in \mathrm{GL}_2(\mathbb{R})$ on $\mathbb{CP}^1$. -/
noncomputable def mobiusAction (M : GL (Fin 2) ℝ) (p : OnePoint ℂ) : OnePoint ℂ :=
  let _ := Classical.decEq ℂ; (M.map (algebraMap ℝ ℂ)) • p

/-- Canonical Möbius action of $M \in \mathrm{GL}_2(\mathbb{R})$ on $\mathbb{RP}^1$. -/
noncomputable def mobiusActionReal (M : GL (Fin 2) ℝ) (p : OnePoint ℝ) : OnePoint ℝ :=
  let _ := Classical.decEq ℝ; M • p

lemma mobiusAction_infty_of_eq_zero {M : GL (Fin 2) ℝ} (hc : M.val 1 0 = 0) :
    mobiusAction M ∞ = ∞ := by
  let _ := Classical.decEq ℂ; rw [mobiusAction, OnePoint.smul_infty_eq_ite]; simp [hc]

lemma mobiusAction_infty_of_ne_zero {M : GL (Fin 2) ℝ} (hc : M.val 1 0 ≠ 0) :
    mobiusAction M ∞ = (((M.val 0 0 / M.val 1 0 : ℝ) : ℂ) : OnePoint ℂ) := by
  let _ := Classical.decEq ℂ; rw [mobiusAction, OnePoint.smul_infty_eq_ite]; simp [hc]

lemma mobiusAction_coe_of_eq_zero {M : GL (Fin 2) ℝ} {z : ℂ}
    (h : (M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ) = 0) : mobiusAction M (z : OnePoint ℂ) = ∞ := by
  let _ := Classical.decEq ℂ; rw [mobiusAction, OnePoint.smul_some_eq_ite]; simp [h]

lemma mobiusAction_coe_of_ne_zero {M : GL (Fin 2) ℝ} {z : ℂ}
    (h : (M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ) ≠ 0) : mobiusAction M (z : OnePoint ℂ) =
      ((((M.val 0 0 : ℂ) * z + (M.val 0 1 : ℂ)) /
        ((M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ)) : ℂ) : OnePoint ℂ) := by
  let _ := Classical.decEq ℂ; rw [mobiusAction, OnePoint.smul_some_eq_ite]; simp [h]

lemma mobiusActionReal_infty_of_eq_zero {M : GL (Fin 2) ℝ} (hc : M.val 1 0 = 0) :
    mobiusActionReal M ∞ = ∞ := by
  let _ := Classical.decEq ℝ; rw [mobiusActionReal, OnePoint.smul_infty_eq_ite]; simp [hc]

lemma mobiusActionReal_infty_of_ne_zero {M : GL (Fin 2) ℝ} (hc : M.val 1 0 ≠ 0) :
    mobiusActionReal M ∞ = ((M.val 0 0 / M.val 1 0 : ℝ) : OnePoint ℝ) := by
  let _ := Classical.decEq ℝ; rw [mobiusActionReal, OnePoint.smul_infty_eq_ite]; simp [hc]

lemma mobiusActionReal_coe_of_eq_zero {M : GL (Fin 2) ℝ} {x : ℝ}
    (h : M.val 1 0 * x + M.val 1 1 = 0) : mobiusActionReal M (x : OnePoint ℝ) = ∞ := by
  let _ := Classical.decEq ℝ; rw [mobiusActionReal, OnePoint.smul_some_eq_ite]; simp [h]

lemma mobiusActionReal_coe_of_ne_zero {M : GL (Fin 2) ℝ} {x : ℝ}
    (h : M.val 1 0 * x + M.val 1 1 ≠ 0) : mobiusActionReal M (x : OnePoint ℝ) =
      (((M.val 0 0 * x + M.val 0 1) / (M.val 1 0 * x + M.val 1 1) : ℝ) : OnePoint ℝ) := by
  let _ := Classical.decEq ℝ; rw [mobiusActionReal, OnePoint.smul_some_eq_ite]; simp [h]

@[simp] lemma mobiusAction_one (p : OnePoint ℂ) : mobiusAction 1 p = p := by
  let _ := Classical.decEq ℂ; rw [mobiusAction, map_one, one_smul]

@[simp] lemma mobiusAction_mul (M N : GL (Fin 2) ℝ) (p : OnePoint ℂ) :
    mobiusAction (M * N) p = mobiusAction M (mobiusAction N p) := by
  let _ := Classical.decEq ℂ; rw [mobiusAction, map_mul, mul_smul]; rfl

@[simp] lemma mobiusAction_inv_mobiusAction (M : GL (Fin 2) ℝ) (p : OnePoint ℂ) :
    mobiusAction M⁻¹ (mobiusAction M p) = p := by
  rw [← mobiusAction_mul, inv_mul_cancel, mobiusAction_one]

@[simp] lemma mobiusAction_mobiusAction_inv (M : GL (Fin 2) ℝ) (p : OnePoint ℂ) :
    mobiusAction M (mobiusAction M⁻¹ p) = p := by
  rw [← mobiusAction_mul, mul_inv_cancel, mobiusAction_one]

@[simp] lemma mobiusActionReal_one (p : OnePoint ℝ) : mobiusActionReal 1 p = p := by
  let _ := Classical.decEq ℝ; exact one_smul (GL (Fin 2) ℝ) p

@[simp] lemma mobiusActionReal_mul (M N : GL (Fin 2) ℝ) (p : OnePoint ℝ) :
    mobiusActionReal (M * N) p = mobiusActionReal M (mobiusActionReal N p) := by
  let _ := Classical.decEq ℝ; exact mul_smul M N p

@[simp] lemma mobiusActionReal_inv_mobiusActionReal (M : GL (Fin 2) ℝ) (p : OnePoint ℝ) :
    mobiusActionReal M⁻¹ (mobiusActionReal M p) = p := by
  rw [← mobiusActionReal_mul, inv_mul_cancel, mobiusActionReal_one]

@[simp] lemma mobiusActionReal_mobiusActionReal_inv (M : GL (Fin 2) ℝ) (p : OnePoint ℝ) :
    mobiusActionReal M (mobiusActionReal M⁻¹ p) = p := by
  rw [← mobiusActionReal_mul, mul_inv_cancel, mobiusActionReal_one]

/-- Real Möbius action as a homeomorphism of $\mathbb{CP}^1$. -/
noncomputable def mobiusHomeomorph (M : GL (Fin 2) ℝ) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := mobiusAction M; invFun := mobiusAction M⁻¹
  left_inv := mobiusAction_inv_mobiusAction M; right_inv := mobiusAction_mobiusAction_inv M
  continuous_toFun := by
    let _ := Classical.decEq ℂ; exact continuous_const_smul (M.map (algebraMap ℝ ℂ))
  continuous_invFun := by
    let _ := Classical.decEq ℂ; exact continuous_const_smul (M⁻¹.map (algebraMap ℝ ℂ))

@[simp] lemma mobiusHomeomorph_apply (M : GL (Fin 2) ℝ) (p : OnePoint ℂ) :
    mobiusHomeomorph M p = mobiusAction M p := (rfl)

@[simp] lemma mobiusHomeomorph_symm (M : GL (Fin 2) ℝ) :
    (mobiusHomeomorph M).symm = mobiusHomeomorph M⁻¹ := (rfl)

/-- Real Möbius action as a homeomorphism of $\mathbb{RP}^1$. -/
noncomputable def mobiusRealHomeomorph (M : GL (Fin 2) ℝ) : OnePoint ℝ ≃ₜ OnePoint ℝ where
  toFun := mobiusActionReal M; invFun := mobiusActionReal M⁻¹
  left_inv := mobiusActionReal_inv_mobiusActionReal M
  right_inv := mobiusActionReal_mobiusActionReal_inv M
  continuous_toFun := by let _ := Classical.decEq ℝ; exact continuous_const_smul M
  continuous_invFun := by let _ := Classical.decEq ℝ; exact continuous_const_smul M⁻¹

@[simp] lemma mobiusRealHomeomorph_apply (M : GL (Fin 2) ℝ) (p : OnePoint ℝ) :
    mobiusRealHomeomorph M p = mobiusActionReal M p := (rfl)

@[simp] lemma mobiusRealHomeomorph_symm (M : GL (Fin 2) ℝ) :
    (mobiusRealHomeomorph M).symm = mobiusRealHomeomorph M⁻¹ := (rfl)

@[simp] lemma mobiusAction_embedRealProj (M : GL (Fin 2) ℝ) (p : OnePoint ℝ) :
    mobiusAction M (embedRealProj p) = embedRealProj (mobiusActionReal M p) := by
  let _ := Classical.decEq ℝ; let _ := Classical.decEq ℂ
  exact (OnePoint.map_smul (algebraMap ℝ ℂ) M p).symm

lemma mobiusAction_conjProj (M : GL (Fin 2) ℝ) (p : OnePoint ℂ) :
    mobiusAction M (conjProj p) = conjProj (mobiusAction M p) := by
  let _ := Classical.decEq ℂ
  have h := OnePoint.map_smul (starRingEnd ℂ) (M.map (algebraMap ℝ ℂ)) p
  rw [show (M.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = M.map (algebraMap ℝ ℂ) by ext; simp] at h
  exact h.symm

@[simp, grind =] lemma mobiusAction_mem_realProjLine_iff (M : GL (Fin 2) ℝ) (p : OnePoint ℂ) :
    mobiusAction M p ∈ realProjLine ↔ p ∈ realProjLine :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨mobiusActionReal M⁻¹ x, by
      rw [← mobiusAction_embedRealProj, hx, mobiusAction_inv_mobiusAction]⟩,
   fun ⟨x, hx⟩ ↦ hx ▸ by rw [mobiusAction_embedRealProj]; exact embedRealProj_mem_realProjLine _⟩

/-- Projective inversion $z \mapsto z^{-1}$ on $\mathbb{CP}^1$, exchanging $0$ and $\infty$. -/
noncomputable def invProjComplex (p : OnePoint ℂ) : OnePoint ℂ := mobiusAction (swapMatrix ℝ) p

lemma invProjComplex_def (p : OnePoint ℂ) :
    invProjComplex p = mobiusAction (swapMatrix ℝ) p := (rfl)

@[simp, grind =] lemma invProjComplex_infty : invProjComplex ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  rw [invProjComplex, mobiusAction_infty_of_ne_zero (by simp [swapMatrix, swapMat])]
  simp [swapMatrix, swapMat]

@[simp, grind =] lemma invProjComplex_zero : invProjComplex ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [invProjComplex, mobiusAction_coe_of_eq_zero]; simp [swapMatrix, swapMat]

lemma invProjComplex_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    invProjComplex (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [invProjComplex, mobiusAction_coe_of_ne_zero (by simp [swapMatrix, swapMat, hz])]
  simp [swapMatrix, swapMat]

@[simp, grind =] lemma invProjComplex_one :
    invProjComplex ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  rw [invProjComplex_coe_of_ne_zero one_ne_zero, inv_one]

@[simp] lemma invProjComplex_invProjComplex (p : OnePoint ℂ) :
    invProjComplex (invProjComplex p) = p := by
  rw [invProjComplex, invProjComplex, ← mobiusAction_mul, swapMatrix_mul_self, mobiusAction_one]

lemma invProjComplex_conjProj (p : OnePoint ℂ) :
    invProjComplex (conjProj p) = conjProj (invProjComplex p) := mobiusAction_conjProj _ p

@[simp, grind =] lemma invProjComplex_mem_realProjLine_iff (p : OnePoint ℂ) :
    invProjComplex p ∈ realProjLine ↔ p ∈ realProjLine := mobiusAction_mem_realProjLine_iff _ p

/-- Projective inversion as an involutive homeomorphism of $\mathbb{CP}^1$. -/
noncomputable def invProjComplexHomeomorph : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  mobiusHomeomorph (swapMatrix ℝ)

@[simp] lemma invProjComplexHomeomorph_apply (p : OnePoint ℂ) :
    invProjComplexHomeomorph p = invProjComplex p := (rfl)

@[simp] lemma invProjComplexHomeomorph_symm :
    invProjComplexHomeomorph.symm = invProjComplexHomeomorph := by
  ext p; rw [Homeomorph.symm_apply_eq]; exact (invProjComplex_invProjComplex p).symm

/-- The open upper half-plane $\mathbb{H} = \{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
def upperHalfSet : Set ℂ := {z : ℂ | 0 < z.im}

/-- The open lower half-plane $\mathbb{H}_- = \{z \in \mathbb{C} \mid \mathrm{Im}(z) < 0\}$. -/
def lowerHalfSet : Set ℂ := {z : ℂ | z.im < 0}

@[simp, grind =] lemma mem_upperHalfSet_iff (z : ℂ) : z ∈ upperHalfSet ↔ 0 < z.im := Iff.rfl

@[simp, grind =] lemma mem_lowerHalfSet_iff (z : ℂ) : z ∈ lowerHalfSet ↔ z.im < 0 := Iff.rfl

/-- The open upper half-plane is open in $\mathbb{C}$. -/
theorem isOpen_upperHalfSet : IsOpen upperHalfSet :=
  isOpen_lt continuous_const Complex.continuous_im

/-- The open lower half-plane is open in $\mathbb{C}$. -/
theorem isOpen_lowerHalfSet : IsOpen lowerHalfSet :=
  isOpen_lt Complex.continuous_im continuous_const

/-- The open upper half-plane is convex over $\mathbb{R}$. -/
theorem convex_upperHalfSet : Convex ℝ upperHalfSet := convex_halfSpace_gt Complex.imCLM.isLinear 0

/-- The open lower half-plane is convex over $\mathbb{R}$. -/
theorem convex_lowerHalfSet : Convex ℝ lowerHalfSet := convex_halfSpace_lt Complex.imCLM.isLinear 0

/-- Positive-determinant real Möbius transformations preserve $\mathbb{H}$. -/
theorem mobiusAction_mem_upperHalfSet {M : GL (Fin 2) ℝ} (hM : IsPosDet M) {z : ℂ}
    (hz : z ∈ upperHalfSet) :
    ∃ w ∈ upperHalfSet, mobiusAction M (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
  have hden : (M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ) ≠ 0 := fun h0 ↦ by
    have hc : M.val 1 0 = 0 :=
      (mul_eq_zero.mp (by simpa using congr_arg Complex.im h0)).resolve_right hz.ne'
    have hd : M.val 1 1 = 0 := by simpa [hc] using h0
    have hdet := M.det_ne_zero; rw [Matrix.det_fin_two, hc, hd] at hdet; simp at hdet
  refine ⟨((M.val 0 0 : ℂ) * z + (M.val 0 1 : ℂ)) / ((M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ)), ?_,
    mobiusAction_coe_of_ne_zero hden⟩
  rw [mem_upperHalfSet_iff, Complex.div_im, div_sub_div_same,
    show ((M.val 0 0 : ℂ) * z + (M.val 0 1 : ℂ)).im * ((M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ)).re -
      ((M.val 0 0 : ℂ) * z + (M.val 0 1 : ℂ)).re * ((M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ)).im =
      M.val.det * z.im by simp [Matrix.det_fin_two]; ring]
  exact div_pos (mul_pos hM hz) (Complex.normSq_pos.mpr hden)

/-- The open upper half-plane embedded in $\mathbb{CP}^1$. -/
def upperHalfProj : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' upperHalfSet

/-- The open lower half-plane embedded in $\mathbb{CP}^1$. -/
def lowerHalfProj : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' lowerHalfSet

@[simp, grind =] lemma coe_mem_upperHalfProj_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ upperHalfProj ↔ 0 < z.im := by simp [upperHalfProj]

@[simp, grind =] lemma coe_mem_lowerHalfProj_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ lowerHalfProj ↔ z.im < 0 := by simp [lowerHalfProj]

@[simp] lemma infty_notMem_upperHalfProj : (∞ : OnePoint ℂ) ∉ upperHalfProj :=
  fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz

@[simp] lemma infty_notMem_lowerHalfProj : (∞ : OnePoint ℂ) ∉ lowerHalfProj :=
  fun ⟨z, _, hz⟩ ↦ OnePoint.coe_ne_infty z hz

/-- The embedded open upper half-plane is open in $\mathbb{CP}^1$. -/
theorem isOpen_upperHalfProj : IsOpen upperHalfProj :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_upperHalfSet

/-- The embedded open lower half-plane is open in $\mathbb{CP}^1$. -/
theorem isOpen_lowerHalfProj : IsOpen lowerHalfProj :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_lowerHalfSet

/-- The embedded open upper half-plane is connected in $\mathbb{CP}^1$. -/
theorem isConnected_upperHalfProj : IsConnected upperHalfProj :=
  IsConnected.image ⟨⟨Complex.I, by simp⟩, convex_upperHalfSet.isPreconnected⟩ _
    OnePoint.continuous_coe.continuousOn

/-- The embedded open lower half-plane is connected in $\mathbb{CP}^1$. -/
theorem isConnected_lowerHalfProj : IsConnected lowerHalfProj :=
  IsConnected.image ⟨⟨-Complex.I, by simp⟩, convex_lowerHalfSet.isPreconnected⟩ _
    OnePoint.continuous_coe.continuousOn

/-- The embedded open upper and lower half-planes are disjoint. -/
theorem disjoint_upperHalfProj_lowerHalfProj : Disjoint upperHalfProj lowerHalfProj :=
  Set.disjoint_left.mpr fun _ ⟨_, hz, hEq⟩ hl ↦ lt_asymm hz (by simpa [← hEq] using hl)

/-- Decomposition $\mathbb{CP}^1 \setminus \mathbb{RP}^1 = \mathbb{H} \sqcup \mathbb{H}_-$. -/
theorem compl_realProjLine_eq : realProjLineᶜ = upperHalfProj ∪ lowerHalfProj := by
  ext p; induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    simp only [mem_compl_iff, coe_mem_realProjLine_iff, mem_union, coe_mem_upperHalfProj_iff,
      coe_mem_lowerHalfProj_iff]
    exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩

/-- The frontier of the embedded open upper half-plane in $\mathbb{CP}^1$ is $\mathbb{RP}^1$. -/
theorem frontier_upperHalfProj : frontier upperHalfProj = realProjLine := by
  ext p; rw [frontier, isOpen_upperHalfProj.interior_eq]
  induction p using OnePoint.rec with
  | infty =>
    rw [Set.mem_sdiff]; simp only [infty_notMem_upperHalfProj, not_false_eq_true, and_true,
      infty_mem_realProjLine, iff_true]
    refine mem_closure_iff.mpr fun U hU hinf ↦ ?_
    obtain ⟨R, hR⟩ :=
      ((OnePoint.isOpen_iff_of_mem hinf).mp hU).2.isBounded.subset_closedBall (0 : ℂ)
    set r : ℝ := max R 0 + 1; have hr : 0 < r := by positivity
    refine ⟨(((r : ℂ) * Complex.I : ℂ) : OnePoint ℂ), by_contra fun hnot ↦ ?_, by simpa using hr⟩
    have hle : ‖(r : ℂ) * Complex.I‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hnot
    have hnorm : ‖(r : ℂ) * Complex.I‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one]
    linarith [le_max_left R 0]
  | coe z =>
    rw [Set.mem_sdiff, coe_mem_upperHalfProj_iff, coe_mem_realProjLine_iff]
    refine ⟨fun ⟨hcl, hnot⟩ ↦ by_contra fun hne ↦ ?_, fun hzim ↦
      ⟨mem_closure_iff.mpr fun U hU hzU ↦ ?_, by linarith⟩⟩
    · obtain ⟨q, hqL, hqU⟩ := mem_closure_iff.mp hcl lowerHalfProj isOpen_lowerHalfProj
        ((coe_mem_lowerHalfProj_iff z).mpr (lt_of_le_of_ne (not_lt.mp hnot) hne))
      exact Set.disjoint_left.mp disjoint_upperHalfProj_lowerHalfProj hqU hqL
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage OnePoint.continuous_coe) z hzU
      refine ⟨((z + ((ε / 2 : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ), hball ?_,
        by simp [hzim, half_pos hε]⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hε).le, Complex.norm_I, mul_one]; exact half_lt_self hε

/-- The frontier of the embedded open lower half-plane in $\mathbb{CP}^1$ is $\mathbb{RP}^1$. -/
theorem frontier_lowerHalfProj : frontier lowerHalfProj = realProjLine := by
  have himg : lowerHalfProj = conjProjHomeomorph '' upperHalfProj := by
    ext p; rw [conjProjHomeomorph.image_eq_preimage_symm, conjProjHomeomorph_symm]
    induction p using OnePoint.rec <;> simp [Complex.conj_im]
  rw [himg, ← conjProjHomeomorph.image_frontier, frontier_upperHalfProj,
    conjProjHomeomorph.image_eq_preimage_symm, conjProjHomeomorph_symm]
  ext p; simp

/-- The Cayley homeomorphism $\kappa : \mathbb{H} \xrightarrow{\sim} \mathbb{D}$,
$z \mapsto (z - i) / (z + i)$. -/
noncomputable def cayleyHomeomorph : upperHalfSet ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun z := ⟨(z.val - Complex.I) / (z.val + Complex.I),
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo z.property⟩
  invFun w := ⟨Complex.I * (1 + w.val) / (1 - w.val),
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo w.property⟩
  left_inv z := Subtype.ext <| TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg z.property.le)
  right_inv w := Subtype.ext <| by
    have hsub : 1 - w.val ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hm : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := h ▸ w.property; simp at hm
    have hden : Complex.I * (1 + w.val) / (1 - w.val) + Complex.I ≠ 0 := by
      rw [show Complex.I * (1 + w.val) / (1 - w.val) + Complex.I = 2 * Complex.I / (1 - w.val) by
        field_simp [hsub]; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsub
    field_simp [hsub, hden]; ring
  continuous_toFun := ((continuous_subtypeVal.sub continuous_const).div
    (continuous_subtypeVal.add continuous_const) fun z ↦
      TauCeti.add_I_ne_zero_of_im_nonneg z.property.le).subtype_mk _
  continuous_invFun := ((continuous_const.mul (continuous_const.add continuous_subtypeVal)).div
    (continuous_const.sub continuous_subtypeVal) fun w hw ↦ by
      have h1 : (w : ℂ) = 1 := (sub_eq_zero.mp hw).symm
      have hm : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := h1 ▸ w.property
      simp at hm).subtype_mk _

@[simp] lemma cayleyHomeomorph_apply (z : upperHalfSet) :
    (cayleyHomeomorph z : ℂ) = (z.val - Complex.I) / (z.val + Complex.I) := (rfl)

@[simp] lemma cayleyHomeomorph_symm_apply (w : Metric.ball (0 : ℂ) 1) :
    (cayleyHomeomorph.symm w : ℂ) = Complex.I * (1 + w.val) / (1 - w.val) := (rfl)

/-- The Riemann sphere $\mathbb{CP}^1 = \mathrm{OnePoint}\,\mathbb{C}$ is locally connected. -/
theorem locallyConnectedSpace_onePointComplex : LocallyConnectedSpace (OnePoint ℂ) := by
  have hcoe : ∀ (z : ℂ) (U : Set (OnePoint ℂ)), U ∈ 𝓝 (z : OnePoint ℂ) →
      ∃ V ∈ 𝓝 (z : OnePoint ℂ), IsPreconnected V ∧ V ⊆ U := fun z U hU ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hU)
    exact ⟨((↑) : ℂ → OnePoint ℂ) '' Metric.ball z ε,
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨z, Metric.mem_ball_self hε, rfl⟩,
      (((convex_ball z ε).isConnected (Metric.nonempty_ball.mpr hε)).image _
        OnePoint.continuous_coe.continuousOn).isPreconnected,
      fun _ ⟨_, hw, hEq⟩ ↦ hEq ▸ hball hw⟩
  rw [locallyConnectedSpace_iff_connected_subsets]; intro p U hU
  induction p using OnePoint.rec with
  | coe z => exact hcoe z U hU
  | infty =>
    have h0 : invProjComplexHomeomorph ((0 : ℂ) : OnePoint ℂ) = ∞ := by simp
    obtain ⟨V, hV_nhds, hV_conn, hV_sub⟩ := hcoe 0 (invProjComplexHomeomorph ⁻¹' U)
      (invProjComplexHomeomorph.continuous.continuousAt.preimage_mem_nhds (h0.symm ▸ hU))
    exact ⟨invProjComplexHomeomorph '' V,
      by rw [← h0, ← invProjComplexHomeomorph.map_nhds_eq]; exact Filter.image_mem_map hV_nhds,
      hV_conn.image _ invProjComplexHomeomorph.continuous.continuousOn,
      fun _ ⟨_, hq, hEq⟩ ↦ hEq ▸ hV_sub hq⟩

end ProjectiveGeometry

/-! ### Split real rational maps, projective extension, and Möbius covariance -/

section SplitRatMapCore

/-- A split real rational map $\varphi(z) = c \prod_{k \in \iota} (a_k + b_k z)^{\lambda_k}$. -/
@[ext] structure SplitRatMap (ι : Type*) where
  /-- Leading real constant $c$. -/
  leadConst : ℝ
  /-- Constant coefficients $a_k \in \mathbb{R}$. -/
  constCoeff : ι → ℝ
  /-- Linear coefficients $b_k \in \mathbb{R}$. -/
  linCoeff : ι → ℝ
  /-- Integer multiplicities $\lambda_k \in \mathbb{Z}$. -/
  mult : ι → ℤ

namespace SplitRatMap

variable {ι : Type*}

/-- Linear polynomial factor $a_k + b_k X \in \mathbb{R}[X]$. -/
noncomputable def factorPoly (φ : SplitRatMap ι) (k : ι) : ℝ[X] :=
  Polynomial.C (φ.constCoeff k) + Polynomial.C (φ.linCoeff k) * Polynomial.X

lemma factorPoly_def (φ : SplitRatMap ι) (k : ι) :
    φ.factorPoly k =
      Polynomial.C (φ.constCoeff k) + Polynomial.C (φ.linCoeff k) * Polynomial.X := (rfl)

/-- Complex evaluation $a_k + b_k z$ of the $k$-th linear factor of `φ`. -/
def factorEval (φ : SplitRatMap ι) (k : ι) (z : ℂ) : ℂ :=
  (φ.constCoeff k : ℂ) + (φ.linCoeff k : ℂ) * z

lemma factorEval_def (φ : SplitRatMap ι) (k : ι) (z : ℂ) :
    φ.factorEval k z = (φ.constCoeff k : ℂ) + (φ.linCoeff k : ℂ) * z := (rfl)

@[simp, grind =] lemma eval_factorPoly (φ : SplitRatMap ι) (k : ι) (x : ℝ) :
    (φ.factorPoly k).eval x = φ.constCoeff k + φ.linCoeff k * x := by simp [factorPoly_def]

@[simp, grind =] lemma aeval_factorPoly (φ : SplitRatMap ι) (k : ι) (z : ℂ) :
    Polynomial.aeval z (φ.factorPoly k) = φ.factorEval k z := by
  simp [factorPoly_def, factorEval_def]

@[simp, grind =] lemma factorEval_ofReal (φ : SplitRatMap ι) (k : ι) (x : ℝ) :
    φ.factorEval k (x : ℂ) = ((φ.constCoeff k + φ.linCoeff k * x : ℝ) : ℂ) := by
  simp [factorEval_def]

@[simp, grind =] lemma factorEval_conj (φ : SplitRatMap ι) (k : ι) (z : ℂ) :
    φ.factorEval k (conj z) = conj (φ.factorEval k z) := by simp [factorEval_def]

/-- Projective root $r_k \in \mathbb{RP}^1$ of the $k$-th factor. -/
noncomputable def projRoot (φ : SplitRatMap ι) (k : ι) : OnePoint ℝ :=
  let _ := Classical.decEq ℝ
  if φ.linCoeff k = 0 then ∞ else ((-φ.constCoeff k / φ.linCoeff k : ℝ) : OnePoint ℝ)

lemma projRoot_of_linCoeff_eq_zero {φ : SplitRatMap ι} {k : ι} (hb : φ.linCoeff k = 0) :
    φ.projRoot k = ∞ := by simp [projRoot, hb]

lemma projRoot_of_linCoeff_ne_zero {φ : SplitRatMap ι} {k : ι} (hb : φ.linCoeff k ≠ 0) :
    φ.projRoot k = ((-φ.constCoeff k / φ.linCoeff k : ℝ) : OnePoint ℝ) := by simp [projRoot, hb]

@[simp, grind =] lemma projRoot_eq_infty_iff (φ : SplitRatMap ι) (k : ι) :
    φ.projRoot k = ∞ ↔ φ.linCoeff k = 0 := by simp [projRoot]

lemma factorEval_eq_zero_iff {φ : SplitRatMap ι} {k : ι}
    (hk : φ.constCoeff k ≠ 0 ∨ φ.linCoeff k ≠ 0) (z : ℂ) :
    φ.factorEval k z = 0 ↔ (z : OnePoint ℂ) = embedRealProj (φ.projRoot k) := by
  by_cases hb : φ.linCoeff k = 0
  · rw [projRoot_of_linCoeff_eq_zero hb, embedRealProj_infty, factorEval_def, hb,
      Complex.ofReal_zero, zero_mul, add_zero]
    exact ⟨fun h ↦ ((hk.resolve_right (not_not.mpr hb)) (Complex.ofReal_eq_zero.mp h)).elim,
      fun h ↦ (OnePoint.coe_ne_infty z h).elim⟩
  · rw [projRoot_of_linCoeff_ne_zero hb, embedRealProj_coe, OnePoint.coe_eq_coe, factorEval_def]
    have hbc : (φ.linCoeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    exact ⟨fun h0 ↦ by rw [Complex.ofReal_div, Complex.ofReal_neg, eq_div_iff hbc, mul_comm,
        eq_neg_of_add_eq_zero_right h0], fun hz ↦ by
        rw [hz, Complex.ofReal_div, Complex.ofReal_neg, mul_div_cancel₀ _ hbc, add_neg_cancel]⟩

/-- Reciprocal split real rational map $\varphi^{-1}$. -/
noncomputable def inv (φ : SplitRatMap ι) : SplitRatMap ι :=
  ⟨φ.leadConst⁻¹, φ.constCoeff, φ.linCoeff, fun k ↦ -φ.mult k⟩

@[simp, grind =] lemma inv_leadConst (φ : SplitRatMap ι) : φ.inv.leadConst = φ.leadConst⁻¹ := (rfl)

@[simp, grind =] lemma inv_constCoeff (φ : SplitRatMap ι) : φ.inv.constCoeff = φ.constCoeff := (rfl)

@[simp, grind =] lemma inv_linCoeff (φ : SplitRatMap ι) : φ.inv.linCoeff = φ.linCoeff := (rfl)

@[simp, grind =] lemma inv_mult (φ : SplitRatMap ι) (k : ι) : φ.inv.mult k = -φ.mult k := (rfl)

@[simp, grind =] lemma factorEval_inv (φ : SplitRatMap ι) (k : ι) (z : ℂ) :
    φ.inv.factorEval k z = φ.factorEval k z := (rfl)

@[simp, grind =] lemma projRoot_inv (φ : SplitRatMap ι) (k : ι) :
    φ.inv.projRoot k = φ.projRoot k := (rfl)

/-- Möbius pullback of `φ` along $M \in \mathrm{GL}_2(\mathbb{R})$. -/
def mobiusPullback (M : GL (Fin 2) ℝ) (φ : SplitRatMap ι) : SplitRatMap ι :=
  ⟨φ.leadConst, fun k ↦ φ.constCoeff k * M.val 1 1 + φ.linCoeff k * M.val 0 1,
    fun k ↦ φ.constCoeff k * M.val 1 0 + φ.linCoeff k * M.val 0 0, φ.mult⟩

@[simp, grind =] lemma mobiusPullback_leadConst (M : GL (Fin 2) ℝ) (φ : SplitRatMap ι) :
    (φ.mobiusPullback M).leadConst = φ.leadConst := (rfl)

@[simp, grind =] lemma mobiusPullback_constCoeff (M : GL (Fin 2) ℝ) (φ : SplitRatMap ι) (k : ι) :
    (φ.mobiusPullback M).constCoeff k = φ.constCoeff k * M.val 1 1 + φ.linCoeff k * M.val 0 1 :=
      (rfl)

@[simp, grind =] lemma mobiusPullback_linCoeff (M : GL (Fin 2) ℝ) (φ : SplitRatMap ι) (k : ι) :
    (φ.mobiusPullback M).linCoeff k = φ.constCoeff k * M.val 1 0 + φ.linCoeff k * M.val 0 0 := (rfl)

@[simp, grind =] lemma mobiusPullback_mult (M : GL (Fin 2) ℝ) (φ : SplitRatMap ι) :
    (φ.mobiusPullback M).mult = φ.mult := (rfl)

@[simp] lemma mobiusPullback_one (φ : SplitRatMap ι) : φ.mobiusPullback 1 = φ := by
  ext k <;> simp [mobiusPullback]

lemma mobiusPullback_mul (M N : GL (Fin 2) ℝ) (φ : SplitRatMap ι) :
    φ.mobiusPullback (M * N) = (φ.mobiusPullback M).mobiusPullback N := by
  ext k <;> simp [mobiusPullback, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma factorEval_mobiusPullback (M : GL (Fin 2) ℝ) (φ : SplitRatMap ι) (k : ι) (z : ℂ) :
    (φ.mobiusPullback M).factorEval k z =
      (φ.constCoeff k : ℂ) * ((M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ)) +
        (φ.linCoeff k : ℂ) * ((M.val 0 0 : ℂ) * z + (M.val 0 1 : ℂ)) := by
  simp only [factorEval_def, mobiusPullback_constCoeff, mobiusPullback_linCoeff,
    Complex.ofReal_add, Complex.ofReal_mul]; ring

lemma factorEval_mobiusPullback_of_den_ne_zero (M : GL (Fin 2) ℝ) (φ : SplitRatMap ι) (k : ι)
    {z : ℂ} (hden : (M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ) ≠ 0) :
    (φ.mobiusPullback M).factorEval k z = ((M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ)) *
      φ.factorEval k
        (((M.val 0 0 : ℂ) * z + (M.val 0 1 : ℂ)) / ((M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ))) := by
  rw [factorEval_mobiusPullback, factorEval_def, mul_add]; field_simp [hden]

/-- Regularity predicate for a split real rational map on a finite index set $\iota$. -/
def IsRegular [Fintype ι] (φ : SplitRatMap ι) : Prop :=
  φ.leadConst ≠ 0 ∧ (∀ k : ι, φ.constCoeff k ≠ 0 ∨ φ.linCoeff k ≠ 0) ∧
    (∀ k : ι, φ.mult k ≠ 0) ∧ ∑ k : ι, φ.mult k = 0 ∧ Function.Injective φ.projRoot

@[simp, grind =] lemma isRegular_iff [Fintype ι] (φ : SplitRatMap ι) :
    φ.IsRegular ↔ φ.leadConst ≠ 0 ∧ (∀ k : ι, φ.constCoeff k ≠ 0 ∨ φ.linCoeff k ≠ 0) ∧
      (∀ k : ι, φ.mult k ≠ 0) ∧ ∑ k : ι, φ.mult k = 0 ∧ Function.Injective φ.projRoot := Iff.rfl

lemma IsRegular.leadConst_ne_zero [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular) :
    φ.leadConst ≠ 0 := hφ.1

lemma IsRegular.factor_nontrivial [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular) (k : ι) :
    φ.constCoeff k ≠ 0 ∨ φ.linCoeff k ≠ 0 := hφ.2.1 k

lemma IsRegular.mult_ne_zero [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular) (k : ι) :
    φ.mult k ≠ 0 := hφ.2.2.1 k

lemma IsRegular.sum_mult_eq_zero [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular) :
    ∑ k : ι, φ.mult k = 0 := hφ.2.2.2.1

lemma IsRegular.projRoot_injective [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular) :
    Function.Injective φ.projRoot := hφ.2.2.2.2

private lemma IsRegular.eq_of_factorEval_eq_zero [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    {j k : ι} {z : ℂ} (hj : φ.factorEval j z = 0) (hk : φ.factorEval k z = 0) : j = k :=
  hφ.projRoot_injective <| embedRealProj_injective <|
    ((factorEval_eq_zero_iff (hφ.factor_nontrivial j) z).mp hj).symm.trans
      ((factorEval_eq_zero_iff (hφ.factor_nontrivial k) z).mp hk)

lemma IsRegular.inv [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular) : φ.inv.IsRegular :=
  ⟨inv_ne_zero hφ.leadConst_ne_zero, hφ.factor_nontrivial,
    fun k ↦ neg_ne_zero.mpr (hφ.mult_ne_zero k), by simp [hφ.sum_mult_eq_zero],
    hφ.projRoot_injective⟩

lemma projRoot_mobiusPullback (M : GL (Fin 2) ℝ) {φ : SplitRatMap ι} {k : ι}
    (hk : φ.constCoeff k ≠ 0 ∨ φ.linCoeff k ≠ 0) :
    (φ.mobiusPullback M).projRoot k = mobiusActionReal M⁻¹ (φ.projRoot k) := by
  suffices hM : mobiusActionReal M ((φ.mobiusPullback M).projRoot k) = φ.projRoot k by
    rw [← hM, mobiusActionReal_inv_mobiusActionReal]
  have haux : ∀ u v : ℝ, φ.constCoeff k * u + φ.linCoeff k * v = 0 → u ≠ 0 →
      ((v / u : ℝ) : OnePoint ℝ) = φ.projRoot k := fun u v huv hu ↦ by
    have hb : φ.linCoeff k ≠ 0 := fun hb0 ↦
      hk.elim (· ((mul_eq_zero.mp (by simpa [hb0] using huv)).resolve_right hu)) (· hb0)
    rw [projRoot_of_linCoeff_ne_zero hb, OnePoint.coe_eq_coe, div_eq_div_iff hu hb]; linarith
  by_cases hb' : (φ.mobiusPullback M).linCoeff k = 0
  · rw [projRoot_of_linCoeff_eq_zero hb']
    by_cases hc : M.val 1 0 = 0
    · rw [mobiusActionReal_infty_of_eq_zero hc]
      exact (projRoot_of_linCoeff_eq_zero ((mul_eq_zero.mp
        (by simpa [mobiusPullback_linCoeff, hc] using hb')).resolve_right (gl2_00_ne_zero hc))).symm
    · rw [mobiusActionReal_infty_of_ne_zero hc]; exact haux _ _ hb' hc
  · rw [projRoot_of_linCoeff_ne_zero hb']
    set x : ℝ := -(φ.mobiusPullback M).constCoeff k / (φ.mobiusPullback M).linCoeff k
    have hcomb : φ.constCoeff k * (M.val 1 0 * x + M.val 1 1) +
        φ.linCoeff k * (M.val 0 0 * x + M.val 0 1) = 0 := by
      have hx : (φ.mobiusPullback M).constCoeff k + (φ.mobiusPullback M).linCoeff k * x = 0 := by
        dsimp only [x]; rw [mul_div_cancel₀ _ hb', add_neg_cancel]
      rw [mobiusPullback_constCoeff, mobiusPullback_linCoeff] at hx; linarith
    by_cases hden : M.val 1 0 * x + M.val 1 1 = 0
    · rw [mobiusActionReal_coe_of_eq_zero hden]
      exact (projRoot_of_linCoeff_eq_zero ((mul_eq_zero.mp (by simpa [hden] using hcomb))
        |>.resolve_right (gl2_num_ne_zero_real hden))).symm
    · rw [mobiusActionReal_coe_of_ne_zero hden]; exact haux _ _ hcomb hden

/-- Real Möbius pullbacks preserve regularity of split real rational maps. -/
theorem IsRegular.mobiusPullback [Fintype ι] {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (M : GL (Fin 2) ℝ) : (φ.mobiusPullback M).IsRegular := by
  refine ⟨hφ.leadConst_ne_zero, fun k ↦ by_contra fun h0 ↦ ?_, hφ.mult_ne_zero,
    hφ.sum_mult_eq_zero, fun k₁ k₂ hEq ↦ ?_⟩
  · push Not at h0; rcases h0 with ⟨h1, h2⟩
    simp only [mobiusPullback_constCoeff, mobiusPullback_linCoeff] at h1 h2
    have hdet := M.det_ne_zero; rw [Matrix.det_fin_two] at hdet
    exact (hφ.factor_nontrivial k).elim
      (· ((mul_eq_zero.mp (show φ.constCoeff k * (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) =
        0 by
        linear_combination M.val 0 0 * h1 - M.val 0 1 * h2)).resolve_right hdet))
      (· ((mul_eq_zero.mp (show φ.linCoeff k * (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) =
        0 by
        linear_combination M.val 1 1 * h2 - M.val 1 0 * h1)).resolve_right hdet))
  · rw [projRoot_mobiusPullback M (hφ.factor_nontrivial k₁),
      projRoot_mobiusPullback M (hφ.factor_nontrivial k₂)] at hEq
    exact hφ.projRoot_injective ((mobiusRealHomeomorph M⁻¹).injective hEq)

private lemma eventually_factorEval_ne_zero (φ : SplitRatMap ι) (s : Finset ι) {z₀ : ℂ}
    (hz : ∀ k ∈ s, φ.factorEval k z₀ ≠ 0) : ∀ᶠ z in 𝓝 z₀, ∀ k ∈ s, φ.factorEval k z ≠ 0 := by
  rw [Filter.eventually_all_finset]
  exact fun k hk ↦
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne (hz k hk)

variable [Fintype ι]

/-- Real evaluation $\varphi(x) = c \prod_{k \in \iota} (a_k + b_k x)^{\lambda_k}$. -/
noncomputable def evalReal (φ : SplitRatMap ι) (x : ℝ) : ℝ :=
  φ.leadConst * ∏ k : ι, (φ.constCoeff k + φ.linCoeff k * x) ^ φ.mult k

lemma evalReal_def (φ : SplitRatMap ι) (x : ℝ) :
    φ.evalReal x = φ.leadConst * ∏ k : ι, (φ.constCoeff k + φ.linCoeff k * x) ^ φ.mult k := (rfl)

/-- Complex affine evaluation $\varphi(z) = c \prod_{k \in \iota} (a_k + b_k z)^{\lambda_k}$. -/
noncomputable def evalComplex (φ : SplitRatMap ι) (z : ℂ) : ℂ :=
  (φ.leadConst : ℂ) * ∏ k : ι, (φ.factorEval k z) ^ φ.mult k

lemma evalComplex_def (φ : SplitRatMap ι) (z : ℂ) :
    φ.evalComplex z = (φ.leadConst : ℂ) * ∏ k : ι, (φ.factorEval k z) ^ φ.mult k := (rfl)

@[simp, grind =] lemma evalComplex_ofReal (φ : SplitRatMap ι) (x : ℝ) :
    φ.evalComplex (x : ℂ) = (φ.evalReal x : ℂ) := by
  simp [evalComplex_def, evalReal_def, Complex.ofReal_prod]

@[simp, grind =] lemma evalComplex_conj (φ : SplitRatMap ι) (z : ℂ) :
    φ.evalComplex (conj z) = conj (φ.evalComplex z) := by simp [evalComplex_def, map_prod]

lemma evalComplex_ne_zero_of_forall_ne_zero {φ : SplitRatMap ι} (hφ : φ.IsRegular) {z : ℂ}
    (hz : ∀ k : ι, φ.factorEval k z ≠ 0) : φ.evalComplex z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hφ.leadConst_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (hz k))

lemma evalComplex_inv (φ : SplitRatMap ι) (z : ℂ) : φ.inv.evalComplex z = (φ.evalComplex z)⁻¹ := by
  rw [evalComplex_def, evalComplex_def, inv_leadConst, Complex.ofReal_inv, mul_inv,
    ← Finset.prod_inv_distrib]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [factorEval_inv, inv_mult, zpow_neg]

/-- Complex evaluation $\varphi$ is complex-analytic at every finite non-special point $z_0$. -/
theorem analyticAt_evalComplex (φ : SplitRatMap ι) {z₀ : ℂ}
    (hz : ∀ k : ι, φ.factorEval k z₀ ≠ 0) : AnalyticAt ℂ φ.evalComplex z₀ :=
  analyticAt_const.mul <| Finset.analyticAt_fun_prod Finset.univ fun k _ ↦
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).zpow (hz k)

/-- Projective value $\widehat{\varphi}(\infty) \in \mathbb{CP}^1$. -/
noncomputable def inftyVal (φ : SplitRatMap ι) : OnePoint ℂ :=
  let _ := Classical.propDecidable
  if ∃ k : ι, φ.linCoeff k = 0 ∧ 0 < φ.mult k then ((0 : ℂ) : OnePoint ℂ)
  else if ∃ k : ι, φ.linCoeff k = 0 ∧ φ.mult k < 0 then ∞
  else (((φ.leadConst * ∏ k : ι, (φ.linCoeff k) ^ φ.mult k : ℝ) : ℂ) : OnePoint ℂ)

private lemma inftyVal_of_forall_ne_zero (φ : SplitRatMap ι) (hlin : ∀ k : ι, φ.linCoeff k ≠ 0) :
    φ.inftyVal = (((φ.leadConst * ∏ k : ι, (φ.linCoeff k) ^ φ.mult k : ℝ) : ℂ) : OnePoint ℂ) := by
  rw [inftyVal, ite_eq_right (fun ⟨k, hk, _⟩ ↦ hlin k hk),
    ite_eq_right (fun ⟨k, hk, _⟩ ↦ hlin k hk)]

/-- Projective extension $\widehat{\varphi} : \mathbb{CP}^1 \to \mathbb{CP}^1$. -/
noncomputable def evalProj (φ : SplitRatMap ι) (p : OnePoint ℂ) : OnePoint ℂ :=
  let _ := Classical.propDecidable
  OnePoint.rec φ.inftyVal
    (fun z ↦
      if ∃ k : ι, φ.factorEval k z = 0 ∧ 0 < φ.mult k then ((0 : ℂ) : OnePoint ℂ)
      else if ∃ k : ι, φ.factorEval k z = 0 ∧ φ.mult k < 0 then ∞
      else (φ.evalComplex z : OnePoint ℂ)) p

@[simp] lemma evalProj_infty (φ : SplitRatMap ι) : φ.evalProj ∞ = φ.inftyVal := (rfl)

private lemma evalProj_coe_eq (φ : SplitRatMap ι) (z : ℂ) :
    φ.evalProj (z : OnePoint ℂ) =
      let _ := Classical.propDecidable
      if ∃ k : ι, φ.factorEval k z = 0 ∧ 0 < φ.mult k then ((0 : ℂ) : OnePoint ℂ)
      else if ∃ k : ι, φ.factorEval k z = 0 ∧ φ.mult k < 0 then ∞
      else (φ.evalComplex z : OnePoint ℂ) := rfl

lemma evalProj_coe_of_forall_ne_zero (φ : SplitRatMap ι) {z : ℂ}
    (hz : ∀ k : ι, φ.factorEval k z ≠ 0) :
    φ.evalProj (z : OnePoint ℂ) = (φ.evalComplex z : OnePoint ℂ) := by
  rw [evalProj_coe_eq]; simp [hz]

lemma evalProj_projRoot_of_pos {φ : SplitRatMap ι} (hφ : φ.IsRegular) {k : ι} (hk : 0 < φ.mult k) :
    φ.evalProj (embedRealProj (φ.projRoot k)) = ((0 : ℂ) : OnePoint ℂ) := by
  by_cases hb : φ.linCoeff k = 0
  · rw [projRoot_of_linCoeff_eq_zero hb, embedRealProj_infty, evalProj_infty, inftyVal]
    exact ite_eq_left ⟨k, hb, hk⟩
  · rw [projRoot_of_linCoeff_ne_zero hb, embedRealProj_coe, evalProj_coe_eq]
    exact ite_eq_left ⟨k, (factorEval_eq_zero_iff (hφ.factor_nontrivial k) _).mpr
      (by rw [projRoot_of_linCoeff_ne_zero hb, embedRealProj_coe]), hk⟩

lemma evalProj_projRoot_of_neg {φ : SplitRatMap ι} (hφ : φ.IsRegular) {k : ι} (hk : φ.mult k < 0) :
    φ.evalProj (embedRealProj (φ.projRoot k)) = ∞ := by
  by_cases hb : φ.linCoeff k = 0
  · rw [projRoot_of_linCoeff_eq_zero hb, embedRealProj_infty, evalProj_infty, inftyVal,
      ite_eq_right (fun ⟨j, hj, hp⟩ ↦ by
        have := hφ.projRoot_injective ((projRoot_eq_infty_iff φ j).mpr hj |>.trans
          ((projRoot_eq_infty_iff φ k).mpr hb).symm); subst this; omega),
      ite_eq_left ⟨k, hb, hk⟩]
  · rw [projRoot_of_linCoeff_ne_zero hb, embedRealProj_coe, evalProj_coe_eq]
    have h0 : φ.factorEval k ((-φ.constCoeff k / φ.linCoeff k : ℝ) : ℂ) = 0 :=
      (factorEval_eq_zero_iff (hφ.factor_nontrivial k) _).mpr
        (by rw [projRoot_of_linCoeff_ne_zero hb, embedRealProj_coe])
    rw [ite_eq_right (fun ⟨j, hj, hp⟩ ↦ by
        have := hφ.eq_of_factorEval_eq_zero hj h0; subst this; omega),
      ite_eq_left ⟨k, h0, hk⟩]

/-- The real dessin $\Gamma = \widehat{\varphi}^{-1}(\mathbb{RP}^1) \subseteq \mathbb{CP}^1$. -/
noncomputable def dessinSet (φ : SplitRatMap ι) : Set (OnePoint ℂ) := φ.evalProj ⁻¹' realProjLine

lemma dessinSet_def (φ : SplitRatMap ι) : φ.dessinSet = φ.evalProj ⁻¹' realProjLine := (rfl)

@[simp, grind =] lemma mem_dessinSet_iff (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    p ∈ φ.dessinSet ↔ φ.evalProj p ∈ realProjLine := Iff.rfl

/-- Predicate that $p \in \mathbb{CP}^1$ is a zero of $\widehat{\varphi}$. -/
def IsZeroPoint (φ : SplitRatMap ι) (p : OnePoint ℂ) : Prop := φ.evalProj p = ((0 : ℂ) : OnePoint ℂ)

/-- Predicate that $p \in \mathbb{CP}^1$ is a pole of $\widehat{\varphi}$. -/
def IsPolePoint (φ : SplitRatMap ι) (p : OnePoint ℂ) : Prop := φ.evalProj p = ∞

/-- Predicate that $p \in \mathbb{CP}^1$ is a $1$-point of $\widehat{\varphi}$. -/
def IsOnePoint (φ : SplitRatMap ι) (p : OnePoint ℂ) : Prop := φ.evalProj p = ((1 : ℂ) : OnePoint ℂ)

@[simp, grind =] lemma isZeroPoint_iff (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    φ.IsZeroPoint p ↔ φ.evalProj p = ((0 : ℂ) : OnePoint ℂ) := Iff.rfl

@[simp, grind =] lemma isPolePoint_iff (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    φ.IsPolePoint p ↔ φ.evalProj p = ∞ := Iff.rfl

@[simp, grind =] lemma isOnePoint_iff (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    φ.IsOnePoint p ↔ φ.evalProj p = ((1 : ℂ) : OnePoint ℂ) := Iff.rfl

lemma mem_dessinSet_of_isZeroPoint {φ : SplitRatMap ι} {p : OnePoint ℂ} (hp : φ.IsZeroPoint p) :
    p ∈ φ.dessinSet := by rw [mem_dessinSet_iff, hp]; simp

lemma mem_dessinSet_of_isPolePoint {φ : SplitRatMap ι} {p : OnePoint ℂ} (hp : φ.IsPolePoint p) :
    p ∈ φ.dessinSet := by rw [mem_dessinSet_iff, hp]; simp

lemma mem_dessinSet_of_isOnePoint {φ : SplitRatMap ι} {p : OnePoint ℂ} (hp : φ.IsOnePoint p) :
    p ∈ φ.dessinSet := by rw [mem_dessinSet_iff, hp]; simp

/-- Reciprocal evaluation: $\widehat{\varphi^{-1}} = \mathrm{inv} \circ \widehat{\varphi}$. -/
theorem evalProj_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular) (p : OnePoint ℂ) :
    φ.inv.evalProj p = invProjComplex (φ.evalProj p) := by
  by_cases hroot : ∃ k : ι, p = embedRealProj (φ.projRoot k)
  · rcases hroot with ⟨k, rfl⟩
    rcases lt_or_gt_of_ne (hφ.mult_ne_zero k) with hneg | hpos
    · rw [evalProj_projRoot_of_neg hφ hneg, ← projRoot_inv φ k,
        evalProj_projRoot_of_pos hφ.inv (by simpa using hneg), invProjComplex_infty]
    · rw [evalProj_projRoot_of_pos hφ hpos, ← projRoot_inv φ k,
        evalProj_projRoot_of_neg hφ.inv (by simpa using hpos), invProjComplex_zero]
  · push Not at hroot; induction p using OnePoint.rec with
    | infty =>
      have hlin : ∀ k : ι, φ.linCoeff k ≠ 0 := fun k hk ↦
        hroot k (by rw [projRoot_of_linCoeff_eq_zero hk, embedRealProj_infty])
      rw [evalProj_infty, evalProj_infty, inftyVal_of_forall_ne_zero φ.inv hlin,
        inftyVal_of_forall_ne_zero φ hlin,
        invProjComplex_coe_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hφ.leadConst_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (hlin k)))),
        OnePoint.coe_eq_coe, ← Complex.ofReal_inv, Complex.ofReal_inj, inv_leadConst, mul_inv,
        ← Finset.prod_inv_distrib]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [inv_linCoeff, inv_mult, zpow_neg]
    | coe z =>
      have hfac : ∀ k : ι, φ.factorEval k z ≠ 0 := fun k hk ↦
        hroot k ((factorEval_eq_zero_iff (hφ.factor_nontrivial k) z).mp hk)
      rw [evalProj_coe_of_forall_ne_zero φ.inv hfac, evalProj_coe_of_forall_ne_zero φ hfac,
        invProjComplex_coe_of_ne_zero (evalComplex_ne_zero_of_forall_ne_zero hφ hfac),
        evalComplex_inv]

/-- Projective zeros of a regular map are its roots with positive multiplicity. -/
theorem isZeroPoint_iff_exists_pos {φ : SplitRatMap ι} (hφ : φ.IsRegular) (p : OnePoint ℂ) :
    φ.IsZeroPoint p ↔ ∃ k : ι, p = embedRealProj (φ.projRoot k) ∧ 0 < φ.mult k := by
  refine ⟨fun hp ↦ ?_, fun ⟨k, hEq, hk⟩ ↦ hEq ▸ evalProj_projRoot_of_pos hφ hk⟩
  rw [isZeroPoint_iff] at hp; induction p using OnePoint.rec with
  | infty =>
    rw [evalProj_infty, inftyVal] at hp; split_ifs at hp with hpos hneg
    · rcases hpos with ⟨k, hk, hm⟩
      exact ⟨k, by rw [projRoot_of_linCoeff_eq_zero hk, embedRealProj_infty], hm⟩
    · exact (OnePoint.infty_ne_coe 0 hp).elim
    · exact (mul_ne_zero hφ.leadConst_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        zpow_ne_zero _ fun hk ↦ (lt_or_gt_of_ne (hφ.mult_ne_zero k)).elim
          (fun hm ↦ hneg ⟨k, hk, hm⟩) (fun hm ↦ hpos ⟨k, hk, hm⟩))
        (Complex.ofReal_eq_zero.mp (OnePoint.coe_injective hp))).elim
  | coe z =>
    rw [evalProj_coe_eq] at hp; split_ifs at hp with hpos hneg
    · rcases hpos with ⟨k, hk, hm⟩
      exact ⟨k, (factorEval_eq_zero_iff (hφ.factor_nontrivial k) z).mp hk, hm⟩
    · exact (OnePoint.infty_ne_coe 0 hp).elim
    · exact (evalComplex_ne_zero_of_forall_ne_zero hφ (fun k hk ↦
        (lt_or_gt_of_ne (hφ.mult_ne_zero k)).elim
          (fun hm ↦ hneg ⟨k, hk, hm⟩) (fun hm ↦ hpos ⟨k, hk, hm⟩))
        (OnePoint.coe_injective hp)).elim

/-- Projective poles of a regular map are its roots with negative multiplicity. -/
theorem isPolePoint_iff_exists_neg {φ : SplitRatMap ι} (hφ : φ.IsRegular) (p : OnePoint ℂ) :
    φ.IsPolePoint p ↔ ∃ k : ι, p = embedRealProj (φ.projRoot k) ∧ φ.mult k < 0 := by
  have hiff : φ.IsPolePoint p ↔ φ.inv.IsZeroPoint p := by
    rw [isPolePoint_iff, isZeroPoint_iff, evalProj_inv hφ]
    exact ⟨fun h ↦ by rw [h, invProjComplex_infty],
      fun h ↦ by rw [← invProjComplex_invProjComplex (φ.evalProj p), h, invProjComplex_zero]⟩
  rw [hiff, isZeroPoint_iff_exists_pos hφ.inv]; simp only [projRoot_inv, inv_mult, Left.neg_pos_iff]

lemma isOnePoint_inv_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular) (p : OnePoint ℂ) :
    φ.inv.IsOnePoint p ↔ φ.IsOnePoint p := by
  rw [isOnePoint_iff, isOnePoint_iff, evalProj_inv hφ]
  exact ⟨fun h ↦ by simpa using congr_arg invProjComplex h, fun h ↦ by simp [h]⟩

lemma dessinSet_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular) : φ.inv.dessinSet = φ.dessinSet := by
  ext p; rw [mem_dessinSet_iff, mem_dessinSet_iff, evalProj_inv hφ,
    invProjComplex_mem_realProjLine_iff]

/-- Conjugation equivariance $\sigma \circ \widehat{\varphi} = \widehat{\varphi} \circ \sigma$. -/
theorem conjProj_evalProj (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    conjProj (φ.evalProj p) = φ.evalProj (conjProj p) := by
  induction p using OnePoint.rec with
  | infty => rw [conjProj_infty, evalProj_infty, inftyVal]; split_ifs <;> simp
  | coe z =>
    have h0 : ∀ k : ι, φ.factorEval k (conj z) = 0 ↔ φ.factorEval k z = 0 :=
      fun k ↦ by rw [factorEval_conj, map_eq_zero]
    rw [conjProj_coe, evalProj_coe_eq, evalProj_coe_eq]; simp only [h0]; split_ifs <;>
      simp [evalComplex_conj]

lemma isZeroPoint_conjProj_iff (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    φ.IsZeroPoint (conjProj p) ↔ φ.IsZeroPoint p := by
  rw [isZeroPoint_iff, isZeroPoint_iff, ← conjProj_evalProj]
  exact ⟨fun h ↦ by simpa using congr_arg conjProj h, fun h ↦ by simp [h]⟩

lemma isPolePoint_conjProj_iff (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    φ.IsPolePoint (conjProj p) ↔ φ.IsPolePoint p := by
  rw [isPolePoint_iff, isPolePoint_iff, ← conjProj_evalProj]
  exact ⟨fun h ↦ by simpa using congr_arg conjProj h, fun h ↦ by simp [h]⟩

lemma isOnePoint_conjProj_iff (φ : SplitRatMap ι) (p : OnePoint ℂ) :
    φ.IsOnePoint (conjProj p) ↔ φ.IsOnePoint p := by
  rw [isOnePoint_iff, isOnePoint_iff, ← conjProj_evalProj]
  exact ⟨fun h ↦ by simpa using congr_arg conjProj h, fun h ↦ by simp [h]⟩

/-- Every real projective point lies in the dessin: $\mathbb{RP}^1 \subseteq \Gamma$. -/
theorem realProjLine_subset_dessinSet (φ : SplitRatMap ι) : realProjLine ⊆ φ.dessinSet := by
  rintro _ ⟨q, rfl⟩
  rw [mem_dessinSet_iff, mem_realProjLine_iff_conjProj_eq, conjProj_evalProj,
    conjProj_embedRealProj]

@[simp] lemma preimage_conjProj_dessinSet (φ : SplitRatMap ι) :
    conjProj ⁻¹' φ.dessinSet = φ.dessinSet := by
  ext p; rw [mem_preimage, mem_dessinSet_iff, mem_dessinSet_iff, ← conjProj_evalProj,
    conjProj_mem_realProjLine_iff]

private lemma prod_zpow_scale {α : Type*} [CommGroupWithZero α] {c : α} (hc : c ≠ 0)
    {m : ι → ℤ} (hm : ∑ k : ι, m k = 0) {f g : ι → α} (hfg : ∀ k, f k = c * g k) :
    ∏ k : ι, (f k) ^ m k = ∏ k : ι, (g k) ^ m k := by
  have hconst : ∏ k : ι, c ^ m k = 1 := by
    have : ∀ s : Finset ι, ∏ k ∈ s, c ^ m k = c ^ (∑ k ∈ s, m k) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]
    rw [this Finset.univ, hm, zpow_zero]
  simp_rw [hfg, mul_zpow, Finset.prod_mul_distrib, hconst, one_mul]

/-- Covariance of projective evaluation under real Möbius transformations:
$\widehat{\varphi \circ M}(p) = \widehat{\varphi}(M \cdot p)$. -/
theorem evalProj_mobiusPullback {φ : SplitRatMap ι} (hφ : φ.IsRegular) (M : GL (Fin 2) ℝ)
    (p : OnePoint ℂ) : (φ.mobiusPullback M).evalProj p = φ.evalProj (mobiusAction M p) := by
  have hφM := hφ.mobiusPullback M
  by_cases hroot : ∃ k : ι, p = embedRealProj ((φ.mobiusPullback M).projRoot k)
  · rcases hroot with ⟨k, rfl⟩
    rw [show mobiusAction M (embedRealProj ((φ.mobiusPullback M).projRoot k)) =
      embedRealProj (φ.projRoot k) by
        rw [projRoot_mobiusPullback M (hφ.factor_nontrivial k), mobiusAction_embedRealProj,
          mobiusActionReal_mobiusActionReal_inv]]
    rcases lt_or_gt_of_ne (hφ.mult_ne_zero k) with hneg | hpos
    · rw [evalProj_projRoot_of_neg hφM hneg, evalProj_projRoot_of_neg hφ hneg]
    · rw [evalProj_projRoot_of_pos hφM hpos, evalProj_projRoot_of_pos hφ hpos]
  · push Not at hroot
    have hnot_root : ∀ k : ι, mobiusAction M p ≠ embedRealProj (φ.projRoot k) := fun k hEq ↦
      hroot k (by rw [projRoot_mobiusPullback M (hφ.factor_nontrivial k),
        ← mobiusAction_embedRealProj, ← hEq, mobiusAction_inv_mobiusAction])
    induction p using OnePoint.rec with
    | infty =>
      have hlinM : ∀ k : ι, (φ.mobiusPullback M).linCoeff k ≠ 0 := fun k hk ↦
        hroot k (by rw [projRoot_of_linCoeff_eq_zero hk, embedRealProj_infty])
      rw [evalProj_infty, inftyVal_of_forall_ne_zero _ hlinM]
      by_cases hc : M.val 1 0 = 0
      · rw [mobiusAction_infty_of_eq_zero hc, evalProj_infty,
          inftyVal_of_forall_ne_zero φ fun k hk ↦
            hlinM k (by simp [mobiusPullback_linCoeff, hc, hk]),
          OnePoint.coe_eq_coe, Complex.ofReal_inj]
        congr 1; exact prod_zpow_scale (gl2_00_ne_zero hc) hφ.sum_mult_eq_zero fun k ↦ by
          rw [mobiusPullback_linCoeff, hc, mul_zero, zero_add, mul_comm]
      · rw [mobiusAction_infty_of_ne_zero hc, evalProj_coe_of_forall_ne_zero φ fun k h0 ↦
            hnot_root k <| by rw [mobiusAction_infty_of_ne_zero hc]; exact
              (factorEval_eq_zero_iff (hφ.factor_nontrivial k) _).mp h0,
          OnePoint.coe_eq_coe, evalComplex_ofReal, Complex.ofReal_inj, evalReal_def]
        congr 1; exact prod_zpow_scale hc hφ.sum_mult_eq_zero fun k ↦ by
          rw [mobiusPullback_linCoeff]; field_simp [hc]
    | coe z =>
      have hfacM : ∀ k : ι, (φ.mobiusPullback M).factorEval k z ≠ 0 := fun k h0 ↦
        hroot k ((factorEval_eq_zero_iff (hφM.factor_nontrivial k) z).mp h0)
      rw [evalProj_coe_of_forall_ne_zero (φ.mobiusPullback M) hfacM]
      by_cases hden : (M.val 1 0 : ℂ) * z + (M.val 1 1 : ℂ) = 0
      · rw [mobiusAction_coe_of_eq_zero hden, evalProj_infty,
          inftyVal_of_forall_ne_zero φ fun k hk ↦ hfacM k <| by
            rw [factorEval_mobiusPullback, hden, mul_zero, zero_add, hk, Complex.ofReal_zero,
              zero_mul],
          OnePoint.coe_eq_coe, evalComplex_def, Complex.ofReal_mul, Complex.ofReal_prod]
        simp_rw [Complex.ofReal_zpow]; congr 1
        exact prod_zpow_scale (gl2_num_ne_zero_complex hden) hφ.sum_mult_eq_zero fun k ↦ by
          rw [factorEval_mobiusPullback, hden, mul_zero, zero_add, mul_comm]
      · rw [mobiusAction_coe_of_ne_zero hden, evalProj_coe_of_forall_ne_zero φ fun k h0 ↦
            hnot_root k <| by rw [mobiusAction_coe_of_ne_zero hden]; exact
              (factorEval_eq_zero_iff (hφ.factor_nontrivial k) _).mp h0,
          OnePoint.coe_eq_coe, evalComplex_def, evalComplex_def]
        congr 1; exact prod_zpow_scale hden hφ.sum_mult_eq_zero fun k ↦
          factorEval_mobiusPullback_of_den_ne_zero M φ k hden

lemma isZeroPoint_mobiusPullback_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular) (M : GL (Fin 2) ℝ)
    (p : OnePoint ℂ) : (φ.mobiusPullback M).IsZeroPoint p ↔ φ.IsZeroPoint (mobiusAction M p) := by
  rw [isZeroPoint_iff, isZeroPoint_iff, evalProj_mobiusPullback hφ]

lemma isPolePoint_mobiusPullback_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular) (M : GL (Fin 2) ℝ)
    (p : OnePoint ℂ) : (φ.mobiusPullback M).IsPolePoint p ↔ φ.IsPolePoint (mobiusAction M p) := by
  rw [isPolePoint_iff, isPolePoint_iff, evalProj_mobiusPullback hφ]

lemma isOnePoint_mobiusPullback_iff {φ : SplitRatMap ι} (hφ : φ.IsRegular) (M : GL (Fin 2) ℝ)
    (p : OnePoint ℂ) : (φ.mobiusPullback M).IsOnePoint p ↔ φ.IsOnePoint (mobiusAction M p) := by
  rw [isOnePoint_iff, isOnePoint_iff, evalProj_mobiusPullback hφ]

lemma preimage_mobiusAction_dessinSet {φ : SplitRatMap ι} (hφ : φ.IsRegular) (M : GL (Fin 2) ℝ) :
    mobiusAction M ⁻¹' φ.dessinSet = (φ.mobiusPullback M).dessinSet := by
  ext p; rw [mem_preimage, mem_dessinSet_iff, mem_dessinSet_iff, evalProj_mobiusPullback hφ]

/-- Near any finite point $z_0 \in \mathbb{C}$ with $\widehat{\varphi}(z_0) \neq \infty$,
$\widehat{\varphi}$ agrees with a complex-analytic germ $g$ at $z_0$. -/
theorem exists_analyticAt_evalProj_of_ne_infty {φ : SplitRatMap ι} (hφ : φ.IsRegular) {z₀ : ℂ}
    (hne : φ.evalProj (z₀ : OnePoint ℂ) ≠ ∞) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      ∀ᶠ z : ℂ in 𝓝 z₀, φ.evalProj (z : OnePoint ℂ) = (g z : OnePoint ℂ) := by
  classical
  by_cases h0 : ∃ k : ι, φ.factorEval k z₀ = 0
  · rcases h0 with ⟨k₀, hk₀⟩
    have hother : ∀ k ∈ Finset.univ.erase k₀, φ.factorEval k z₀ ≠ 0 := fun k hk h0k ↦
      (Finset.mem_erase.mp hk).1 (hφ.eq_of_factorEval_eq_zero h0k hk₀)
    have hpos : 0 < φ.mult k₀ := (lt_or_gt_of_ne (hφ.mult_ne_zero k₀)).resolve_left fun hneg ↦
      hne ((factorEval_eq_zero_iff (hφ.factor_nontrivial k₀) z₀).mp hk₀ ▸
        evalProj_projRoot_of_neg hφ hneg)
    refine ⟨fun z ↦ (φ.leadConst : ℂ) * (φ.factorEval k₀ z) ^ (φ.mult k₀).toNat *
        ∏ k ∈ Finset.univ.erase k₀, (φ.factorEval k z) ^ φ.mult k,
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).pow _)).mul
        (Finset.analyticAt_fun_prod _ fun k hk ↦
          (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).zpow (hother k hk)), ?_⟩
    filter_upwards [eventually_factorEval_ne_zero φ (Finset.univ.erase k₀) hother] with z hz
    by_cases hzk₀ : φ.factorEval k₀ z = 0
    · rw [(factorEval_eq_zero_iff (hφ.factor_nontrivial k₀) z).mp hzk₀,
        evalProj_projRoot_of_pos hφ hpos]
      simp [hzk₀, zero_pow (by omega : (φ.mult k₀).toNat ≠ 0)]
    · rw [evalProj_coe_of_forall_ne_zero φ fun k ↦
          if hk : k = k₀ then hk ▸ hzk₀ else hz k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩),
        OnePoint.coe_eq_coe, evalComplex_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), mul_assoc]
      congr 2; rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
  · push Not at h0
    refine ⟨φ.evalComplex, φ.analyticAt_evalComplex h0, ?_⟩
    filter_upwards [eventually_factorEval_ne_zero φ Finset.univ fun k _ ↦ h0 k] with z hz
    exact evalProj_coe_of_forall_ne_zero φ fun k ↦ hz k (Finset.mem_univ k)

lemma evalProj_eq_inv_comp_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular) :
    φ.evalProj = invProjComplexHomeomorph ∘ φ.inv.evalProj :=
  funext fun p ↦ by simp [evalProj_inv hφ]

lemma evalProj_eq_swap_comp_inv {φ : SplitRatMap ι} (hφ : φ.IsRegular) :
    φ.evalProj = (φ.mobiusPullback (swapMatrix ℝ)).evalProj ∘ invProjComplexHomeomorph :=
  funext fun q ↦ by
    rw [Function.comp_apply, invProjComplexHomeomorph_apply, invProjComplex_def,
      evalProj_mobiusPullback hφ, ← mobiusAction_mul, swapMatrix_mul_self, mobiusAction_one]

/-- Continuity of the projective extension $\widehat{\varphi} : \mathbb{CP}^1 \to \mathbb{CP}^1$. -/
theorem continuous_evalProj {φ : SplitRatMap ι} (hφ : φ.IsRegular) : Continuous φ.evalProj := by
  have hcoe_fin : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ z : ℂ, ψ.evalProj (z : OnePoint ℂ) ≠ ∞ →
      ContinuousAt ψ.evalProj (z : OnePoint ℂ) := fun ψ hψ z hne ↦ by
    obtain ⟨g, hg, hev⟩ := exists_analyticAt_evalProj_of_ne_infty hψ hne
    rw [OnePoint.continuousAt_coe]
    exact (OnePoint.continuous_coe.continuousAt.comp hg.continuousAt).congr
      (hev.mono fun _ h ↦ h.symm)
  have hcoe : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ z : ℂ,
      ContinuousAt ψ.evalProj (z : OnePoint ℂ) := fun ψ hψ z ↦ by
    by_cases hinf : ψ.evalProj (z : OnePoint ℂ) = ∞
    · rw [evalProj_eq_inv_comp_inv hψ]
      exact invProjComplexHomeomorph.continuous.continuousAt.comp (hcoe_fin ψ.inv hψ.inv z <| by
        rw [evalProj_inv hψ, hinf, invProjComplex_infty]; exact OnePoint.coe_ne_infty 0)
    · exact hcoe_fin ψ hψ z hinf
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  induction p using OnePoint.rec with
  | coe z => exact hcoe φ hφ z
  | infty =>
    rw [evalProj_eq_swap_comp_inv hφ]
    exact ((show invProjComplexHomeomorph ∞ = ((0 : ℂ) : OnePoint ℂ) by simp).symm ▸
      hcoe _ (hφ.mobiusPullback (swapMatrix ℝ)) 0).comp
        invProjComplexHomeomorph.continuous.continuousAt

/-- The real dessin $\Gamma = \widehat{\varphi}^{-1}(\mathbb{RP}^1)$ is closed. -/
theorem isClosed_dessinSet {φ : SplitRatMap ι} (hφ : φ.IsRegular) : IsClosed φ.dessinSet :=
  isClosed_realProjLine.preimage (continuous_evalProj hφ)

/-- The complement $\mathbb{CP}^1 \setminus \Gamma$ is open in $\mathbb{CP}^1$. -/
theorem isOpen_compl_dessinSet {φ : SplitRatMap ι} (hφ : φ.IsRegular) : IsOpen φ.dessinSetᶜ :=
  (isClosed_dessinSet hφ).isOpen_compl

end SplitRatMap

end SplitRatMapCore

/-! ### Logarithmic derivative, critical points, degree bound, and saturation -/

section LogDerivAndCriticalPoints

namespace SplitRatMap

variable {ι : Type*}

private lemma natDegree_prod_factorPoly_le (φ : SplitRatMap ι) (s : Finset ι) :
    (∏ j ∈ s, φ.factorPoly j).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (φ.factorPoly a).natDegree ≤ 1 := by
      rw [factorPoly_def]
      exact (Polynomial.natDegree_add_le _ _).trans <|
        max_le (by simp) <| (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma coeff_prod_factorPoly_card (φ : SplitRatMap ι) (s : Finset ι) :
    (∏ j ∈ s, φ.factorPoly j).coeff s.card = ∏ j ∈ s, φ.linCoeff j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      factorPoly_def, add_mul, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_succ_of_le (natDegree_prod_factorPoly_le φ s)),
      mul_zero, zero_add, ih]

private lemma aeval_ofReal_eq_eval (p : ℝ[X]) (x : ℝ) :
    Polynomial.aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

private lemma hasDerivAt_affine {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a b z : 𝕜) :
    HasDerivAt (fun w : 𝕜 ↦ a + b * w) b z :=
  ((hasDerivAt_const z a).add ((hasDerivAt_const z b).mul (hasDerivAt_id z))).congr_deriv (by ring)

variable [Fintype ι]

/-- Index set $\iota_{\mathrm{fin}} = \{k \in \iota \mid b_k \neq 0\}$ of finite special points. -/
noncomputable def finFactorSet (φ : SplitRatMap ι) : Finset ι :=
  let _ := Classical.propDecidable; Finset.univ.filter fun k : ι ↦ φ.linCoeff k ≠ 0

@[simp, grind =] lemma mem_finFactorSet_iff (φ : SplitRatMap ι) (k : ι) :
    k ∈ φ.finFactorSet ↔ φ.linCoeff k ≠ 0 := by simp [finFactorSet]

/-- Logarithmic derivative numerator polynomial $H(X) \in \mathbb{R}[X]$. -/
noncomputable def logDerivNumPoly (φ : SplitRatMap ι) : ℝ[X] :=
  let _ := Classical.decEq ι
  ∑ k ∈ φ.finFactorSet,
    Polynomial.C ((φ.mult k : ℝ) * φ.linCoeff k) * ∏ j ∈ φ.finFactorSet.erase k, φ.factorPoly j

lemma eval_logDerivNumPoly [DecidableEq ι] (φ : SplitRatMap ι) (x : ℝ) :
    φ.logDerivNumPoly.eval x = ∑ k ∈ φ.finFactorSet, (φ.mult k : ℝ) * φ.linCoeff k *
      ∏ j ∈ φ.finFactorSet.erase k, (φ.constCoeff j + φ.linCoeff j * x) := by
  rw [logDerivNumPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1; exact Finset.prod_congr (by ext j; simp) fun j _ ↦ φ.eval_factorPoly j x

lemma aeval_logDerivNumPoly [DecidableEq ι] (φ : SplitRatMap ι) (z : ℂ) :
    Polynomial.aeval z φ.logDerivNumPoly = ∑ k ∈ φ.finFactorSet,
      (φ.mult k : ℂ) * (φ.linCoeff k : ℂ) * ∏ j ∈ φ.finFactorSet.erase k, φ.factorEval j z := by
  rw [logDerivNumPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_prod, Complex.coe_algebraMap, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  congr 1; exact Finset.prod_congr (by ext j; simp) fun j _ ↦ φ.aeval_factorPoly j z

/-- Predicate that $z \in \mathbb{C}$ is a finite non-special critical point of $\varphi$. -/
def IsNonSpecialCritPoint (φ : SplitRatMap ι) (z : ℂ) : Prop :=
  (∀ k : ι, φ.factorEval k z ≠ 0) ∧ deriv φ.evalComplex z = 0

@[simp, grind =] lemma isNonSpecialCritPoint_iff (φ : SplitRatMap ι) (z : ℂ) :
    φ.IsNonSpecialCritPoint z ↔
      (∀ k : ι, φ.factorEval k z ≠ 0) ∧ deriv φ.evalComplex z = 0 := Iff.rfl

/-- Exact complex derivative formula at any finite non-special point $z$. -/
theorem hasDerivAt_evalComplex (φ : SplitRatMap ι) {z : ℂ} (hz : ∀ k : ι, φ.factorEval k z ≠ 0) :
    HasDerivAt φ.evalComplex
      (φ.evalComplex z * (Polynomial.aeval z φ.logDerivNumPoly /
        ∏ j ∈ φ.finFactorSet, φ.factorEval j z)) z := by
  classical
  have hfac_d : ∀ k ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun w : ℂ ↦ (φ.factorEval k w) ^ φ.mult k)
        (((φ.mult k : ℂ) * (φ.factorEval k z) ^ (φ.mult k - 1)) * (φ.linCoeff k : ℂ)) z :=
    fun k _ ↦ (hasDerivAt_zpow (φ.mult k) (φ.factorEval k z) (Or.inl (hz k))).comp z
      (hasDerivAt_affine (φ.constCoeff k : ℂ) (φ.linCoeff k : ℂ) z)
  refine ((HasDerivAt.fun_finsetProd hfac_d).const_mul (φ.leadConst : ℂ)).congr_deriv ?_
  simp only [smul_eq_mul]
  rw [evalComplex_def, aeval_logDerivNumPoly, mul_assoc, Finset.sum_div, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ φ.finFactorSet)
      fun k _ hk ↦ by rw [mem_finFactorSet_iff, not_not] at hk; simp [hk]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(Finset.mul_prod_erase φ.finFactorSet (fun j ↦ φ.factorEval j z) hk).symm,
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (φ.factorEval j z) ^ φ.mult j)
      (Finset.mem_univ k)).symm,
    mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j), zpow_sub_one₀ (hz k)]
  field_simp [hz k]

/-- Exact real derivative formula at any finite non-special real point $x$. -/
theorem hasDerivAt_evalReal (φ : SplitRatMap ι) {x : ℝ}
    (hx : ∀ k : ι, φ.constCoeff k + φ.linCoeff k * x ≠ 0) :
    HasDerivAt φ.evalReal
      (φ.evalReal x * (φ.logDerivNumPoly.eval x /
        ∏ j ∈ φ.finFactorSet, (φ.constCoeff j + φ.linCoeff j * x))) x := by
  have hc := φ.hasDerivAt_evalComplex fun k ↦ by
    rw [factorEval_ofReal, ne_eq, Complex.ofReal_eq_zero]; exact hx k
  have hprod : (∏ j ∈ φ.finFactorSet, φ.factorEval j (x : ℂ)) =
      ((∏ j ∈ φ.finFactorSet, (φ.constCoeff j + φ.linCoeff j * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun j _ ↦ φ.factorEval_ofReal j x
  rw [evalComplex_ofReal, aeval_ofReal_eq_eval, hprod, ← Complex.ofReal_div,
    ← Complex.ofReal_mul] at hc
  have hre := hc.real_of_complex
  rw [show (fun t : ℝ ↦ (φ.evalComplex (t : ℂ)).re) = φ.evalReal from
    funext fun t ↦ by rw [evalComplex_ofReal, Complex.ofReal_re], Complex.ofReal_re] at hre
  exact hre

/-- Characterization of finite non-special critical points as roots of $H(X) = 0$. -/
theorem isNonSpecialCritPoint_iff_aeval_eq_zero {φ : SplitRatMap ι} (hφ : φ.IsRegular) (z : ℂ) :
    φ.IsNonSpecialCritPoint z ↔ Polynomial.aeval z φ.logDerivNumPoly = 0 := by
  classical
  refine ⟨fun ⟨hz, hd⟩ ↦ ?_, fun haeval ↦ ?_⟩
  · rw [(φ.hasDerivAt_evalComplex hz).deriv] at hd
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hd).resolve_left
      (evalComplex_ne_zero_of_forall_ne_zero hφ hz))).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j)
  · have hz : ∀ k : ι, φ.factorEval k z ≠ 0 := fun k₀ hk₀ ↦ by
      have hk₀_fin : k₀ ∈ φ.finFactorSet := (mem_finFactorSet_iff φ k₀).mpr fun hb0 ↦
        (hφ.factor_nontrivial k₀).resolve_right (not_not.mpr hb0)
          (by simpa [factorEval_def, hb0] using hk₀)
      rw [aeval_logDerivNumPoly, Finset.sum_eq_single k₀] at haeval
      · exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (hφ.mult_ne_zero k₀))
            (Complex.ofReal_ne_zero.mpr ((mem_finFactorSet_iff φ k₀).mp hk₀_fin)))
          (Finset.prod_ne_zero_iff.mpr fun j hj h0j ↦
            (Finset.mem_erase.mp hj).1 (hφ.eq_of_factorEval_eq_zero h0j hk₀)) haeval
      · intro k _ hne
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hk₀_fin⟩) hk₀, mul_zero]
      · exact fun hnot ↦ (hnot hk₀_fin).elim
    exact ⟨hz, by rw [(φ.hasDerivAt_evalComplex hz).deriv, haeval, zero_div, mul_zero]⟩

/-- For $|\iota| \ge 2$, the logarithmic derivative numerator $H \in \mathbb{R}[X]$ is nonzero. -/
theorem logDerivNumPoly_ne_zero {φ : SplitRatMap ι} (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι) :
    φ.logDerivNumPoly ≠ 0 := fun h0 ↦ by
  obtain ⟨k₁, k₂, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ι, k₀ ∈ φ.finFactorSet := by
    by_cases h1 : φ.linCoeff k₁ = 0
    · exact ⟨k₂, (mem_finFactorSet_iff φ k₂).mpr fun h2 ↦ hne <| hφ.projRoot_injective <|
        (projRoot_eq_infty_iff φ k₁).mpr h1 |>.trans ((projRoot_eq_infty_iff φ k₂).mpr h2).symm⟩
    · exact ⟨k₁, (mem_finFactorSet_iff φ k₁).mpr h1⟩
  have hcrit : φ.IsNonSpecialCritPoint ((-φ.constCoeff k₀ / φ.linCoeff k₀ : ℝ) : ℂ) := by
    rw [isNonSpecialCritPoint_iff_aeval_eq_zero hφ, h0, map_zero]
  exact hcrit.1 k₀ (by rw [factorEval_ofReal, Complex.ofReal_eq_zero,
    mul_div_cancel₀ _ ((mem_finFactorSet_iff φ k₀).mp hk₀), add_neg_cancel])

/-- Degree bound $\deg H \le |\iota| - 2$ for regular split real rational maps ($|\iota| \ge 2$). -/
theorem natDegree_logDerivNumPoly_le {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) : φ.logDerivNumPoly.natDegree ≤ Fintype.card ι - 2 := by
  classical
  have hdeg_le : φ.logDerivNumPoly.natDegree ≤ φ.finFactorSet.card - 1 := by
    rw [logDerivNumPoly]
    refine (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le_iff.mpr fun k hk ↦
      (Polynomial.natDegree_C_mul_le _ _).trans <| (natDegree_prod_factorPoly_le φ _).trans ?_
    rw [Finset.card_erase_of_mem hk]
  by_cases hall : ∀ k : ι, φ.linCoeff k ≠ 0
  · have hfin : φ.finFactorSet = Finset.univ := by ext k; simp [hall k]
    rw [hfin, Finset.card_univ] at hdeg_le
    have hcoeff : φ.logDerivNumPoly.coeff (Fintype.card ι - 1) = 0 := by
      rw [logDerivNumPoly, hfin, ← Polynomial.lcoeff_apply, map_sum,
        Finset.sum_congr rfl fun k _ ↦ by
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
            show Fintype.card ι - 1 = (Finset.univ.erase k).card by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ],
            coeff_prod_factorPoly_card, mul_assoc,
            Finset.mul_prod_erase Finset.univ φ.linCoeff (Finset.mem_univ k)],
        ← Finset.sum_mul, ← Int.cast_sum, hφ.sum_mult_eq_zero, Int.cast_zero, zero_mul]
    rcases eq_or_lt_of_le hdeg_le with heq | hlt
    · exact (logDerivNumPoly_ne_zero hφ hm (Polynomial.leadingCoeff_eq_zero.mp
        (by rw [Polynomial.leadingCoeff, heq, hcoeff]))).elim
    · omega
  · push Not at hall; rcases hall with ⟨k₀, hk₀⟩
    have hcard_le : φ.finFactorSet.card ≤ Fintype.card ι - 1 :=
      (Finset.card_le_card fun k hk ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ (mem_finFactorSet_iff φ k).mp hk (hEq ▸ hk₀), Finset.mem_univ k⟩).trans_eq <| by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]
    omega

private lemma subset_roots_logDerivNumPoly {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) :
    {z : ℂ | φ.IsNonSpecialCritPoint z} ⊆
      ((φ.logDerivNumPoly.map (algebraMap ℝ ℂ)).roots.toFinset : Set ℂ) := by
  classical
  have hHc_ne : φ.logDerivNumPoly.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
    logDerivNumPoly_ne_zero hφ hm <|
      Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0)
  intro z hz
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hHc_ne, Polynomial.IsRoot,
    Polynomial.eval_map, ← Polynomial.aeval_def]
  exact (isNonSpecialCritPoint_iff_aeval_eq_zero hφ z).mp hz

/-- Finiteness of finite non-special critical points for $|\iota| \ge 2$. -/
theorem finite_nonSpecialCritPoint {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) : {z : ℂ | φ.IsNonSpecialCritPoint z}.Finite :=
  (φ.logDerivNumPoly.map (algebraMap ℝ ℂ)).roots.toFinset.finite_toSet.subset
    (subset_roots_logDerivNumPoly hφ hm)

/-- Sharp upper bound $|\{z \in \mathbb{C} \mid \text{non-special critical}\}| \le |\iota| - 2$. -/
theorem ncard_nonSpecialCritPoint_le {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) :
    {z : ℂ | φ.IsNonSpecialCritPoint z}.ncard ≤ Fintype.card ι - 2 := by
  classical
  let Hc : ℂ[X] := φ.logDerivNumPoly.map (algebraMap ℝ ℂ)
  calc {z : ℂ | φ.IsNonSpecialCritPoint z}.ncard
      ≤ (Hc.roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard (subset_roots_logDerivNumPoly hφ hm) Hc.roots.toFinset.finite_toSet
    _ = Hc.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Hc.roots.card := Multiset.toFinset_card_le _
    _ ≤ Hc.natDegree := Polynomial.card_roots' Hc
    _ = φ.logDerivNumPoly.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
    _ ≤ Fintype.card ι - 2 := natDegree_logDerivNumPoly_le hφ hm

/-- Real critical-point saturation: if $S \subseteq \mathbb{R}$ consists of $|\iota| - 2$ finite
non-special critical points, then all complex finite non-special critical points lie in $S$. -/
theorem all_crit_real_of_ncard_real_crit_eq {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) {S : Set ℝ}
    (hS_crit : ∀ x ∈ S, φ.IsNonSpecialCritPoint (x : ℂ)) (hS_card : S.ncard = Fintype.card ι - 2) :
    {z : ℂ | φ.IsNonSpecialCritPoint z} = ((↑) : ℝ → ℂ) '' S := by
  have hsub : ((↑) : ℝ → ℂ) '' S ⊆ {z : ℂ | φ.IsNonSpecialCritPoint z} := by
    rintro _ ⟨x, hx, rfl⟩; exact hS_crit x hx
  have hcard : (((↑) : ℝ → ℂ) '' S).ncard = Fintype.card ι - 2 := by
    rw [Set.ncard_image_of_injective S Complex.ofReal_injective, hS_card]
  exact (Set.eq_of_subset_of_ncard_le hsub (hcard ▸ ncard_nonSpecialCritPoint_le hφ hm)
    (finite_nonSpecialCritPoint hφ hm)).symm

/-- At real critical-point saturation ($|S| = |\iota| - 2$), every $x \in S$ satisfies
$\varphi''(x) \neq 0$. -/
theorem deriv_deriv_evalReal_ne_zero_of_ncard_real_crit_eq {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) {S : Set ℝ} (hS_crit : ∀ x ∈ S, φ.IsNonSpecialCritPoint (x : ℂ))
    (hS_card : S.ncard = Fintype.card ι - 2) {x : ℝ} (hx : x ∈ S) :
    deriv (deriv φ.evalReal) x ≠ 0 := by
  classical
  have hH_ne := logDerivNumPoly_ne_zero hφ hm
  have hS_fin : S.Finite := ((finite_nonSpecialCritPoint hφ hm).subset
    (by rintro _ ⟨y, hy, rfl⟩; exact hS_crit y hy)).of_finite_image Complex.ofReal_injective.injOn
  let Sf : Finset ℝ := hS_fin.toFinset
  have hSf_sub : Sf.val ≤ φ.logDerivNumPoly.roots := Multiset.le_iff_count.mpr fun y ↦ by
    by_cases hy : y ∈ Sf
    · rw [Multiset.count_eq_one_of_mem Sf.nodup hy]
      have ha := (isNonSpecialCritPoint_iff_aeval_eq_zero hφ (y : ℂ)).mp
        (hS_crit y (hS_fin.mem_toFinset.mp hy))
      rw [aeval_ofReal_eq_eval, Complex.ofReal_eq_zero] at ha
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((Polynomial.mem_roots hH_ne).mpr ha))
    · rw [Multiset.count_eq_zero_of_notMem hy]; exact Nat.zero_le _
  have hcount_x : φ.logDerivNumPoly.rootMultiplicity x = 1 := by
    have hroots_eq : φ.logDerivNumPoly.roots = Sf.val := (Multiset.eq_of_le_of_card_le hSf_sub <| by
      have hSf_card : Sf.val.card = Fintype.card ι - 2 := by
        change Sf.card = Fintype.card ι - 2
        rw [← Set.ncard_coe_finset, hS_fin.coe_toFinset, hS_card]
      have := Polynomial.card_roots' φ.logDerivNumPoly
      have := natDegree_logDerivNumPoly_le hφ hm; omega).symm
    rw [← Polynomial.count_roots, hroots_eq,
      Multiset.count_eq_one_of_mem Sf.nodup (hS_fin.mem_toFinset.mpr hx)]
  have hroot_x : φ.logDerivNumPoly.IsRoot x := by
    have ha := (isNonSpecialCritPoint_iff_aeval_eq_zero hφ (x : ℂ)).mp (hS_crit x hx)
    rwa [aeval_ofReal_eq_eval, Complex.ofReal_eq_zero] at ha
  have hHx_deriv_ne : (Polynomial.derivative φ.logDerivNumPoly).eval x ≠ 0 := fun h0 ↦ by
    rcases Polynomial.dvd_iff_isRoot.mpr hroot_x with ⟨q, hq⟩
    have hq_root : q.IsRoot x := by
      have hd := congr_arg (fun p : ℝ[X] ↦ p.eval x) (congr_arg Polynomial.derivative hq)
      simp [Polynomial.derivative_mul, Polynomial.derivative_sub, h0] at hd; exact hd.symm
    rcases Polynomial.dvd_iff_isRoot.mpr hq_root with ⟨r, hr⟩
    have h2 : 2 ≤ φ.logDerivNumPoly.rootMultiplicity x :=
      (Polynomial.le_rootMultiplicity_iff hH_ne).mpr
        (by rw [hq, hr, sq, ← mul_assoc]; exact dvd_mul_right _ _)
    omega
  have hfac_x : ∀ k : ι, φ.constCoeff k + φ.linCoeff k * x ≠ 0 := fun k h0 ↦
    (hS_crit x hx).1 k (by rw [factorEval_ofReal, h0, Complex.ofReal_zero])
  let Q : ℝ → ℝ := fun t ↦ φ.evalReal t / ∏ j ∈ φ.finFactorSet, (φ.constCoeff j + φ.linCoeff j * t)
  have hQ_diff : DifferentiableAt ℝ Q x :=
    (φ.hasDerivAt_evalReal hfac_x).differentiableAt.div
      ((HasDerivAt.fun_finsetProd fun j _ ↦
        hasDerivAt_affine (φ.constCoeff j) (φ.linCoeff j) x).differentiableAt)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_x j)
  have hev_deriv : deriv φ.evalReal =ᶠ[𝓝 x] fun t ↦ Q t * φ.logDerivNumPoly.eval t := by
    have hne_ev : ∀ᶠ t : ℝ in 𝓝 x, ∀ k ∈ (Finset.univ : Finset ι),
        φ.constCoeff k + φ.linCoeff k * t ≠ 0 := by
      rw [Filter.eventually_all_finset]
      exact fun k _ ↦
        (show Continuous fun t : ℝ ↦ φ.constCoeff k + φ.linCoeff k * t from
          continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_ne
            (hfac_x k)
    filter_upwards [hne_ev] with t ht
    rw [(φ.hasDerivAt_evalReal fun k ↦ ht k (Finset.mem_univ k)).deriv]; dsimp only [Q]; ring
  rw [hev_deriv.deriv_eq, (hQ_diff.hasDerivAt.fun_mul (φ.logDerivNumPoly.hasDerivAt x)).deriv,
    hroot_x.eq_zero, mul_zero, zero_add]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hφ.leadConst_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (hfac_x k)))
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_x j)) hHx_deriv_ne

end SplitRatMap

end LogDerivAndCriticalPoints

end RealDessin
