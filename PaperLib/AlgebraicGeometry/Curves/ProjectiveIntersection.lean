/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.LocalIntersection
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Projective Local Intersection Multiplicity and `GL_3(K)` Invariance

For a field `K`, a projective point `P : Projectivization K (Fin 3 → K)`, and homogeneous plane
curve polynomials `F G : MvPolynomial (Fin 3) K` of degrees `d` and `e`, this module defines
projective local intersection multiplicity `I_P(F, G)` on `ℙ²(K)` via affine chart stalks and
establishes chart independence, Fulton's algebraic axioms, product additivity, and `GL_3(K)`
coordinate-change invariance under standard Lean axioms (`0` megatheorems).

## Main declarations

* `MvPolynomial.projChartCoord`, `MvPolynomial.projIntersectionMult`: standard affine chart
  coordinates on `ℙ²(K)` and projective local intersection multiplicity `I_P(F, G)`.
* `MvPolynomial.projIntersectionMult_eq_chart`, `MvPolynomial.projIntersectionMult_mk_one`,
  `MvPolynomial.projIntersectionMult_mk_010`, `MvPolynomial.projIntersectionMult_mk_100`:
  chart independence and coordinate specializations of `projIntersectionMult`.
* `MvPolynomial.isRelPrime_dehomogenize_of_isHomogeneous`: preservation of relative primality
  under coordinate dehomogenization.
* `MvPolynomial.projIntersectionMult_comm`,
  `MvPolynomial.projIntersectionMult_eq_zero_of_notMem_inter`,
  `MvPolynomial.projIntersectionMult_pos_iff_of_isRelPrime`,
  `MvPolynomial.projIntersectionMult_C_mul_left`,
  `MvPolynomial.projIntersectionMult_C_mul_right`, `MvPolynomial.projIntersectionMult_neg_left`,
  `MvPolynomial.projIntersectionMult_neg_right`, `MvPolynomial.projIntersectionMult_mul_right`,
  `MvPolynomial.projIntersectionMult_mul_left`, `MvPolynomial.projIntersectionMult_prod_right`,
  `MvPolynomial.projIntersectionMult_linearSubst`: Fulton properties, product additivity, and
  `GL_3(K)` coordinate-change invariance.

## References

* Adriano De Santana, Rene Baltazar, Robson Vinciguerra, Wilian De Araujo, *On Isotropy Groups
  of Quantum Plane*, arXiv:2505.19295 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace MvPolynomial
open scoped Matrix

/-! ### 1. Affine chart coordinates, `GL_3(K)` stalk equivalence, and projective multiplicity -/

section ChartCoordinates
variable {K : Type*} [Field K]

/-- Standard `i`-th affine chart coordinates `(P_{i.succAbove 0}/P_i, P_{i.succAbove 1}/P_i)`
of a projective point `P : Projectivization K (Fin 3 → K)`. -/
def projChartCoord (i : Fin 3) (P : Projectivization K (Fin 3 → K)) : Fin 2 → K :=
  fun j ↦ P.rep (i.succAbove j) / P.rep i

/-- Definitional unfolding of `projChartCoord`. -/
theorem projChartCoord_def (i : Fin 3) (P : Projectivization K (Fin 3 → K)) :
    projChartCoord i P = fun j ↦ P.rep (i.succAbove j) / P.rep i := by rfl

@[simp, grind =]
theorem projChartCoord_apply (i : Fin 3) (P : Projectivization K (Fin 3 → K)) (j : Fin 2) :
    projChartCoord i P j = P.rep (i.succAbove j) / P.rep i := by rfl

/-- On any nonzero homogeneous representative `v : Fin 3 → K`, `projChartCoord i` evaluates to
`fun j ↦ v (i.succAbove j) / v i`. -/
@[simp, grind =]
theorem projChartCoord_mk (i : Fin 3) {v : Fin 3 → K} (hv : v ≠ 0) :
    projChartCoord i (Projectivization.mk K v hv) = fun j ↦ v (i.succAbove j) / v i := by
  ext j
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  have hc_at (l : Fin 3) : (Projectivization.mk K v hv).rep l = (c : K) * v l := by
    simpa [Units.smul_def] using congrFun hc.symm l
  rw [projChartCoord_apply, hc_at, hc_at, mul_div_mul_left _ _ c.ne_zero]

private def chartCoordPoly (i l : Fin 3) : MvPolynomial (Fin 2) K :=
  if hli : l = i then 1 else X (Classical.choose (Fin.exists_succAbove_eq hli))

private lemma eval_chartCoordPoly {i l : Fin 3} (P : Projectivization K (Fin 3 → K))
    (hi : P.rep i ≠ 0) :
    eval (projChartCoord i P) (chartCoordPoly i l) = P.rep l / P.rep i := by
  dsimp only [chartCoordPoly]
  split_ifs with hli
  · subst hli; simp [div_self hi]
  · have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hli)
    simp [projChartCoord_apply, hspec]

private def chartStalkEval (p : Fin 2 → K) :
    Localization.AtPrime (pointMaximalIdeal p) →ₐ[K] K :=
  IsLocalization.liftAlgHom (M := (pointMaximalIdeal p).primeCompl) (f := aeval p) fun s ↦
    isUnit_iff_ne_zero.mpr fun hs0 ↦ s.property (mem_pointMaximalIdeal_iff.mpr hs0)

private lemma chartStalkEval_mk' (p : Fin 2 → K) (a : MvPolynomial (Fin 2) K)
    (s : (pointMaximalIdeal p).primeCompl) :
    chartStalkEval p (IsLocalization.mk' (Localization.AtPrime (pointMaximalIdeal p)) a s) =
      eval p a / eval p s.val := by
  have hs0 : eval p s.val ≠ 0 := fun h ↦ s.property (mem_pointMaximalIdeal_iff.mpr h)
  refine eq_div_of_mul_eq hs0 ?_
  calc chartStalkEval p (IsLocalization.mk' _ a s) * eval p s.val
      = chartStalkEval p (IsLocalization.mk' _ a s * algebraMap _ _ s.val) := by
          rw [map_mul]
          congr 1
          exact (IsLocalization.lift_eq (M := (pointMaximalIdeal p).primeCompl) _ s.val).symm
    _ = chartStalkEval p (algebraMap _ _ a) := by
          rw [mul_comm, IsLocalization.mk'_spec']
    _ = eval p a := IsLocalization.lift_eq (M := (pointMaximalIdeal p).primeCompl) _ a

private def linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) (j l : Fin 3) : MvPolynomial (Fin 2) K :=
  ∑ m : Fin 3, C (M l m) * chartCoordPoly j m

private lemma eval_linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) (j l : Fin 3)
    {Q : Projectivization K (Fin 3 → K)} (hj : Q.rep j ≠ 0) :
    eval (projChartCoord j Q) (linCoordPoly M j l) = (M *ᵥ Q.rep) l / Q.rep j := by
  simp only [linCoordPoly, map_sum, map_mul, eval_C, eval_chartCoordPoly Q hj,
    Matrix.mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma linCoordPoly_notMem (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    {Q P : Projectivization K (Fin 3 → K)}
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) :
    linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i ∈
      (pointMaximalIdeal (projChartCoord j Q)).primeCompl := by
  have hne : (M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep ≠ 0 := fun h0 ↦ by
    have h0' := congrArg ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K).val *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0'
    exact Q.rep_ne_zero h0'
  have hP_mk : P = Projectivization.mk K ((M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep) hne := by
    rw [← hQP]
    conv_lhs => rw [← Q.mk_rep, generalLinearProjectivizationEquiv_mk]
    simp [Matrix.map_id]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K
    ((M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep) hne
  have hMi : ((M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep) i ≠ 0 := fun h0 ↦ hi <| by
    simpa [hP_mk, Units.smul_def, h0] using congrFun hc.symm i
  change linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i ∉ pointMaximalIdeal (projChartCoord j Q)
  rw [mem_pointMaximalIdeal_iff, eval_linCoordPoly _ j i hj, div_eq_zero_iff]
  exact not_or.mpr ⟨hMi, hj⟩

private def linearBaseHom (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    {Q P : Projectivization K (Fin 3 → K)}
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) :
    MvPolynomial (Fin 2) K →ₐ[K]
      Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q)) :=
  let Oj := Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))
  let si : (pointMaximalIdeal (projChartCoord j Q)).primeCompl :=
    ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩
  aeval fun k : Fin 2 ↦
    IsLocalization.mk' Oj (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j (i.succAbove k)) si

private lemma chartStalkEval_comp_linearBaseHom (M : Matrix.GeneralLinearGroup (Fin 3) K)
    {i j : Fin 3} {Q P : Projectivization K (Fin 3 → K)}
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) (p : MvPolynomial (Fin 2) K) :
    chartStalkEval (projChartCoord j Q) (linearBaseHom M hQP hj hi p) =
      eval (projChartCoord i P) p := by
  have hne : (M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep ≠ 0 := fun h0 ↦ by
    have h0' := congrArg ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K).val *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0'
    exact Q.rep_ne_zero h0'
  have hP_mk : P = Projectivization.mk K ((M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep) hne := by
    rw [← hQP]
    conv_lhs => rw [← Q.mk_rep, generalLinearProjectivizationEquiv_mk]
    simp [Matrix.map_id]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K
    ((M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep) hne
  have hMi : ((M : Matrix (Fin 3) (Fin 3) K) *ᵥ Q.rep) i ≠ 0 := fun h0 ↦ hi <| by
    simpa [hP_mk, Units.smul_def, h0] using congrFun hc.symm i
  have hcomp : (chartStalkEval (projChartCoord j Q)).comp (linearBaseHom M hQP hj hi) =
      aeval (projChartCoord i P) := by
    ext k
    simp only [linearBaseHom, AlgHom.comp_apply, aeval_X, chartStalkEval_mk',
      eval_linCoordPoly _ j _ hj, hP_mk, projChartCoord_mk _ hne]
    field_simp [hj, hMi]
  exact AlgHom.congr_fun hcomp p

private def linearStalkHom (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) :
    Localization.AtPrime (pointMaximalIdeal (projChartCoord i P)) →ₐ[K]
      Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q)) :=
  IsLocalization.liftAlgHom (M := (pointMaximalIdeal (projChartCoord i P)).primeCompl)
    (f := linearBaseHom M hQP hj hi) fun s ↦ by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hm
      have hker : RingHom.ker (chartStalkEval (projChartCoord j Q)).toRingHom =
          IsLocalRing.maximalIdeal
            (Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))) := by
        ext z
        obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq
          (pointMaximalIdeal (projChartCoord j Q)).primeCompl z
        rw [RingHom.mem_ker, IsLocalization.AtPrime.mk'_mem_maximal_iff _ (pointMaximalIdeal _),
          mem_pointMaximalIdeal_iff]
        change chartStalkEval (projChartCoord j Q) (IsLocalization.mk' _ a t) = 0 ↔ _
        rw [chartStalkEval_mk', div_eq_zero_iff]
        have ht0 : eval (projChartCoord j Q) t.val ≠ 0 := fun h ↦
          t.property (mem_pointMaximalIdeal_iff.mpr h)
        exact or_iff_left ht0
      have h0 : chartStalkEval (projChartCoord j Q) (linearBaseHom M hQP hj hi s.val) = 0 := by
        rwa [← hker, RingHom.mem_ker] at hm
      rw [chartStalkEval_comp_linearBaseHom] at h0
      exact s.property (mem_pointMaximalIdeal_iff.mpr h0)

private lemma linearStalkHom_chartCoordPoly (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) (l : Fin 3) :
    linearStalkHom M Q P hQP hj hi
        (algebraMap (MvPolynomial (Fin 2) K) _ (chartCoordPoly i l)) =
      IsLocalization.mk' (Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q)))
        (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j l)
        ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩ := by
  let Oj := Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))
  let Oi := Localization.AtPrime (pointMaximalIdeal (projChartCoord i P))
  have h1 :
      linearStalkHom M Q P hQP hj hi
          (algebraMap (MvPolynomial (Fin 2) K) Oi (chartCoordPoly i l)) =
        linearBaseHom M hQP hj hi (chartCoordPoly i l) := IsLocalization.lift_eq _ _
  rw [h1]
  by_cases hli : l = i
  · subst hli
    have hcl : (chartCoordPoly (K := K) l l) = 1 := by simp [chartCoordPoly]
    rw [hcl, map_one]
    exact (IsLocalization.mk'_self' Oj
      (x := (⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j l, linCoordPoly_notMem M hQP hj hi⟩ :
        (pointMaximalIdeal (projChartCoord j Q)).primeCompl))).symm
  · have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hli)
    have hcl : (chartCoordPoly (K := K) i l) =
        X (Classical.choose (Fin.exists_succAbove_eq hli)) := by
      simp [chartCoordPoly, hli]
    rw [hcl]
    simp only [linearBaseHom, aeval_X]
    rw [hspec]

private lemma linearStalkHom_linCoordPoly (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) (m : Fin 3) :
    (linearStalkHom M Q P hQP hj hi)
        (algebraMap (MvPolynomial (Fin 2) K)
          (Localization.AtPrime (pointMaximalIdeal (projChartCoord i P)))
          (linCoordPoly (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K).val i m)) =
      IsLocalization.mk' (Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q)))
        (chartCoordPoly j m)
        ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩ := by
  let Oj := Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))
  let Oi := Localization.AtPrime (pointMaximalIdeal (projChartCoord i P))
  let si : (pointMaximalIdeal (projChartCoord j Q)).primeCompl :=
    ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩
  let Minv : Matrix (Fin 3) (Fin 3) K := (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K).val
  change (linearStalkHom M Q P hQP hj hi)
      (algebraMap (MvPolynomial (Fin 2) K) Oi (linCoordPoly Minv i m)) = _
  have hterm_map (x : Fin 3) :
      (linearStalkHom M Q P hQP hj hi)
          (algebraMap (MvPolynomial (Fin 2) K) Oi (C (Minv m x) * chartCoordPoly i x)) =
        algebraMap K Oj (Minv m x) *
          IsLocalization.mk' Oj (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j x) si := by
    rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K) Oi,
      (linearStalkHom M Q P hQP hj hi).commutes,
      linearStalkHom_chartCoordPoly M Q P hQP hj hi x]
  rw [linCoordPoly, map_sum, map_sum]
  simp_rw [hterm_map]
  have hsum : (∑ x : Fin 3, algebraMap K Oj (Minv m x) *
      IsLocalization.mk' Oj (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j x) si) =
      IsLocalization.mk' Oj
        (∑ x : Fin 3, C (Minv m x) * linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j x) si := by
    apply (IsLocalization.map_units Oj si).mul_right_inj.mp
    rw [IsLocalization.mk'_spec', Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_left_comm, IsLocalization.mk'_spec', map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2) K) Oj]
  rw [hsum]
  congr 1
  simp only [linCoordPoly, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlin : (∑ x : Fin 3, ∑ y : Fin 3, C (Minv m y) * (C (M.val y x) * chartCoordPoly j x)) =
      ∑ x : Fin 3, C ((Minv * M.val) m x) * chartCoordPoly j x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]
  rw [hlin]
  have hprod : Minv * M.val = 1 := by
    dsimp only [Minv]; rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hprod]
  simp [Matrix.one_apply]

private lemma linearStalkHom_comp (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hPQ : generalLinearProjectivizationEquiv K M⁻¹ P = Q)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) :
    (linearStalkHom M Q P hQP hj hi).comp (linearStalkHom M⁻¹ P Q hPQ hi hj) = AlgHom.id K _ := by
  let Oj := Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))
  let Oi := Localization.AtPrime (pointMaximalIdeal (projChartCoord i P))
  let si : (pointMaximalIdeal (projChartCoord j Q)).primeCompl :=
    ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩
  have hcomp_poly : ((linearStalkHom M Q P hQP hj hi).comp (linearBaseHom M⁻¹ hPQ hi hj)) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) Oj := by
    ext k
    simp only [AlgHom.comp_apply, linearBaseHom, aeval_X, IsScalarTower.coe_toAlgHom']
    let sMinv : (pointMaximalIdeal (projChartCoord i P)).primeCompl :=
      ⟨linCoordPoly (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K).val i j,
        linCoordPoly_notMem M⁻¹ hPQ hi hj⟩
    have hmk : IsLocalization.mk' Oi
        (linCoordPoly (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K).val i (j.succAbove k)) sMinv *
        algebraMap (MvPolynomial (Fin 2) K) Oi sMinv.val =
        algebraMap (MvPolynomial (Fin 2) K) Oi
          (linCoordPoly (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K).val i (j.succAbove k)) := by
      rw [mul_comm]; exact IsLocalization.mk'_spec' Oi _ sMinv
    have hmap := congrArg (linearStalkHom M Q P hQP hj hi) hmk
    rw [map_mul, linearStalkHom_linCoordPoly M Q P hQP hj hi j,
      linearStalkHom_linCoordPoly M Q P hQP hj hi (j.succAbove k)] at hmap
    have hkj : j.succAbove k ≠ j := Fin.succAbove_ne j k
    have hck : chartCoordPoly j (j.succAbove k) = (X k : MvPolynomial (Fin 2) K) := by
      dsimp only [chartCoordPoly]
      rw [dite_eq_right_of_eq_false (eq_false hkj)]
      congr 1
      exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hkj))
    have hcj : (chartCoordPoly (K := K) j j) = 1 := by simp [chartCoordPoly]
    rw [hck, hcj] at hmap
    have hmul := congrArg (· * algebraMap (MvPolynomial (Fin 2) K) Oj si.val) hmap
    rw [mul_assoc, mul_comm (IsLocalization.mk' Oj (1 : MvPolynomial (Fin 2) K) si),
      IsLocalization.mk'_spec' Oj (1 : MvPolynomial (Fin 2) K) si, map_one, mul_one,
      mul_comm (IsLocalization.mk' Oj (X k) si), IsLocalization.mk'_spec' Oj (X k) si] at hmul
    exact hmul
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (pointMaximalIdeal (projChartCoord j Q)).primeCompl ?_
  refine RingHom.ext fun p ↦ ?_
  change linearStalkHom M Q P hQP hj hi (linearStalkHom M⁻¹ P Q hPQ hi hj (algebraMap _ Oj p)) =
    algebraMap _ Oj p
  have h1 : linearStalkHom M⁻¹ P Q hPQ hi hj (algebraMap _ Oj p) =
      linearBaseHom M⁻¹ hPQ hi hj p := IsLocalization.lift_eq _ p
  rw [h1]
  exact AlgHom.congr_fun hcomp_poly p

private def linearStalkAlgEquiv (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hPQ : generalLinearProjectivizationEquiv K M⁻¹ P = Q)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) :
    Localization.AtPrime (pointMaximalIdeal (projChartCoord i P)) ≃ₐ[K]
      Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q)) :=
  AlgEquiv.ofAlgHom (linearStalkHom M Q P hQP hj hi) (linearStalkHom M⁻¹ P Q hPQ hi hj)
    (linearStalkHom_comp M Q P hQP hPQ hj hi)
    (by
      have hPQ' : generalLinearProjectivizationEquiv K (M⁻¹)⁻¹ Q = P := by simpa using hQP
      exact linearStalkHom_comp M⁻¹ P Q hPQ hPQ' hi hj)

private lemma algebraMap_dehomogenize_linearSubst (M : Matrix.GeneralLinearGroup (Fin 3) K)
    {i j : Fin 3} (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hPQ : generalLinearProjectivizationEquiv K M⁻¹ P = Q)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) {d : ℕ}
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) :
    linearStalkAlgEquiv M Q P hQP hPQ hj hi
        (algebraMap (MvPolynomial (Fin 2) K) _ (TauCeti.dehomogenize i F)) =
      (IsLocalization.mk' (Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))) 1
          ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩) ^ d *
        algebraMap (MvPolynomial (Fin 2) K) _
          (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F)) := by
  let Oj := Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))
  let si : (pointMaximalIdeal (projChartCoord j Q)).primeCompl :=
    ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩
  let inv_si : Oj := IsLocalization.mk' Oj 1 si
  have hL : linearStalkAlgEquiv M Q P hQP hPQ hj hi
      (algebraMap (MvPolynomial (Fin 2) K) _ (TauCeti.dehomogenize i F)) =
      aeval (fun l : Fin 3 ↦ inv_si *
        algebraMap (MvPolynomial (Fin 2) K) Oj
          (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j l)) F := by
    have hst : linearStalkAlgEquiv M Q P hQP hPQ hj hi
        (algebraMap (MvPolynomial (Fin 2) K) _ (TauCeti.dehomogenize i F)) =
        linearBaseHom M hQP hj hi (TauCeti.dehomogenize i F) := IsLocalization.lift_eq _ _
    rw [hst]
    change (linearBaseHom M hQP hj hi).comp (TauCeti.dehomogenize i) F = _
    congr 1
    ext l
    simp only [AlgHom.comp_apply, TauCeti.dehomogenize_X, aeval_X, linearBaseHom]
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) l
    · simp only [Fin.insertNth_apply_same, map_one]
      have hspec := IsLocalization.mk'_spec' Oj (1 : MvPolynomial (Fin 2) K) si
      rw [map_one] at hspec
      rw [mul_comm, hspec]
    · simp only [Fin.insertNth_apply_succAbove, aeval_X]
      rw [← IsLocalization.mk'_one
        (M := (pointMaximalIdeal (projChartCoord j Q)).primeCompl)
        Oj (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j (i.succAbove k)),
        ← IsLocalization.mk'_mul, one_mul, mul_one]
  have hdehom_X (m : Fin 3) :
      TauCeti.dehomogenize (R := K) j (X m) = chartCoordPoly j m := by
    refine Fin.succAboveCases j ?_ (fun k ↦ ?_) m
    · simp [TauCeti.dehomogenize_X, chartCoordPoly]
    · simp only [TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove, chartCoordPoly,
        dite_eq_right_of_eq_false (eq_false (Fin.succAbove_ne j k))]
      congr 1
      exact (Fin.succAbove_right_injective
        (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne j k)))).symm
  have hdehom_C (c : K) : TauCeti.dehomogenize (R := K) j (C c) = C c := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hR : algebraMap (MvPolynomial (Fin 2) K) Oj
      (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F)) =
      aeval (fun l : Fin 3 ↦ algebraMap (MvPolynomial (Fin 2) K) Oj
        (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j l)) F := by
    change ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) Oj).comp
      ((TauCeti.dehomogenize j).comp (linearSubst (M : Matrix (Fin 3) (Fin 3) K)))) F = _
    congr 1
    ext l
    simp only [AlgHom.comp_apply, linearSubst_X, aeval_X, IsScalarTower.coe_toAlgHom',
      map_sum, map_mul, hdehom_C, hdehom_X, linCoordPoly]
  rw [hL, hR]
  let p : Fin 3 → Oj := fun l ↦
    algebraMap (MvPolynomial (Fin 2) K) Oj (linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j l)
  have hsmul := (hF.map (algebraMap K Oj)).eval_smul inv_si p
  simpa only [eval_map, ← aeval_def, Pi.smul_def, smul_eq_mul, p] using hsmul

private lemma map_localIntersectionIdeal_linearSubst (M : Matrix.GeneralLinearGroup (Fin 3) K)
    {i j : Fin 3} (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hPQ : generalLinearProjectivizationEquiv K M⁻¹ P = Q)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    (localIntersectionIdeal K (projChartCoord i P)
        (TauCeti.dehomogenize i F) (TauCeti.dehomogenize i G)).map
        (linearStalkAlgEquiv M Q P hQP hPQ hj hi).toRingHom =
      localIntersectionIdeal K (projChartCoord j Q)
        (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F))
        (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) G)) := by
  let Oj := Localization.AtPrime (pointMaximalIdeal (projChartCoord j Q))
  let Oi := Localization.AtPrime (pointMaximalIdeal (projChartCoord i P))
  let si : (pointMaximalIdeal (projChartCoord j Q)).primeCompl :=
    ⟨linCoordPoly (M : Matrix (Fin 3) (Fin 3) K) j i, linCoordPoly_notMem M hQP hj hi⟩
  let u : Ojˣ := (IsLocalization.map_units Oj si).unit
  have hinv_u : IsLocalization.mk' Oj (1 : MvPolynomial (Fin 2) K) si = (↑u⁻¹ : Oj) := by
    apply u.isUnit.mul_left_cancel
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Units.val_mk, IsUnit.unit_spec,
      IsLocalization.mk'_spec', map_one]
  have hpow_unit (n : ℕ) :
      IsUnit ((IsLocalization.mk' Oj (1 : MvPolynomial (Fin 2) K) si) ^ n) := by
    rw [hinv_u]; exact (u⁻¹ ^ n).isUnit
  have hF_eq := algebraMap_dehomogenize_linearSubst M Q P hQP hPQ hj hi hF
  have hG_eq := algebraMap_dehomogenize_linearSubst M Q P hQP hPQ hj hi hG
  change (Ideal.span
      {algebraMap (MvPolynomial (Fin 2) K) Oi (TauCeti.dehomogenize i F),
       algebraMap (MvPolynomial (Fin 2) K) Oi (TauCeti.dehomogenize i G)}).map
      (linearStalkAlgEquiv M Q P hQP hPQ hj hi).toRingHom =
    Ideal.span
      {algebraMap (MvPolynomial (Fin 2) K) Oj
        (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F)),
       algebraMap (MvPolynomial (Fin 2) K) Oj
        (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) G))}
  rw [Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨y, rfl | rfl, rfl⟩
    · change (linearStalkAlgEquiv M Q P hQP hPQ hj hi)
        (algebraMap _ _ (TauCeti.dehomogenize i F)) ∈ _
      rw [hF_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · change (linearStalkAlgEquiv M Q P hQP hPQ hj hi)
        (algebraMap _ _ (TauCeti.dehomogenize i G)) ∈ _
      rw [hG_eq]
      exact Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rintro _ (rfl | rfl)
    · obtain ⟨v, hv⟩ := hpow_unit d
      have hmem : (IsLocalization.mk' Oj (1 : MvPolynomial (Fin 2) K) si) ^ d *
          algebraMap (MvPolynomial (Fin 2) K) Oj
            (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F)) ∈
          Ideal.span (linearStalkAlgEquiv M Q P hQP hPQ hj hi ''
            {algebraMap (MvPolynomial (Fin 2) K) Oi (TauCeti.dehomogenize i F),
             algebraMap (MvPolynomial (Fin 2) K) Oi (TauCeti.dehomogenize i G)}) := by
        rw [← hF_eq]
        exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
      rw [← hv] at hmem
      simpa [mul_assoc] using Ideal.mul_mem_left _ (↑v⁻¹ : Oj) hmem
    · obtain ⟨v, hv⟩ := hpow_unit e
      have hmem : (IsLocalization.mk' Oj (1 : MvPolynomial (Fin 2) K) si) ^ e *
          algebraMap (MvPolynomial (Fin 2) K) Oj
            (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) G)) ∈
          Ideal.span (linearStalkAlgEquiv M Q P hQP hPQ hj hi ''
            {algebraMap (MvPolynomial (Fin 2) K) Oi (TauCeti.dehomogenize i F),
             algebraMap (MvPolynomial (Fin 2) K) Oi (TauCeti.dehomogenize i G)}) := by
        rw [← hG_eq]
        exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
      rw [← hv] at hmem
      simpa [mul_assoc] using Ideal.mul_mem_left _ (↑v⁻¹ : Oj) hmem

private lemma affineIntersectionMult_linearSubst_chart
    (M : Matrix.GeneralLinearGroup (Fin 3) K) {i j : Fin 3}
    (Q P : Projectivization K (Fin 3 → K))
    (hQP : generalLinearProjectivizationEquiv K M Q = P)
    (hj : Q.rep j ≠ 0) (hi : P.rep i ≠ 0) {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    affineIntersectionMult K (projChartCoord j Q)
        (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F))
        (TauCeti.dehomogenize j (linearSubst (M : Matrix (Fin 3) (Fin 3) K) G)) =
      affineIntersectionMult K (projChartCoord i P)
        (TauCeti.dehomogenize i F) (TauCeti.dehomogenize i G) := by
  have hPQ : generalLinearProjectivizationEquiv K M⁻¹ P = Q := by
    rw [← hQP]
    induction Q using Projectivization.ind with | h v hv =>
      simp [generalLinearProjectivizationEquiv_mk, Matrix.map_id]
  rw [affineIntersectionMult_def, affineIntersectionMult_def]
  exact ((Ideal.quotientEquivAlg _ _ (linearStalkAlgEquiv M Q P hQP hPQ hj hi)
    (map_localIntersectionIdeal_linearSubst M Q P hQP hPQ
      hj hi hF hG).symm).toLinearEquiv.finrank_eq).symm

private lemma affineIntersectionMult_chart_eq {i j : Fin 3} (P : Projectivization K (Fin 3 → K))
    (hi : P.rep i ≠ 0) (hj : P.rep j ≠ 0) {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    affineIntersectionMult K (projChartCoord i P)
        (TauCeti.dehomogenize i F) (TauCeti.dehomogenize i G) =
      affineIntersectionMult K (projChartCoord j P)
        (TauCeti.dehomogenize j F) (TauCeti.dehomogenize j G) := by
  have h1P : generalLinearProjectivizationEquiv K (1 : Matrix.GeneralLinearGroup (Fin 3) K) P =
      P := by
    induction P using Projectivization.ind with | h v hv =>
      simp [generalLinearProjectivizationEquiv_mk, Matrix.map_id]
  simpa [linearSubst_one] using
    (affineIntersectionMult_linearSubst_chart 1 P P h1P hj hi hF hG).symm

end ChartCoordinates

section ProjMultDefs

/-- Projective local intersection multiplicity `I_P(F, G)` of `F, G : MvPolynomial (Fin 3) K` at
`P : Projectivization K (Fin 3 → K)`, evaluated in the canonical nonvanishing affine chart of `P`.
-/
def projIntersectionMult (K : Type*) [Field K] (P : Projectivization K (Fin 3 → K))
    (F G : MvPolynomial (Fin 3) K) : ℕ :=
  affineIntersectionMult K (projChartCoord (Classical.choose (Function.ne_iff.mp P.rep_ne_zero)) P)
    (TauCeti.dehomogenize (Classical.choose (Function.ne_iff.mp P.rep_ne_zero)) F)
    (TauCeti.dehomogenize (Classical.choose (Function.ne_iff.mp P.rep_ne_zero)) G)

/-- Definitional unfolding of `projIntersectionMult`. -/
theorem projIntersectionMult_def (K : Type*) [Field K] (P : Projectivization K (Fin 3 → K))
    (F G : MvPolynomial (Fin 3) K) :
    projIntersectionMult K P F G =
      affineIntersectionMult K
        (projChartCoord (Classical.choose (Function.ne_iff.mp P.rep_ne_zero)) P)
        (TauCeti.dehomogenize (Classical.choose (Function.ne_iff.mp P.rep_ne_zero)) F)
        (TauCeti.dehomogenize (Classical.choose (Function.ne_iff.mp P.rep_ne_zero)) G) := by rfl

end ProjMultDefs

section ChartProperties
variable {K : Type*} [Field K]

/-- **Chart independence of projective intersection multiplicity**: whenever `F` and `G` are
homogeneous and `P` lies in the `i`-th standard affine chart (`P.rep i ≠ 0`),
`projIntersectionMult K P F G` equals the affine local intersection multiplicity in chart `i`. -/
theorem projIntersectionMult_eq_chart (i : Fin 3) {P : Projectivization K (Fin 3 → K)}
    (hi : P.rep i ≠ 0) {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    projIntersectionMult K P F G =
      affineIntersectionMult K (projChartCoord i P)
        (TauCeti.dehomogenize i F) (TauCeti.dehomogenize i G) := by
  rw [projIntersectionMult_def]
  exact affineIntersectionMult_chart_eq P
    (Classical.choose_spec (Function.ne_iff.mp P.rep_ne_zero)) hi hF hG

/-- Specialization of `projIntersectionMult` at `[x : y : 1]` in the chart `X 2 ≠ 0`. -/
theorem projIntersectionMult_mk_one (x y : K) {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    projIntersectionMult K (Projectivization.mk K ![x, y, 1] (by simp)) F G =
      affineIntersectionMult K ![x, y] (TauCeti.dehomogenize 2 F) (TauCeti.dehomogenize 2 G) := by
  have hv : (![x, y, 1] : Fin 3 → K) ≠ 0 := by simp
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K ![x, y, 1] hv
  have hrep2 : (Projectivization.mk K ![x, y, 1] hv).rep 2 ≠ 0 := by
    have hc2 := congrFun hc.symm 2
    have hc2' : (Projectivization.mk K ![x, y, 1] hv).rep 2 = (c : K) := by
      simpa [Units.smul_def] using hc2
    exact hc2' ▸ c.ne_zero
  rw [projIntersectionMult_eq_chart 2 hrep2 hF hG, projChartCoord_mk 2 hv]
  congr 1
  ext j
  fin_cases j <;> simp [show Fin.succAbove (2 : Fin 3) 0 = 0 by decide,
    show Fin.succAbove (2 : Fin 3) 1 = 1 by decide]

/-- Specialization of `projIntersectionMult` at `[0 : 1 : 0]` in the chart `X 1 ≠ 0`. -/
theorem projIntersectionMult_mk_010 {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    projIntersectionMult K (Projectivization.mk K ![0, 1, 0] (by simp)) F G =
      affineIntersectionMult K 0 (TauCeti.dehomogenize 1 F) (TauCeti.dehomogenize 1 G) := by
  have hv : (![0, 1, 0] : Fin 3 → K) ≠ 0 := by simp
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K ![0, 1, 0] hv
  have hrep1 : (Projectivization.mk K ![0, 1, 0] hv).rep 1 ≠ 0 := by
    have hc1 := congrFun hc.symm 1
    have hc1' : (Projectivization.mk K ![0, 1, 0] hv).rep 1 = (c : K) := by
      simpa [Units.smul_def] using hc1
    exact hc1' ▸ c.ne_zero
  rw [projIntersectionMult_eq_chart 1 hrep1 hF hG, projChartCoord_mk 1 hv]
  congr 1
  ext j
  fin_cases j <;> simp [show Fin.succAbove (1 : Fin 3) 0 = 0 by decide,
    show Fin.succAbove (1 : Fin 3) 1 = 2 by decide]

/-- Specialization of `projIntersectionMult` at `[1 : 0 : 0]` in the chart `X 0 ≠ 0`. -/
theorem projIntersectionMult_mk_100 {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    projIntersectionMult K (Projectivization.mk K ![1, 0, 0] (by simp)) F G =
      affineIntersectionMult K 0 (TauCeti.dehomogenize 0 F) (TauCeti.dehomogenize 0 G) := by
  have hv : (![1, 0, 0] : Fin 3 → K) ≠ 0 := by simp
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K ![1, 0, 0] hv
  have hrep0 : (Projectivization.mk K ![1, 0, 0] hv).rep 0 ≠ 0 := by
    have hc0 := congrFun hc.symm 0
    have hc0' : (Projectivization.mk K ![1, 0, 0] hv).rep 0 = (c : K) := by
      simpa [Units.smul_def] using hc0
    exact hc0' ▸ c.ne_zero
  rw [projIntersectionMult_eq_chart 0 hrep0 hF hG, projChartCoord_mk 0 hv]
  congr 1
  ext j
  fin_cases j <;> simp [show Fin.succAbove (0 : Fin 3) 0 = 1 by decide,
    show Fin.succAbove (0 : Fin 3) 1 = 2 by decide]

end ChartProperties

/-! ### 2. Fulton properties and `GL_3(K)` coordinate-change invariance -/

section FultonAndLinearChange
variable {K : Type*} [Field K]

private lemma exists_irreducible_common_factor {α : Type*} [CommRing α] [WfDvdMonoid α]
    {a b : α} (ha : a ≠ 0) (hnot : ¬ IsRelPrime a b) :
    ∃ w : α, Irreducible w ∧ w ∣ a ∧ w ∣ b := by
  by_contra! hall
  refine hnot fun d hda hdb ↦ ?_
  by_contra hd_nu
  obtain ⟨w, hw_irr, hwd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu
    (ne_zero_of_dvd_ne_zero ha hda)
  exact hall w hw_irr (dvd_trans hwd hda) (dvd_trans hwd hdb)

private lemma dvd_of_dehomogenize_dvd {n dH dP : ℕ} (i : Fin (n + 1))
    {H P : MvPolynomial (Fin (n + 1)) K} (hH : H.IsHomogeneous dH) (hP : P.IsHomogeneous dP)
    (hHi : ¬ X i ∣ H) (hdvd : TauCeti.dehomogenize i H ∣ TauCeti.dehomogenize i P) : H ∣ P := by
  rcases eq_or_ne P 0 with rfl | hP0
  · exact dvd_zero H
  have hdehom_P0 : TauCeti.dehomogenize i P ≠ 0 := fun h0 ↦
    hP0 (TauCeti.dehomogenize_injOn i dP hP (isHomogeneous_zero _ _ dP) (by simpa using h0))
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hdehom_P0)
  have hdehom_H0 : TauCeti.dehomogenize i H ≠ 0 := left_ne_zero_of_mul (hq ▸ hdehom_P0)
  obtain ⟨H', hH'_hom, hH'_dehom⟩ :=
    TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := TauCeti.dehomogenize i H)
  have hdeg_le_H : (TauCeti.dehomogenize i H).totalDegree ≤ dH :=
    (TauCeti.totalDegree_dehomogenize_le i H).trans hH.totalDegree_le
  set rH := dH - (TauCeti.dehomogenize i H).totalDegree
  have hH_eq : H = H' * X i ^ rH := by
    have hhom_rhs := hH'_hom.mul (isHomogeneous_X_pow (R := K) i rH)
    rw [Nat.add_sub_cancel' hdeg_le_H] at hhom_rhs
    exact TauCeti.dehomogenize_injOn i dH hH hhom_rhs (by simp [hH'_dehom])
  have hdeg_H : (TauCeti.dehomogenize i H).totalDegree = dH := by
    by_contra hne
    have hpos : 1 ≤ rH := by omega
    refine hHi ⟨H' * X i ^ (rH - 1), ?_⟩
    conv_lhs => rw [hH_eq, ← Nat.sub_add_cancel hpos, pow_succ]
    ring
  obtain ⟨Q, hQ_hom, hQ_dehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := q)
  have hdeg_le : dH + q.totalDegree ≤ dP := by
    rw [← hdeg_H, ← totalDegree_mul_of_isDomain hdehom_H0 hq0, ← hq]
    exact (TauCeti.totalDegree_dehomogenize_le i P).trans hP.totalDegree_le
  set e := dP - (dH + q.totalDegree)
  have hprod_hom : (H * (Q * X i ^ e)).IsHomogeneous dP := by
    have h := hH.mul (hQ_hom.mul (isHomogeneous_X_pow (R := K) i e))
    rwa [← add_assoc, Nat.add_sub_cancel' hdeg_le] at h
  exact ⟨Q * X i ^ e, TauCeti.dehomogenize_injOn i dP hP hprod_hom (by simp [hQ_dehom, hq])⟩

private lemma not_X_dvd_homogenization_irr {n : ℕ} (i : Fin (n + 1)) {w : MvPolynomial (Fin n) K}
    (hw_irr : Irreducible w) {W : MvPolynomial (Fin (n + 1)) K}
    (hW_hom : W.IsHomogeneous w.totalDegree) (hW_dehom : TauCeti.dehomogenize i W = w) :
    ¬ X i ∣ W := by
  rintro ⟨U, hU⟩
  have hW0 : W ≠ 0 := fun h0 ↦ hw_irr.ne_zero (by rw [← hW_dehom, h0, map_zero])
  have hU0 : U ≠ 0 := right_ne_zero_of_mul (hU ▸ hW0)
  have htotW := hW_hom.totalDegree hW0
  rw [hU, totalDegree_mul_of_isDomain (X_ne_zero i) hU0, totalDegree_X] at htotW
  have hdehom_U : TauCeti.dehomogenize i U = w := by
    rw [← hW_dehom, hU, map_mul, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_mul]
  have hdeg_le := hdehom_U ▸ TauCeti.totalDegree_dehomogenize_le i U
  omega

/-- Dehomogenization along any coordinate `i` preserves relative primality of homogeneous
polynomials `F, G`. -/
theorem isRelPrime_dehomogenize_of_isHomogeneous {n d₁ d₂ : ℕ} (i : Fin (n + 1))
    {F G : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d₁) (hG : G.IsHomogeneous d₂)
    (hFG : IsRelPrime F G) :
    IsRelPrime (TauCeti.dehomogenize i F) (TauCeti.dehomogenize i G) := by
  by_contra hnot_rel
  rcases eq_or_ne (TauCeti.dehomogenize i F) 0 with hf0 | hf_ne
  · have hF0 : F = 0 := TauCeti.dehomogenize_injOn i d₁ hF (isHomogeneous_zero _ _ d₁)
      (hf0.trans (map_zero _).symm)
    have huG : IsUnit G := isRelPrime_zero_left.mp (hF0 ▸ hFG)
    exact hnot_rel (hf0 ▸ (huG.map (TauCeti.dehomogenize i).toRingHom).isRelPrime_right)
  · obtain ⟨w, hw_irr, hwf, hwg⟩ := exists_irreducible_common_factor hf_ne hnot_rel
    obtain ⟨W, hW_hom, hW_dehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i le_rfl (p := w)
    have hWXi := not_X_dvd_homogenization_irr i hw_irr hW_hom hW_dehom
    have hWF := dvd_of_dehomogenize_dvd i hW_hom hF hWXi (hW_dehom.symm ▸ hwf)
    have hWG := dvd_of_dehomogenize_dvd i hW_hom hG hWXi (hW_dehom.symm ▸ hwg)
    exact hw_irr.not_isUnit (hW_dehom ▸ (hFG hWF hWG).map (TauCeti.dehomogenize i).toRingHom)

/-- Symmetry of projective local intersection multiplicity in `F` and `G`. -/
theorem projIntersectionMult_comm (P : Projectivization K (Fin 3 → K))
    (F G : MvPolynomial (Fin 3) K) :
    projIntersectionMult K P F G = projIntersectionMult K P G F := by
  rw [projIntersectionMult_def, projIntersectionMult_def, affineIntersectionMult_comm]

/-- If `P ∉ F.projectiveZeroSet K ∩ G.projectiveZeroSet K`, then `projIntersectionMult K P F G = 0`.
-/
theorem projIntersectionMult_eq_zero_of_notMem_inter {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) {P : Projectivization K (Fin 3 → K)}
    (hP : P ∉ F.projectiveZeroSet K ∩ G.projectiveZeroSet K) :
    projIntersectionMult K P F G = 0 := by
  set i := Classical.choose (Function.ne_iff.mp P.rep_ne_zero)
  have hi : P.rep i ≠ 0 := Classical.choose_spec (Function.ne_iff.mp P.rep_ne_zero)
  rw [projIntersectionMult_def]
  refine affineIntersectionMult_eq_zero_of_eval_ne_zero ?_
  have hev_iff (H : MvPolynomial (Fin 3) K) {m : ℕ} (hH : H.IsHomogeneous m) :
      eval (projChartCoord i P) (TauCeti.dehomogenize i H) = 0 ↔ P ∈ H.projectiveZeroSet K := by
    rw [projChartCoord_def, TauCeti.eval_dehomogenize_div i hH P.rep hi, mul_eq_zero,
      hH.mem_projectiveZeroSet_iff_aeval_rep, aeval_eq_eval]
    have hpow : (P.rep i)⁻¹ ^ m ≠ 0 := pow_ne_zero m (inv_ne_zero hi)
    exact ⟨fun h ↦ h.resolve_left hpow, Or.inr⟩
  by_contra hnot
  rw [not_or, not_not, not_not] at hnot
  exact hP ⟨(hev_iff F hF).mp hnot.1, (hev_iff G hG).mp hnot.2⟩

/-- For relatively prime homogeneous `F, G`, `0 < projIntersectionMult K P F G` holds if and only
if `P ∈ F.projectiveZeroSet K ∩ G.projectiveZeroSet K`. -/
theorem projIntersectionMult_pos_iff_of_isRelPrime {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G)
    {P : Projectivization K (Fin 3 → K)} :
    0 < projIntersectionMult K P F G ↔ P ∈ F.projectiveZeroSet K ∩ G.projectiveZeroSet K := by
  set i := Classical.choose (Function.ne_iff.mp P.rep_ne_zero)
  have hi : P.rep i ≠ 0 := Classical.choose_spec (Function.ne_iff.mp P.rep_ne_zero)
  rw [projIntersectionMult_def,
    affineIntersectionMult_pos_iff_of_isRelPrime
      (isRelPrime_dehomogenize_of_isHomogeneous i hF hG hFG),
    projChartCoord_def, TauCeti.eval_dehomogenize_div i hF P.rep hi,
    TauCeti.eval_dehomogenize_div i hG P.rep hi, Set.mem_inter_iff,
    hF.mem_projectiveZeroSet_iff_aeval_rep, hG.mem_projectiveZeroSet_iff_aeval_rep, aeval_eq_eval]
  simp [hi]

/-- Nonzero scalar invariance of `projIntersectionMult` in the left argument. -/
theorem projIntersectionMult_C_mul_left (P : Projectivization K (Fin 3 → K)) {c : K} (hc : c ≠ 0)
    (F G : MvPolynomial (Fin 3) K) :
    projIntersectionMult K P (C c * F) G = projIntersectionMult K P F G := by
  rw [projIntersectionMult_def, projIntersectionMult_def, map_mul, ← algebraMap_eq,
    (TauCeti.dehomogenize _).commutes c, algebraMap_eq, affineIntersectionMult_C_mul_left _ hc]

/-- Nonzero scalar invariance of `projIntersectionMult` in the right argument. -/
theorem projIntersectionMult_C_mul_right (P : Projectivization K (Fin 3 → K)) {c : K} (hc : c ≠ 0)
    (F G : MvPolynomial (Fin 3) K) :
    projIntersectionMult K P F (C c * G) = projIntersectionMult K P F G := by
  rw [projIntersectionMult_comm, projIntersectionMult_C_mul_left P hc, projIntersectionMult_comm]

/-- Sign invariance of `projIntersectionMult` in the left argument. -/
@[simp]
theorem projIntersectionMult_neg_left (P : Projectivization K (Fin 3 → K))
    (F G : MvPolynomial (Fin 3) K) :
    projIntersectionMult K P (-F) G = projIntersectionMult K P F G := by
  simpa using projIntersectionMult_C_mul_left P (neg_ne_zero.mpr one_ne_zero) F G

/-- Sign invariance of `projIntersectionMult` in the right argument. -/
@[simp]
theorem projIntersectionMult_neg_right (P : Projectivization K (Fin 3 → K))
    (F G : MvPolynomial (Fin 3) K) :
    projIntersectionMult K P F (-G) = projIntersectionMult K P F G := by
  simpa using projIntersectionMult_C_mul_right P (neg_ne_zero.mpr one_ne_zero) F G

/-- Product additivity on the right for projective local intersection multiplicity. -/
theorem projIntersectionMult_mul_right (P : Projectivization K (Fin 3 → K))
    {d e₁ e₂ : ℕ} {F G₁ G₂ : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (hG₁ : G₁.IsHomogeneous e₁) (hG₂ : G₂.IsHomogeneous e₂) (hrel : IsRelPrime F (G₁ * G₂)) :
    projIntersectionMult K P F (G₁ * G₂) =
      projIntersectionMult K P F G₁ + projIntersectionMult K P F G₂ := by
  set i := Classical.choose (Function.ne_iff.mp P.rep_ne_zero)
  have hi : P.rep i ≠ 0 := Classical.choose_spec (Function.ne_iff.mp P.rep_ne_zero)
  rw [projIntersectionMult_eq_chart i hi hF (hG₁.mul hG₂),
    projIntersectionMult_eq_chart i hi hF hG₁, projIntersectionMult_eq_chart i hi hF hG₂, map_mul]
  have hrel' : IsRelPrime (TauCeti.dehomogenize i F)
      (TauCeti.dehomogenize i G₁ * TauCeti.dehomogenize i G₂) := by
    rw [← map_mul]
    exact isRelPrime_dehomogenize_of_isHomogeneous i hF (hG₁.mul hG₂) hrel
  exact affineIntersectionMult_mul_right _ hrel'

/-- Product additivity on the left for projective local intersection multiplicity. -/
theorem projIntersectionMult_mul_left (P : Projectivization K (Fin 3 → K))
    {d₁ d₂ e : ℕ} {F₁ F₂ G : MvPolynomial (Fin 3) K} (hF₁ : F₁.IsHomogeneous d₁)
    (hF₂ : F₂.IsHomogeneous d₂) (hG : G.IsHomogeneous e) (hrel : IsRelPrime (F₁ * F₂) G) :
    projIntersectionMult K P (F₁ * F₂) G =
      projIntersectionMult K P F₁ G + projIntersectionMult K P F₂ G := by
  rw [projIntersectionMult_comm, projIntersectionMult_mul_right P hG hF₁ hF₂ hrel.symm,
    projIntersectionMult_comm P G F₁, projIntersectionMult_comm P G F₂]

private lemma isHomogeneous_finsetProd {σ ι : Type*} (t : Finset ι)
    (e : ι → ℕ) (G : ι → MvPolynomial σ K) (ht : ∀ k ∈ t, (G k).IsHomogeneous (e k)) :
    (∏ k ∈ t, G k).IsHomogeneous (∑ k ∈ t, e k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isHomogeneous_one σ K
  | insert b u hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact (ht b (Finset.mem_insert_self b u)).mul
      (ih fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))

/-- Finite-product additivity on the right for projective local intersection multiplicity. -/
theorem projIntersectionMult_prod_right {ι : Type*} (P : Projectivization K (Fin 3 → K))
    {d : ℕ} {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (s : Finset ι) (e : ι → ℕ) (G : ι → MvPolynomial (Fin 3) K)
    (hG : ∀ k ∈ s, (G k).IsHomogeneous (e k)) (hrel : IsRelPrime F (∏ k ∈ s, G k)) :
    projIntersectionMult K P F (∏ k ∈ s, G k) = ∑ k ∈ s, projIntersectionMult K P F (G k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine projIntersectionMult_eq_zero_of_notMem_inter hF (isHomogeneous_one _ _) ?_
    rintro ⟨_, h1⟩
    have hv := (isHomogeneous_one (Fin 3) K).mem_projectiveZeroSet_iff_aeval_rep P |>.mp h1
    simp at hv
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hrel ⊢
    have ha_hom : (G a).IsHomogeneous (e a) := hG a (Finset.mem_insert_self a s)
    have hs_hom : ∀ k ∈ s, (G k).IsHomogeneous (e k) :=
      fun k hk ↦ hG k (Finset.mem_insert_of_mem hk)
    rw [projIntersectionMult_mul_right P hF ha_hom (isHomogeneous_finsetProd s e G hs_hom) hrel,
      Finset.sum_insert ha, ih hs_hom hrel.of_mul_right_right]

/-- **Projective linear-change invariance**: for any `M : Matrix.GeneralLinearGroup (Fin 3) K`,
homogeneous `F, G`, and point `Q`, the projective local intersection multiplicity of
`linearSubst M F` and `linearSubst M G` at `Q` equals `projIntersectionMult K (M • Q) F G`. -/
theorem projIntersectionMult_linearSubst (M : Matrix.GeneralLinearGroup (Fin 3) K)
    (Q : Projectivization K (Fin 3 → K)) {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) :
    projIntersectionMult K Q (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F)
        (linearSubst (M : Matrix (Fin 3) (Fin 3) K) G) =
      projIntersectionMult K (generalLinearProjectivizationEquiv K M Q) F G := by
  let P := generalLinearProjectivizationEquiv K M Q
  set j := Classical.choose (Function.ne_iff.mp Q.rep_ne_zero)
  have hj : Q.rep j ≠ 0 := Classical.choose_spec (Function.ne_iff.mp Q.rep_ne_zero)
  set i := Classical.choose (Function.ne_iff.mp P.rep_ne_zero)
  have hi : P.rep i ≠ 0 := Classical.choose_spec (Function.ne_iff.mp P.rep_ne_zero)
  rw [projIntersectionMult_eq_chart j hj (hF.linearSubst _) (hG.linearSubst _),
    projIntersectionMult_eq_chart i hi hF hG]
  exact affineIntersectionMult_linearSubst_chart M Q P rfl hj hi hF hG

end FultonAndLinearChange

end MvPolynomial
end
