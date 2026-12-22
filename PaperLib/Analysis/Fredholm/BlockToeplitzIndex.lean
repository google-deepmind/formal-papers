/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.BlockToeplitzCalkin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Fredholm.SemiFredholmPath
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gohberg--Krein Block Toeplitz Index Formula and Smooth Winding Formulas

This module proves the Gohberg--Krein block Toeplitz index theorem on
`PaperLib.BlockToeplitz.VecHardySpace (EuclideanSpace ℂ (Fin n))` together with smooth integral
and eigenvalue-sum formulas for the circle winding number:

1. **Gohberg--Krein block Toeplitz index theorem**
   (`PaperLib.BlockToeplitz.index_continuousBlockToeplitz`):
   for every continuous matrix symbol `A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)` with
   `∀ t, (A t).det ≠ 0`,
   `(continuousBlockToeplitz A).index = -circleWindingNumber (detContinuousMap A)`.
   The proof proceeds via uniform trigonometric-polynomial approximation, multiplication by a shift
   monomial `e_M I_n`, and Euclidean-domain reduction of polynomial matrices over `Polynomial ℂ`
   using permutations and elementary transvections.
2. **Smooth winding integral, eigenvalue sum, and Hermitian vanishing**
   (`PaperLib.BlockToeplitz.circleWindingNumber_eq_integral`,
   `PaperLib.BlockToeplitz.circleWindingNumber_prod_eigenvalues`,
   `PaperLib.BlockToeplitz.circleWindingNumber_eq_zero_of_im_eq_zero`,
   `PaperLib.BlockToeplitz.index_continuousBlockToeplitz_eq_zero_of_isHermitian`):
   for `2π`-periodic `C¹` nowhere-vanishing lifts, `circleWindingNumber` equals
   `(2πi)⁻¹ ∫_0^{2π} f'(k)/f(k) dk`, splits additively over smooth eigenvalue factorizations, and
   vanishes on nowhere-zero real symbols and invertible Hermitian block symbols.

## Main declarations

* `PaperLib.BlockToeplitz.index_continuousBlockToeplitz`.
* `PaperLib.BlockToeplitz.circleWindingNumber_eq_integral`,
  `PaperLib.BlockToeplitz.circleWindingNumber_prod_eigenvalues`,
  `PaperLib.BlockToeplitz.circleWindingNumber_eq_zero_of_im_eq_zero`,
  `PaperLib.BlockToeplitz.index_continuousBlockToeplitz_eq_zero_of_isHermitian`.

## References

* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open _root_ (Matrix)
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace PaperLib.BlockToeplitz

section GohbergKreinIndex

private lemma index_continuousBlockToeplitz_mul {n : ℕ}
    {A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t, (A t).det ≠ 0) (hB : ∀ t, (B t).det ≠ 0) :
    (continuousBlockToeplitz (A * B)).index =
      (continuousBlockToeplitz A).index + (continuousBlockToeplitz B).index := by
  have hFA : (continuousBlockToeplitz A).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr hA
  have hFB : (continuousBlockToeplitz B).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr hB
  have hFAB : (continuousBlockToeplitz (A * B)).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr fun t ↦ by simp [Matrix.det_mul, hA t, hB t]
  have hcomp : ContinuousLinearMap.calkinMk ℂ _ (continuousBlockToeplitz (A * B)) =
      ContinuousLinearMap.calkinMk ℂ _
        (continuousBlockToeplitz A ∘L continuousBlockToeplitz B) := by
    rw [eq_comm, ContinuousLinearMap.calkinMk_eq_iff]
    exact isCompactOperator_continuousBlockToeplitz_comp_sub A B
  rw [ContinuousLinearMap.index_eq_of_calkinMk_eq hFAB hcomp, ContinuousLinearMap.index_def,
    ContinuousLinearMap.index_def, ContinuousLinearMap.index_def]
  exact hFA.index_comp hFB

private lemma index_and_winding_eq_of_homotopy {n : ℕ}
    {γ : ℝ → C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hγ_cont : Continuous γ)
    (hγ_det : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : UnitAddCircle, (γ s t).det ≠ 0) :
    (continuousBlockToeplitz (γ 1)).index = (continuousBlockToeplitz (γ 0)).index ∧
      circleWindingNumber (detContinuousMap (γ 1)) =
        circleWindingNumber (detContinuousMap (γ 0)) := by
  have hind : (continuousBlockToeplitz (γ 1)).index = (continuousBlockToeplitz (γ 0)).index := by
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have hcont' : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦ continuousBlockToeplitz (γ s.val) :=
      (continuous_continuousBlockToeplitz n).comp (hγ_cont.comp continuous_subtypeVal)
    have hfred : ∀ s : Set.Icc (0 : ℝ) 1, (continuousBlockToeplitz (γ s.val)).IsFredholm :=
      fun s ↦ isFredholm_continuousBlockToeplitz_iff.mpr (hγ_det s.val s.property)
    exact Continuous.index_eq_of_preconnectedSpace hcont' hfred ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have hwind : circleWindingNumber (detContinuousMap (γ 1)) =
      circleWindingNumber (detContinuousMap (γ 0)) := by
    have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    let u : Set.Icc (0 : ℝ) 1 → (C(UnitAddCircle, ℂ))ˣ := fun s ↦
      ((ContinuousMap.isUnit_iff_forall_ne_zero (detContinuousMap (γ s.val))).mpr
        (hγ_det s.val s.property)).unit
    have hu_cont : Continuous u := by
      rw [Units.continuous_iff]
      have hpair : Continuous fun p : Set.Icc (0 : ℝ) 1 × UnitAddCircle ↦ γ p.1.val p.2 :=
        continuous_eval.comp
          ((hγ_cont.comp (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)
      constructor
      · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact hpair.matrix_det
      · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        have hval (s : Set.Icc (0 : ℝ) 1) (t : UnitAddCircle) :
            ((↑(u s)⁻¹ : C(UnitAddCircle, ℂ)) t) = ((γ s.val t).det)⁻¹ := by
          apply mul_left_cancel₀ (hγ_det s.val s.property t)
          have hmul : detContinuousMap (γ s.val) t * (↑(u s)⁻¹ : C(UnitAddCircle, ℂ)) t = 1 :=
            congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) (u s).val_inv
          have heq : (γ s.val t).det * (↑(u s)⁻¹ : C(UnitAddCircle, ℂ)) t = 1 := hmul
          rw [heq, mul_inv_cancel₀ (hγ_det s.val s.property t)]
        rw [show (Function.uncurry fun s t ↦ (↑(u s)⁻¹ : C(UnitAddCircle, ℂ)) t) =
            fun p : Set.Icc (0 : ℝ) 1 × UnitAddCircle ↦ ((γ p.1.val p.2).det)⁻¹ from
          funext fun p ↦ hval p.1 p.2]
        exact hpair.matrix_det.inv₀ fun p ↦ hγ_det p.1.val p.1.property p.2
    have hloc := isLocallyConstant_circleWindingNumber.comp_continuous hu_cont
    exact hloc.apply_eq_of_preconnectedSpace ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  exact ⟨hind, hwind⟩

private lemma evalCLM_singleCLM {n : ℕ} (i j : Fin n) (x : HardySpace) :
    lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 i
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 j x) =
      if j = i then x else 0 := by
  rw [lp.evalCLM_apply, lp.singleContinuousLinearMap_apply]
  change (lp.single 2 j x : Fin n → HardySpace) i = _
  by_cases h : j = i
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h]

private def lpSuccCLM (m : ℕ) :
    lp (fun _ : Fin (m + 1) ↦ HardySpace) 2 →L[ℂ]
      HardySpace × lp (fun _ : Fin m ↦ HardySpace) 2 :=
  (lp.evalCLM ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 0).prod
    (∑ i : Fin m, lp.singleContinuousLinearMap ℂ (fun _ : Fin m ↦ HardySpace) 2 i ∘L
      lp.evalCLM ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 i.succ)

private def lpSuccInvCLM (m : ℕ) :
    HardySpace × lp (fun _ : Fin m ↦ HardySpace) 2 →L[ℂ]
      lp (fun _ : Fin (m + 1) ↦ HardySpace) 2 :=
  (lp.singleContinuousLinearMap ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 0).comp
    (ContinuousLinearMap.fst ℂ HardySpace _) +
    ∑ i : Fin m,
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 i.succ).comp
        ((lp.evalCLM ℂ (fun _ : Fin m ↦ HardySpace) 2 i).comp
          (ContinuousLinearMap.snd ℂ HardySpace _))

private lemma lp_eq_iff_evalCLM {n : ℕ} (x y : lp (fun _ : Fin n ↦ HardySpace) 2) :
    x = y ↔ ∀ k : Fin n,
      lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 k x =
        lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 k y :=
  ⟨fun h _ ↦ h ▸ rfl,
    fun h ↦ lp.ext (funext fun k ↦ by simpa [lp.evalCLM_apply] using h k)⟩

private lemma lpSuccCLM_fst (m : ℕ) (g : lp (fun _ : Fin (m + 1) ↦ HardySpace) 2) :
    (lpSuccCLM m g).1 = lp.evalCLM ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 0 g := rfl

private lemma lpSuccCLM_snd_evalCLM (m : ℕ) (g : lp (fun _ : Fin (m + 1) ↦ HardySpace) 2)
    (r : Fin m) :
    lp.evalCLM ℂ (fun _ : Fin m ↦ HardySpace) 2 r (lpSuccCLM m g).2 =
      lp.evalCLM ℂ (fun _ : Fin (m + 1) ↦ HardySpace) 2 r.succ g := by
  simp only [lpSuccCLM, ContinuousLinearMap.prod_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_sum, evalCLM_singleCLM]
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir; simp [hir]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def vecHardySuccCLE (m : ℕ) :
    VecHardySpace (EuclideanSpace ℂ (Fin (m + 1))) ≃L[ℂ]
      HardySpace × VecHardySpace (EuclideanSpace ℂ (Fin m)) :=
  have h1 : ∀ g, lpSuccInvCLM m (lpSuccCLM m g) = g := by
    intro g
    rw [lp_eq_iff_evalCLM]
    intro k
    simp only [lpSuccInvCLM, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_add, map_sum,
      evalCLM_singleCLM]
    refine Fin.cases ?_ ?_ k
    · simp [lpSuccCLM_fst, Fin.succ_ne_zero]
    · intro r
      have h0 : (if (0 : Fin (m + 1)) = r.succ then (lpSuccCLM m g).1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero r)
      rw [h0, zero_add, Finset.sum_eq_single r]
      · split_ifs with h
        · exact lpSuccCLM_snd_evalCLM m g r
        · exact absurd rfl h
      · intro i _ hir; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.succ_inj.mp h) hir
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : ∀ p, lpSuccCLM m (lpSuccInvCLM m p) = p := by
    intro ⟨x, y⟩
    apply Prod.ext
    · rw [lpSuccCLM_fst]
      simp only [lpSuccInvCLM, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_add, map_sum,
        evalCLM_singleCLM, ite_true]
      have htail : ∑ i : Fin m, (if i.succ = (0 : Fin (m + 1)) then
          lp.evalCLM ℂ (fun _ : Fin m ↦ HardySpace) 2 i y else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)
      rw [htail, add_zero]
    · rw [lp_eq_iff_evalCLM]
      intro r
      rw [lpSuccCLM_snd_evalCLM]
      simp only [lpSuccInvCLM, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_add, map_sum,
        evalCLM_singleCLM]
      have h0 : (if (0 : Fin (m + 1)) = r.succ then x else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero r)
      rw [h0, zero_add, Finset.sum_eq_single r]
      · simp
      · intro i _ hir; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.succ_inj.mp h) hir
      · intro hm; exact absurd (Finset.mem_univ _) hm
  let e_lp : lp (fun _ : Fin (m + 1) ↦ HardySpace) 2 ≃L[ℂ]
      HardySpace × lp (fun _ : Fin m ↦ HardySpace) 2 :=
    ContinuousLinearEquiv.ofContinuousLinearMap (lpSuccCLM m) (lpSuccInvCLM m)
      (ContinuousLinearMap.ext h2) (ContinuousLinearMap.ext h1)
  ((vecHardyFinEquiv (m + 1)).toContinuousLinearEquiv.trans e_lp).trans
    ((ContinuousLinearEquiv.refl ℂ HardySpace).prodCongr
      (vecHardyFinEquiv m).symm.toContinuousLinearEquiv)

private lemma vecHardySuccCLE_fst (m : ℕ) (z : VecHardySpace (EuclideanSpace ℂ (Fin (m + 1)))) :
    (vecHardySuccCLE m z).1 = vecHardyFinEquiv (m + 1) z 0 := by
  simp [vecHardySuccCLE, lpSuccCLM, lp.evalCLM_apply]

private lemma vecHardySuccCLE_snd (m : ℕ) (z : VecHardySpace (EuclideanSpace ℂ (Fin (m + 1))))
    (i : Fin m) :
    vecHardyFinEquiv m (vecHardySuccCLE m z).2 i = vecHardyFinEquiv (m + 1) z i.succ := by
  change vecHardyFinEquiv m ((vecHardyFinEquiv m).symm
    ((lpSuccCLM m (vecHardyFinEquiv (m + 1) z)).2)) i = _
  rw [(vecHardyFinEquiv m).apply_symm_apply,
    ← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin m ↦ HardySpace) (p := 2) i,
    lpSuccCLM_snd_evalCLM, lp.evalCLM_apply]

private lemma det_succ_of_zero_row_col {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hrow : ∀ j : Fin m, M 0 j.succ = 0) (_hcol : ∀ i : Fin m, M i.succ 0 = 0) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin m ↦ M i.succ j.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, Fin.succAbove_zero]
  have htail : ∑ x : Fin m, (-1) ^ (x.succ : ℕ) * M 0 x.succ *
      (M.submatrix Fin.succ x.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [hrow x]
  rw [htail, add_zero]
  rfl

private lemma index_continuousBlockToeplitz_blockDiag {m : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)}
    (hrow : ∀ j : Fin m, continuousMatrixEntry A 0 j.succ = 0)
    (hcol : ∀ i : Fin m, continuousMatrixEntry A i.succ 0 = 0)
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    let a₀₀ := continuousMatrixEntry A 0 0
    let A' :=
      ofMatrixContinuousMap (Matrix.of fun i j : Fin m ↦ continuousMatrixEntry A i.succ j.succ)
    (continuousBlockToeplitz A).index =
      (continuousToeplitz a₀₀).index + (continuousBlockToeplitz A').index ∧
      circleWindingNumber (detContinuousMap A) =
        circleWindingNumber a₀₀ + circleWindingNumber (detContinuousMap A') := by
  intro a₀₀ A'
  have hdet_eq (t : UnitAddCircle) : (A t).det = a₀₀ t * (A' t).det :=
    det_succ_of_zero_row_col (A t)
      (fun j ↦ congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) (hrow j))
      (fun i ↦ congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) (hcol i))
  have ha0 : ∀ t, a₀₀ t ≠ 0 := fun t ht ↦ hA t (by rw [hdet_eq, ht, zero_mul])
  have hA' : ∀ t, (A' t).det ≠ 0 := fun t ht ↦ hA t (by rw [hdet_eq, ht, mul_zero])
  have hwind : circleWindingNumber (detContinuousMap A) =
      circleWindingNumber a₀₀ + circleWindingNumber (detContinuousMap A') := by
    have hdeq : detContinuousMap A = a₀₀ * detContinuousMap A' := by ext t; exact hdet_eq t
    rw [hdeq, circleWindingNumber_mul ha0 hA']
  have hconj :
      (vecHardySuccCLE m).toContinuousLinearMap ∘L continuousBlockToeplitz A ∘L
          (vecHardySuccCLE m).symm.toContinuousLinearMap =
        (continuousToeplitz a₀₀).prodMap (continuousBlockToeplitz A') := by
    refine ContinuousLinearMap.ext fun ⟨x₀, x'⟩ ↦ Prod.ext ?_ ?_
    · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change (vecHardySuccCLE m
        (continuousBlockToeplitz A ((vecHardySuccCLE m).symm (x₀, x')))).1 = _
      rw [vecHardySuccCLE_fst, vecHardyFinEquiv_continuousBlockToeplitz_apply, Fin.sum_univ_succ]
      have htail : ∑ j : Fin m, continuousToeplitz (continuousMatrixEntry A 0 j.succ)
          (vecHardyFinEquiv (m + 1) ((vecHardySuccCLE m).symm (x₀, x')) j.succ) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [hrow j]; simp
      have hhead : vecHardyFinEquiv (m + 1) ((vecHardySuccCLE m).symm (x₀, x')) 0 = x₀ := by
        rw [← vecHardySuccCLE_fst m ((vecHardySuccCLE m).symm (x₀, x')),
          (vecHardySuccCLE m).apply_symm_apply]
      rw [htail, add_zero, hhead]; rfl
    · apply (vecHardyFinEquiv m).injective
      apply lp.ext; funext i
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change vecHardyFinEquiv m (vecHardySuccCLE m
        (continuousBlockToeplitz A ((vecHardySuccCLE m).symm (x₀, x')))).2 i = _
      rw [vecHardySuccCLE_snd, vecHardyFinEquiv_continuousBlockToeplitz_apply, Fin.sum_univ_succ]
      have hcol0 : continuousToeplitz (continuousMatrixEntry A i.succ 0)
          (vecHardyFinEquiv (m + 1) ((vecHardySuccCLE m).symm (x₀, x')) 0) = 0 := by
        rw [hcol i]; simp
      have hsnd (j : Fin m) :
          vecHardyFinEquiv (m + 1) ((vecHardySuccCLE m).symm (x₀, x')) j.succ =
            vecHardyFinEquiv m x' j := by
        rw [← vecHardySuccCLE_snd m ((vecHardySuccCLE m).symm (x₀, x')) j,
          (vecHardySuccCLE m).apply_symm_apply]
      rw [hcol0, zero_add]
      simp_rw [hsnd]
      change _ = vecHardyFinEquiv m (continuousBlockToeplitz A' x') i
      rw [vecHardyFinEquiv_continuousBlockToeplitz_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [A']
  have hF0 : (continuousToeplitz a₀₀).IsFredholm := isFredholm_continuousToeplitz_iff.mpr ha0
  have hFA' : (continuousBlockToeplitz A').IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr hA'
  have := hF0.finite_ker; have := hF0.finite_coker
  have := hFA'.finite_ker; have := hFA'.finite_coker
  have : Module.Free ℂ ↥(continuousToeplitz a₀₀).toLinearMap.ker :=
    Module.Free.of_divisionRing ℂ ↥(continuousToeplitz a₀₀).toLinearMap.ker
  have : Module.Free ℂ (HardySpace ⧸ (continuousToeplitz a₀₀).toLinearMap.range) :=
    Module.Free.of_divisionRing ℂ (HardySpace ⧸ (continuousToeplitz a₀₀).toLinearMap.range)
  have : Module.Free ℂ ↥(continuousBlockToeplitz A').toLinearMap.ker :=
    Module.Free.of_divisionRing ℂ ↥(continuousBlockToeplitz A').toLinearMap.ker
  have : Module.Free ℂ (VecHardySpace (EuclideanSpace ℂ (Fin m)) ⧸
      (continuousBlockToeplitz A').toLinearMap.range) :=
    Module.Free.of_divisionRing ℂ (VecHardySpace (EuclideanSpace ℂ (Fin m)) ⧸
      (continuousBlockToeplitz A').toLinearMap.range)
  refine ⟨?_, hwind⟩
  have hind_conj :
      ((vecHardySuccCLE m).toContinuousLinearMap ∘L continuousBlockToeplitz A ∘L
          (vecHardySuccCLE m).symm.toContinuousLinearMap).index =
        (continuousBlockToeplitz A).index := by
    rw [← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.index_comp_equiv _ (vecHardySuccCLE m).symm,
      ContinuousLinearMap.index_equiv_comp _ (vecHardySuccCLE m)]
  change (continuousBlockToeplitz A).index = _
  rw [← hind_conj, hconj, ContinuousLinearMap.index_prodMap]

private lemma index_continuousBlockToeplitz_const {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.det ≠ 0) :
    (continuousBlockToeplitz (ContinuousMap.const UnitAddCircle M)).index = 0 ∧
      circleWindingNumber (detContinuousMap (ContinuousMap.const UnitAddCircle M)) = 0 := by
  let T := continuousBlockToeplitz (ContinuousMap.const UnitAddCircle M)
  let S := continuousBlockToeplitz (ContinuousMap.const UnitAddCircle M⁻¹)
  have hconst (N : Matrix (Fin n) (Fin n) ℂ) (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
      (continuousBlockToeplitz (ContinuousMap.const UnitAddCircle N) f :
        Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) N).compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val := by
    rw [continuousBlockToeplitz_const, blockToeplitz_const]
    exact coe_vecToeplitz_const_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) N) _ f
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  have hMinv' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hbij : Function.Bijective T := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨S, fun f ↦ Subtype.ext ?_, fun f ↦ Subtype.ext ?_⟩
    · apply Lp.ext
      have hST : (S (T f) : Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹).compLpL 2 (AddCircle.haarAddCircle (T := 1))
            ((Matrix.toEuclideanCLM (𝕜 := ℂ) M).compLpL 2 (AddCircle.haarAddCircle (T := 1))
              f.val) := by
        rw [hconst M⁻¹ (T f), hconst M f]
      rw [hST]
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹).coeFn_compLpL
          ((Matrix.toEuclideanCLM (𝕜 := ℂ) M).compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val),
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M).coeFn_compLpL f.val] with t h1 h2
      rw [h1, h2]
      ext i
      simp [Matrix.mulVec_mulVec, hMinv]
    · apply Lp.ext
      have hTS : (T (S f) : Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) M).compLpL 2 (AddCircle.haarAddCircle (T := 1))
            ((Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹).compLpL 2 (AddCircle.haarAddCircle (T := 1))
              f.val) := by
        rw [hconst M (S f), hconst M⁻¹ f]
      rw [hTS]
      filter_upwards [(Matrix.toEuclideanCLM (𝕜 := ℂ) M).coeFn_compLpL
          ((Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹).compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val),
        (Matrix.toEuclideanCLM (𝕜 := ℂ) M⁻¹).coeFn_compLpL f.val] with t h1 h2
      rw [h1, h2]
      ext i
      simp [Matrix.mulVec_mulVec, hMinv']
  refine ⟨ContinuousLinearMap.index_eq_zero_of_bijective T hbij, ?_⟩
  have hdet : detContinuousMap (ContinuousMap.const UnitAddCircle M) =
      ContinuousMap.const UnitAddCircle M.det := rfl
  rw [hdet, circleWindingNumber_const hM]

private lemma continuous_finsetSum {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def polyEvalSymbol (p : Polynomial ℂ) : C(UnitAddCircle, ℂ) where
  toFun t := p.eval (AddCircle.fourier (T := 1) 1 t)
  continuous_toFun := by
    have heq : (fun t ↦ p.eval (AddCircle.fourier (T := 1) 1 t)) =
        fun t ↦ ∑ k ∈ p.support, p.coeff k * (AddCircle.fourier (T := 1) 1 t) ^ k :=
      funext fun t ↦ p.eval_eq_sum
    rw [heq]
    exact continuous_finsetSum p.support fun k _ ↦
      continuous_const.mul ((AddCircle.fourier (T := 1) 1).continuous.pow k)

private def polyMatrixSymbol {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) :=
  ofMatrixContinuousMap (P.map polyEvalSymbol)

private lemma polyMatrixSymbol_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) (Polynomial ℂ)) :
    polyMatrixSymbol (P * Q) = polyMatrixSymbol P * polyMatrixSymbol Q := by
  ext t i j
  simp only [polyMatrixSymbol, ofMatrixContinuousMap_apply, Matrix.map_apply,
    polyEvalSymbol, ContinuousMap.coe_mk, mul_apply, Matrix.mul_apply,
    ← Polynomial.coe_evalRingHom, map_sum, map_mul]

private lemma polyMatrixSymbol_det_eq_eval {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (t : UnitAddCircle) :
    (polyMatrixSymbol P t).det = P.det.eval (AddCircle.fourier (T := 1) 1 t) := by
  have hmap : polyMatrixSymbol P t =
      P.map (Polynomial.evalRingHom (AddCircle.fourier (T := 1) 1 t)) := by
    ext i j; simp [polyMatrixSymbol, polyEvalSymbol]
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

private lemma polyMatrixSymbol_transvection_det {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : Polynomial ℂ) (t : UnitAddCircle) :
    (polyMatrixSymbol (Matrix.transvection i j p) t).det ≠ 0 := by
  have hdet : (polyMatrixSymbol (Matrix.transvection i j p) t).det = 1 := by
    rw [polyMatrixSymbol_det_eq_eval, Matrix.det_transvection_of_ne i j hij, Polynomial.eval_one]
  rw [hdet]; exact one_ne_zero

private lemma polyMatrixSymbol_transvection_good {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (p : Polynomial ℂ) :
    (continuousBlockToeplitz (polyMatrixSymbol (Matrix.transvection i j p))).index = 0 ∧
      circleWindingNumber
        (detContinuousMap (polyMatrixSymbol (Matrix.transvection i j p))) = 0 := by
  let γ : ℝ → C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) :=
    fun s ↦ polyMatrixSymbol (Matrix.transvection i j (Polynomial.C (s : ℂ) * p))
  have hγ_cont : Continuous γ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    by_cases hrc : i = r ∧ j = c
    · have heq : (fun x : ℝ × UnitAddCircle ↦ Function.uncurry (fun s t ↦ γ s t) x r c) =
          fun x ↦ (if r = c then (1 : ℂ) else 0) + (x.1 : ℂ) * polyEvalSymbol p x.2 := by
        ext ⟨s, t⟩
        by_cases hdiag : r = c <;>
          simp [γ, Function.uncurry, polyMatrixSymbol, polyEvalSymbol, Matrix.transvection,
            hrc.1, hrc.2, hdiag]
      rw [heq]
      exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
        ((polyEvalSymbol p).continuous.comp continuous_snd))
    · have heq : (fun x : ℝ × UnitAddCircle ↦ Function.uncurry (fun s t ↦ γ s t) x r c) =
          fun _ ↦ if r = c then (1 : ℂ) else 0 := by
        ext ⟨s, t⟩
        by_cases hdiag : r = c
        · have hne' : ¬(i = c ∧ j = c) := fun ⟨hi, hj⟩ ↦ hij (hi.trans hj.symm)
          simp [γ, Function.uncurry, polyMatrixSymbol, polyEvalSymbol, Matrix.transvection,
            hdiag, hne']
        · simp [γ, Function.uncurry, polyMatrixSymbol, polyEvalSymbol, Matrix.transvection,
            hrc, hdiag]
      rw [heq]; exact continuous_const
  have hγ_det (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : ∀ t : UnitAddCircle, (γ s t).det ≠ 0 :=
    polyMatrixSymbol_transvection_det hij (Polynomial.C (s : ℂ) * p)
  have hhom := index_and_winding_eq_of_homotopy hγ_cont hγ_det
  have h1 : γ 1 = polyMatrixSymbol (Matrix.transvection i j p) := by simp [γ]
  have h0 : γ 0 = 1 := by
    ext t r c
    by_cases hrc : r = c <;>
      simp [γ, polyMatrixSymbol, polyEvalSymbol, Matrix.transvection, hrc]
  rw [h1, h0, continuousBlockToeplitz_one, ContinuousLinearMap.index_id, detContinuousMap_one,
    circleWindingNumber_one] at hhom
  exact hhom

private lemma index_polyMatrixSymbol_blockDiag {m : ℕ}
    (Q' : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ))
    (hrow' : ∀ j : Fin m, continuousMatrixEntry (polyMatrixSymbol Q') 0 j.succ = 0)
    (hcol' : ∀ i : Fin m, continuousMatrixEntry (polyMatrixSymbol Q') i.succ 0 = 0)
    (hQ'_det : ∀ t : UnitAddCircle, (polyMatrixSymbol Q' t).det ≠ 0)
    (ih : ∀ Q_sub : Matrix (Fin m) (Fin m) (Polynomial ℂ),
      (∀ t, (polyMatrixSymbol Q_sub t).det ≠ 0) →
      (continuousBlockToeplitz (polyMatrixSymbol Q_sub)).index =
        -circleWindingNumber (detContinuousMap (polyMatrixSymbol Q_sub))) :
    (continuousBlockToeplitz (polyMatrixSymbol Q')).index =
      -circleWindingNumber (detContinuousMap (polyMatrixSymbol Q')) := by
  have hbd := index_continuousBlockToeplitz_blockDiag hrow' hcol' hQ'_det
  let a₀₀ := continuousMatrixEntry (polyMatrixSymbol Q') 0 0
  let Q_sub : Matrix (Fin m) (Fin m) (Polynomial ℂ) := Matrix.of fun i j ↦ Q' i.succ j.succ
  have hA'_eq :
      ofMatrixContinuousMap (Matrix.of fun i j : Fin m ↦
        continuousMatrixEntry (polyMatrixSymbol Q') i.succ j.succ) = polyMatrixSymbol Q_sub := by
    ext t i j; rfl
  have hdeq_det (t : UnitAddCircle) :
      (polyMatrixSymbol Q' t).det = a₀₀ t * (polyMatrixSymbol Q_sub t).det :=
    det_succ_of_zero_row_col (polyMatrixSymbol Q' t)
      (fun j ↦ congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) (hrow' j))
      (fun i ↦ congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f t) (hcol' i))
  have ha00_ne : ∀ t, a₀₀ t ≠ 0 := fun t ht ↦ hQ'_det t (by rw [hdeq_det t, ht, zero_mul])
  have hsub_det : ∀ t, (polyMatrixSymbol Q_sub t).det ≠ 0 := fun t ht ↦
    hQ'_det t (by rw [hdeq_det t, ht, mul_zero])
  have h_ind_a00 : (continuousToeplitz a₀₀).index = -circleWindingNumber a₀₀ :=
    TauCeti.index_continuousToeplitz ha00_ne
  have h_ind_sub := ih Q_sub hsub_det
  dsimp only at hbd
  rw [hbd.1, hbd.2, hA'_eq, h_ind_a00, h_ind_sub]
  ring

private lemma index_polyMatrixSymbol {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℂ))
    (hP : ∀ t : UnitAddCircle, (polyMatrixSymbol P t).det ≠ 0) :
    (continuousBlockToeplitz (polyMatrixSymbol P)).index =
      -circleWindingNumber (detContinuousMap (polyMatrixSymbol P)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih_dim =>
    cases n with
    | zero =>
      have hsub : Subsingleton (VecHardySpace (EuclideanSpace ℂ (Fin 0))) := by
        refine ⟨fun x y ↦ Subtype.ext <| Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _)⟩
      have h0 : continuousBlockToeplitz (polyMatrixSymbol P) = 0 := Subsingleton.elim _ _
      rw [h0, ContinuousLinearMap.index_zero, Module.finrank_zero_of_subsingleton, sub_self]
      have h1 : detContinuousMap (polyMatrixSymbol P) = 1 := by
        ext t; simp [polyMatrixSymbol]
      rw [h1, circleWindingNumber_one, neg_zero]
    | succ m =>
      have hinj : ∀ (d : ℕ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ)),
          (∀ t, (polyMatrixSymbol Q t).det ≠ 0) →
          (∃ i j : Fin (m + 1), Q i j ≠ 0 ∧ (Q i j).natDegree ≤ d) →
          (continuousBlockToeplitz (polyMatrixSymbol Q)).index =
            -circleWindingNumber (detContinuousMap (polyMatrixSymbol Q)) := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih_deg =>
          intro Q hQ ⟨i₀, j₀, hQne, hQdeg⟩
          let swL (a b : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ) :=
            Matrix.of fun r c ↦ if Equiv.swap a b r = c then 1 else 0
          let swL_C (a b : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
            Matrix.of fun r c ↦ if Equiv.swap a b r = c then 1 else 0
          have hsw_inv (a b : Fin (m + 1)) : swL_C a b * swL_C a b = 1 := by
            ext r c
            simp only [swL_C, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
            rw [Finset.sum_eq_single (Equiv.swap a b r)]
            · simp [Equiv.swap_apply_self]
            · intro k _ hk; simp [hk.symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hsw_det (a b : Fin (m + 1)) : (swL_C a b).det ≠ 0 := fun h ↦ by
            have := congrArg Matrix.det (hsw_inv a b)
            rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
            exact zero_ne_one this
          have hsw_sym (a b : Fin (m + 1)) :
              polyMatrixSymbol (swL a b) = ContinuousMap.const UnitAddCircle (swL_C a b) := by
            ext t r c
            simp only [polyMatrixSymbol, ofMatrixContinuousMap_apply, Matrix.map_apply, swL,
              swL_C, ContinuousMap.const_apply, Matrix.of_apply]
            split_ifs <;> simp [polyEvalSymbol]
          have hsw_good (a b : Fin (m + 1)) :
              (∀ t, (polyMatrixSymbol (swL a b) t).det ≠ 0) ∧
              (continuousBlockToeplitz (polyMatrixSymbol (swL a b))).index = 0 ∧
              circleWindingNumber (detContinuousMap (polyMatrixSymbol (swL a b))) = 0 := by
            have hconst := index_continuousBlockToeplitz_const (swL_C a b) (hsw_det a b)
            rw [hsw_sym a b]
            exact ⟨fun _ ↦ hsw_det a b, hconst.1, hconst.2⟩
          let Q₁ := swL 0 i₀ * Q * swL 0 j₀
          have hQ₁_det : ∀ t, (polyMatrixSymbol Q₁ t).det ≠ 0 := fun t ↦ by
            simp only [Q₁, polyMatrixSymbol_mul, mul_apply, Matrix.det_mul]
            exact mul_ne_zero (mul_ne_zero ((hsw_good 0 i₀).1 t) (hQ t)) ((hsw_good 0 j₀).1 t)
          have hQ₁_eq :
              (continuousBlockToeplitz (polyMatrixSymbol Q₁)).index =
                (continuousBlockToeplitz (polyMatrixSymbol Q)).index ∧
              circleWindingNumber (detContinuousMap (polyMatrixSymbol Q₁)) =
                circleWindingNumber (detContinuousMap (polyMatrixSymbol Q)) := by
            simp only [Q₁, polyMatrixSymbol_mul]
            have h12 : ∀ t, ((polyMatrixSymbol (swL 0 i₀) * polyMatrixSymbol Q) t).det ≠ 0 :=
              fun t ↦ by simp [Matrix.det_mul, (hsw_good 0 i₀).1 t, hQ t]
            rw [index_continuousBlockToeplitz_mul h12 (hsw_good 0 j₀).1,
              index_continuousBlockToeplitz_mul (hsw_good 0 i₀).1 hQ,
              (hsw_good 0 i₀).2.1, (hsw_good 0 j₀).2.1, zero_add, add_zero,
              detContinuousMap_mul, detContinuousMap_mul,
              circleWindingNumber_mul (fun t ↦ by simpa using h12 t) (hsw_good 0 j₀).1,
              circleWindingNumber_mul (hsw_good 0 i₀).1 hQ,
              (hsw_good 0 i₀).2.2, (hsw_good 0 j₀).2.2, zero_add, add_zero]
            exact ⟨rfl, rfl⟩
          have hQ₁_00 : Q₁ 0 0 = Q i₀ j₀ := by
            have hL (r c : Fin (m + 1)) : (swL 0 i₀ * Q) r c = Q (Equiv.swap 0 i₀ r) c := by
              simp only [swL, Matrix.mul_apply, Matrix.of_apply]
              rw [Finset.sum_eq_single (Equiv.swap 0 i₀ r)]
              · simp
              · intro k _ hk; simp [hk.symm]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            have hR (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ))
                (r c : Fin (m + 1)) :
                (A * swL 0 j₀) r c = A r (Equiv.swap 0 j₀ c) := by
              simp only [swL, Matrix.mul_apply, Matrix.of_apply]
              rw [Finset.sum_eq_single (Equiv.swap 0 j₀ c)]
              · simp [Equiv.swap_apply_self]
              · intro k _ hk
                have hne : Equiv.swap 0 j₀ k ≠ c :=
                  fun h ↦ hk (by rw [← h, Equiv.swap_apply_self])
                simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            change (swL 0 i₀ * Q * swL 0 j₀) 0 0 = Q i₀ j₀
            rw [hR (swL 0 i₀ * Q) 0 0, hL, Equiv.swap_apply_left, Equiv.swap_apply_left]
          have hQ₁_ne : Q₁ 0 0 ≠ 0 := hQ₁_00 ▸ hQne
          have hQ₁_deg : (Q₁ 0 0).natDegree ≤ d := hQ₁_00 ▸ hQdeg
          by_cases hdiv_col : ∃ i : Fin (m + 1), i ≠ 0 ∧ Q₁ i 0 % Q₁ 0 0 ≠ 0
          · obtain ⟨i, hi0, hirem⟩ := hdiv_col
            let q := Q₁ i 0 / Q₁ 0 0
            let T := Matrix.transvection i 0 (-q)
            let Q₂ := T * Q₁
            have hT_good := polyMatrixSymbol_transvection_good hi0 (-q)
            have hT_det : ∀ t, (polyMatrixSymbol T t).det ≠ 0 :=
              polyMatrixSymbol_transvection_det hi0 (-q)
            have hQ₂_det : ∀ t, (polyMatrixSymbol Q₂ t).det ≠ 0 := fun t ↦ by
              simp [Q₂, polyMatrixSymbol_mul, Matrix.det_mul, hT_det t, hQ₁_det t]
            have hQ₂_i0 : Q₂ i 0 = Q₁ i 0 % Q₁ 0 0 := by
              have hmul : T * Q₁ =
                  Q₁ + Matrix.single (α := Polynomial ℂ) i (0 : Fin (m + 1)) (-q) * Q₁ := by
                simp only [T, Matrix.transvection, Matrix.add_mul, Matrix.one_mul]
              change (T * Q₁) i 0 = _
              rw [hmul, Matrix.add_apply]
              have hsm : (Matrix.single (α := Polynomial ℂ) i (0 : Fin (m + 1)) (-q) * Q₁) i 0 =
                  -q * Q₁ 0 0 := by
                simp only [Matrix.mul_apply, Matrix.single_apply]
                rw [Finset.sum_eq_single 0]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              rw [hsm]
              have hdm := EuclideanDomain.div_add_mod (Q₁ i 0) (Q₁ 0 0)
              calc Q₁ i 0 + -q * Q₁ 0 0 =
                    (Q₁ 0 0 * q + Q₁ i 0 % Q₁ 0 0) - q * Q₁ 0 0 := by rw [hdm]; ring
                _ = Q₁ i 0 % Q₁ 0 0 := by ring
            have hQ₁_natDeg_ne : (Q₁ 0 0).natDegree ≠ 0 := fun hz ↦
              not_lt_of_ge (Polynomial.zero_le_degree_iff.mpr hirem)
                ((Polynomial.degree_mod_lt (Q₁ i 0) hQ₁_ne).trans_le
                  (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hz))
            have hdeg_lt : (Q₂ i 0).natDegree < d := by
              rw [hQ₂_i0]
              exact (Polynomial.natDegree_mod_lt (Q₁ i 0) hQ₁_natDeg_ne).trans_le hQ₁_deg
            have ih2 := ih_deg (Q₂ i 0).natDegree hdeg_lt Q₂ hQ₂_det
              ⟨i, 0, hQ₂_i0 ▸ hirem, le_rfl⟩
            have hQ₂_eq :
                (continuousBlockToeplitz (polyMatrixSymbol Q₂)).index =
                  (continuousBlockToeplitz (polyMatrixSymbol Q₁)).index ∧
                circleWindingNumber (detContinuousMap (polyMatrixSymbol Q₂)) =
                  circleWindingNumber (detContinuousMap (polyMatrixSymbol Q₁)) := by
              simp only [Q₂, polyMatrixSymbol_mul]
              rw [index_continuousBlockToeplitz_mul hT_det hQ₁_det, hT_good.1, zero_add,
                detContinuousMap_mul, circleWindingNumber_mul hT_det hQ₁_det, hT_good.2, zero_add]
              exact ⟨rfl, rfl⟩
            rw [← hQ₁_eq.1, ← hQ₁_eq.2, ← hQ₂_eq.1, ← hQ₂_eq.2]
            exact ih2
          · by_cases hdiv_row : ∃ j : Fin (m + 1), j ≠ 0 ∧ Q₁ 0 j % Q₁ 0 0 ≠ 0
            · obtain ⟨j, hj0, hjrem⟩ := hdiv_row
              let q := Q₁ 0 j / Q₁ 0 0
              let T := Matrix.transvection 0 j (-q)
              let Q₂ := Q₁ * T
              have hT_good := polyMatrixSymbol_transvection_good hj0.symm (-q)
              have hT_det : ∀ t, (polyMatrixSymbol T t).det ≠ 0 :=
                polyMatrixSymbol_transvection_det hj0.symm (-q)
              have hQ₂_det : ∀ t, (polyMatrixSymbol Q₂ t).det ≠ 0 := fun t ↦ by
                simp [Q₂, polyMatrixSymbol_mul, Matrix.det_mul, hT_det t, hQ₁_det t]
              have hQ₂_0j : Q₂ 0 j = Q₁ 0 j % Q₁ 0 0 := by
                have hmul : Q₁ * T =
                    Q₁ + Q₁ * Matrix.single (α := Polynomial ℂ) (0 : Fin (m + 1)) j (-q) := by
                  simp only [T, Matrix.transvection, Matrix.mul_add, Matrix.mul_one]
                change (Q₁ * T) 0 j = _
                rw [hmul, Matrix.add_apply]
                have hsm : (Q₁ * Matrix.single (α := Polynomial ℂ) (0 : Fin (m + 1)) j (-q)) 0 j =
                    Q₁ 0 0 * (-q) := by
                  simp only [Matrix.mul_apply, Matrix.single_apply]
                  rw [Finset.sum_eq_single 0]
                  · simp
                  · intro k _ hk; simp [Ne.symm hk]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hsm]
                have hdm := EuclideanDomain.div_add_mod (Q₁ 0 j) (Q₁ 0 0)
                calc Q₁ 0 j + Q₁ 0 0 * -q =
                      (Q₁ 0 0 * q + Q₁ 0 j % Q₁ 0 0) - Q₁ 0 0 * q := by rw [hdm]; ring
                  _ = Q₁ 0 j % Q₁ 0 0 := by ring
              have hQ₁_natDeg_ne : (Q₁ 0 0).natDegree ≠ 0 := fun hz ↦
                not_lt_of_ge (Polynomial.zero_le_degree_iff.mpr hjrem)
                  ((Polynomial.degree_mod_lt (Q₁ 0 j) hQ₁_ne).trans_le
                    (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hz))
              have hdeg_lt : (Q₂ 0 j).natDegree < d := by
                rw [hQ₂_0j]
                exact (Polynomial.natDegree_mod_lt (Q₁ 0 j) hQ₁_natDeg_ne).trans_le hQ₁_deg
              have ih2 := ih_deg (Q₂ 0 j).natDegree hdeg_lt Q₂ hQ₂_det
                ⟨0, j, hQ₂_0j ▸ hjrem, le_rfl⟩
              have hQ₂_eq :
                  (continuousBlockToeplitz (polyMatrixSymbol Q₂)).index =
                    (continuousBlockToeplitz (polyMatrixSymbol Q₁)).index ∧
                  circleWindingNumber (detContinuousMap (polyMatrixSymbol Q₂)) =
                    circleWindingNumber (detContinuousMap (polyMatrixSymbol Q₁)) := by
                simp only [Q₂, polyMatrixSymbol_mul]
                rw [index_continuousBlockToeplitz_mul hQ₁_det hT_det, hT_good.1, add_zero,
                  detContinuousMap_mul, circleWindingNumber_mul hQ₁_det hT_det, hT_good.2, add_zero]
                exact ⟨rfl, rfl⟩
              rw [← hQ₁_eq.1, ← hQ₁_eq.2, ← hQ₂_eq.1, ← hQ₂_eq.2]
              exact ih2
            · push Not at hdiv_col hdiv_row
              let u : Fin m → Polynomial ℂ := fun i ↦ -(Q₁ i.succ 0 / Q₁ 0 0)
              let v : Fin m → Polynomial ℂ := fun j ↦ -(Q₁ 0 j.succ / Q₁ 0 0)
              let L_elim : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ) :=
                1 + ∑ i : Fin m, Matrix.single i.succ 0 (u i)
              let R_elim : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ) :=
                1 + ∑ j : Fin m, Matrix.single 0 j.succ (v j)
              have hL_single (i₁ i₂ : Fin m) (a b : Polynomial ℂ) :
                  Matrix.single i₁.succ (0 : Fin (m + 1)) a *
                    Matrix.single i₂.succ (0 : Fin (m + 1)) b = 0 := by
                refine Matrix.ext fun r c ↦ ?_
                simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                by_cases hk : k = 0
                · subst hk; exact mul_eq_zero_of_right _
                    (ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Fin.succ_ne_zero i₂))
                · exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hk) _
              have hR_single (j₁ j₂ : Fin m) (a b : Polynomial ℂ) :
                  Matrix.single (0 : Fin (m + 1)) j₁.succ a *
                    Matrix.single (0 : Fin (m + 1)) j₂.succ b = 0 := by
                refine Matrix.ext fun r c ↦ ?_
                simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                by_cases hk : k = 0
                · subst hk; exact mul_eq_zero_of_left
                    (ite_eq_right_iff.mpr fun h ↦ absurd h.2 (Fin.succ_ne_zero j₁)) _
                · exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hk)
              have hL_prod : ∀ l : List (Fin m), l.Nodup →
                  (l.map fun i ↦ Matrix.transvection i.succ (0 : Fin (m + 1)) (u i)).prod =
                    1 + ∑ i ∈ l.toFinset, Matrix.single i.succ (0 : Fin (m + 1)) (u i) := by
                intro l hl
                induction l with
                | nil => simp
                | cons a tl ih =>
                  have hnd := List.nodup_cons.mp hl
                  rw [List.map_cons, List.prod_cons, ih hnd.2, List.toFinset_cons,
                    Finset.sum_insert (by simpa using hnd.1)]
                  simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
                    Matrix.mul_one, Finset.mul_sum, Finset.sum_add_distrib]
                  have hzero : ∑ i ∈ tl.toFinset,
                      Matrix.single a.succ (0 : Fin (m + 1)) (u a) *
                        Matrix.single i.succ (0 : Fin (m + 1)) (u i) = 0 :=
                    Finset.sum_eq_zero fun i _ ↦ hL_single a i (u a) (u i)
                  rw [hzero, add_zero]; abel
              have hR_prod : ∀ l : List (Fin m), l.Nodup →
                  (l.map fun j ↦ Matrix.transvection (0 : Fin (m + 1)) j.succ (v j)).prod =
                    1 + ∑ j ∈ l.toFinset, Matrix.single (0 : Fin (m + 1)) j.succ (v j) := by
                intro l hl
                induction l with
                | nil => simp
                | cons a tl ih =>
                  have hnd := List.nodup_cons.mp hl
                  rw [List.map_cons, List.prod_cons, ih hnd.2, List.toFinset_cons,
                    Finset.sum_insert (by simpa using hnd.1)]
                  simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
                    Matrix.mul_one, Finset.mul_sum, Finset.sum_add_distrib]
                  have hzero : ∑ j ∈ tl.toFinset,
                      Matrix.single (0 : Fin (m + 1)) a.succ (v a) *
                        Matrix.single (0 : Fin (m + 1)) j.succ (v j) = 0 :=
                    Finset.sum_eq_zero fun j _ ↦ hR_single a j (v a) (v j)
                  rw [hzero, add_zero]; abel
              have hL_good_list : ∀ l : List (Fin m),
                  let P := (l.map fun i ↦ Matrix.transvection i.succ (0 : Fin (m + 1)) (u i)).prod
                  (∀ t, (polyMatrixSymbol P t).det ≠ 0) ∧
                    (continuousBlockToeplitz (polyMatrixSymbol P)).index = 0 ∧
                    circleWindingNumber (detContinuousMap (polyMatrixSymbol P)) = 0 := by
                intro l
                induction l with
                | nil =>
                  have h1 : polyMatrixSymbol
                      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ)) = 1 := by
                    ext t r c; by_cases hrc : r = c <;> simp [polyMatrixSymbol, polyEvalSymbol, hrc]
                  simp only [List.map_nil, List.prod_nil, h1]
                  exact ⟨fun _ ↦ by simp, by simp, by simp⟩
                | cons a tl ih =>
                  obtain ⟨ih_det, ih_ind, ih_wind⟩ := ih
                  have hT_good := polyMatrixSymbol_transvection_good (Fin.succ_ne_zero a) (u a)
                  have hT_det : ∀ t, (polyMatrixSymbol
                      (Matrix.transvection a.succ (0 : Fin (m + 1)) (u a)) t).det ≠ 0 :=
                    polyMatrixSymbol_transvection_det (Fin.succ_ne_zero a) (u a)
                  simp only [List.map_cons, List.prod_cons, polyMatrixSymbol_mul]
                  refine ⟨fun t ↦ by simp [Matrix.det_mul, hT_det t, ih_det t], ?_, ?_⟩
                  · rw [index_continuousBlockToeplitz_mul hT_det ih_det,
                      hT_good.1, ih_ind, zero_add]
                  · rw [detContinuousMap_mul, circleWindingNumber_mul hT_det ih_det, hT_good.2,
                      ih_wind, zero_add]
              have hR_good_list : ∀ l : List (Fin m),
                  let P := (l.map fun j ↦ Matrix.transvection (0 : Fin (m + 1)) j.succ (v j)).prod
                  (∀ t, (polyMatrixSymbol P t).det ≠ 0) ∧
                    (continuousBlockToeplitz (polyMatrixSymbol P)).index = 0 ∧
                    circleWindingNumber (detContinuousMap (polyMatrixSymbol P)) = 0 := by
                intro l
                induction l with
                | nil =>
                  have h1 : polyMatrixSymbol
                      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ)) = 1 := by
                    ext t r c; by_cases hrc : r = c <;> simp [polyMatrixSymbol, polyEvalSymbol, hrc]
                  simp only [List.map_nil, List.prod_nil, h1]
                  exact ⟨fun _ ↦ by simp, by simp, by simp⟩
                | cons a tl ih =>
                  obtain ⟨ih_det, ih_ind, ih_wind⟩ := ih
                  have hT_good :=
                    polyMatrixSymbol_transvection_good (Fin.succ_ne_zero a).symm (v a)
                  have hT_det : ∀ t, (polyMatrixSymbol
                      (Matrix.transvection (0 : Fin (m + 1)) a.succ (v a)) t).det ≠ 0 :=
                    polyMatrixSymbol_transvection_det (Fin.succ_ne_zero a).symm (v a)
                  simp only [List.map_cons, List.prod_cons, polyMatrixSymbol_mul]
                  refine ⟨fun t ↦ by simp [Matrix.det_mul, hT_det t, ih_det t], ?_, ?_⟩
                  · rw [index_continuousBlockToeplitz_mul hT_det ih_det,
                      hT_good.1, ih_ind, zero_add]
                  · rw [detContinuousMap_mul, circleWindingNumber_mul hT_det ih_det, hT_good.2,
                      ih_wind, zero_add]
              have hL_good :
                  (∀ t, (polyMatrixSymbol L_elim t).det ≠ 0) ∧
                    (continuousBlockToeplitz (polyMatrixSymbol L_elim)).index = 0 ∧
                    circleWindingNumber (detContinuousMap (polyMatrixSymbol L_elim)) = 0 := by
                have heq : L_elim = ((Finset.univ : Finset (Fin m)).toList.map
                    fun i ↦ Matrix.transvection i.succ (0 : Fin (m + 1)) (u i)).prod := by
                  rw [hL_prod _ (Finset.nodup_toList _), Finset.toList_toFinset]
                rw [heq]; exact hL_good_list _
              have hR_good :
                  (∀ t, (polyMatrixSymbol R_elim t).det ≠ 0) ∧
                    (continuousBlockToeplitz (polyMatrixSymbol R_elim)).index = 0 ∧
                    circleWindingNumber (detContinuousMap (polyMatrixSymbol R_elim)) = 0 := by
                have heq : R_elim = ((Finset.univ : Finset (Fin m)).toList.map
                    fun j ↦ Matrix.transvection (0 : Fin (m + 1)) j.succ (v j)).prod := by
                  rw [hR_prod _ (Finset.nodup_toList _), Finset.toList_toFinset]
                rw [heq]; exact hR_good_list _
              let Q' := L_elim * Q₁ * R_elim
              have hQ'_det : ∀ t, (polyMatrixSymbol Q' t).det ≠ 0 := fun t ↦ by
                simp only [Q', polyMatrixSymbol_mul, mul_apply, Matrix.det_mul]
                exact mul_ne_zero (mul_ne_zero (hL_good.1 t) (hQ₁_det t)) (hR_good.1 t)
              have hQ'_eq :
                  (continuousBlockToeplitz (polyMatrixSymbol Q')).index =
                    (continuousBlockToeplitz (polyMatrixSymbol Q₁)).index ∧
                  circleWindingNumber (detContinuousMap (polyMatrixSymbol Q')) =
                    circleWindingNumber (detContinuousMap (polyMatrixSymbol Q₁)) := by
                simp only [Q', polyMatrixSymbol_mul]
                have h12 : ∀ t, ((polyMatrixSymbol L_elim * polyMatrixSymbol Q₁) t).det ≠ 0 :=
                  fun t ↦ by simp [Matrix.det_mul, hL_good.1 t, hQ₁_det t]
                rw [index_continuousBlockToeplitz_mul h12 hR_good.1,
                  index_continuousBlockToeplitz_mul hL_good.1 hQ₁_det,
                  hL_good.2.1, hR_good.2.1, zero_add, add_zero,
                  detContinuousMap_mul, detContinuousMap_mul,
                  circleWindingNumber_mul (fun t ↦ by simpa using h12 t) hR_good.1,
                  circleWindingNumber_mul hL_good.1 hQ₁_det,
                  hL_good.2.2, hR_good.2.2, zero_add, add_zero]
                exact ⟨rfl, rfl⟩
              have hLmul : L_elim * Q₁ = Q₁ +
                  ∑ i : Fin m,
                    Matrix.single (α := Polynomial ℂ) i.succ (0 : Fin (m + 1)) (u i) * Q₁ := by
                simp only [L_elim, Matrix.add_mul, Matrix.one_mul, Finset.sum_mul]
              have hRmul (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℂ)) :
                  A * R_elim = A +
                    ∑ j : Fin m,
                      A * Matrix.single (α := Polynomial ℂ) (0 : Fin (m + 1)) j.succ (v j) := by
                simp only [R_elim, Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum]
              have hLQ0 (c : Fin (m + 1)) : (L_elim * Q₁) 0 c = Q₁ 0 c := by
                rw [hLmul, Matrix.add_apply, Matrix.sum_apply]
                have hsum0 : ∑ i : Fin m, (Matrix.single (α := Polynomial ℂ)
                    i.succ (0 : Fin (m + 1)) (u i) * Q₁) 0 c = 0 := by
                  refine Finset.sum_eq_zero fun i _ ↦ ?_
                  simp only [Matrix.mul_apply, Matrix.single_apply]
                  refine Finset.sum_eq_zero fun k _ ↦ ?_
                  simp [Fin.succ_ne_zero]
                rw [hsum0, add_zero]
              have hLQi0 (i : Fin m) : (L_elim * Q₁) i.succ 0 = 0 := by
                rw [hLmul, Matrix.add_apply, Matrix.sum_apply]
                have hsum : ∑ i' : Fin m, (Matrix.single (α := Polynomial ℂ)
                    i'.succ (0 : Fin (m + 1)) (u i') * Q₁) i.succ 0 = u i * Q₁ 0 0 := by
                  rw [Finset.sum_eq_single i]
                  · simp only [Matrix.mul_apply, Matrix.single_apply]
                    rw [Finset.sum_eq_single 0]
                    · simp
                    · intro k _ hk; simp [Ne.symm hk]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro i' _ hi'
                    simp only [Matrix.mul_apply, Matrix.single_apply]
                    refine Finset.sum_eq_zero fun k _ ↦ ?_
                    simp [Fin.succ_inj.ne.mpr hi']
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                rw [hsum]
                have hdm := EuclideanDomain.div_add_mod (Q₁ i.succ 0) (Q₁ 0 0)
                rw [hdiv_col i.succ (Fin.succ_ne_zero i), add_zero] at hdm
                calc Q₁ i.succ 0 + u i * Q₁ 0 0 =
                      Q₁ 0 0 * (Q₁ i.succ 0 / Q₁ 0 0) - (Q₁ i.succ 0 / Q₁ 0 0) * Q₁ 0 0 := by
                    { simp only [u, hdm]; ring }
                  _ = 0 := by ring
              have hrow' (j : Fin m) :
                  continuousMatrixEntry (polyMatrixSymbol Q') 0 j.succ = 0 := by
                have h0 : Q' 0 j.succ = 0 := by
                  change ((L_elim * Q₁) * R_elim) 0 j.succ = 0
                  rw [hRmul (L_elim * Q₁), Matrix.add_apply, Matrix.sum_apply, hLQ0 j.succ]
                  have hsum : ∑ x : Fin m, ((L_elim * Q₁) * Matrix.single (α := Polynomial ℂ)
                      (0 : Fin (m + 1)) x.succ (v x)) 0 j.succ = Q₁ 0 0 * v j := by
                    rw [Finset.sum_eq_single j]
                    · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
                      · simp only [Matrix.single_apply, ite_true, and_self]
                        rw [hLQ0 0]
                      · intro k _ hk; simp [Ne.symm hk]
                      · intro hm; exact absurd (Finset.mem_univ _) hm
                    · intro x _ hx
                      simp only [Matrix.mul_apply, Matrix.single_apply]
                      refine Finset.sum_eq_zero fun k _ ↦ ?_
                      simp [Fin.succ_inj.ne.mpr hx]
                    · intro hm; exact absurd (Finset.mem_univ _) hm
                  rw [hsum]
                  have hdm := EuclideanDomain.div_add_mod (Q₁ 0 j.succ) (Q₁ 0 0)
                  rw [hdiv_row j.succ (Fin.succ_ne_zero j), add_zero] at hdm
                  calc Q₁ 0 j.succ + Q₁ 0 0 * v j =
                        Q₁ 0 0 * (Q₁ 0 j.succ / Q₁ 0 0) + Q₁ 0 0 * -(Q₁ 0 j.succ / Q₁ 0 0) := by
                      { conv_lhs => rw [← hdm]; rfl }
                    _ = 0 := by ring
                ext t; simp [polyMatrixSymbol, h0, polyEvalSymbol]
              have hcol' (i : Fin m) :
                  continuousMatrixEntry (polyMatrixSymbol Q') i.succ 0 = 0 := by
                have h0 : Q' i.succ 0 = 0 := by
                  change ((L_elim * Q₁) * R_elim) i.succ 0 = 0
                  rw [hRmul (L_elim * Q₁), Matrix.add_apply, Matrix.sum_apply, hLQi0 i]
                  have hsum : ∑ x : Fin m, ((L_elim * Q₁) * Matrix.single (α := Polynomial ℂ)
                      (0 : Fin (m + 1)) x.succ (v x)) i.succ 0 = 0 := by
                    refine Finset.sum_eq_zero fun x _ ↦ ?_
                    simp only [Matrix.mul_apply, Matrix.single_apply]
                    refine Finset.sum_eq_zero fun k _ ↦ ?_
                    simp [Fin.succ_ne_zero]
                  rw [hsum, add_zero]
                ext t; simp [polyMatrixSymbol, h0, polyEvalSymbol]
              rw [← hQ₁_eq.1, ← hQ₁_eq.2, ← hQ'_eq.1, ← hQ'_eq.2]
              exact index_polyMatrixSymbol_blockDiag Q' hrow' hcol' hQ'_det
                (ih_dim m (Nat.lt_succ_self m))
      have hdet_poly : P.det ≠ 0 := fun h ↦ hP 0 <| by
        rw [polyMatrixSymbol_det_eq_eval, h, Polynomial.eval_zero]
      have hPne : ∃ i j : Fin (m + 1), P i j ≠ 0 := by
        by_contra! hall
        have : P = 0 := Matrix.ext hall
        simp [this] at hdet_poly
      obtain ⟨i₀, j₀, hij0⟩ := hPne
      exact hinj (P i₀ j₀).natDegree P hP ⟨i₀, j₀, hij0, le_rfl⟩

private lemma index_continuousBlockToeplitz_diagonal {n : ℕ} (f : Fin n → C(UnitAddCircle, ℂ))
    (hf : ∀ i t, f i t ≠ 0) :
    let D := ofMatrixContinuousMap (Matrix.of fun i j : Fin n ↦ if i = j then f i else 0)
    (continuousBlockToeplitz D).index = -∑ i : Fin n, circleWindingNumber (f i) ∧
      circleWindingNumber (detContinuousMap D) = ∑ i : Fin n, circleWindingNumber (f i) := by
  induction n with
  | zero =>
    intro D
    have hsub : Subsingleton (VecHardySpace (EuclideanSpace ℂ (Fin 0))) := by
      refine ⟨fun x y ↦ Subtype.ext <| Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _)⟩
    have h0 : continuousBlockToeplitz D = 0 := Subsingleton.elim _ _
    have h1 : detContinuousMap D = 1 := by ext t; simp [D]
    rw [h0, ContinuousLinearMap.index_zero, Module.finrank_zero_of_subsingleton, sub_self,
      h1, circleWindingNumber_one]
    simp
  | succ m ih =>
    intro D
    have hD_det : ∀ t, (D t).det ≠ 0 := fun t ↦ by
      have hdiag : D t = Matrix.diagonal (fun i ↦ f i t) := by
        ext i j; by_cases hij : i = j <;> simp [D, hij]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf i t
    have hrow : ∀ j : Fin m, continuousMatrixEntry D 0 j.succ = 0 := fun j ↦ by
      ext t; simp [D, (Fin.succ_ne_zero j).symm]
    have hcol : ∀ i : Fin m, continuousMatrixEntry D i.succ 0 = 0 := fun i ↦ by
      ext t; simp [D, Fin.succ_ne_zero i]
    have hbd := index_continuousBlockToeplitz_blockDiag hrow hcol hD_det
    have ha0 : continuousMatrixEntry D 0 0 = f 0 := by ext t; simp [D]
    have hA' :
        ofMatrixContinuousMap (Matrix.of fun i j : Fin m ↦ continuousMatrixEntry D i.succ j.succ) =
          ofMatrixContinuousMap (Matrix.of fun i j : Fin m ↦ if i = j then f i.succ else 0) := by
      ext t i j; by_cases hij : i = j <;> simp [D, hij]
    dsimp only at hbd
    rw [ha0, hA'] at hbd
    obtain ⟨ih_ind, ih_wind⟩ := ih (fun i ↦ f i.succ) (fun i t ↦ hf i.succ t)
    rw [hbd.1, hbd.2, index_continuousToeplitz (hf 0), ih_ind, ih_wind, Fin.sum_univ_succ]
    refine ⟨by ring, rfl⟩

private lemma exists_norm_sub_lt_of_forall_det_ne_zero {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    ∃ δ > 0, ∀ B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ),
      (∀ i j : Fin n, ‖continuousMatrixEntry B i j - continuousMatrixEntry A i j‖ < δ) →
      ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ t : UnitAddCircle, (((1 - s) : ℂ) • A t + (s : ℂ) • B t).det ≠ 0 := by
  let toMat : (Fin n × Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun x i j ↦ x (i, j)
  have hcont_toMat : Continuous toMat :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j)
  let detFn : (Fin n × Fin n → ℂ) → ℂ := fun x ↦ (toMat x).det
  have hopen : IsOpen {x : Fin n × Fin n → ℂ | detFn x ≠ 0} :=
    isOpen_ne.preimage hcont_toMat.matrix_det
  let f : UnitAddCircle → (Fin n × Fin n → ℂ) := fun t p ↦ A t p.1 p.2
  have hf_cont : Continuous f :=
    continuous_pi fun p ↦ (continuousMatrixEntry A p.1 p.2).continuous
  have hball (t : UnitAddCircle) :
      ∃ r > 0, Metric.ball (f t) (2 * r) ⊆ {x | detFn x ≠ 0} := by
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.mp hopen (f t) (by simpa [detFn, toMat, f] using hA t)
    exact ⟨ε / 2, half_pos hε, by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hsub⟩
  choose r hr_pos hr_sub using hball
  have hcover :
      (Set.univ : Set UnitAddCircle) ⊆ ⋃ t : UnitAddCircle, f ⁻¹' Metric.ball (f t) (r t) :=
    fun t _ ↦ Set.mem_iUnion.mpr ⟨t, by simpa using hr_pos t⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun t ↦ f ⁻¹' Metric.ball (f t) (r t))
    (fun t ↦ Metric.isOpen_ball.preimage hf_cont) hcover
  have hSne : S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have := hS (Set.mem_univ (0 : UnitAddCircle))
    simp [hem] at this
  let δ : ℝ := S.inf' hSne r
  have hδ : 0 < δ := (Finset.lt_inf'_iff hSne).mpr fun t _ ↦ hr_pos t
  refine ⟨δ, hδ, fun B hB s hs t ↦ ?_⟩
  have ht_mem := hS (Set.mem_univ t)
  simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop] at ht_mem
  obtain ⟨t₁, ht₁S, ht₁_dist⟩ := ht_mem
  let y : Fin n × Fin n → ℂ := fun p ↦ (((1 - s : ℝ) : ℂ) • A t + (s : ℂ) • B t) p.1 p.2
  have hy_dist : dist y (f t) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro ⟨i, j⟩
    have hdiff : y (i, j) - f t (i, j) = (s : ℂ) * (B t i j - A t i j) := by
      simp only [y, f, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖B t i j - A t i j‖
        ≤ 1 * ‖B t i j - A t i j‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ = ‖(continuousMatrixEntry B i j - continuousMatrixEntry A i j) t‖ := by simp
      _ ≤ ‖continuousMatrixEntry B i j - continuousMatrixEntry A i j‖ :=
          ContinuousMap.norm_coe_le_norm _ _
      _ < δ := hB i j
  have hy_ball : y ∈ Metric.ball (f t₁) (2 * r t₁) := by
    rw [Metric.mem_ball] at ht₁_dist ⊢
    calc dist y (f t₁) ≤ dist y (f t) + dist (f t) (f t₁) := dist_triangle _ _ _
      _ < δ + r t₁ := add_lt_add hy_dist ht₁_dist
      _ ≤ r t₁ + r t₁ := add_le_add (Finset.inf'_le r ht₁S) le_rfl
      _ = 2 * r t₁ := by ring
  have hdet_y : detFn y ≠ 0 := hr_sub t₁ hy_ball
  have hy_mat : toMat y = ((1 - s) : ℂ) • A t + (s : ℂ) • B t := by
    ext i j; simp [toMat, y]
  simpa [detFn, hy_mat] using hdet_y

private lemma polyEvalSymbol_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → ℕ) (t : UnitAddCircle) :
    polyEvalSymbol (∑ x ∈ s, Polynomial.C (c x) * Polynomial.X ^ k x) t =
      ∑ x ∈ s, c x * (AddCircle.fourier (T := 1) 1 t) ^ k x := by
  change (Polynomial.evalRingHom (AddCircle.fourier (T := 1) 1 t))
    (∑ x ∈ s, Polynomial.C (c x) * Polynomial.X ^ k x) = _
  simp [Polynomial.coe_evalRingHom]

private lemma exists_trigPoly_close (φ : C(UnitAddCircle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℤ →₀ ℂ),
      ‖(∑ k ∈ c.support, c k • AddCircle.fourier (T := 1) k) - φ‖ < δ := by
  have hd : Dense (Submodule.span ℂ (Set.range
      (@AddCircle.fourier 1)) : Set C(UnitAddCircle, ℂ)) := by
    simpa [Submodule.dense_iff_topologicalClosure_eq_top] using
      (AddCircle.span_fourier_closure_eq_top (T := 1))
  obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ φ) δ hδ
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hp_mem
  obtain ⟨c, rfl⟩ := hp_mem
  refine ⟨c, ?_⟩
  simpa [dist_eq_norm, Finsupp.sum, norm_sub_rev] using hp_dist

private lemma fourier_natCast_eq_pow (m : ℕ) (t : UnitAddCircle) :
    AddCircle.fourier (T := 1) (m : ℤ) t = (AddCircle.fourier (T := 1) 1 t) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]

/-- **Gohberg--Krein block Toeplitz index formula**: for every continuous matrix symbol `A` with
`(A t).det ≠ 0` everywhere on `UnitAddCircle`, the Fredholm index of `continuousBlockToeplitz A`
equals `-TauCeti.circleWindingNumber (detContinuousMap A)`. -/
theorem index_continuousBlockToeplitz {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (continuousBlockToeplitz A).index = -TauCeti.circleWindingNumber (detContinuousMap A) := by
  obtain ⟨δ, hδ, hhom_det⟩ := exists_norm_sub_lt_of_forall_det_ne_zero A hA
  have hex : ∀ p : Fin n × Fin n, ∃ c : ℤ →₀ ℂ,
      ‖(∑ k ∈ c.support, c k • AddCircle.fourier (T :=
          1) k) - continuousMatrixEntry A p.1 p.2‖ < δ :=
    fun p ↦ exists_trigPoly_close (continuousMatrixEntry A p.1 p.2) hδ
  choose c hc using hex
  let B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) :=
    ofMatrixContinuousMap (Matrix.of fun i j ↦ ∑ k ∈ (c (i, j)).support, c
        (i, j) k • AddCircle.fourier k)
  let γ : ℝ → C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) :=
    fun s ↦ ((1 - s : ℝ) : ℂ) • A + (s : ℂ) • B
  have hγ_cont : Continuous γ := by
    have hc1 : Continuous fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) • A :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const
    have hc2 : Continuous fun s : ℝ ↦ (s : ℂ) • B :=
      (Complex.continuous_ofReal.comp continuous_id).smul continuous_const
    exact hc1.add hc2
  have hγ_det : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : UnitAddCircle, (γ s t).det ≠ 0 := by
    intro s hs t
    simpa [γ] using hhom_det B (fun i j ↦ by simpa [B] using hc (i, j)) s hs t
  have hhom := index_and_winding_eq_of_homotopy hγ_cont hγ_det
  have h1 : γ 1 = B := by ext t i j; simp [γ]
  have h0 : γ 0 = A := by ext t i j; simp [γ]
  rw [h1, h0] at hhom
  have hB_det : ∀ t, (B t).det ≠ 0 := fun t ↦ by simpa [γ] using hγ_det 1 ⟨by norm_num, le_rfl⟩ t
  let M : ℕ := Finset.univ.sup fun p : Fin n × Fin n ↦ (c p).support.sup Int.natAbs
  have hM (p : Fin n × Fin n) (k : ℤ) (hk : k ∈ (c p).support) :
      (↑(k + (M : ℤ)).toNat : ℤ) = k + (M : ℤ) := by
    have hle : k.natAbs ≤ (c p).support.sup Int.natAbs := Finset.le_sup hk
    have hle' : (c p).support.sup Int.natAbs ≤ M :=
      Finset.le_sup (f := fun p : Fin n × Fin n ↦ (c p).support.sup Int.natAbs) (Finset.mem_univ p)
    have h0 : 0 ≤ k + (M : ℤ) := by omega
    exact Int.toNat_of_nonneg h0
  let shiftM : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) :=
    ofMatrixContinuousMap (Matrix.of fun i j ↦ if i = j then AddCircle.fourier (T :=
        1) (M : ℤ) else 0)
  have hshift_diag := index_continuousBlockToeplitz_diagonal
    (fun _ : Fin n ↦ AddCircle.fourier (T := 1) (M : ℤ)) (fun _ ↦ fourier_apply_ne_zero _)
  have hshift_det : ∀ t, (shiftM t).det ≠ 0 := fun t ↦ by
    have hdiag : shiftM t = Matrix.diagonal (fun _ : Fin n ↦ AddCircle.fourier (T :=
        1) (M : ℤ) t) := by
      ext i j; by_cases hij : i = j <;> simp [shiftM, hij]
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ fourier_apply_ne_zero _ _
  let P : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Matrix.of fun i j ↦ ∑ k ∈ (c (i, j)).support,
      Polynomial.C (c (i, j) k) * Polynomial.X ^ (k + (M : ℤ)).toNat
  have hshift_mul : shiftM * B = polyMatrixSymbol P := by
    ext t i j
    simp only [mul_apply, Matrix.mul_apply, shiftM, B,
      ofMatrixContinuousMap_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, polyMatrixSymbol, P, ofMatrixContinuousMap_apply, Matrix.map_apply,
        Matrix.of_apply]
      rw [polyEvalSymbol_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← fourier_natCast_eq_pow, hM (i, j) k hk, AddCircle.fourier_add]
      ring
    · intro r _ hri; simp [hri.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_det : ∀ t, (polyMatrixSymbol P t).det ≠ 0 := fun t ↦ by
    rw [← hshift_mul, mul_apply, Matrix.det_mul]
    exact mul_ne_zero (hshift_det t) (hB_det t)
  have hP_ind := index_polyMatrixSymbol P hP_det
  rw [← hshift_mul, index_continuousBlockToeplitz_mul hshift_det hB_det, detContinuousMap_mul,
    circleWindingNumber_mul hshift_det hB_det] at hP_ind
  dsimp only at hshift_diag
  rw [hshift_diag.1, hshift_diag.2, neg_add] at hP_ind
  have hB_ind : (continuousBlockToeplitz B).index = -circleWindingNumber (detContinuousMap B) := by
    linarith
  rw [← hhom.1, ← hhom.2, hB_ind]

end GohbergKreinIndex

section SmoothWinding

private lemma exists_periodic_lift_cont (f : ℝ → ℂ) (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_cont : Continuous f) :
    ∃ F : C(UnitAddCircle, ℂ), ∀ k : ℝ, F (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) = f k := by
  let g : ℝ → ℂ := fun r ↦ f (2 * Real.pi * r)
  have hg_per : Function.Periodic g 1 := fun r ↦ by
    simp only [g, mul_add, mul_one]
    exact hf_per (2 * Real.pi * r)
  have hg_cont : Continuous g := hf_cont.comp (continuous_const.mul continuous_id)
  let F : C(UnitAddCircle, ℂ) :=
    ⟨hg_per.lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
        hg_cont⟩
  refine ⟨F, fun k ↦ ?_⟩
  change hg_per.lift ((k / (2 * Real.pi) : ℝ) : UnitAddCircle) = f k
  simp only [Function.Periodic.lift_coe, g]
  congr 1; field_simp [Real.pi_ne_zero]

/-- Smooth logarithmic-derivative integral formula for the circle winding number. -/
theorem circleWindingNumber_eq_integral {a : C(UnitAddCircle, ℂ)} {f : ℝ → ℂ}
    (hf_c1 : ContDiff ℝ 1 f) (hf_ne : ∀ k : ℝ, f k ≠ 0)
    (ha : ∀ k : ℝ, a (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) = f k) :
    (circleWindingNumber a : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ k in (0 : ℝ)..(2 * Real.pi), deriv f k / f k := by
  have ha_ne : ∀ t : UnitAddCircle, a t ≠ 0 := fun t ↦ by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    have heq : (((2 * Real.pi * r) / (2 * Real.pi) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
      congr 1; field_simp [Real.pi_ne_zero]
    rw [← heq, ha (2 * Real.pi * r)]; exact hf_ne _
  obtain ⟨L, hL⟩ := exists_continuousMap_exp_eq_of_forall_ne_zero ha_ne
  let d : ℤ := circleWindingNumber a
  let g : ℝ → ℂ := fun k ↦ L (((k / (2 * Real.pi) : ℝ) : UnitAddCircle))
  have hg_cont : Continuous g := L.continuous.comp
    (continuous_quotient_mk'.comp (continuous_id.div_const (2 * Real.pi)))
  have hg_per : g (2 * Real.pi) = g 0 := by
    have heq : (((2 * Real.pi) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
        ((0 / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
      rw [div_self (mul_ne_zero two_ne_zero Real.pi_pos.ne'), zero_div]
      exact QuotientAddGroup.eq.mpr (by simp)
    exact congrArg L heq
  have hg_exp (k : ℝ) :
      Complex.exp (g k) = f k * Complex.exp (-(Complex.I * (d : ℂ) * (k : ℂ))) := by
    have hfk := hL (((k / (2 * Real.pi) : ℝ) : UnitAddCircle))
    rw [ha k] at hfk
    have hfour : AddCircle.fourier (T := 1) d (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        Complex.exp (Complex.I * (d : ℂ) * (k : ℂ)) := by
      rw [AddCircle.fourier_coe_apply]
      congr 1; push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    change f k =
      AddCircle.fourier (T :=
          1) d (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) * Complex.exp (g k) at hfk
    rw [hfk, hfour, mul_comm (Complex.exp (Complex.I * (d : ℂ) * (k : ℂ))) (Complex.exp (g k)),
      mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  let h : ℝ → ℂ := fun k ↦ f k * Complex.exp (-(Complex.I * (d : ℂ) * (k : ℂ)))
  have hh_deriv (k₀ : ℝ) : HasDerivAt h (h k₀ * (deriv f k₀ / f k₀ - Complex.I * (d : ℂ))) k₀ := by
    have hf_d : HasDerivAt f (deriv f k₀) k₀ := (hf_c1.differentiable one_ne_zero k₀).hasDerivAt
    have hexp_arg : HasDerivAt (fun k : ℝ ↦ -(Complex.I * (d : ℂ) * (k : ℂ)))
        (-(Complex.I * (d : ℂ))) k₀ := by
      have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 k₀ :=
        ((Complex.ofRealCLM.hasDerivAt (x := k₀)).congr_of_eventuallyEq
          (.of_forall fun y ↦ (Complex.ofRealCLM_apply y).symm)).congr_deriv (by simp)
      simpa only [neg_mul, mul_one] using hid.const_mul (-(Complex.I * (d : ℂ)))
    have hexp_d : HasDerivAt (fun k : ℝ ↦ Complex.exp (-(Complex.I * (d : ℂ) * (k : ℂ))))
        (Complex.exp (-(Complex.I * (d : ℂ) * (k₀ : ℂ))) * -(Complex.I * (d : ℂ))) k₀ :=
      hexp_arg.cexp
    refine (hf_d.mul hexp_d).congr_deriv ?_
    have hfk0 : f k₀ ≠ 0 := hf_ne k₀
    field_simp [hfk0]; ring
  have hg_deriv (k₀ : ℝ) : HasDerivAt g (deriv f k₀ / f k₀ - Complex.I * (d : ℂ)) k₀ := by
    let ratio : ℝ → ℂ := fun k ↦ h k / h k₀
    have hh0 : h k₀ ≠ 0 := mul_ne_zero (hf_ne k₀) (Complex.exp_ne_zero _)
    have hg_small : ∀ᶠ k in 𝓝 k₀, ‖g k - g k₀‖ < Real.pi := by
      have hmem : Metric.ball (g k₀) Real.pi ∈ 𝓝 (g k₀) := Metric.ball_mem_nhds _ Real.pi_pos
      filter_upwards [hg_cont.continuousAt.preimage_mem_nhds hmem] with k hk
      simpa [Metric.mem_ball, dist_eq_norm] using hk
    have hlog_eq : (fun k ↦ g k₀ + Complex.log (ratio k)) =ᶠ[𝓝 k₀] g := by
      filter_upwards [hg_small] with k hk
      have him_abs : |(g k - g k₀).im| < Real.pi :=
        (Complex.abs_im_le_norm (g k - g k₀)).trans_lt hk
      have him_range : (g k - g k₀).im ∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨(abs_lt.mp him_abs).1, (abs_lt.mp him_abs).2.le⟩
      have hexp_ratio : Complex.exp (g k - g k₀) = ratio k := by
        rw [Complex.exp_sub, hg_exp k, hg_exp k₀]
      rw [← hexp_ratio, Complex.log_exp him_range.1 him_range.2]; ring
    have hratio_d : HasDerivAt ratio (deriv f k₀ / f k₀ - Complex.I * (d : ℂ)) k₀ := by
      simpa [ratio, mul_div_cancel_left₀ _ hh0] using (hh_deriv k₀).div_const (h k₀)
    have hlog_d : HasDerivAt (fun k ↦ g k₀ + Complex.log (ratio k))
        (deriv f k₀ / f k₀ - Complex.I * (d : ℂ)) k₀ := by
      have h1 : ratio k₀ = 1 := div_self hh0
      have hcl := Complex.hasDerivAt_log (z := ratio k₀) (h1.symm ▸ Complex.one_mem_slitPlane)
      have hcomp := hcl.comp k₀ hratio_d
      rw [h1, inv_one, one_mul] at hcomp; exact hcomp.const_add (g k₀)
    exact hlog_d.congr_of_eventuallyEq hlog_eq.symm
  have hint_eq : ∫ k in (0 : ℝ)..(2 * Real.pi), (deriv f k / f k - Complex.I * (d : ℂ)) =
      g (2 * Real.pi) - g 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ ↦ hg_deriv k) ?_
    exact ((hf_c1.continuous_deriv le_rfl).div hf_c1.continuous hf_ne).sub continuous_const
      |>.intervalIntegrable _ _
  have hint_lhs : ∫ k in (0 : ℝ)..(2 * Real.pi), (deriv f k / f k - Complex.I * (d : ℂ)) =
      (∫ k in (0 : ℝ)..(2 * Real.pi), deriv f k / f k) -
        (2 * Real.pi : ℂ) * (Complex.I * (d : ℂ)) := by
    have hi1 : IntervalIntegrable (fun k ↦ deriv f k / f k) volume 0 (2 * Real.pi) :=
      ((hf_c1.continuous_deriv le_rfl).div hf_c1.continuous hf_ne).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ Complex.I * (d : ℂ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul]
    push_cast; ring
  rw [hg_per, sub_self, hint_lhs, sub_eq_zero] at hint_eq
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · exact Complex.I_ne_zero
  calc (d : ℂ) = (2 * Real.pi * Complex.I)⁻¹ * ((2 * Real.pi : ℂ) * (Complex.I * (d : ℂ))) := by
        field_simp [hpi]
    _ = (2 * Real.pi * Complex.I)⁻¹ * ∫ k in (0 : ℝ)..(2 * Real.pi), deriv f k / f k := by
        rw [← hint_eq]

private lemma circleWindingNumber_prod {ι : Type*} (s : Finset ι) (a : ι → C(UnitAddCircle, ℂ))
    (ha : ∀ i ∈ s, ∀ t : UnitAddCircle, a i t ≠ 0) :
    circleWindingNumber (∏ i ∈ s, a i) = ∑ i ∈ s, circleWindingNumber (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx_ne : ∀ t, a x t ≠ 0 := ha x (Finset.mem_insert_self x s)
    have hs_ne : ∀ t, (∏ i ∈ s, a i) t ≠ 0 := fun t ↦ by
      rw [FunLike.coe_prod, Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ ha i (Finset.mem_insert_of_mem hi) t
    rw [circleWindingNumber_mul hx_ne hs_ne, ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegrable_finsetSum {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finsetSum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finsetSum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Smooth eigenvalue-product winding formula: if `det(A(k / 2π)) = ∏ j, λ j k` with
`2π`-periodic `C¹` nowhere-vanishing functions `λ j`, then `wind(det A)` equals both the sum of
their integer winding numbers and `(2πi)⁻¹ ∫_0^{2π} ∑ j, λ_j'(k)/λ_j(k) dk`. -/
theorem circleWindingNumber_prod_eigenvalues {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)} {eig : Fin n → ℝ → ℂ}
    (heig_per : ∀ j, Function.Periodic (eig j) (2 * Real.pi))
    (heig_c1 : ∀ j, ContDiff ℝ 1 (eig j))
    (heig_ne : ∀ j k, eig j k ≠ 0)
    (hdet : ∀ k : ℝ,
      (A (((k / (2 * Real.pi) : ℝ) : UnitAddCircle))).det = ∏ j : Fin n, eig j k) :
    ∃ (eigSym : Fin n → C(UnitAddCircle, ℂ)),
      (∀ j k, eigSym j (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) = eig j k) ∧
      (∀ j t, eigSym j t ≠ 0) ∧
      circleWindingNumber (detContinuousMap A) = ∑ j : Fin n, circleWindingNumber (eigSym j) ∧
      (circleWindingNumber (detContinuousMap A) : ℂ) =
        (2 * Real.pi * Complex.I)⁻¹ *
          ∫ k in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin n, deriv (eig j) k / eig j k := by
  have hex : ∀ j : Fin n, ∃ F : C(UnitAddCircle, ℂ),
      ∀ k : ℝ, F (((k / (2 * Real.pi) : ℝ) : UnitAddCircle)) = eig j k :=
    fun j ↦ exists_periodic_lift_cont (eig j) (heig_per j) (heig_c1 j).continuous
  choose eigSym heigSym using hex
  have heig_sym_ne (j : Fin n) (t : UnitAddCircle) : eigSym j t ≠ 0 := by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    have heq : (((2 * Real.pi * r) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
        (r : UnitAddCircle) := by
      congr 1; field_simp [Real.pi_ne_zero]
    rw [← heq, heigSym j (2 * Real.pi * r)]
    exact heig_ne j _
  have hprod_eq : detContinuousMap A = ∏ j : Fin n, eigSym j := by
    ext t
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    have heq : (((2 * Real.pi * r) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
        (r : UnitAddCircle) := by
      congr 1; field_simp [Real.pi_ne_zero]
    rw [← heq, detContinuousMap_apply, hdet (2 * Real.pi * r), FunLike.coe_prod,
      Finset.prod_apply]
    refine Finset.prod_congr rfl fun j _ ↦ (heigSym j (2 * Real.pi * r)).symm
  have hwind_sum : circleWindingNumber (detContinuousMap A) =
      ∑ j : Fin n, circleWindingNumber (eigSym j) := by
    rw [hprod_eq]
    exact circleWindingNumber_prod Finset.univ eigSym fun j _ ↦ heig_sym_ne j
  refine ⟨eigSym, heigSym, heig_sym_ne, hwind_sum, ?_⟩
  have hint_j (j : Fin n) : (circleWindingNumber (eigSym j) : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ k in (0 : ℝ)..(2 * Real.pi), deriv (eig j) k / eig j k :=
    circleWindingNumber_eq_integral (heig_c1 j) (heig_ne j) (heigSym j)
  have hint_int (j : Fin n) (_ : j ∈ Finset.univ) :
      IntervalIntegrable (fun k ↦ deriv (eig j) k / eig j k) volume 0 (2 * Real.pi) :=
    (((heig_c1 j).continuous_deriv le_rfl).div
      (heig_c1 j).continuous (heig_ne j)).intervalIntegrable _ _
  rw [hwind_sum, Int.cast_sum]
  simp_rw [hint_j, ← Finset.mul_sum, ← intervalIntegral_finsetSum hint_int]

/-- Every nowhere-vanishing real-valued continuous symbol on `UnitAddCircle` has winding number
`0`. -/
theorem circleWindingNumber_eq_zero_of_im_eq_zero {a : C(UnitAddCircle, ℂ)}
    (ha_ne : ∀ t : UnitAddCircle, a t ≠ 0) (ha_im : ∀ t : UnitAddCircle, (a t).im = 0) :
    circleWindingNumber a = 0 := by
  have hre_ne : ∀ t : UnitAddCircle, (a t).re ≠ 0 := fun t hre ↦
    ha_ne t (Complex.ext hre (ha_im t))
  by_cases h0 : 0 < (a 0).re
  · have hpos : ∀ t : UnitAddCircle, 0 < (a t).re := by
      intro t
      by_contra! hle
      have hlt : (a t).re < 0 := lt_of_le_of_ne hle (hre_ne t)
      have hre_cont : Continuous fun x : UnitAddCircle ↦ (a x).re :=
        Complex.continuous_re.comp a.continuous
      obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value₂
        (Set.mem_univ t) (Set.mem_univ (0 : UnitAddCircle))
        hre_cont.continuousOn continuousOn_const hlt.le h0.le
      exact hre_ne c hc
    have hlog : HasContinuousLogOn (fun x ↦ a x / AddCircle.fourier 0 x) Set.univ := by
      refine hasContinuousLogOn_of_mapsTo_slitPlane
        (a.continuous.continuousOn.div (AddCircle.fourier 0).continuous.continuousOn
          fun _ _ ↦ fourier_apply_ne_zero 0 _)
        fun t _ ↦ ?_
      rw [AddCircle.fourier_zero, div_one]
      exact Or.inl (hpos t)
    exact (circleWindingNumber_eq_iff ha_ne).mpr hlog
  · have h0' : (a 0).re < 0 := lt_of_le_of_ne (not_lt.mp h0) (hre_ne 0)
    have hneg : ∀ t : UnitAddCircle, (a t).re < 0 := by
      intro t
      by_contra! hle
      have hgt : 0 < (a t).re := lt_of_le_of_ne hle (hre_ne t).symm
      have hre_cont : Continuous fun x : UnitAddCircle ↦ (a x).re :=
        Complex.continuous_re.comp a.continuous
      obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value₂
        (Set.mem_univ (0 : UnitAddCircle)) (Set.mem_univ t)
        hre_cont.continuousOn continuousOn_const h0'.le hgt.le
      exact hre_ne c hc
    have hna_ne : ∀ t : UnitAddCircle, (-a) t ≠ 0 := fun t ↦ neg_ne_zero.mpr (ha_ne t)
    have hlog : HasContinuousLogOn (fun x ↦ (-a) x / AddCircle.fourier 0 x) Set.univ := by
      refine hasContinuousLogOn_of_mapsTo_slitPlane
        ((-a).continuous.continuousOn.div (AddCircle.fourier 0).continuous.continuousOn
          fun _ _ ↦ fourier_apply_ne_zero 0 _)
        fun t _ ↦ ?_
      exact Or.inl (by simp [hneg t])
    have hwna : circleWindingNumber (-a) = 0 := (circleWindingNumber_eq_iff hna_ne).mpr hlog
    have hna_mul : -a = ContinuousMap.const UnitAddCircle (-1 : ℂ) * a := by
      ext t; simp
    rw [hna_mul, circleWindingNumber_mul (fun _ ↦ by norm_num) ha_ne,
      circleWindingNumber_const (by norm_num), zero_add] at hwna
    exact hwna

/-- For every continuous Hermitian matrix symbol `A` with `∀ t, (A t).det ≠ 0`, both the winding
number `circleWindingNumber (detContinuousMap A)` and the Fredholm index of
`continuousBlockToeplitz A` vanish. -/
theorem index_continuousBlockToeplitz_eq_zero_of_isHermitian {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hHerm : ∀ t : UnitAddCircle, (A t).IsHermitian)
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    circleWindingNumber (detContinuousMap A) = 0 ∧ (continuousBlockToeplitz A).index = 0 := by
  have him : ∀ t : UnitAddCircle, (detContinuousMap A t).im = 0 := fun t ↦ by
    have hdet_conj : star (A t).det = (A t).det := by
      calc star (A t).det = ((A t)ᴴ).det := (Matrix.det_conjTranspose (A t)).symm
        _ = (A t).det := by rw [(hHerm t).eq]
    exact Complex.conj_eq_iff_im.mp hdet_conj
  have hw : circleWindingNumber (detContinuousMap A) = 0 :=
    circleWindingNumber_eq_zero_of_im_eq_zero hA him
  refine ⟨hw, ?_⟩
  rw [index_continuousBlockToeplitz hA, hw, neg_zero]

end SmoothWinding

section Witnesses

/-- Non-vacuity witness 1: a `2 × 2` diagonal continuous matrix symbol `diag(e₁, 1)` has
nowhere-vanishing determinant, determinant winding `1`, and Fredholm index `-1`. -/
private theorem exists_continuousBlockToeplitz_fredholm_nontrivial :
    ∃ A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t : UnitAddCircle, (A t).det ≠ 0) ∧
        (continuousBlockToeplitz A).IsFredholm ∧
        circleWindingNumber (detContinuousMap A) = 1 ∧
        (continuousBlockToeplitz A).index = -1 := by
  let A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
    ofMatrixContinuousMap (Matrix.of ![![AddCircle.fourier (T := 1) 1, 0], ![0, 1]])
  have hdet (t : UnitAddCircle) : (A t).det = AddCircle.fourier (T := 1) 1 t := by
    simp [A, Matrix.det_fin_two]
  have hAne (t : UnitAddCircle) : (A t).det ≠ 0 := by
    rw [hdet]; exact fourier_apply_ne_zero 1 t
  have hdet_eq : detContinuousMap A = AddCircle.fourier (T := 1) 1 := by ext t; exact hdet t
  refine ⟨A, hAne, isFredholm_continuousBlockToeplitz_iff.mpr hAne, ?_, ?_⟩
  · rw [hdet_eq, circleWindingNumber_fourier]
  · rw [index_continuousBlockToeplitz hAne, hdet_eq, circleWindingNumber_fourier]

/-- Non-vacuity witness 2: a `2 × 2` non-constant Hermitian symbol `[[0, e_{-1}], [e_1, 0]]`
satisfies `∀ t, (A t).det ≠ 0`, `circleWindingNumber (detContinuousMap A) = 0`, and
`(continuousBlockToeplitz A).index = 0`. -/
private theorem exists_continuousBlockToeplitz_hermitian_index_zero :
    ∃ A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t : UnitAddCircle, (A t).IsHermitian) ∧
        (∀ t : UnitAddCircle, (A t).det ≠ 0) ∧
        circleWindingNumber (detContinuousMap A) = 0 ∧
        (continuousBlockToeplitz A).index = 0 := by
  let A : C(UnitAddCircle, Matrix (Fin 2) (Fin 2) ℂ) :=
    ofMatrixContinuousMap (Matrix.of ![![0, AddCircle.fourier (T :=
        1) (-1)], ![AddCircle.fourier (T := 1) 1, 0]])
  have hE (t : UnitAddCircle) :
      A t 0 0 = 0 ∧ A t 1 1 = 0 ∧
      A t 0 1 = AddCircle.fourier (T := 1) (-1) t ∧ A t 1 0 = AddCircle.fourier (T := 1) 1 t :=
    ⟨by simp [A], by simp [A], by simp [A], by simp [A]⟩
  have hHerm (t : UnitAddCircle) : (A t).IsHermitian := by
    obtain ⟨h00, h11, h01, h10⟩ := hE t
    ext i j; revert i j
    rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    simp only [Matrix.conjTranspose_apply]
    refine ⟨⟨by simp [h00], ?_⟩, ⟨?_, by simp [h11]⟩⟩
    · rw [h10, h01, AddCircle.fourier_neg, Complex.star_def]
    · rw [h01, h10, AddCircle.fourier_neg, ← Complex.star_def, star_star]
  have hAne (t : UnitAddCircle) : (A t).det ≠ 0 := by
    obtain ⟨h00, h11, h01, h10⟩ := hE t
    have hdet : (A t).det = -1 := by
      rw [Matrix.det_fin_two, h00, h11, h01, h10, zero_mul, zero_sub, ← AddCircle.fourier_add]; simp
    rw [hdet]; norm_num
  exact ⟨A, hHerm, hAne, index_continuousBlockToeplitz_eq_zero_of_isHermitian hHerm hAne⟩

end Witnesses

end PaperLib.BlockToeplitz
end
end
