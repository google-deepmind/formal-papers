module

public import PaperLib.Probability.RandomMatrix.ComplexHouseholderChart

import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Fréchet Derivative and Jacobian of the Complex Householder--Stereographic Chart

In Lean with standard axioms, this module computes the Fréchet derivative and exact real Jacobian
`((B - λ I_m).det.re)² * (1 + ∑ ‖y_j‖²)^{-(m + 1)}` of the complex Householder--stereographic
chart `cHouseChart ∘ (hermSplitEquiv m).symm` constructed in `ComplexHouseholderChart`.

## Main declarations

* `ProbabilityTheory.hasFDerivAt_cHouseChart_det`: Fréchet differentiability and exact real
  Jacobian determinant of `cHouseChart ∘ (hermSplitEquiv m).symm`.

## References

* Anna Yesypenko, *Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices*,
  arXiv:2610.04574 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

private abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private abbrev Herm (n : ℕ) := selfAdjoint.submodule ℝ (CMat n)

open scoped Matrix.Norms.Elementwise in
private lemma hasFDerivAt_cMatMul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → CMat n} {f' g' : E →L[ℝ] CMat n} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun z ↦ f z * g z) (LinearMap.toContinuousLinearMap
      ({ toFun := fun v ↦ f' v * g x + f x * g' v
         map_add' := fun _ _ ↦ by simp [Matrix.add_mul, Matrix.mul_add]; abel
         map_smul' := fun _ _ ↦ by simp [map_smul, smul_add] } : E →ₗ[ℝ] CMat n)) x := by
  have hentry (i j : Fin n) :
      ∃ Mij : E →L[ℝ] ℂ, HasFDerivAt (fun z ↦ (f z * g z) i j) Mij x ∧
        ∀ v, Mij v = (f' v * g x + f x * g' v) i j := by
    have hterm (k : Fin n) :
        ∃ Tk : E →L[ℝ] ℂ, HasFDerivAt (fun z ↦ f z i k * g z k j) Tk x ∧
          ∀ v, Tk v = f' v i k * g x k j + f x i k * g' v k j := by
      let pi_ik : CMat n →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℂ) i)
      let pi_kj : CMat n →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℂ) k)
      have hf_ik : HasFDerivAt (fun z ↦ f z i k) (pi_ik.comp f') x := pi_ik.hasFDerivAt.comp x hf
      have hg_kj : HasFDerivAt (fun z ↦ g z k j) (pi_kj.comp g') x := pi_kj.hasFDerivAt.comp x hg
      refine ⟨_, hf_ik.mul hg_kj, fun v ↦ ?_⟩
      change f x i k * g' v k j + g x k j * f' v i k = f' v i k * g x k j + f x i k * g' v k j
      ring
    choose Tfn hTfderiv hTapp using hterm
    refine ⟨∑ k : Fin n, Tfn k,
      (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hTfderiv k).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by change (f z * g z) i j = _; rw [Matrix.mul_apply]),
      fun v ↦ by simp [hTapp, Matrix.mul_apply, Finset.sum_add_distrib]⟩
  choose Mfn hMfderiv hMapp using hentry
  exact (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ hMfderiv i j).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ Matrix.ext fun i j ↦ by
      change (Mfn i j) v = (f' v * g x + f x * g' v) i j; exact hMapp i j v)

open scoped Matrix.Norms.Elementwise in
private lemma hasFDerivAt_cHouseRefl {m : ℕ} (y : Fin m → ℂ) :
    ∃ dQ : (Fin m → ℂ) →L[ℝ] CMat (m + 1), HasFDerivAt (cHouseRefl (m := m)) dQ y ∧
      (∀ h : Fin m → ℂ, (dQ h)ᴴ = dQ h) ∧
      (∀ h : Fin m → ℂ, cHouseRefl y * dQ h + dQ h * cHouseRefl y = 0) ∧
      (∀ (h : Fin m → ℂ) (k : Fin m), (cHouseRefl y * dQ h) k.succ 0 =
        -(((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) : ℂ))⁻¹ *
          (h k - (star y ⬝ᵥ h) /
            ((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) *
              (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) + 1) : ℝ) : ℂ) * y k))) := by
  set s := ∑ j : Fin m, Complex.normSq (y j)
  set r := Real.sqrt (1 + s)
  have h1s : 0 < 1 + s := by
    have : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _; linarith
  have hr : 0 < r := Real.sqrt_pos.mpr h1s
  have hr1 : 0 < r + 1 := by linarith
  have hr2 : r ^ 2 = 1 + s := Real.sq_sqrt h1s.le
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr1c : ((r + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1.ne'
  let dNormSq (j : Fin m) : (Fin m → ℂ) →L[ℝ] ℝ :=
    (2 * (y j).re) • (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) +
    (2 * (y j).im) • (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) j))
  have hdNormSq_fderiv (j : Fin m) :
      HasFDerivAt (fun z : Fin m → ℂ ↦ Complex.normSq (z j)) (dNormSq j) y := by
    have hproj : HasFDerivAt (fun z : Fin m → ℂ ↦ z j)
        (ContinuousLinearMap.proj (R := ℝ) j) y := hasFDerivAt_apply j y
    have hre : HasFDerivAt (fun z : Fin m → ℂ ↦ (z j).re)
        (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) y :=
      Complex.reCLM.hasFDerivAt.comp y hproj
    have him : HasFDerivAt (fun z : Fin m → ℂ ↦ (z j).im)
        (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) j)) y :=
      Complex.imCLM.hasFDerivAt.comp y hproj
    exact (((hre.mul hre).add (him.mul him)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ Complex.normSq_apply (z j))).congr_fderiv
      (by ext h; simp [dNormSq]; ring)
  let dg : (Fin m → ℂ) →L[ℝ] ℝ := ∑ j : Fin m, dNormSq j
  have hdg_apply : ∀ h : Fin m → ℂ, dg h = 2 * (star y ⬝ᵥ h).re := fun h ↦ by
    simp only [dg, dNormSq, FunLike.coe_sum, Finset.sum_apply,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, neg_mul, sub_neg_eq_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg : HasFDerivAt (fun z : Fin m → ℂ ↦ 1 + ∑ j : Fin m, Complex.normSq (z j)) dg y := by
    have hsum : HasFDerivAt (fun z : Fin m → ℂ ↦ ∑ j : Fin m, Complex.normSq (z j)) dg y :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hdNormSq_fderiv j).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ((hasFDerivAt_const (1 : ℝ) y).add hsum).congr_fderiv (zero_add dg)
  let dr : (Fin m → ℂ) →L[ℝ] ℝ := (1 / (2 * r)) • dg
  have hdr_apply : ∀ h : Fin m → ℂ, dr h = (star y ⬝ᵥ h).re / r := fun h ↦ by
    simp only [dr, smul_apply, smul_eq_mul, hdg_apply]; field_simp [hr.ne']
  have hr_deriv : HasFDerivAt (fun z : Fin m → ℂ ↦
      Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j))) dr y := hg.sqrt h1s.ne'
  have hrinv_real : HasFDerivAt (fun z : Fin m → ℂ ↦
      (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)))⁻¹) ((-(r ^ 2)⁻¹) • dr) y :=
    (hasDerivAt_inv hr.ne').comp_hasFDerivAt y hr_deriv
  let drinvC : (Fin m → ℂ) →L[ℝ] ℂ := Complex.ofRealCLM.comp ((-(r ^ 2)⁻¹) • dr)
  have hrinvC : HasFDerivAt (fun z : Fin m → ℂ ↦
      ((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) : ℂ))⁻¹) drinvC y :=
    (Complex.ofRealCLM.hasFDerivAt.comp y hrinv_real).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp)
  have hrr1 : HasFDerivAt (fun z : Fin m → ℂ ↦
        Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) *
          (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) + 1))
      ((2 * r + 1) • dr) y :=
    (hr_deriv.mul (hr_deriv.add (hasFDerivAt_const (1 : ℝ) y))).congr_fderiv
      (by ext v; simp [dr]; ring)
  have hrr1_inv_real : HasFDerivAt (fun z : Fin m → ℂ ↦
        (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) *
          (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) + 1))⁻¹)
      ((-((r * (r + 1)) ^ 2)⁻¹ * (2 * r + 1)) • dr) y :=
    ((hasDerivAt_inv (mul_pos hr hr1).ne').comp_hasFDerivAt y hrr1).congr_fderiv
      (by ext v; simp [dr]; ring)
  let drr1C : (Fin m → ℂ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((-((r * (r + 1)) ^ 2)⁻¹ * (2 * r + 1)) • dr)
  have hrr1C : HasFDerivAt (fun z : Fin m → ℂ ↦
        (((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) *
          (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) + 1) : ℝ) : ℂ))⁻¹) drr1C y :=
    (Complex.ofRealCLM.hasFDerivAt.comp y hrr1_inv_real).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp)
  let projC (k : Fin m) : (Fin m → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) k
  let conjProjC (l : Fin m) : (Fin m → ℂ) →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (projC l)
  have hdiv_col (k : Fin m) :
      ∃ dk : (Fin m → ℂ) →L[ℝ] ℂ,
        HasFDerivAt (fun z : Fin m → ℂ ↦
          -(z k / (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) : ℂ))) dk y ∧
        ∀ h, dk h = -(h k / (r : ℂ) - (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) * y k) := by
    refine ⟨_, (((projC k).hasFDerivAt.mul hrinvC).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv, projC]), fun h ↦ ?_⟩
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, drinvC,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, hdr_apply, projC,
      ContinuousLinearMap.proj_apply,
      show Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) = r from rfl]
    push_cast; field_simp [hrc]; ring
  have hdiv_row (l : Fin m) :
      ∃ dl : (Fin m → ℂ) →L[ℝ] ℂ,
        HasFDerivAt (fun z : Fin m → ℂ ↦
          -(star (z l) / (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) : ℂ))) dl y ∧
        ∀ h, dl h = star (-(h l / (r : ℂ) - (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) * y l)) := by
    refine ⟨_, (((conjProjC l).hasFDerivAt.mul hrinvC).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv, conjProjC, projC]),
      fun h ↦ ?_⟩
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, drinvC,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, hdr_apply, conjProjC, projC,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
      map_neg, map_sub, map_div₀, map_mul, Complex.star_def, Complex.conj_ofReal,
      show Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) = r from rfl]
    push_cast; field_simp [hrc]; ring
  have hblk (k l : Fin m) :
      ∃ dkl : (Fin m → ℂ) →L[ℝ] ℂ,
        HasFDerivAt (fun z : Fin m → ℂ ↦ (if k = l then (1 : ℂ) else 0) -
          z k * star (z l) / (((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) *
            (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (z j)) + 1) : ℝ) : ℂ))) dkl y ∧
        ∀ h, dkl h = -((y k * star (h l) + h k * star (y l)) / ((r * (r + 1) : ℝ) : ℂ) +
          y k * star (y l) *
            (((-((r * (r + 1)) ^ 2)⁻¹ * (2 * r + 1) * ((star y ⬝ᵥ h).re / r)) : ℝ) : ℂ)) := by
    have hprod := ((projC k).hasFDerivAt.mul (conjProjC l).hasFDerivAt).mul hrr1C
    refine ⟨_, ((hasFDerivAt_const (if k = l then (1 : ℂ) else 0) y).sub hprod)
      |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv, projC, conjProjC]),
      fun h ↦ ?_⟩
    change 0 - ((projC k y * conjProjC l y) * drr1C h +
        (((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) *
          (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) + 1) : ℝ) : ℂ))⁻¹ *
          (projC k y * conjProjC l h + conjProjC l y * projC k h)) = _
    simp only [zero_sub, drr1C, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_apply, smul_eq_mul, hdr_apply, projC, conjProjC, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.proj_apply, Complex.star_def,
      show Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) = r from rfl]
    push_cast; field_simp [hrc, hr1c]; ring
  choose dCol hdCol_fderiv hdCol_app using hdiv_col
  choose dRow hdRow_fderiv hdRow_app using hdiv_row
  choose dBlk hdBlk_fderiv hdBlk_app using hblk
  let dQ_entry : Fin (m + 1) → Fin (m + 1) → (Fin m → ℂ) →L[ℝ] ℂ := fun i j ↦
    Fin.cases (Fin.cases (-drinvC) dRow j)
      (fun k ↦ Fin.cases (dCol k) (fun l ↦ dBlk k l) j) i
  let dQ : (Fin m → ℂ) →L[ℝ] CMat (m + 1) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ dQ_entry i j
  have hdQ : HasFDerivAt (cHouseRefl (m := m)) dQ y :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      Fin.cases
        (Fin.cases
          (hrinvC.neg.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ cHouseRefl_zero_zero z))
          (fun l ↦ (hdRow_fderiv l).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ cHouseRefl_zero_succ z l)) j)
        (fun k ↦ Fin.cases
          ((hdCol_fderiv k).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ cHouseRefl_succ_zero z k))
          (fun l ↦ (hdBlk_fderiv k l).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦ cHouseRefl_succ_succ z k l)) j) i
  have hdQ_herm : ∀ h : Fin m → ℂ, (dQ h)ᴴ = dQ h := fun h ↦ Matrix.ext fun i j ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
    · change star ((-drinvC) h) = (-drinvC) h
      simp [drinvC]
    · change star (dCol l h) = dRow l h
      rw [hdRow_app l h, hdCol_app l h]
    · change star (dRow k h) = dCol k h
      rw [hdRow_app k h, hdCol_app k h, star_star]
    · change star (dBlk l k h) = dBlk k l h
      rw [hdBlk_app l k h, hdBlk_app k l h]
      simp only [map_neg, map_add, map_div₀, map_mul, Complex.star_def,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
      ring
  have hdQ_skew : ∀ h : Fin m → ℂ, cHouseRefl y * dQ h + dQ h * cHouseRefl y = 0 := fun h ↦ by
    have hconst : HasFDerivAt (fun z : Fin m → ℂ ↦ cHouseRefl z * cHouseRefl z)
        (0 : (Fin m → ℂ) →L[ℝ] CMat (m + 1)) y := by
      rw [show (fun z : Fin m → ℂ ↦ cHouseRefl z * cHouseRefl z) = fun _ ↦ 1 from
        funext cHouseRefl_mul_self]
      exact hasFDerivAt_const _ _
    have hu := congrArg (fun L ↦ L h) ((hasFDerivAt_cMatMul hdQ hdQ).unique hconst)
    change dQ h * cHouseRefl y + cHouseRefl y * dQ h = 0 at hu
    rwa [add_comm (dQ h * cHouseRefl y)] at hu
  have hcol : ∀ (h : Fin m → ℂ) (k : Fin m), (cHouseRefl y * dQ h) k.succ 0 =
      -((r : ℂ)⁻¹ * (h k - (star y ⬝ᵥ h) / ((r * (r + 1) : ℝ) : ℂ) * y k)) := fun h k ↦ by
    have hdQ0 : dQ h 0 0 = (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) := by
      change (-drinvC) h = _
      simp only [neg_apply, drinvC, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_apply, smul_eq_mul, hdr_apply]
      push_cast; field_simp [hrc]
    have hdQs : ∀ a : Fin m, dQ h a.succ 0 =
        -(h a / (r : ℂ) - (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) * y a) := fun a ↦ hdCol_app a h
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, cHouseRefl_succ_zero, cHouseRefl_succ_succ,
      hdQ0, hdQs]
    change -(y k / (r : ℂ)) * (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) +
        ∑ a : Fin m,
          ((if k = a then (1 : ℂ) else 0) - y k * star (y a) / ((r * (r + 1) : ℝ) : ℂ)) *
            -(h a / (r : ℂ) - (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) * y a) = _
    set tR : ℂ := ((star y ⬝ᵥ h).re : ℂ)
    set yh : ℂ := star y ⬝ᵥ h
    have hsum : ∑ a : Fin m,
          ((if k = a then (1 : ℂ) else 0) - y k * star (y a) / ((r * (r + 1) : ℝ) : ℂ)) *
            -(h a / (r : ℂ) - (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) * y a) =
        -(h k / (r : ℂ) - tR / (r : ℂ) ^ 3 * y k) +
          yh * (y k / ((r : ℂ) ^ 2 * ((r + 1 : ℝ) : ℂ))) -
          (s : ℂ) * (tR * y k / ((r : ℂ) ^ 4 * ((r + 1 : ℝ) : ℂ))) := by
      have hterm : ∀ a : Fin m,
          ((if k = a then (1 : ℂ) else 0) - y k * star (y a) / ((r * (r + 1) : ℝ) : ℂ)) *
            -(h a / (r : ℂ) - (((star y ⬝ᵥ h).re / r ^ 3 : ℝ) : ℂ) * y a) =
          (if k = a then -(h a / (r : ℂ) - tR / (r : ℂ) ^ 3 * y a) else 0) +
            (star (y a) * h a) * (y k / ((r : ℂ) ^ 2 * ((r + 1 : ℝ) : ℂ))) -
            ((Complex.normSq (y a) : ℝ) : ℂ) *
              (tR * y k / ((r : ℂ) ^ 4 * ((r + 1 : ℝ) : ℂ))) := fun a ↦ by
        have hya : star (y a) * y a = (Complex.normSq (y a) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        simp only [tR, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul]
        by_cases hka : k = a
        · subst hka; simp only [ite_true]
          calc (1 - y k * star (y k) / ((r : ℂ) * ((r + 1 : ℝ) : ℂ))) *
                -(h k / (r : ℂ) - ((star y ⬝ᵥ h).re : ℂ) / (r : ℂ) ^ 3 * y k)
              = -(h k / (r : ℂ) - ((star y ⬝ᵥ h).re : ℂ) / (r : ℂ) ^ 3 * y k) +
                (star (y k) * h k) * (y k / ((r : ℂ) ^ 2 * ((r + 1 : ℝ) : ℂ))) -
                (star (y k) * y k) *
                  (((star y ⬝ᵥ h).re : ℂ) * y k / ((r : ℂ) ^ 4 * ((r + 1 : ℝ) : ℂ))) := by
                  field_simp [hrc, hr1c]; ring
            _ = _ := by rw [hya]
        · simp only [hka, ite_false, zero_sub, zero_add]
          calc -(y k * star (y a) / ((r : ℂ) * ((r + 1 : ℝ) : ℂ))) *
                -(h a / (r : ℂ) - ((star y ⬝ᵥ h).re : ℂ) / (r : ℂ) ^ 3 * y a)
              = (star (y a) * h a) * (y k / ((r : ℂ) ^ 2 * ((r + 1 : ℝ) : ℂ))) -
                (star (y a) * y a) *
                  (((star y ⬝ᵥ h).re : ℂ) * y k / ((r : ℂ) ^ 4 * ((r + 1 : ℝ) : ℂ))) := by
                  field_simp [hrc, hr1c]
            _ = _ := by rw [hya]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, ← Finset.sum_mul]
      rw [show (∑ a : Fin m, star (y a) * h a) = yh from rfl,
        show (∑ a : Fin m, (Complex.normSq (y a) : ℂ)) = (s : ℂ) by simp [s]]
    rw [hsum, show (s : ℂ) = (r : ℂ) ^ 2 - 1 by exact_mod_cast (by linarith : s = r ^ 2 - 1)]
    push_cast; field_simp [hrc, hr1c]; ring
  exact ⟨dQ, hdQ, hdQ_herm, hdQ_skew, hcol⟩

private lemma det_cStereographicMatrix {m : ℕ} (y : Fin m → ℂ) :
    Complex.normSq ((Matrix.of fun k l : Fin m ↦
        -((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) : ℂ))⁻¹ *
          ((if k = l then (1 : ℂ) else 0) - y k * star (y l) /
            ((Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) *
              (Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j)) + 1) : ℝ) : ℂ))).det) =
      (1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ)) := by
  set s := ∑ j : Fin m, Complex.normSq (y j)
  set r := Real.sqrt (1 + s)
  have h1s : 0 < 1 + s := by
    have : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _; linarith
  have hr : 0 < r := Real.sqrt_pos.mpr h1s
  have hr1 : 0 < r + 1 := by linarith
  have hr2 : r ^ 2 = 1 + s := Real.sq_sqrt h1s.le
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr1c : ((r + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1.ne'
  let A : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun k _ ↦ -(y k / ((r * (r + 1) : ℝ) : ℂ))
  let B : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun _ l ↦ star (y l)
  have hmat : (Matrix.of fun k l : Fin m ↦
        -(r : ℂ)⁻¹ * ((if k = l then (1 : ℂ) else 0) - y k * star (y l) /
          ((r * (r + 1) : ℝ) : ℂ))) = (-(r : ℂ)⁻¹) • (1 + A * B) := by
    ext k l
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      A, B, smul_eq_mul]
    ring
  have hdet1 : (1 + A * B).det = (r : ℂ)⁻¹ := by
    rw [Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, A, B, Matrix.of_apply]
    have hsum : ∑ j : Fin m, star (y j) * -(y j / ((r * (r + 1) : ℝ) : ℂ)) =
        -((s : ℂ) / ((r * (r + 1) : ℝ) : ℂ)) := by
      have hterm : ∀ j : Fin m, star (y j) * -(y j / ((r * (r + 1) : ℝ) : ℂ)) =
          (Complex.normSq (y j) : ℂ) * (-(1 / ((r * (r + 1) : ℝ) : ℂ))) := fun j ↦ by
        rw [Complex.star_def, mul_neg, mul_div_assoc', mul_comm ((starRingEnd ℂ) (y j)) (y j),
          Complex.mul_conj]
        ring
      simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]; ring
    rw [hsum, show (s : ℂ) = (r : ℂ) ^ 2 - 1 by exact_mod_cast (by linarith : s = r ^ 2 - 1)]
    push_cast; field_simp [hrc, hr1c]; ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin, hdet1, map_mul, map_pow, Complex.normSq_neg,
    ← Complex.ofReal_inv, Complex.normSq_ofReal, ← sq, ← pow_mul, ← pow_add,
    show 2 * m + 2 = 2 * (m + 1) by ring, inv_pow,
    show r ^ (2 * (m + 1)) = (1 + s) ^ (m + 1) by rw [pow_mul, hr2],
    ← Real.rpow_natCast, ← Real.rpow_neg h1s.le]
  congr 1; push_cast; ring

/-- At every point of `cHouseDomain m`, the chart `cHouseChart ∘ (hermSplitEquiv m).symm` is
Fréchet differentiable with real Jacobian determinant
`((B - λ I_m).det.re)² * (1 + ∑ ‖y_j‖²)^{-(m + 1)}`. -/
theorem hasFDerivAt_cHouseChart_det {m : ℕ}
    (p : ℝ × (Fin m → ℂ) × selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ))
    (hp : p ∈ cHouseDomain m) :
    ∃ D : selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) →L[ℝ]
        selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
      HasFDerivAt (cHouseChart ∘ (hermSplitEquiv m).symm) D (hermSplitEquiv m p) ∧
      |D.det| = (((p.2.2 : Matrix (Fin m) (Fin m) ℂ) - (p.1 : ℂ) • 1).det.re) ^ 2 *
        (1 + ∑ j : Fin m, Complex.normSq (p.2.1 j)) ^ (-(m + 1 : ℝ)) := by
  rcases p with ⟨lam, y, B⟩
  obtain ⟨dQ, hdQ, hdQ_herm, hdQ_skew, hdQ_col⟩ := hasFDerivAt_cHouseRefl y
  set Q := cHouseRefl y
  have hQ2 : Q * Q = 1 := cHouseRefl_mul_self y
  have hQh : Qᴴ = Q := cHouseRefl_conjTranspose y
  set M : CMat (m + 1) := (diagBlockHerm lam B).val
  have hM_herm : Mᴴ = M := (isHermitian_coe_herm (diagBlockHerm lam B)).eq
  let comm : (Fin m → ℂ) →ₗ[ℝ] Herm (m + 1) :=
    { toFun := fun h ↦ ⟨Q * dQ h * M - M * (Q * dQ h), by
        change (Q * dQ h * M - M * (Q * dQ h))ᴴ = _
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hM_herm, hdQ_herm h, hQh]
        rw [eq_neg_of_add_eq_zero_right (hdQ_skew h), Matrix.mul_neg, Matrix.neg_mul,
          sub_neg_eq_add, neg_add_eq_sub, Matrix.mul_assoc]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [map_add, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [map_smul, smul_sub] }
  let diagLin : (ℝ × (Fin m → ℂ) × Herm m) →ₗ[ℝ] Herm (m + 1) :=
    { toFun := fun q ↦ diagBlockHerm q.1 q.2.2
      map_add' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
      map_smul' := fun _ _ ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;>
          simp [Complex.real_smul] }
  let Tlin : (ℝ × (Fin m → ℂ) × Herm m) →ₗ[ℝ] Herm (m + 1) :=
    diagLin + comm.comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  let D : Herm (m + 1) →L[ℝ] Herm (m + 1) := ((hermitianCongruenceLinearMap Q).comp
    (Tlin.comp (hermSplitEquiv m).symm.toLinearMap)).toContinuousLinearMap
  have hD_fderiv : HasFDerivAt (cHouseChart ∘ (hermSplitEquiv m).symm) D
      (hermSplitEquiv m (lam, y, B)) := by
    suffices hphi : HasFDerivAt (cHouseChart (m := m))
        ((hermitianCongruenceLinearMap Q).comp Tlin).toContinuousLinearMap (lam, y, B) by
      have hphi' : HasFDerivAt (cHouseChart (m := m))
          ((hermitianCongruenceLinearMap Q).comp Tlin).toContinuousLinearMap
          ((hermSplitEquiv m).symm (hermSplitEquiv m (lam, y, B))) := by
        rwa [ContinuousLinearEquiv.symm_apply_apply]
      exact (hphi'.comp (hermSplitEquiv m (lam, y, B))
        (hermSplitEquiv m).symm.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun A ↦ by simp [D])
    open scoped Matrix.Norms.Elementwise in
    have hQMQ : HasFDerivAt (fun q : ℝ × (Fin m → ℂ) × Herm m ↦
        cHouseRefl q.2.1 * (diagBlockHerm q.1 q.2.2).val * cHouseRefl q.2.1)
        ((Herm (m + 1)).subtypeL.comp
          ((hermitianCongruenceLinearMap Q).comp Tlin).toContinuousLinearMap)
        (lam, y, B) := by
      let projY : (ℝ × (Fin m → ℂ) × Herm m) →L[ℝ] (Fin m → ℂ) :=
        (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
      have hQp : HasFDerivAt (cHouseRefl (m := m) ∘ projY) (dQ.comp projY) (lam, y, B) :=
        hdQ.comp (lam, y, B) projY.hasFDerivAt
      refine (hasFDerivAt_cMatMul (hasFDerivAt_cMatMul hQp
        ((Herm (m + 1)).subtypeL.comp diagLin.toContinuousLinearMap).hasFDerivAt) hQp).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      have hskew : dQ v.2.1 * Q = -(Q * dQ v.2.1) := eq_neg_of_add_eq_zero_right (hdQ_skew v.2.1)
      have hterm : Q * (Q * dQ v.2.1 * M - M * (Q * dQ v.2.1)) * Q =
          dQ v.2.1 * M * Q + Q * M * dQ v.2.1 := by
        have h1 : Q * (Q * dQ v.2.1 * M) * Q = dQ v.2.1 * M * Q := by
          rw [← Matrix.mul_assoc Q (Q * dQ v.2.1), ← Matrix.mul_assoc Q Q, hQ2, Matrix.one_mul]
        have h2 : Q * (M * (Q * dQ v.2.1)) * Q = -(Q * M * dQ v.2.1) := by
          calc Q * (M * (Q * dQ v.2.1)) * Q = Q * M * (Q * (dQ v.2.1 * Q)) := by
                simp only [Matrix.mul_assoc]
            _ = -(Q * M * (Q * Q * dQ v.2.1)) := by
                rw [hskew]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
            _ = -(Q * M * dQ v.2.1) := by rw [hQ2, Matrix.one_mul]
        rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_neg_eq_add]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply, Function.comp_apply, projY, diagLin, Tlin, comm,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_fst, LinearMap.coe_snd,
        coe_hermitianCongruenceLinearMap_apply, Submodule.coe_add]
      change (dQ v.2.1 * M + Q * (diagBlockHerm v.1 v.2.2).val) * Q + Q * M * dQ v.2.1 =
        Q * ((diagBlockHerm v.1 v.2.2).val + (Q * dQ v.2.1 * M - M * (Q * dQ v.2.1))) * Qᴴ
      rw [hQh, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hterm]; abel
    let projH : CMat (m + 1) →L[ℝ] Herm (m + 1) := selfAdjointPartL ℝ (CMat (m + 1))
    have hprojH : ∀ X : Herm (m + 1), projH (X : CMat (m + 1)) = X := fun X ↦
      Subtype.ext (IsSelfAdjoint.coe_selfAdjointPart_apply ℝ X.property)
    have hback := projH.hasFDerivAt.comp (lam, y, B) hQMQ
    rw [show (⇑projH ∘ fun q : ℝ × (Fin m → ℂ) × Herm m ↦ cHouseRefl q.2.1 *
        (diagBlockHerm q.1 q.2.2).val * cHouseRefl q.2.1) = cHouseChart from funext fun q ↦
      by simp only [Function.comp_apply, ← coe_cHouseChart q, hprojH]] at hback
    exact hback.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ hprojH _)
  have hD_det : |D.det| = (((B : CMat m) - (lam : ℂ) • 1).det.re) ^ 2 *
      (1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ)) := by
    have hD_lin : D.toLinearMap = (hermitianCongruenceLinearMap Q).comp
        ((hermSplitEquiv m).toLinearMap.comp (((hermSplitEquiv m).symm.toLinearMap.comp Tlin).comp
          (hermSplitEquiv m).symm.toLinearMap)) := by ext A; simp [D]
    have hconj : LinearMap.det ((hermSplitEquiv m).toLinearMap.comp
        (((hermSplitEquiv m).symm.toLinearMap.comp Tlin).comp
          (hermSplitEquiv m).symm.toLinearMap)) =
        LinearMap.det ((hermSplitEquiv m).symm.toLinearMap.comp Tlin) :=
      LinearMap.det_conj _ (hermSplitEquiv m).toLinearEquiv
    have hQdet : |LinearMap.det (hermitianCongruenceLinearMap Q)| = 1 :=
      det_hermitianCongruence_unitary (cHouseRefl_mul_conjTranspose y)
    rw [ContinuousLinearMap.det, hD_lin, LinearMap.det_comp, abs_mul, hQdet, one_mul, hconj]
    let F : Module.End ℝ (ℝ × (Fin m → ℂ) × Herm m) :=
      (hermSplitEquiv m).symm.toLinearMap.comp Tlin
    set r := Real.sqrt (1 + ∑ j : Fin m, Complex.normSq (y j))
    let Lmat : CMat m := Matrix.of fun k l ↦
      -(r : ℂ)⁻¹ * ((if k = l then (1 : ℂ) else 0) - y k * star (y l) / ((r * (r + 1) : ℝ) : ℂ))
    let Smat : CMat m := (B : CMat m) - (lam : ℂ) • 1
    have hF1 : ∀ v, (F v).1 = v.1 := fun ⟨dlam, h, dB⟩ ↦ by
      have hcomm00 : ((comm h : Herm (m + 1)) : CMat (m + 1)) 0 0 = 0 := by
        simp only [comm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_succ, M, coe_diagBlockHerm_zero_zero, coe_diagBlockHerm_zero_succ,
          coe_diagBlockHerm_succ_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        ring
      simp only [F, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ContinuousLinearEquiv.coe_toLinearEquiv, hermSplitEquiv_symm_fst, Tlin, diagLin,
        LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_fst,
        LinearMap.coe_snd, Submodule.coe_add, Matrix.add_apply, coe_diagBlockHerm_zero_zero,
        hcomm00, add_zero, Complex.ofReal_re]
    have hF2 : ∀ v, (F v).2.1 = (-(Smat * Lmat)) *ᵥ v.2.1 := fun ⟨dlam, h, dB⟩ ↦ by
      ext l
      have hcol_eq : ∀ k : Fin m, (Q * dQ h) k.succ 0 = (Lmat *ᵥ h) k := fun k ↦ by
        rw [hdQ_col h k]
        have hsum1 : ∑ j : Fin m, (r : ℂ)⁻¹ * (if k = j then (1 : ℂ) else 0) * h j =
            (r : ℂ)⁻¹ * h k := by
          simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
        have hsum2 : ∑ j : Fin m, (r : ℂ)⁻¹ * (y k * star (y j) / ((r * (r + 1) : ℝ) : ℂ)) *
              h j = (r : ℂ)⁻¹ * ((star y ⬝ᵥ h) / ((r * (r + 1) : ℝ) : ℂ) * y k) := by
          simp_rw [show ∀ j : Fin m, (r : ℂ)⁻¹ * (y k * star (y j) / ((r * (r + 1) : ℝ) : ℂ)) *
              h j = (star (y j) * h j) * ((r : ℂ)⁻¹ * y k / ((r * (r + 1) : ℝ) : ℂ)) from
              fun _ ↦ by ring, ← Finset.sum_mul]
          rw [show ∑ i : Fin m, star (y i) * h i = star y ⬝ᵥ h from rfl]; ring
        rw [show (Lmat *ᵥ h) k = -(∑ j : Fin m, (r : ℂ)⁻¹ * (if k = j then (1 : ℂ) else 0) * h j -
              ∑ j : Fin m, (r : ℂ)⁻¹ * (y k * star (y j) / ((r * (r + 1) : ℝ) : ℂ)) * h j) by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            simp only [Matrix.mulVec, dotProduct, Lmat, Matrix.of_apply]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum1, hsum2, mul_sub]
      have hcomm_calc : (comm h : CMat (m + 1)) l.succ 0 =
          (lam : ℂ) * (Q * dQ h) l.succ 0 -
            ∑ k : Fin m, (B : CMat m) l k * (Q * dQ h) k.succ 0 := by
        simp only [comm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_succ, M, coe_diagBlockHerm_zero_zero, coe_diagBlockHerm_succ_zero,
          coe_diagBlockHerm_succ_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
          zero_add]
        ring
      rw [show (F (dlam, h, dB)).2.1 l = (comm h : CMat (m + 1)) l.succ 0 by
            simp [F, Tlin, diagLin],
        hcomm_calc]
      simp_rw [hcol_eq]
      rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, show Smat *ᵥ (Lmat *ᵥ h) =
          (B : CMat m) *ᵥ (Lmat *ᵥ h) - (lam : ℂ) • (Lmat *ᵥ h) by
          rw [show Smat = (B : CMat m) - (lam : ℂ) • 1 from rfl, Matrix.sub_mulVec,
            Matrix.smul_mulVec, Matrix.one_mulVec]]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]; ring
    let W : (Fin m → ℂ) →ₗ[ℝ] Herm m :=
      { toFun := fun h ↦ ((hermSplitEquiv m).symm (comm h)).2.2
        map_add' := fun _ _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ by simp [map_smul] }
    let A0 : CMat m := -(Smat * Lmat)
    have hSmat_herm : Smat.IsHermitian :=
      (isHermitian_coe_herm B).sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
    have hSmat_det_im : Smat.det.im = 0 := by
      have hconj := Matrix.det_conjTranspose Smat
      rw [hSmat_herm.eq] at hconj
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    have hSmat_normSq : Complex.normSq Smat.det = (Smat.det.re) ^ 2 := by
      rw [Complex.normSq_apply, hSmat_det_im, mul_zero, add_zero, sq]
    have hA0_det : Complex.normSq A0.det =
        (Smat.det.re) ^ 2 * (1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ)) := by
      rw [show A0 = (-1 : ℂ) • (Smat * Lmat) by simp [A0], Matrix.det_smul, Matrix.det_mul,
        map_mul, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow, one_mul,
        hSmat_normSq, det_cStereographicMatrix]
    have hA0_ne : A0.det ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hA0_det
      have hS_pos : 0 < Smat.det.re := by
        have hp_re := (mem_cHouseDomain_iff.mp hp).2.det_pos
        rw [Complex.pos_iff] at hp_re; exact hp_re.1
      have : 0 < (Smat.det.re) ^ 2 *
          (1 + ∑ j : Fin m, Complex.normSq (y j)) ^ (-(m + 1 : ℝ)) :=
        mul_pos (pow_pos hS_pos 2) (Real.rpow_pos_of_pos (by
          have : 0 ≤ ∑ j : Fin m, Complex.normSq (y j) :=
            Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _; linarith) _)
      linarith
    let D0 : Module.End ℝ (ℝ × (Fin m → ℂ) × Herm m) :=
      LinearMap.prodMap LinearMap.id
        (LinearMap.prodMap (A0.mulVecLin.restrictScalars ℝ) LinearMap.id)
    let U : Module.End ℝ (ℝ × (Fin m → ℂ) × Herm m) :=
      { toFun := fun v ↦ (v.1, v.2.1, v.2.2 + W (A0⁻¹ *ᵥ v.2.1))
        map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, map_add]; abel))
        map_smul' := fun r v ↦ Prod.ext rfl (Prod.ext rfl (by
          have hinv_smul : A0⁻¹ *ᵥ ((r : ℂ) • v.2.1) = (r : ℂ) • (A0⁻¹ *ᵥ v.2.1) :=
            Matrix.mulVec_smul A0⁻¹ (r : ℂ) v.2.1
          change _ + W (A0⁻¹ *ᵥ (r • v.2.1)) = _
          rw [show (r • v.2.1 : Fin m → ℂ) = (r : ℂ) • v.2.1 from
            funext fun _ ↦ Complex.real_smul, hinv_smul,
            show ((r : ℂ) • (A0⁻¹ *ᵥ v.2.1) : Fin m → ℂ) = r • (A0⁻¹ *ᵥ v.2.1) from
            funext fun _ ↦ (Complex.real_smul).symm]
          simp [map_smul, smul_add])) }
    have hF_eq : F = U.comp D0 := LinearMap.ext fun ⟨dlam, h, dB⟩ ↦ by
      refine Prod.ext (hF1 (dlam, h, dB)) (Prod.ext (hF2 (dlam, h, dB)) ?_)
      have hinv : A0⁻¹ *ᵥ (A0 *ᵥ h) = h := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA0_ne),
          Matrix.one_mulVec]
      simpa [U, D0, hinv] using (Subtype.ext <| Matrix.ext fun k l ↦ by
        simp [F, Tlin, diagLin, W] : (F (dlam, h, dB)).2.2 = dB + W h)
    have hU_det : LinearMap.det U = 1 := by
      let E1 := ℝ × (Fin m → ℂ)
      let eProd : (ℝ × (Fin m → ℂ) × Herm m) ≃ₗ[ℝ] (E1 × Herm m) :=
        { toFun := fun v ↦ ((v.1, v.2.1), v.2.2), invFun := fun v ↦ (v.1.1, v.1.2, v.2)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      let b := (Module.Free.chooseBasis ℝ E1).prod (Module.Free.chooseBasis ℝ (Herm m))
      rw [← LinearMap.det_conj U eProd, ← LinearMap.det_toMatrix b]
      set M_U := LinearMap.toMatrix b b (eProd.toLinearMap.comp (U.comp eProd.symm.toLinearMap))
      have hblock : M_U = Matrix.fromBlocks (1 : Matrix _ _ ℝ) 0
          (Matrix.of fun i2 j1 ↦ M_U (Sum.inr i2) (Sum.inl j1)) (1 : Matrix _ _ ℝ) := by
        ext i j; rcases i with i1 | i2 <;> rcases j with j1 | j2
        · simp [M_U, LinearMap.toMatrix_apply, b, eProd, U, Finsupp.single_apply,
            Matrix.one_apply]
        · simp only [M_U, LinearMap.toMatrix_apply, b, Module.Basis.prod_apply,
            Module.Basis.prod_repr_inl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eProd, U,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          change ((Module.Free.chooseBasis ℝ E1).repr 0) i1 = 0; simp
        · simp [Matrix.fromBlocks_apply₂₁]
        · simp [M_U, LinearMap.toMatrix_apply, b, eProd, U, Finsupp.single_apply,
            Matrix.one_apply]
      rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    change |LinearMap.det F| = _
    rw [hF_eq, LinearMap.det_comp, hU_det, one_mul, LinearMap.det_prodMap, LinearMap.det_id,
      one_mul, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      LinearMap.det_restrictScalars_eq_normSq, Matrix.det_mulVecLin, abs_of_nonneg
      (Complex.normSq_nonneg _), hA0_det]
  exact ⟨D, hD_fderiv, hD_det⟩

end ProbabilityTheory
