module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Conic.SelfConcordant
public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Optimization.SelfConcordant.Nesterov
import PaperLib.Optimization.SelfConcordant.Trilinear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Nesterov Lower Bounds and Conic Closure for Self-Concordant Functions

Global lower inequalities, directional average-Hessian curvature bounds, positive linear
combination closure, and a smooth non-quadratic witness for self-concordant functions on
`EuclideanSpace ℝ ι`:

1. **Rational lower bound on Nesterov's auxiliary function**:
   `Conic.sq_div_two_mul_one_add_le_nesterovOmega` proving `t ^ 2 / (2 * (1 + t)) ≤ ω(t)` for
   all `t ≥ 0`.
2. **Global one-dimensional and multivariate Nesterov lower bounds**:
   `Conic.IsSelfConcordant1DOn.le_apply_sub` (`f 0 + t * f' 0 + ω(t * √(f'' 0)) ≤ f t` for
   all `t ≥ 0`), `Optimization.IsSelfConcordant.le_apply_sub`
   (`f x + ⟪∇f x, y - x⟫ + Msc⁻² ω(Msc ‖y - x‖_x) ≤ f y`), and the rational quadratic lower
   bound `Optimization.IsSelfConcordant.sq_hessianLocalNorm_div_two_le_apply_sub` valid for all
   `Msc ≥ 0`.
3. **Directional average-Hessian curvature lower bound**:
   `Optimization.dotProduct_hessianMat_le_of_hasLipschitzGrad` and
   `Optimization.IsSelfConcordant.div_two_mul_one_add_le_inner_averageHessianMat_toEuclideanLin`
   showing `⟪v, ∇²f(x) v⟫ / (1 + 2 Msc √β ‖y - x‖) ≤ ⟪v, averageHessianMat f x y v⟫` under
   global `β`-smoothness and Hessian positive definiteness.
4. **Closure under positive rescaling and positive weighted sums**:
   `Optimization.IsSelfConcordant.smul_div_sqrt`, `Optimization.IsSelfConcordant.sum`, and
   `Optimization.IsSelfConcordant.sum_univ`.
5. **Smooth non-quadratic benchmark witness**: `Optimization.atanIntegral1D`
   (`x ↦ x arctan x - (1 / 2) log (1 + x²)`), which is globally `C^∞`, `1`-smooth, and
   `1`-self-concordant (`Optimization.isSelfConcordant1DOn_atanIntegral1D`) with nonzero
   third derivative, together with a sharpness witness
   `Optimization.not_isSelfConcordant1DOn_quarter_atanIntegral1D`.

## Main declarations

* `Conic.sq_div_two_mul_one_add_le_nesterovOmega`.
* `Conic.IsSelfConcordant1DOn.secondDeriv_ge_div_sq`, `Conic.IsSelfConcordant1DOn.le_apply_sub`.
* `Optimization.IsSelfConcordant.le_apply_sub`,
  `Optimization.IsSelfConcordant.sq_hessianLocalNorm_div_two_le_apply_sub`,
  `Optimization.dotProduct_hessianMat_le_of_hasLipschitzGrad`,
  `Optimization.IsSelfConcordant.div_two_mul_one_add_le_inner_averageHessianMat_toEuclideanLin`.
* `Optimization.IsSelfConcordant.smul_div_sqrt`, `Optimization.IsSelfConcordant.sum`,
  `Optimization.IsSelfConcordant.sum_univ`.
* `Optimization.atanIntegral1D`, `Optimization.hasDerivAt_atanIntegral1D`,
  `Optimization.isSelfConcordant1DOn_atanIntegral1D`,
  `Optimization.not_isSelfConcordant1DOn_quarter_atanIntegral1D`.

## References

* Yonathan Efroni, Ben Kretzu, Daniel Jiang, Jalaj Bhandari, Zheqing, et al., *Aligned Multi
  Objective Optimization*, arXiv:2502.14096 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### 1. Rational lower bound on Nesterov's auxiliary function -/

namespace Conic

private lemma monotoneOn_Icc_of_deriv {a b : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Ioo a b, 0 ≤ g' t) : MonotoneOn g (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; exact hg' t ht)

private lemma antitoneOn_Ico_of_deriv {a b : ℝ} {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Ico a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Ioo a b, g' t ≤ 0) : AntitoneOn g (Set.Ico a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact (hd t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; exact hg' t ht)

/-- Global rational lower bound on Nesterov's auxiliary function:
`t ^ 2 / (2 * (1 + t)) ≤ nesterovOmega t` for every `t ≥ 0`. -/
theorem sq_div_two_mul_one_add_le_nesterovOmega {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / (2 * (1 + t)) ≤ nesterovOmega t := by
  let g : ℝ → ℝ := fun u ↦ nesterovOmega u - u ^ 2 / (2 * (1 + u))
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_Icc_of_deriv
      (g' := fun u ↦ u / (1 + u) - (2 * u * (2 * (1 + u)) - u ^ 2 * 2) / (2 * (1 + u)) ^ 2)
      (fun u hu ↦ ?_) fun u hu ↦ ?_
    · have h1u : 1 + u ≠ 0 := by linarith [hu.1]
      have hden : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) 2 u := by
        simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).const_mul (2 : ℝ)
      convert (hasDerivAt_nesterovOmega (by linarith [hu.1])).fun_sub
        ((hasDerivAt_pow 2 u).fun_div hden (mul_ne_zero two_ne_zero h1u)) using 1
      ring
    · have h1u : 0 < 1 + u := by linarith [hu.1]
      have heq : u / (1 + u) - (2 * u * (2 * (1 + u)) - u ^ 2 * 2) / (2 * (1 + u)) ^ 2 =
          u ^ 2 / (2 * (1 + u) ^ 2) := by
        field_simp [h1u.ne']; ring
      rw [heq]; positivity
  have h0t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, nesterovOmega_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, mul_one, zero_div, sub_zero] at h0t
  linarith

/-! ### 2. Global lower bounds for 1D standard self-concordant functions -/

private lemma abs_inv_sqrt_deriv_le {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsSelfConcordant1DOn f s) {t : ℝ} (ht : t ∈ s) (hpos : 0 < deriv (deriv f) t)
    (hd2 : DifferentiableOn ℝ (deriv (deriv f)) s) :
    HasDerivAt (fun x ↦ (Real.sqrt (deriv (deriv f) x))⁻¹)
      (-(deriv (deriv (deriv f)) t / (2 * Real.sqrt (deriv (deriv f) t))) /
        (Real.sqrt (deriv (deriv f) t)) ^ 2) t ∧
      |-(deriv (deriv (deriv f)) t / (2 * Real.sqrt (deriv (deriv f) t))) /
        (Real.sqrt (deriv (deriv f) t)) ^ 2| ≤ 1 := by
  have hdiff := (hd2.differentiableAt (hf.1.mem_nhds ht)).hasDerivAt
  have hsqrt_pos : 0 < Real.sqrt (deriv (deriv f) t) := Real.sqrt_pos.mpr hpos
  refine ⟨(hdiff.sqrt hpos.ne').inv hsqrt_pos.ne', ?_⟩
  have h3sq := (hf.2.2 t ht).2
  have h3_le : |deriv (deriv (deriv f)) t| ≤
      2 * deriv (deriv f) t * Real.sqrt (deriv (deriv f) t) := by
    have h1 : |deriv (deriv (deriv f)) t| ^ 2 ≤
        (2 * deriv (deriv f) t * Real.sqrt (deriv (deriv f) t)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le, sq_abs]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  have hden_pos : 0 < 2 * Real.sqrt (deriv (deriv f) t) * (Real.sqrt (deriv (deriv f) t)) ^ 2 :=
    by positivity
  have hden_eq : 2 * Real.sqrt (deriv (deriv f) t) * (Real.sqrt (deriv (deriv f) t)) ^ 2 =
      2 * deriv (deriv f) t * Real.sqrt (deriv (deriv f) t) := by rw [Real.sq_sqrt hpos.le]; ring
  rw [neg_div, abs_neg, div_div, abs_div, abs_of_pos hden_pos, div_le_one hden_pos, hden_eq]
  exact h3_le

private lemma contDiff_three_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Differentiable ℝ (deriv (deriv f)) := by
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := by
    have hcd1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
    have hsm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hcd1
    have heq : deriv f = fun x : ℝ ↦ (fderiv ℝ f x) (1 : ℝ) := funext fun x ↦ by
      rw [fderiv_eq_smul_deriv]; simp
    rw [heq]
    exact hsm.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv (deriv f)) := by
    have hcd1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
    have hcd1' : ContDiff ℝ 2 (deriv f) := by
      have heq : deriv f = fun x : ℝ ↦ (fderiv ℝ f x) (1 : ℝ) := funext fun x ↦ by
        rw [fderiv_eq_smul_deriv]; simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hcd1
    have hcd2 : ContDiff ℝ 1 (fderiv ℝ (deriv f)) := hcd1'.fderiv_right (m := 1) (by norm_num)
    have heq2 : deriv (deriv f) = fun x : ℝ ↦ (fderiv ℝ (deriv f) x) (1 : ℝ) := funext fun x ↦ by
      rw [fderiv_eq_smul_deriv]; simp
    rw [heq2]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hcd2).differentiable (by norm_num)
  exact ⟨hd0, hd1, hd2⟩

/-- Global second-derivative lower bound for a globally defined standard 1D self-concordant
function with `f'' 0 > 0`: for every `t ≥ 0`,
`f'' 0 / (1 + t * √(f'' 0)) ^ 2 ≤ f'' t`. -/
theorem IsSelfConcordant1DOn.secondDeriv_ge_div_sq {f : ℝ → ℝ}
    (hf : IsSelfConcordant1DOn f Set.univ) (hf''0 : 0 < deriv (deriv f) 0)
    {t : ℝ} (ht : 0 ≤ t) :
    deriv (deriv f) 0 / (1 + t * Real.sqrt (deriv (deriv f) 0)) ^ 2 ≤ deriv (deriv f) t := by
  have hcd : ContDiff ℝ 3 f := contDiffOn_univ.mp hf.2.1
  obtain ⟨_, _, hd2⟩ := contDiff_three_derivs hcd
  let g : ℝ → ℝ := deriv (deriv f)
  let ψ : ℝ → ℝ := fun x ↦ (Real.sqrt (g x))⁻¹
  have hpos_all : ∀ x : ℝ, 0 ≤ x → 0 < g x := fun x hx ↦ by
    by_contra hle; push Not at hle
    let A : Set ℝ := Set.Ici (0 : ℝ) ∩ g ⁻¹' Set.Iic 0
    have hA_ne : A.Nonempty := ⟨x, hx, hle⟩
    have hA_bdd : BddBelow A := ⟨0, fun y hy ↦ hy.1⟩
    have hA_closed : IsClosed A :=
      isClosed_Ici.inter (isClosed_Iic.preimage hd2.continuous)
    let t₀ : ℝ := sInf A
    have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h0 ↦ by
      have hg0 : g 0 ≤ 0 := by simpa [← h0] using ht₀_mem.2
      linarith
    have hpos_ico : ∀ u ∈ Set.Ico (0 : ℝ) t₀, 0 < g u := fun u hu ↦ by
      by_contra hu_le; push Not at hu_le
      exact (csInf_le hA_bdd ⟨hu.1, hu_le⟩).not_gt hu.2
    have hanti : AntitoneOn (fun u ↦ ψ u - u) (Set.Ico (0 : ℝ) t₀) := by
      refine antitoneOn_Ico_of_deriv
        (g' := fun u ↦ -(deriv (deriv (deriv f)) u / (2 * Real.sqrt (deriv (deriv f) u))) /
          (Real.sqrt (deriv (deriv f) u)) ^ 2 - 1)
        (fun u hu ↦ (abs_inv_sqrt_deriv_le hf (Set.mem_univ u) (hpos_ico u hu)
          hd2.differentiableOn).1.fun_sub (hasDerivAt_id u))
        fun u hu ↦ sub_nonpos.mpr (abs_le.mp (abs_inv_sqrt_deriv_le hf (Set.mem_univ u)
          (hpos_ico u ⟨hu.1.le, hu.2⟩) hd2.differentiableOn).2).2
    have hbound : ∀ u ∈ Set.Ico (0 : ℝ) t₀, (ψ 0 + t₀)⁻¹ ^ 2 ≤ g u := fun u hu ↦ by
      have h0u := hanti ⟨le_rfl, ht₀_pos⟩ hu hu.1
      have hψu_pos : 0 < ψ u := inv_pos.mpr (Real.sqrt_pos.mpr (hpos_ico u hu))
      have hψu_le : ψ u ≤ ψ 0 + t₀ := by dsimp [ψ] at h0u ⊢; linarith [hu.2]
      have hsqrt_ge : (ψ 0 + t₀)⁻¹ ≤ Real.sqrt (g u) := by
        simpa [ψ] using inv_anti₀ hψu_pos hψu_le
      simpa [Real.sq_sqrt (hpos_ico u hu).le] using pow_le_pow_left₀ (by positivity) hsqrt_ge 2
    have hle_t₀ : (ψ 0 + t₀)⁻¹ ^ 2 ≤ g t₀ := ge_of_tendsto
      (hd2.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ico_mem_nhdsLT ht₀_pos) hbound)
    have hψ0_pos : 0 < ψ 0 + t₀ := by linarith [inv_pos.mpr (Real.sqrt_pos.mpr hf''0)]
    have hpos_t₀ : 0 < (ψ 0 + t₀)⁻¹ ^ 2 := by positivity
    exact absurd ht₀_mem.2 (not_le_of_gt (lt_of_lt_of_le hpos_t₀ hle_t₀))
  have hanti_all : AntitoneOn (fun u ↦ ψ u - u) (Set.Ico (0 : ℝ) (t + 1)) := by
    refine antitoneOn_Ico_of_deriv
      (g' := fun u ↦ -(deriv (deriv (deriv f)) u / (2 * Real.sqrt (deriv (deriv f) u))) /
        (Real.sqrt (deriv (deriv f) u)) ^ 2 - 1)
      (fun u hu ↦ (abs_inv_sqrt_deriv_le hf (Set.mem_univ u) (hpos_all u hu.1)
        hd2.differentiableOn).1.fun_sub (hasDerivAt_id u))
      fun u hu ↦ sub_nonpos.mpr (abs_le.mp (abs_inv_sqrt_deriv_le hf (Set.mem_univ u)
        (hpos_all u hu.1.le) hd2.differentiableOn).2).2
  have h0t := hanti_all ⟨le_rfl, by linarith⟩ ⟨ht, by linarith⟩ ht
  have hr0 : 0 < Real.sqrt (g 0) := Real.sqrt_pos.mpr hf''0
  have hrt : 0 < Real.sqrt (g t) := Real.sqrt_pos.mpr (hpos_all t ht)
  have hψ_le : (Real.sqrt (g t))⁻¹ ≤ (Real.sqrt (g 0))⁻¹ + t := by
    dsimp [ψ] at h0t; linarith
  have hinv_le : (Real.sqrt (g t))⁻¹ ≤ (1 + t * Real.sqrt (g 0)) / Real.sqrt (g 0) := by
    calc (Real.sqrt (g t))⁻¹
        ≤ (Real.sqrt (g 0))⁻¹ + t := hψ_le
      _ = (1 + t * Real.sqrt (g 0)) / Real.sqrt (g 0) := by field_simp [hr0.ne']
  have hpos_left : 0 < (Real.sqrt (g t))⁻¹ := inv_pos.mpr hrt
  have h1 := inv_anti₀ hpos_left hinv_le
  rw [inv_inv, inv_div] at h1
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.sq_sqrt (hpos_all t ht).le, div_pow, Real.sq_sqrt hf''0.le] at hsq
  exact hsq

/-- Global first-order lower bound for a globally defined standard 1D self-concordant function with
`f'' 0 > 0`: for every `t ≥ 0`,
`f 0 + t * f' 0 + nesterovOmega (t * √(f'' 0)) ≤ f t`. -/
theorem IsSelfConcordant1DOn.le_apply_sub {f : ℝ → ℝ}
    (hf : IsSelfConcordant1DOn f Set.univ) (hf''0 : 0 < deriv (deriv f) 0)
    {t : ℝ} (ht : 0 ≤ t) :
    f 0 + t * deriv f 0 + nesterovOmega (t * Real.sqrt (deriv (deriv f) 0)) ≤ f t := by
  have hcd : ContDiff ℝ 3 f := contDiffOn_univ.mp hf.2.1
  obtain ⟨hd0, hd1, _⟩ := contDiff_three_derivs hcd
  set r : ℝ := Real.sqrt (deriv (deriv f) 0)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hf''0
  have hr_sq : r ^ 2 = deriv (deriv f) 0 := Real.sq_sqrt hf''0.le
  let h₁ : ℝ → ℝ := fun u ↦ deriv f u - deriv f 0 - deriv (deriv f) 0 * u / (1 + u * r)
  have hh₁_mono : MonotoneOn h₁ (Set.Icc 0 t) := by
    refine monotoneOn_Icc_of_deriv
      (g' := fun u ↦ deriv (deriv f) u -
        (deriv (deriv f) 0 * (1 + u * r) - deriv (deriv f) 0 * u * r) / (1 + u * r) ^ 2)
      (fun u hu ↦ ?_) fun u hu ↦ ?_
    · have h1ur : 1 + u * r ≠ 0 := by have := mul_nonneg hu.1 hr_pos.le; linarith
      have hden : HasDerivAt (fun x : ℝ ↦ 1 + x * r) r u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).mul_const r)
      have hnum : HasDerivAt (fun x : ℝ ↦ deriv (deriv f) 0 * x) (deriv (deriv f) 0) u := by
        simpa using (hasDerivAt_id u).const_mul (deriv (deriv f) 0)
      exact ((hd1 u).hasDerivAt.sub_const (deriv f 0)).fun_sub (hnum.fun_div hden h1ur)
    · have hid : (deriv (deriv f) 0 * (1 + u * r) - deriv (deriv f) 0 * u * r) / (1 + u * r) ^ 2 =
          deriv (deriv f) 0 / (1 + u * r) ^ 2 := by ring
      rw [hid]
      exact sub_nonneg.mpr (hf.secondDeriv_ge_div_sq hf''0 hu.1.le)
  have hh₁_nonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ h₁ u := fun u hu ↦ by
    simpa [h₁] using hh₁_mono ⟨le_rfl, ht⟩ hu hu.1
  let h₂ : ℝ → ℝ := fun u ↦ f u - f 0 - u * deriv f 0 - nesterovOmega (u * r)
  have hh₂_mono : MonotoneOn h₂ (Set.Icc 0 t) := by
    refine monotoneOn_Icc_of_deriv (g' := h₁) (fun u hu ↦ ?_) fun u hu ↦
      hh₁_nonneg u ⟨hu.1.le, hu.2.le⟩
    have hur_gt : -1 < u * r := by have := mul_nonneg hu.1 hr_pos.le; linarith
    have hmul : HasDerivAt (fun x : ℝ ↦ x * r) r u := by
      simpa using (hasDerivAt_id u).mul_const r
    have hω : HasDerivAt (nesterovOmega ∘ fun x : ℝ ↦ x * r) ((u * r / (1 + u * r)) * r) u :=
      (hasDerivAt_nesterovOmega hur_gt).comp u hmul
    have h1ur : 1 + u * r ≠ 0 := by linarith
    have hr_id : (u * r / (1 + u * r)) * r = deriv (deriv f) 0 * u / (1 + u * r) := by
      rw [← hr_sq]; field_simp [h1ur]
    rw [hr_id] at hω
    have hlin : HasDerivAt (fun x : ℝ ↦ x * deriv f 0) (deriv f 0) u := by
      simpa using (hasDerivAt_id u).mul_const (deriv f 0)
    exact (((hd0 u).hasDerivAt.sub_const (f 0)).fun_sub hlin).fun_sub hω
  have h0t := hh₂_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [h₂, sub_self, zero_mul, nesterovOmega_zero] at h0t
  linarith

end Conic

/-! ### 3. Global lower bounds, directional Hessian bounds, and conic closure -/

namespace Optimization

section LowerBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma line_derivs_val {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (c : ℝ) (x d : EuclideanSpace ℝ ι) :
    (∀ t : ℝ, deriv (fun s : ℝ ↦ c * f (x + s • d)) t = c * ⟪gradient f (x + t • d), d⟫_ℝ) ∧
      (∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ c * f (x + s • d))) t =
        c * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp))) := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • d) d t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hd1 : deriv (fun s : ℝ ↦ c * f (x + s • d)) =
      fun t : ℝ ↦ c * ⟪gradient f (x + t • d), d⟫_ℝ := funext fun t ↦ by
    have hdf := (hf.differentiable (by norm_num) (x + t • d)).hasGradientAt.hasFDerivAt
    have hc := (hdf.comp_hasDerivAt t (hγ t)).const_mul c
    simpa only [Function.comp_def, toDual_apply_apply] using hc.deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ c * f (x + s • d))) =
      fun t : ℝ ↦ c * (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) := by
    rw [hd1]
    exact funext fun t ↦ by
      have hg' := (hf.of_le (by norm_num)).contDiffAt.hasDerivAt_gradient_comp (hγ t)
      have hfl := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hg'
      have heq : ⟪d, TauCeti.hessianOperator f (x + t • d) d⟫_ℝ =
          d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp) := by
        rw [real_inner_comm, ← dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
      have hfl' : HasDerivAt (fun s : ℝ ↦ ⟪gradient f (x + s • d), d⟫_ℝ)
          (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) t := by
        simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm, heq] using hfl
      exact (hfl'.const_mul c).deriv
  exact ⟨fun t ↦ congrFun hd1 t, fun t ↦ congrFun hd2 t⟩

private lemma line_hessianQuad_deriv {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (x d v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ v.ofLp ⬝ᵥ (hessianMat f (x + s • d) *ᵥ v.ofLp))
      (iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) (x + t • d) :=
    (hf.contDiffAt (x := x + t • d)).differentiableAt_iteratedFDeriv
      (by norm_num : (2 : WithTop ℕ∞) < 3)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ ![v, v]
  have hcomp := (ev.hasFDerivAt.comp (x + t • d) hd2.hasFDerivAt).comp_hasDerivAt t hγ
  have heq : (fun s : ℝ ↦ v.ofLp ⬝ᵥ (hessianMat f (x + s • d) *ᵥ v.ofLp)) =
      (⇑ev ∘ iteratedFDeriv ℝ 2 f) ∘ fun s : ℝ ↦ x + s • d := by
    ext s
    rw [Function.comp_apply, Function.comp_apply, ContinuousMultilinearMap.apply_apply,
      dotProduct_hessianMat_mulVec, iteratedFDeriv_two_apply]
    rfl
  have h3 : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) (x + t • d))) d =
      iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v] := by
    have htail : Fin.tail ![d, v, v] = ![v, v] := by ext i; fin_cases i <;> rfl
    change fderiv ℝ (iteratedFDeriv ℝ 2 f) (x + t • d) d ![v, v] =
      iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]
    rw [iteratedFDeriv_succ_apply_left (m := ![d, v, v]), htail]
    rfl
  rwa [← heq, h3] at hcomp

/-- Global Nesterov self-concordant lower bound on `EuclideanSpace ℝ ι`: for any
`Msc`-self-concordant function `f` with `0 < Msc` and any `x, y : EuclideanSpace ℝ ι`,
`f x + ⟪gradient f x, y - x⟫ + Msc⁻² * Conic.nesterovOmega (Msc * hessianLocalNorm f x (y - x))`
is at most `f y`. -/
theorem IsSelfConcordant.le_apply_sub {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (hM : 0 < Msc) (x y : EuclideanSpace ℝ ι) :
    f x + ⟪gradient f x, y - x⟫ +
        (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * hessianLocalNorm f x (y - x)) ≤
      f y := by
  set d : EuclideanSpace ℝ ι := y - x
  set q : ℝ := d.ofLp ⬝ᵥ (hessianMat f x *ᵥ d.ofLp)
  have hpsd := posSemidef_hessianMat (hf.contDiff.of_le (by norm_num)) hf.convexOn x
  have hq_nonneg : 0 ≤ q := by simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg d.ofLp
  rcases hq_nonneg.eq_or_lt with hq0 | hq_pos
  · have hr0 : hessianLocalNorm f x d = 0 := by
      rw [hessianLocalNorm_def]; change Real.sqrt q = 0; rw [← hq0, Real.sqrt_zero]
    rw [hr0, mul_zero, Conic.nesterovOmega_zero, mul_zero, add_zero]
    exact hf.convexOn.add_inner_le_of_hasFDerivAt
      (hf.contDiff.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt y
  · have h1D := hf.isSelfConcordant1DOn_line x d
    let φ : ℝ → ℝ := fun s ↦ Msc ^ 2 * f (x + s • d)
    obtain ⟨hd1, hd2⟩ := line_derivs_val hf.contDiff (Msc ^ 2) x d
    have hφ''0 : 0 < deriv (deriv φ) 0 := by
      rw [hd2 0, zero_smul, add_zero]
      exact mul_pos (sq_pos_of_pos hM) hq_pos
    have hle := h1D.le_apply_sub hφ''0 zero_le_one
    have hsqrt : (1 : ℝ) * Real.sqrt (deriv (deriv φ) 0) = Msc * hessianLocalNorm f x d := by
      rw [one_mul, hd2 0, zero_smul, add_zero, Real.sqrt_mul (sq_nonneg Msc), Real.sqrt_sq hM.le]
      rfl
    have hxy : x + (1 : ℝ) • d = y := by simp [d]
    rw [hsqrt, one_mul, hd1 0, zero_smul, add_zero] at hle
    rw [hxy] at hle
    have hM2_pos : 0 < Msc ^ 2 := sq_pos_of_pos hM
    have hscaled := mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hM2_pos).le
    have hid1 : (1 / Msc ^ 2) * (Msc ^ 2 * f x + Msc ^ 2 * ⟪gradient f x, d⟫_ℝ +
        Conic.nesterovOmega (Msc * hessianLocalNorm f x d)) =
        f x + ⟪gradient f x, d⟫_ℝ +
          (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * hessianLocalNorm f x d) := by
      field_simp [hM2_pos.ne']
    have hid2 : (1 / Msc ^ 2) * (Msc ^ 2 * f y) = f y := by
      field_simp [hM2_pos.ne']
    rw [hid1, hid2] at hscaled
    exact hscaled

/-- Global rational self-concordant quadratic lower bound on `EuclideanSpace ℝ ι`, valid for all
`Msc ≥ 0` (including the quadratic case `Msc = 0`):
`f x + ⟪gradient f x, y - x⟫ + ‖y - x‖_{x} ^ 2 / (2 * (1 + Msc * ‖y - x‖_{x})) ≤ f y`. -/
theorem IsSelfConcordant.sq_hessianLocalNorm_div_two_le_apply_sub
    {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} (hf : IsSelfConcordant f Msc)
    (x y : EuclideanSpace ℝ ι) :
    f x + ⟪gradient f x, y - x⟫ +
        hessianLocalNorm f x (y - x) ^ 2 / (2 * (1 + Msc * hessianLocalNorm f x (y - x))) ≤
      f y := by
  set d : EuclideanSpace ℝ ι := y - x
  set r : ℝ := hessianLocalNorm f x d
  have hr_nonneg : 0 ≤ r := hessianLocalNorm_nonneg f x d
  rcases hf.nonneg.eq_or_lt with hM0 | hM_pos
  · have hfor : ∀ ε : ℝ, 0 < ε →
        f x + ⟪gradient f x, y - x⟫ + r ^ 2 / (2 * (1 + ε * r)) ≤ f y := fun ε hε ↦ by
      have hε_le := (hf.mono (hM0 ▸ hε.le)).le_apply_sub hε x y
      have hω_le := Conic.sq_div_two_mul_one_add_le_nesterovOmega (mul_nonneg hε.le hr_nonneg)
      have hdiv : r ^ 2 / (2 * (1 + ε * r)) =
          (1 / ε ^ 2) * ((ε * r) ^ 2 / (2 * (1 + ε * r))) := by
        field_simp [hε.ne']
      have hmul_ω : (1 / ε ^ 2) * ((ε * r) ^ 2 / (2 * (1 + ε * r))) ≤
          (1 / ε ^ 2) * Conic.nesterovOmega (ε * r) :=
        mul_le_mul_of_nonneg_left hω_le (by positivity)
      linarith
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ f x + ⟪gradient f x, y - x⟫ + r ^ 2 / (2 * (1 + ε * r))) 0 :=
      continuousAt_const.add (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
        (by norm_num))
    have hlim : Filter.Tendsto (fun ε : ℝ ↦ f x + ⟪gradient f x, y - x⟫ + r ^ 2 / (2 * (1 + ε * r)))
        (𝓝[>] 0) (𝓝 (f x + ⟪gradient f x, y - x⟫ + r ^ 2 / (2 * (1 + 0 * r)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hle0 := le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hfor)
    have hM0' : Msc = 0 := hM0.symm
    simpa [hM0', d, r] using hle0
  · have hle := hf.le_apply_sub hM_pos x y
    have hω : (Msc * r) ^ 2 / (2 * (1 + Msc * r)) ≤ Conic.nesterovOmega (Msc * r) :=
      Conic.sq_div_two_mul_one_add_le_nesterovOmega (mul_nonneg hM_pos.le hr_nonneg)
    have hdiv : r ^ 2 / (2 * (1 + Msc * r)) =
        (1 / Msc ^ 2) * ((Msc * r) ^ 2 / (2 * (1 + Msc * r))) := by
      field_simp [hM_pos.ne']
    have hmul_ω : (1 / Msc ^ 2) * ((Msc * r) ^ 2 / (2 * (1 + Msc * r))) ≤
        (1 / Msc ^ 2) * Conic.nesterovOmega (Msc * r) :=
      mul_le_mul_of_nonneg_left hω (by positivity)
    linarith

/-- Second-order smoothness quadratic upper bound `dᵀ ∇²f(z) d ≤ β ‖d‖²` for `C³`, `β`-smooth
functions on `EuclideanSpace ℝ ι`. -/
theorem dotProduct_hessianMat_le_of_hasLipschitzGrad {f : EuclideanSpace ℝ ι → ℝ} {β : ℝ}
    (hf : ContDiff ℝ 3 f) (hsmooth : TauCeti.HasLipschitzGrad β f (gradient f))
    (z d : EuclideanSpace ℝ ι) :
    d.ofLp ⬝ᵥ (hessianMat f z *ᵥ d.ofLp) ≤ β * ‖d‖ ^ 2 := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ⟪gradient f (z + s • d), d⟫_ℝ)
      (d.ofLp ⬝ᵥ (hessianMat f (z + t • d) *ᵥ d.ofLp)) t := fun t ↦ by
    have hg' := (hf.of_le (by norm_num)).contDiffAt.hasDerivAt_gradient_comp
      (by simpa using ((hasDerivAt_id t).smul_const d).const_add z :
        HasDerivAt (fun s : ℝ ↦ z + s • d) d t)
    have heq : ⟪d, TauCeti.hessianOperator f (z + t • d) d⟫_ℝ =
        d.ofLp ⬝ᵥ (hessianMat f (z + t • d) *ᵥ d.ofLp) := by
      rw [real_inner_comm, ← dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm, heq] using
      (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hg'
  have hderiv : HasDerivAt (fun s : ℝ ↦ ⟪gradient f (z + s • d), d⟫_ℝ)
      (d.ofLp ⬝ᵥ (hessianMat f z *ᵥ d.ofLp)) 0 := by
    simpa using hγ 0
  have hslope : Filter.Tendsto (fun s : ℝ ↦ (⟪gradient f (z + s • d), d⟫_ℝ -
      ⟪gradient f (z + (0 : ℝ) • d), d⟫_ℝ) / s) (𝓝[>] 0)
      (𝓝 (d.ofLp ⬝ᵥ (hessianMat f z *ᵥ d.ofLp))) := by
    have h0 := hderiv.tendsto_slope_zero_right
    refine h0.congr fun s ↦ ?_
    simp [div_eq_inv_mul]
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (⟪gradient f (z + s • d), d⟫_ℝ - ⟪gradient f (z + (0 : ℝ) • d), d⟫_ℝ) / s ≤
        β * ‖d‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_pos : 0 < s := hs
    rw [zero_smul, add_zero, ← inner_sub_left, div_le_iff₀ hs_pos]
    calc ⟪gradient f (z + s • d) - gradient f z, d⟫_ℝ
        ≤ ‖gradient f (z + s • d) - gradient f z‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ (β * ‖(z + s • d) - z‖) * ‖d‖ := by gcongr; exact hsmooth.lipschitz _ _
      _ = β * ‖d‖ ^ 2 * s := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]; ring
  exact le_of_tendsto hslope hbound

private lemma inv_one_add_two_mul_le_integral_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    (1 + 2 * a)⁻¹ ≤ ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have h2a : -2 * a ≠ 0 := by linarith
    have hint : ∫ t in (0 : ℝ)..1, Real.exp (-2 * a * t) = (1 - Real.exp (-2 * a)) / (2 * a) := by
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * a * x) / (-2 * a)) (Real.exp (-2 * a * t)) t :=
        fun t _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ -2 * a * x) (-2 * a) t := by
            simpa using (hasDerivAt_id t).const_mul (-2 * a)
          exact (hlin.exp.div_const (-2 * a)).congr_deriv (by field_simp [h2a])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * a * t)).intervalIntegrable 0 1)]
      simp only [mul_one, mul_zero, Real.exp_zero]
      field_simp [h2a]
      ring
    rw [hint]
    have hexp_ge : 1 + 2 * a ≤ Real.exp (2 * a) := by linarith [Real.add_one_le_exp (2 * a)]
    have hexp_le : Real.exp (-2 * a) ≤ (1 + 2 * a)⁻¹ := by
      rw [show (-2 : ℝ) * a = -(2 * a) by ring, Real.exp_neg]
      exact inv_anti₀ (by linarith) hexp_ge
    have h1a : 0 < 1 + 2 * a := by linarith
    have hnum : (2 * a) / (1 + 2 * a) ≤ 1 - Real.exp (-2 * a) := by
      have hid : 1 - (1 + 2 * a)⁻¹ = (2 * a) / (1 + 2 * a) := by
        field_simp [h1a.ne']; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 2 * a)
    have hid2 : ((2 * a) / (1 + 2 * a)) / (2 * a) = (1 + 2 * a)⁻¹ := by
      field_simp [h1a.ne', (by linarith : (2 * a) ≠ 0)]
    rwa [hid2] at hdiv

/-- Directional average-Hessian curvature lower bound: for an `Msc`-self-concordant, `β`-smooth
function `f` with `0 < β` and everywhere positive-definite Hessian, for any
`x, y, v : EuclideanSpace ℝ ι`,
`⟪v, (hessianMat f x).toEuclideanLin v⟫_ℝ / (1 + 2 * Msc * Real.sqrt β * ‖y - x‖) ≤
  ⟪v, (averageHessianMat f x y).toEuclideanLin v⟫_ℝ`. -/
theorem IsSelfConcordant.div_two_mul_one_add_le_inner_averageHessianMat_toEuclideanLin
    {f : EuclideanSpace ℝ ι → ℝ} {Msc β : ℝ}
    (hf : IsSelfConcordant f Msc) (hsmooth : TauCeti.HasLipschitzGrad β f (gradient f))
    (hpos : ∀ z : EuclideanSpace ℝ ι, (hessianMat f z).PosDef) (hβ : 0 < β)
    (x y v : EuclideanSpace ℝ ι) :
    ⟪v, (hessianMat f x).toEuclideanLin v⟫_ℝ / (1 + 2 * Msc * Real.sqrt β * ‖y - x‖) ≤
      ⟪v, (averageHessianMat f x y).toEuclideanLin v⟫_ℝ := by
  have hquad_eq : ∀ M : Matrix ι ι ℝ,
      ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun M ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hquad_eq, hquad_eq]
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv_lp : v.ofLp ≠ 0 := fun h ↦ hv0 (by ext i; exact congrFun h i)
    set d : EuclideanSpace ℝ ι := y - x
    set κ : ℝ := Msc * Real.sqrt β * ‖d‖
    have hκ_nonneg : 0 ≤ κ := mul_nonneg (mul_nonneg hf.nonneg (Real.sqrt_nonneg β)) (norm_nonneg d)
    let ψ : ℝ → ℝ := fun t ↦ v.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ v.ofLp)
    have hψ_pos : ∀ t : ℝ, 0 < ψ t := fun t ↦ by
      simpa only [ψ, star_trivial] using (hpos (x + t • d)).dotProduct_mulVec_pos hv_lp
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]) t :=
      fun t ↦ line_hessianQuad_deriv hf.contDiff x d v t
    have hψ_bound : ∀ t : ℝ, |iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]| ≤ 2 * κ * ψ t :=
      fun t ↦ by
        have hpol := abs_apply_trilinear_le_of_posDef_diag (hpos (x + t • d))
          (isSymmTrilinear_iteratedFDeriv_three (hf.contDiff.contDiffAt (x := x + t • d)))
          (mul_nonneg zero_le_two hf.nonneg) (hf.bound (x + t • d)) d v v
        have hd_le : Real.sqrt (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) ≤
            Real.sqrt β * ‖d‖ := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hβ.le]
          exact dotProduct_hessianMat_le_of_hasLipschitzGrad hf.contDiff hsmooth (x + t • d) d
        have hvv : Real.sqrt (ψ t) * Real.sqrt (ψ t) = ψ t := Real.mul_self_sqrt (hψ_pos t).le
        have hpol' : |iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v]| ≤
            2 * Msc * Real.sqrt (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) * ψ t := by
          simpa only [ψ, mul_assoc, hvv] using hpol
        have hmul1 : 2 * Msc * Real.sqrt (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) ≤
            2 * Msc * (Real.sqrt β * ‖d‖) :=
          mul_le_mul_of_nonneg_left hd_le (mul_nonneg zero_le_two hf.nonneg)
        have hmul2 : 2 * Msc * Real.sqrt (d.ofLp ⬝ᵥ (hessianMat f (x + t • d) *ᵥ d.ofLp)) * ψ t ≤
            2 * (Msc * Real.sqrt β * ‖d‖) * ψ t := by
          have h2 := mul_le_mul_of_nonneg_right hmul1 (hψ_pos t).le
          ring_nf at h2 ⊢; exact h2
        exact hpol'.trans (by simpa only [κ] using hmul2)
    let g : ℝ → ℝ := fun t ↦ Real.log (ψ t) + 2 * κ * t
    have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
      refine Conic.monotoneOn_Icc_of_deriv
        (g' := fun t ↦ iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v] / ψ t + 2 * κ)
        (fun t _ ↦ by
          have hk : HasDerivAt (fun x : ℝ ↦ 2 * κ * x) (2 * κ) t :=
            ((hasDerivAt_id t).const_mul (2 * κ)).congr_deriv (mul_one _)
          exact ((hψ_deriv t).log (hψ_pos t).ne').fun_add hk)
        fun t _ ↦ by
          have habs := abs_le.mp (hψ_bound t)
          have hdiv : -(2 * κ) ≤ iteratedFDeriv ℝ 3 f (x + t • d) ![d, v, v] / ψ t := by
            rw [le_div_iff₀ (hψ_pos t)]; linarith
          linarith
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ 0 * Real.exp (-2 * κ * t) ≤ ψ t := fun t ht ↦ by
      have h0t := hg_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
      simp only [g, mul_zero, add_zero] at h0t
      have hexp : ψ 0 ≤ ψ t * Real.exp (2 * κ * t) := by
        have h1 := Real.exp_le_exp.mpr h0t
        rwa [Real.exp_add, Real.exp_log (hψ_pos 0), Real.exp_log (hψ_pos t)] at h1
      calc ψ 0 * Real.exp (-2 * κ * t)
          ≤ (ψ t * Real.exp (2 * κ * t)) * Real.exp (-2 * κ * t) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = ψ t := by rw [mul_assoc, ← Real.exp_add]; simp
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt
    have hint_ψ := intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦ ψ 0 * Real.exp (-2 * κ * t)).intervalIntegrable
        (μ := volume) 0 1)
      (hψ_cont.intervalIntegrable (μ := volume) 0 1) hpt
    rw [intervalIntegral.integral_const_mul,
      ← dotProduct_averageHessianMat_mulVec (hf.contDiff.of_le (by norm_num))] at hint_ψ
    have hexp_ge := inv_one_add_two_mul_le_integral_exp_neg hκ_nonneg
    have hfinal : ψ 0 * (1 + 2 * κ)⁻¹ ≤ v.ofLp ⬝ᵥ (averageHessianMat f x y *ᵥ v.ofLp) :=
      (mul_le_mul_of_nonneg_left hexp_ge (hψ_pos 0).le).trans hint_ψ
    have hassoc : 1 + 2 * (Msc * Real.sqrt β * ‖d‖) = 1 + 2 * Msc * Real.sqrt β * ‖d‖ := by ring
    rw [hassoc] at hfinal
    simpa only [div_eq_mul_inv, ψ, zero_smul, add_zero, d] using hfinal

/-! ### 4. Closure under positive rescaling and positive weighted sums -/

omit [DecidableEq ι] in
private lemma iteratedFDeriv_const_mul {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (c : ℝ) (x u : EuclideanSpace ℝ ι) :
    iteratedFDeriv ℝ 3 (fun y ↦ c * f y) x ![u, u, u] =
      c * iteratedFDeriv ℝ 3 f x ![u, u, u] := by
  have hfun : (fun y ↦ c * f y) = fun y ↦ c • f y := funext fun y ↦ smul_eq_mul c (f y)
  rw [hfun, iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  rfl

private lemma fderiv_const_mul_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : Differentiable ℝ g) (c : ℝ) :
    fderiv ℝ (fun y ↦ c • g y) = fun y ↦ c • fderiv ℝ g y :=
  funext fun y ↦ fderiv_const_smul (hg y) c

private lemma dotProduct_hessianMat_const_mul {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f)
    (c : ℝ) (x u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ (hessianMat (fun y ↦ c * f y) x *ᵥ u.ofLp) =
      c * (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) := by
  have hmat : hessianMat (fun y ↦ c * f y) x = c • hessianMat f x := by
    ext i j; simp only [hessianMat_apply, Matrix.smul_apply, smul_eq_mul]
    have hfun : (fun y ↦ c * f y) = fun y ↦ c • f y := funext fun y ↦ smul_eq_mul c (f y)
    have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hdf' : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
    rw [hfun, fderiv_const_mul_eq hdf c, fderiv_const_mul_eq hdf' c]
    rfl
  rw [hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Rescaling `f` by `c > 0` yields an `(Msc / √c)`-self-concordant function. -/
theorem IsSelfConcordant.smul_div_sqrt {f : EuclideanSpace ℝ ι → ℝ} {Msc c : ℝ}
    (hf : IsSelfConcordant f Msc) (hc : 0 < c) :
    IsSelfConcordant (fun x ↦ c * f x) (Msc / Real.sqrt c) := by
  refine ⟨div_nonneg hf.nonneg (Real.sqrt_nonneg c), contDiff_const.mul hf.contDiff,
    hf.convexOn.smul hc.le, fun x u ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [iteratedFDeriv_const_mul hf.contDiff c x u,
    dotProduct_hessianMat_const_mul hf.contDiff c x u, abs_mul, abs_of_pos hc]
  have hq : 0 ≤ u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp) := by
    simpa only [star_trivial] using
      (posSemidef_hessianMat (hf.contDiff.of_le (by norm_num))
        hf.convexOn x).dotProduct_mulVec_nonneg u.ofLp
  rw [Real.mul_rpow hc.le hq]
  have hc32 : c ^ ((3 : ℝ) / 2) = c * Real.sqrt c := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hc, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hc32]
  calc c * |iteratedFDeriv ℝ 3 f x ![u, u, u]|
      ≤ c * (2 * Msc * (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hf.bound x u) hc.le
    _ = 2 * (Msc / Real.sqrt c) *
          (c * Real.sqrt c * (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)) := by
        field_simp [hsqrt_pos.ne']

private lemma fderiv_finset_sum_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : Type*} (s : Finset κ)
    {g : κ → E → F} (hg : ∀ i ∈ s, Differentiable ℝ (g i)) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, g i y) = fun y ↦ ∑ i ∈ s, fderiv ℝ (g i) y := by
  have hfn : (fun y ↦ ∑ i ∈ s, g i y) = ∑ i ∈ s, g i :=
    funext fun y ↦ (Finset.sum_apply y s g).symm
  rw [hfn]
  exact funext fun y ↦ fderiv_sum fun i hi ↦ hg i hi y

omit [Fintype ι] [DecidableEq ι] in
private lemma convexOn_univ_sum {κ : Type*} (s : Finset κ)
    {g : κ → EuclideanSpace ℝ ι → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) convex_univ :
      ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Positive linear combination closure for self-concordant functions over any `Finset κ`:
if each `f i` is `Msc`-self-concordant with `0 < w i` and `Msc / √(w i) ≤ M'` for `i ∈ s`,
then `x ↦ ∑ i ∈ s, w i * f i x` is `M'`-self-concordant. -/
theorem IsSelfConcordant.sum {κ : Type*} (s : Finset κ)
    {f : κ → EuclideanSpace ℝ ι → ℝ} {w : κ → ℝ} {Msc M' : ℝ}
    (hf : ∀ i ∈ s, IsSelfConcordant (f i) Msc) (hw : ∀ i ∈ s, 0 < w i)
    (hM_nonneg : 0 ≤ M') (hM_le : ∀ i ∈ s, Msc / Real.sqrt (w i) ≤ M') :
    IsSelfConcordant (fun x ↦ ∑ i ∈ s, w i * f i x) M' := by
  have hcd : ContDiff ℝ 3 (fun x ↦ ∑ i ∈ s, w i * f i x) :=
    ContDiff.sum fun i hi ↦ contDiff_const.mul (hf i hi).contDiff
  have hconv : ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, w i * f i x) :=
    convexOn_univ_sum s fun i hi ↦ (hf i hi).convexOn.smul (hw i hi).le
  refine ⟨hM_nonneg, hcd, hconv, fun x u ↦ ?_⟩
  set q : κ → ℝ := fun i ↦ u.ofLp ⬝ᵥ (hessianMat (f i) x *ᵥ u.ofLp)
  have hq_nonneg : ∀ i ∈ s, 0 ≤ q i := fun i hi ↦ by
    simpa only [q, star_trivial] using
      (posSemidef_hessianMat ((hf i hi).contDiff.of_le (by norm_num))
        (hf i hi).convexOn x).dotProduct_mulVec_nonneg u.ofLp
  have h3_sum : iteratedFDeriv ℝ 3 (fun y ↦ ∑ i ∈ s, w i * f i y) x ![u, u, u] =
      ∑ i ∈ s, w i * iteratedFDeriv ℝ 3 (f i) x ![u, u, u] := by
    have hfun : (fun y ↦ ∑ i ∈ s, w i * f i y) = ∑ i ∈ s, fun y ↦ w i * f i y := by
      ext y; simp
    rw [hfun]
    have hcd_mem : ∀ i ∈ s, ContDiffAt ℝ 3 (fun y ↦ w i * f i y) x :=
      fun i hi ↦ (contDiff_const.mul (hf i hi).contDiff).contDiffAt
    rw [iteratedFDeriv_sum_apply hcd_mem]
    have hsum_apply : (∑ i ∈ s, iteratedFDeriv ℝ 3 (fun y ↦ w i * f i y) x) ![u, u, u] =
        ∑ i ∈ s, (iteratedFDeriv ℝ 3 (fun y ↦ w i * f i y) x) ![u, u, u] := by
      simp
    rw [hsum_apply]
    exact Finset.sum_congr rfl fun i hi ↦ iteratedFDeriv_const_mul (hf i hi).contDiff (w i) x u
  have hhess_sum : u.ofLp ⬝ᵥ (hessianMat (fun y ↦ ∑ i ∈ s, w i * f i y) x *ᵥ u.ofLp) =
      ∑ i ∈ s, w i * q i := by
    have hmat : hessianMat (fun y ↦ ∑ i ∈ s, w i * f i y) x =
        ∑ i ∈ s, w i • hessianMat (f i) x := by
      ext a b
      simp only [hessianMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hdf_i : ∀ i ∈ s, Differentiable ℝ (fun z ↦ w i • f i z) :=
        fun i hi y ↦ ((hf i hi).contDiff.differentiable (by norm_num) y).const_smul (w i)
      have hfun_eq : (fun y ↦ ∑ i ∈ s, w i * f i y) = fun y ↦ ∑ i ∈ s, w i • f i y := by
        ext y; simp [smul_eq_mul]
      rw [hfun_eq, fderiv_finset_sum_eq s hdf_i]
      have hcongr1 : (fun y ↦ ∑ i ∈ s, fderiv ℝ (fun z ↦ w i • f i z) y) =
          fun y ↦ ∑ i ∈ s, w i • fderiv ℝ (f i) y := by
        funext y; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [fderiv_const_mul_eq ((hf i hi).contDiff.differentiable (by norm_num)) (w i)]
      rw [hcongr1]
      have hdf2_i : ∀ i ∈ s, Differentiable ℝ (fun y ↦ w i • fderiv ℝ (f i) y) := fun i hi y ↦
        ((hf i hi).contDiff.fderiv_right (m := 2) (by norm_num)).differentiable
          (by norm_num) y |>.const_smul (w i)
      rw [fderiv_finset_sum_eq s hdf2_i]
      have hsum2 : ((∑ i ∈ s, fderiv ℝ (fun y ↦ w i • fderiv ℝ (f i) y) x)
          (EuclideanSpace.single b 1)) (EuclideanSpace.single a 1) =
          ∑ i ∈ s, ((fderiv ℝ (fun y ↦ w i • fderiv ℝ (f i) y) x)
            (EuclideanSpace.single b 1)) (EuclideanSpace.single a 1) := by
        simp
      rw [hsum2]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hdf2 : Differentiable ℝ (fderiv ℝ (f i)) :=
        (hf i hi).contDiff.fderiv_right (m := 2) (by norm_num) |>.differentiable (by norm_num)
      rw [fderiv_const_mul_eq hdf2 (w i)]
      rfl
    rw [hmat]
    simp only [q, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
  rw [h3_sum, hhess_sum]
  have htri : |∑ i ∈ s, w i * iteratedFDeriv ℝ 3 (f i) x ![u, u, u]| ≤
      ∑ i ∈ s, |w i * iteratedFDeriv ℝ 3 (f i) x ![u, u, u]| := Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ i ∈ s, |w i * iteratedFDeriv ℝ 3 (f i) x ![u, u, u]| ≤
      2 * M' * (w i * q i) ^ ((3 : ℝ) / 2) := fun i hi ↦ by
    have hsm := ((hf i hi).smul_div_sqrt (hw i hi)).mono (hM_le i hi) |>.bound x u
    rw [iteratedFDeriv_const_mul (hf i hi).contDiff (w i) x u,
      dotProduct_hessianMat_const_mul (hf i hi).contDiff (w i) x u] at hsm
    exact hsm
  have hsum_rpow : ∑ i ∈ s, (w i * q i) ^ ((3 : ℝ) / 2) ≤
      (∑ i ∈ s, w i * q i) ^ ((3 : ℝ) / 2) := by
    set S : ℝ := ∑ i ∈ s, w i * q i
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi).le (hq_nonneg i hi)
    rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
    · have hall0 : ∀ i ∈ s, w i * q i = 0 := fun i hi ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          mul_nonneg (hw j hj).le (hq_nonneg j hj)).mp hS0.symm i hi
      have hzeros : ∑ i ∈ s, (w i * q i) ^ ((3 : ℝ) / 2) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hall0 i hi]
      rw [hzeros, ← hS0]; simp
    · have hle_S : ∀ i ∈ s, w i * q i ≤ S := fun i hi ↦
        Finset.single_le_sum (fun j hj ↦ mul_nonneg (hw j hj).le (hq_nonneg j hj)) hi
      have hrpow_le : ∀ i ∈ s, (w i * q i) ^ ((3 : ℝ) / 2) ≤ (w i * q i) * Real.sqrt S :=
        fun i hi ↦ by
          have ha : 0 ≤ w i * q i := mul_nonneg (hw i hi).le (hq_nonneg i hi)
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' ha (by norm_num),
            Real.rpow_one, ← Real.sqrt_eq_rpow]
          gcongr; exact hle_S i hi
      have hS32 : S * Real.sqrt S = S ^ ((3 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hS_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      calc ∑ i ∈ s, (w i * q i) ^ ((3 : ℝ) / 2)
          ≤ ∑ i ∈ s, (w i * q i) * Real.sqrt S := Finset.sum_le_sum hrpow_le
        _ = (∑ i ∈ s, w i * q i) * Real.sqrt S := (Finset.sum_mul s _ _).symm
        _ = S ^ ((3 : ℝ) / 2) := hS32
  calc |∑ i ∈ s, w i * iteratedFDeriv ℝ 3 (f i) x ![u, u, u]|
      ≤ ∑ i ∈ s, |w i * iteratedFDeriv ℝ 3 (f i) x ![u, u, u]| := htri
    _ ≤ ∑ i ∈ s, 2 * M' * (w i * q i) ^ ((3 : ℝ) / 2) := Finset.sum_le_sum hterm
    _ = 2 * M' * ∑ i ∈ s, (w i * q i) ^ ((3 : ℝ) / 2) := (Finset.mul_sum s _ _).symm
    _ ≤ 2 * M' * (∑ i ∈ s, w i * q i) ^ ((3 : ℝ) / 2) := by gcongr

/-- Positive weighted sum over `Finset.univ` on a nonempty finite index type `κ`:
if each `f i` is `Msc`-self-concordant and `w i > 0` for all `i`, then
`x ↦ ∑ i, w i * f i x` is `(Msc / √(min_i w i))`-self-concordant. -/
theorem IsSelfConcordant.sum_univ {κ : Type*} [Fintype κ] [Nonempty κ]
    {f : κ → EuclideanSpace ℝ ι → ℝ} {w : κ → ℝ} {Msc : ℝ}
    (hf : ∀ i, IsSelfConcordant (f i) Msc) (hw : ∀ i, 0 < w i) :
    IsSelfConcordant (fun x ↦ ∑ i, w i * f i x)
      (Msc / Real.sqrt (Finset.univ.inf' Finset.univ_nonempty w)) := by
  set wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  have hsqrt_pos : 0 < Real.sqrt wmin := Real.sqrt_pos.mpr hwmin_pos
  refine IsSelfConcordant.sum Finset.univ (fun i _ ↦ hf i) (fun i _ ↦ hw i)
    (div_nonneg (hf (Classical.arbitrary κ)).nonneg (Real.sqrt_nonneg wmin)) fun i _ ↦ ?_
  have hle : wmin ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
  exact div_le_div_of_nonneg_left (hf i).nonneg hsqrt_pos (Real.sqrt_le_sqrt hle)

end LowerBounds

/-! ### 5. Smooth non-quadratic benchmark witness -/

section Witnesses

/-- Smooth globally `1`-smooth, `1`-self-concordant function
`x ↦ x arctan x - (1 / 2) log (1 + x²)` with strictly positive second derivative `(1 + x²)^(-1)`
and nonzero third derivative. -/
@[expose]
noncomputable def atanIntegral1D (x : ℝ) : ℝ :=
  x * Real.arctan x - (1 / 2 : ℝ) * Real.log (1 + x ^ 2)

lemma atanIntegral1D_def (x : ℝ) :
    atanIntegral1D x = x * Real.arctan x - (1 / 2 : ℝ) * Real.log (1 + x ^ 2) := rfl

@[simp, grind =]
theorem atanIntegral1D_zero : atanIntegral1D 0 = 0 := by simp [atanIntegral1D_def]

/-- First derivative of `atanIntegral1D` is `Real.arctan`. -/
theorem hasDerivAt_atanIntegral1D (x : ℝ) : HasDerivAt atanIntegral1D (Real.arctan x) x := by
  have h1x : 1 + x ^ 2 ≠ 0 := by positivity
  have hquad : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
  have hsub := ((hasDerivAt_id x).mul (Real.hasDerivAt_arctan x)).fun_sub
    ((hquad.log h1x).const_mul (1 / 2 : ℝ))
  change HasDerivAt (fun t : ℝ ↦ t * Real.arctan t - (1 / 2 : ℝ) * Real.log (1 + t ^ 2))
    (Real.arctan x) x
  refine hsub.congr_deriv ?_
  simp only [id_eq]
  field_simp [h1x]
  ring

/-- `atanIntegral1D` is standard 1D self-concordant on all of `ℝ` with strictly positive second
derivative `1 / (1 + x²)`. -/
theorem isSelfConcordant1DOn_atanIntegral1D :
    Conic.IsSelfConcordant1DOn atanIntegral1D Set.univ := by
  refine ⟨isOpen_univ, ?_, fun x _ ↦ ?_⟩
  · have hpos : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ by positivity
    have hcd : ContDiff ℝ 3 (fun t : ℝ ↦ t * Real.arctan t - (1 / 2 : ℝ) * Real.log (1 + t ^ 2)) :=
      (contDiff_id.mul Real.contDiff_arctan).sub
        (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).log hpos))
    exact hcd.contDiffOn
  · have hd1_eq : deriv atanIntegral1D = Real.arctan :=
      funext fun u ↦ (hasDerivAt_atanIntegral1D u).deriv
    have hd2_eq : deriv (deriv atanIntegral1D) = fun u : ℝ ↦ 1 / (1 + u ^ 2) := by
      rw [hd1_eq]; exact funext fun u ↦ (Real.hasDerivAt_arctan u).deriv
    have hd3_at : HasDerivAt (fun u : ℝ ↦ 1 / (1 + u ^ 2)) (-2 * x / (1 + x ^ 2) ^ 2) x := by
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      have hquad : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      exact (hasDerivAt_const x (1 : ℝ)).fun_div hquad h1x |>.congr_deriv (by ring)
    have hd2_x : deriv (deriv atanIntegral1D) x = 1 / (1 + x ^ 2) := congrFun hd2_eq x
    have hd3_x : deriv (deriv (deriv atanIntegral1D)) x = -2 * x / (1 + x ^ 2) ^ 2 := by
      rw [hd2_eq]; exact hd3_at.deriv
    rw [hd2_x, hd3_x]
    have h1x : 0 < 1 + x ^ 2 := by positivity
    refine ⟨by positivity, ?_⟩
    have h_alg : (-2 * x / (1 + x ^ 2) ^ 2) ^ 2 = 4 * x ^ 2 / (1 + x ^ 2) ^ 4 := by
      field_simp [h1x.ne']; ring
    have h_rhs : 4 * (1 / (1 + x ^ 2)) ^ 3 = 4 * (1 + x ^ 2) / (1 + x ^ 2) ^ 4 := by
      field_simp [h1x.ne']
    rw [h_alg, h_rhs]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Sharpness witness: `atanIntegral1D` is not 1D self-concordant when rescaled by `1 / 4`
(corresponding to parameter `Msc = 1 / 2 < 1 / √2` at `x = 1`). -/
theorem not_isSelfConcordant1DOn_quarter_atanIntegral1D :
    ¬ Conic.IsSelfConcordant1DOn (fun x ↦ (1 / 4 : ℝ) * atanIntegral1D x) Set.univ := by
  intro h
  have hd3 := (h.2.2 1 (Set.mem_univ 1)).2
  have hd1_eq : deriv (fun x ↦ (1 / 4 : ℝ) * atanIntegral1D x) =
      fun u : ℝ ↦ (1 / 4 : ℝ) * Real.arctan u :=
    funext fun u ↦ ((hasDerivAt_atanIntegral1D u).const_mul (1 / 4 : ℝ)).deriv
  have hd2 : ∀ u : ℝ, HasDerivAt (fun x ↦ (1 / 4 : ℝ) * Real.arctan x)
      ((1 / 4 : ℝ) * (1 / (1 + u ^ 2))) u := fun u ↦ (Real.hasDerivAt_arctan u).const_mul _
  have hd2_eq : deriv (deriv (fun x ↦ (1 / 4 : ℝ) * atanIntegral1D x)) =
      fun u : ℝ ↦ (1 / 4 : ℝ) * (1 / (1 + u ^ 2)) := by
    rw [hd1_eq]; exact funext fun u ↦ (hd2 u).deriv
  have hd3_at1 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * (1 / (1 + x ^ 2)))
      (-1 / 8 : ℝ) 1 := by
    have hquad : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 2 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 1)
    have h11 : 1 + (1 : ℝ) ^ 2 ≠ 0 := by positivity
    convert ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_div hquad h11).const_mul
      (1 / 4 : ℝ) using 1
    norm_num
  have h2_val : deriv (deriv (fun x ↦ (1 / 4 : ℝ) * atanIntegral1D x)) 1 = 1 / 8 := by
    rw [hd2_eq]; norm_num
  have h3_val : deriv (deriv (deriv (fun x ↦ (1 / 4 : ℝ) * atanIntegral1D x))) 1 = -1 / 8 := by
    rw [hd2_eq]; exact hd3_at1.deriv
  rw [h2_val, h3_val] at hd3
  norm_num at hd3

end Witnesses

end Optimization
