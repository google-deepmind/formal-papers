module

public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import PaperLib.Analysis.Fourier.TorusGaussianWindow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Analysis.Fourier.TorusTransference
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multivariate Periodic Rademacher Multiplier and Product Khintchine Bounds

Multivariate periodic Rademacher multiplier bounds and $d$-fold Khintchine lower bounds on
the $d$-dimensional unit torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` equipped with Haar
probability measure `volume`, proved under standard Lean axioms:

1. **Product Rademacher multiplier bound** (`exists_rademacher_mixedDyadic_eLpNorm_le`): for
   $d \ge 1$ and $1 < p < \infty$, coordinate-wise tensorization of the one-dimensional
   periodic Mihlin–Hörmander theorem yields uniform $L^p(\mathbb{T}^d)$ bounds for randomized
   mixed dyadic partial sums.
2. **$d$-fold Khintchine lower bound** (`product_khintchine_lower_bound`): for $1 \le p \le 2$,
   induction on dimension using Kahane's inequality and Minkowski's inequality in $\ell^{2/p}$
   bounds the $\ell^2$ norm of a $d$-dimensional array by `(TauCeti.kahaneConst p 2 : ℝ) ^ d`
   times its $p$-th product Rademacher moment.

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace PaperLib.UnitAddTorus

open _root_.UnitAddTorus

/-! ### 0. Utility Lemmas -/

private lemma sum_piFinset_range_eq_univ {d J : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin d → ℕ) → M) :
    ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range J), g j =
      ∑ j : Fin d → Fin J, g (fun i ↦ (j i).val) :=
  Finset.sum_bij (fun j hj i ↦ ⟨j i, Finset.mem_range.mp ((Fintype.mem_piFinset.mp hj) i)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ by ext i; exact congr_arg Fin.val (congr_fun h i))
    (fun j _ ↦ ⟨fun i ↦ (j i).val, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (j i).isLt,
      by ext i; rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### 1. One-Dimensional Rademacher Multiplier Bound -/

section OneDimRademacher

private lemma card_mem_tsupport_le_three {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (x : ℝ) [DecidablePred (fun j ↦ x ∈ tsupport (φ j))] (s : Finset ℕ) :
    (s.filter fun j ↦ x ∈ tsupport (φ j)).card ≤ 3 := by
  set t := s.filter fun j ↦ x ∈ tsupport (φ j)
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht]
  refine (Finset.card_le_card (t := Finset.Ico (t.min' ht) (t.min' ht + 3)) fun m hm ↦ ?_).trans
    (by simp)
  rw [Finset.mem_Ico]
  refine ⟨Finset.min'_le t m hm, ?_⟩
  by_contra hge
  push Not at hge
  have hlo := (hφ.mem_tsupport_bounds (Finset.mem_filter.mp hm).2).1
  rw [ite_eq_right_iff.mpr fun h ↦ ((by omega : m ≠ 0) h).elim] at hlo
  have hhi := (hφ.mem_tsupport_bounds (Finset.mem_filter.mp (Finset.min'_mem t ht)).2).2
  have hle : (m : ℤ) - 1 ≤ ((t.min' ht : ℕ) : ℤ) + 1 :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hlo.trans hhi)
  omega

private def rademacherSymbol1D (φ : ℕ → ℝ → ℝ) (J : ℕ) (ε : ℕ → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ∑ j ∈ Finset.range J, ((ε j * φ j (ξ 0) : ℝ) : ℂ)

private lemma contDiff_rademacherSymbol1D {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (J : ℕ) (ε : ℕ → ℝ) : ContDiff ℝ ∞ (rademacherSymbol1D φ J ε) := by
  unfold rademacherSymbol1D
  refine ContDiff.sum fun j _ ↦ Complex.ofRealCLM.contDiff.comp <|
    contDiff_const.mul ((hφ.contDiff j).comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff)

private lemma norm_euclideanSpace_fin1 (ξ : EuclideanSpace ℝ (Fin 1)) : ‖ξ‖ = |ξ 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma norm_rademacherSymbol1D_le {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {C₀ : ℝ} (hC₀_nonneg : 0 ≤ C₀) (hC₀ : ∀ j x, |φ j x| ≤ C₀)
    (J : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖rademacherSymbol1D φ J ε ξ‖ ≤ 3 * C₀ := by
  classical
  unfold rademacherSymbol1D
  have hfilt : ∑ j ∈ Finset.range J, ((ε j * φ j (ξ 0) : ℝ) : ℂ) =
      ∑ j ∈ (Finset.range J).filter (fun j ↦ φ j (ξ 0) ≠ 0), ((ε j * φ j (ξ 0) : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  rw [hfilt]
  calc
    ‖∑ j ∈ (Finset.range J).filter (fun j ↦ φ j (ξ 0) ≠ 0), ((ε j * φ j (ξ 0) : ℝ) : ℂ)‖
        ≤ ∑ _j ∈ (Finset.range J).filter (fun j ↦ φ j (ξ 0) ≠ 0), C₀ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          calc |ε j| * |φ j (ξ 0)| ≤ 1 * C₀ :=
                mul_le_mul (hε j) (hC₀ j (ξ 0)) (abs_nonneg _) zero_le_one
            _ = C₀ := one_mul C₀
    _ = (((Finset.range J).filter (fun j ↦ φ j (ξ 0) ≠ 0)).card : ℝ) * C₀ := by simp
    _ ≤ 3 * C₀ := by gcongr; exact_mod_cast hφ.card_nonzero_le_three (ξ 0) (Finset.range J)

private lemma norm_fderiv_rademacherSymbol1D_le {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {C₁ : ℝ} (hC₁_nonneg : 0 ≤ C₁) (hC₁ : ∀ j x, (2 : ℝ) ^ j * |deriv (φ j) x| ≤ C₁)
    (J : ℕ) {ε : ℕ → ℝ} (hε : ∀ j, |ε j| ≤ 1) {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) :
    ‖fderiv ℝ (rademacherSymbol1D φ J ε) ξ‖ ≤ (6 * C₁) / ‖ξ‖ := by
  classical
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [le_div_iff₀ hξ_pos]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ by
    rw [one_mul, norm_euclideanSpace_fin1]; simp [L]
  have hofReal_norm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  let D : ℕ → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := fun j ↦
    Complex.ofRealCLM.comp
      (ε j • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (φ j) (ξ 0))).comp L))
  have hhas : ∀ j ∈ Finset.range J,
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ ((ε j * φ j (v 0) : ℝ) : ℂ)) (D j) ξ := by
    intro j _
    have hdφ : HasDerivAt (φ j) (deriv (φ j) (ξ 0)) (ξ 0) :=
      ((hφ.contDiff j).differentiable (by simp) (ξ 0)).hasDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp ξ
      ((hdφ.hasFDerivAt.comp ξ L.hasFDerivAt).const_mul (ε j))
  have hfderiv : fderiv ℝ (rademacherSymbol1D φ J ε) ξ = ∑ j ∈ Finset.range J, D j := by
    have heq : rademacherSymbol1D φ J ε =
        ∑ j ∈ Finset.range J, fun v : EuclideanSpace ℝ (Fin 1) ↦ ((ε j * φ j (v 0) : ℝ) : ℂ) := by
      ext v; simp [rademacherSymbol1D]
    rw [heq]
    exact (HasFDerivAt.sum hhas).fderiv
  have hD_norm : ∀ j, ‖D j‖ ≤ |deriv (φ j) (ξ 0)| := fun j ↦ by
    have hts : ‖ContinuousLinearMap.toSpanSingleton ℝ (deriv (φ j) (ξ 0))‖ ≤
        |deriv (φ j) (ξ 0)| :=
      ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun t ↦ by
        simp [Real.norm_eq_abs, mul_comm]
    calc
      ‖D j‖ ≤ ‖Complex.ofRealCLM‖ *
          (‖ε j‖ * (‖ContinuousLinearMap.toSpanSingleton ℝ (deriv (φ j) (ξ 0))‖ * ‖L‖)) := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
              (norm_nonneg _)
      _ ≤ 1 * (1 * (|deriv (φ j) (ξ 0)| * 1)) := by
            gcongr; simpa [Real.norm_eq_abs] using hε j
      _ = |deriv (φ j) (ξ 0)| := by ring
  have hsum_bd : ‖fderiv ℝ (rademacherSymbol1D φ J ε) ξ‖ ≤
      ∑ j ∈ (Finset.range J).filter (fun j ↦ ξ 0 ∈ tsupport (φ j)), |deriv (φ j) (ξ 0)| := by
    rw [hfderiv]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hD_norm j).trans_eq ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · have hev : φ j =ᶠ[𝓝 (ξ 0)] 0 := notMem_tsupport_iff_eventuallyEq.mp hj
      simp [hev.deriv_eq]
  calc
    ‖fderiv ℝ (rademacherSymbol1D φ J ε) ξ‖ * ‖ξ‖
        ≤ (∑ j ∈ (Finset.range J).filter (fun j ↦ ξ 0 ∈ tsupport (φ j)),
            |deriv (φ j) (ξ 0)|) * |ξ 0| := by
          rw [← norm_euclideanSpace_fin1]
          exact mul_le_mul_of_nonneg_right hsum_bd hξ_pos.le
    _ = ∑ j ∈ (Finset.range J).filter (fun j ↦ ξ 0 ∈ tsupport (φ j)),
          |deriv (φ j) (ξ 0)| * |ξ 0| := Finset.sum_mul _ _ _
    _ ≤ ∑ _j ∈ (Finset.range J).filter (fun j ↦ ξ 0 ∈ tsupport (φ j)), (2 * C₁) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hhi : |ξ 0| ≤ 2 * (2 : ℝ) ^ j := by
            have h := (hφ.mem_tsupport_bounds (Finset.mem_filter.mp hj).2).2
            simpa [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using h
          calc |deriv (φ j) (ξ 0)| * |ξ 0|
              ≤ |deriv (φ j) (ξ 0)| * (2 * (2 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left hhi (abs_nonneg _)
            _ = 2 * ((2 : ℝ) ^ j * |deriv (φ j) (ξ 0)|) := by ring
            _ ≤ 2 * C₁ := mul_le_mul_of_nonneg_left (hC₁ j (ξ 0)) zero_le_two
    _ = (((Finset.range J).filter (fun j ↦ ξ 0 ∈ tsupport (φ j))).card : ℝ) * (2 * C₁) := by
          simp
    _ ≤ 3 * (2 * C₁) := by
          gcongr; exact_mod_cast card_mem_tsupport_le_three hφ (ξ 0) (Finset.range J)
    _ = 6 * C₁ := by ring

private lemma exists_rademacher1D_mihlin_const {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ) :
    ∃ A : ℝ≥0, 0 < (A : ℝ) ∧ ∀ (J : ℕ) (ε : ℕ → ℝ), (∀ j, |ε j| ≤ 1) →
      ∀ k ≤ 1, ∀ ξ : EuclideanSpace ℝ (Fin 1), ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (rademacherSymbol1D φ J ε) ξ‖ ≤ A / ‖ξ‖ ^ k := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hφ.exists_abs_le
  obtain ⟨C₁_raw, hC₁_raw⟩ := hφ.exists_deriv_bound 1
  let C₁ : ℝ := max C₁_raw 0
  have hC₁ : ∀ j x, (2 : ℝ) ^ j * |deriv (φ j) x| ≤ C₁ := fun j x ↦ by
    have h := hC₁_raw j x; rw [mul_one, iteratedDeriv_one] at h; exact h.trans (le_max_left _ _)
  let A_real : ℝ := max (3 * C₀) (6 * C₁)
  have hA_pos : 0 < A_real := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Real.toNNReal A_real, by simpa [Real.coe_toNNReal _ hA_pos.le] using hA_pos, ?_⟩
  intro J ε hε k hk ξ hξ
  rw [Real.coe_toNNReal _ hA_pos.le]
  interval_cases k
  · simp only [norm_iteratedFDeriv_zero, pow_zero, div_one]
    exact (norm_rademacherSymbol1D_le hφ hC₀_pos.le hC₀ J hε ξ).trans (le_max_left _ _)
  · simp only [norm_iteratedFDeriv_one, pow_one]
    exact (norm_fderiv_rademacherSymbol1D_le hφ (le_max_right _ _) hC₁ J hε hξ).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg ξ))

private lemma exists_rademacher1D_trigPoly_eLpNorm_le {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (ε : ℕ → ℝ), (∀ j, |ε j| ≤ 1) →
      ∀ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → ℂ),
        eLpNorm (torusTrigPoly s (fun k ↦
            (∑ j ∈ Finset.range J, ((ε j * φ j (k 0 : ℝ) : ℝ) : ℂ)) * c k)) p volume ≤
          ENNReal.ofReal C * eLpNorm (torusTrigPoly s c) p volume := by
  obtain ⟨C_M, hC_M⟩ :=
    eLpNorm_torusTrigPoly_mihlin_le (d := 1) le_rfl (N := 1) (by omega) hp hp_top
  obtain ⟨A, -, hA⟩ := exists_rademacher1D_mihlin_const hφ
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hφ.exists_abs_le
  refine ⟨(C_M : ℝ) * (A : ℝ) + 3 * C₀, by positivity, fun J ε hε s c ↦ ?_⟩
  have hmihlin := hC_M (contDiff_rademacherSymbol1D hφ J ε).contDiffOn (hA J ε hε) s c
  let f₀ := torusTrigPoly s (fun k ↦
    (if k = 0 then 0 else rademacherSymbol1D φ J ε (WithLp.toLp 2 fun i ↦ (k i : ℝ))) * c k)
  let z0 : ℂ := rademacherSymbol1D φ J ε 0 * mFourierCoeff (torusTrigPoly s c) 0
  have hsplit : torusTrigPoly s (fun k ↦
        (∑ j ∈ Finset.range J, ((ε j * φ j (k 0 : ℝ) : ℝ) : ℂ)) * c k) = f₀ + fun _ ↦ z0 := by
    ext x
    simp only [Pi.add_apply, f₀, z0, torusTrigPoly_apply, mFourierCoeff_torusTrigPoly]
    by_cases h0s : (0 : Fin 1 → ℤ) ∈ s
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h0s).elim, ← Finset.add_sum_erase s _ h0s,
        ← Finset.add_sum_erase s _ h0s]
      simp only [ite_true, zero_mul, zero_add, mFourier_zero, FunLike.coe_one,
        Pi.one_apply, mul_one]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [(Finset.mem_erase.mp hk).1, rademacherSymbol1D]
      · simp [rademacherSymbol1D]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h0s h).elim, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ 0 := fun h ↦ h0s (h ▸ hk)
      simp [hkne, rademacherSymbol1D]
  rw [hsplit]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hconst_bd : eLpNorm (fun _ : UnitAddTorus (Fin 1) ↦ z0) p volume ≤
      ENNReal.ofReal (3 * C₀) * eLpNorm (torusTrigPoly s c) p volume := by
    rw [eLpNorm_const z0 hp0 (NeZero.ne volume)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one]
    have hcoeff :
        ‖mFourierCoeff (torusTrigPoly s c) 0‖ₑ ≤ eLpNorm (torusTrigPoly s c) p volume := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      calc ‖∫ x : UnitAddTorus (Fin 1), mFourier (-(0 : Fin 1 → ℤ)) x • torusTrigPoly s c x‖ₑ
          ≤ ∫⁻ x : UnitAddTorus (Fin 1),
              ‖mFourier (-(0 : Fin 1 → ℤ)) x • torusTrigPoly s c x‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ x : UnitAddTorus (Fin 1), ‖torusTrigPoly s c x‖ₑ := by
            simp [neg_zero, mFourier_zero]
        _ = eLpNorm (torusTrigPoly s c) 1 volume :=
            (eLpNorm_one_eq_lintegral_eNorm
              (continuous_torusTrigPoly _ _).aestronglyMeasurable).symm
        _ ≤ eLpNorm (torusTrigPoly s c) p volume := eLpNorm_le_eLpNorm_of_exponent_le hp.le
    calc ‖z0‖ₑ = ‖rademacherSymbol1D φ J ε 0‖ₑ * ‖mFourierCoeff (torusTrigPoly s c) 0‖ₑ := by
          simp [z0]
      _ ≤ ENNReal.ofReal (3 * C₀) * eLpNorm (torusTrigPoly s c) p volume := by
          gcongr; rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_rademacherSymbol1D_le hφ hC₀_pos.le hC₀ J hε 0)
  calc
    eLpNorm (f₀ + fun _ ↦ z0) p volume
        ≤ eLpNorm f₀ p volume + eLpNorm (fun _ : UnitAddTorus (Fin 1) ↦ z0) p volume :=
          eLpNorm_add_le hp.le
    _ ≤ ((C_M : ℝ≥0∞) * (A : ℝ≥0∞) + ENNReal.ofReal (3 * C₀)) *
          eLpNorm (torusTrigPoly s c) p volume := by
          rw [add_mul]; exact add_le_add hmihlin hconst_bd
    _ = ENNReal.ofReal ((C_M : ℝ) * (A : ℝ) + 3 * C₀) * eLpNorm (torusTrigPoly s c) p volume := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_coe_nnreal]

end OneDimRademacher

/-! ### 2. Multivariate Product Rademacher Multiplier Bound via Fubini -/

section MultiDimRademacher

private lemma mixedDyadicBlock_torusTrigPoly {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) (j : Fin d → ℕ)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    mixedDyadicBlock φ j (torusTrigPoly s c) =
      torusTrigPoly s (fun k ↦ (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * c k) := by
  refine eq_of_mFourierCoeff_eq_of_continuous (continuous_mixedDyadicBlock _ _ _)
    (continuous_torusTrigPoly _ _) fun k ↦ ?_
  rw [mFourierCoeff_mixedDyadicBlock hφ, mFourierCoeff_torusTrigPoly, mFourierCoeff_torusTrigPoly]
  split_ifs <;> ring

private lemma eLpNorm_coord_multiplier_le {n : ℕ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (μ : ℤ → ℂ) {M : ℝ≥0∞} (hM_top : M ≠ (∞ : ℝ≥0∞))
    (hM : ∀ (s₁ : Finset (Fin 1 → ℤ)) (c₁ : (Fin 1 → ℤ) → ℂ),
      eLpNorm (torusTrigPoly s₁ (fun k ↦ μ (k 0) * c₁ k)) p volume ≤
        M * eLpNorm (torusTrigPoly s₁ c₁) p volume)
    (i₀ : Fin (n + 1)) (s : Finset (Fin (n + 1) → ℤ)) (c : (Fin (n + 1) → ℤ) → ℂ) :
    eLpNorm (torusTrigPoly s (fun k ↦ μ (k i₀) * c k)) p volume ≤
      M * eLpNorm (torusTrigPoly s c) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (continuous_torusTrigPoly _ _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (continuous_torusTrigPoly _ _).aestronglyMeasurable]
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ (volume : Measure UnitAddCircle)) i₀
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  have hvol_eq : ∀ k : ℕ, (volume : Measure (UnitAddTorus (Fin k))) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure UnitAddCircle)) := fun _ ↦ by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, hhaar]
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure UnitAddCircle) := by
    rw [hvol_eq 1]
    exact MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hsplit_int : ∀ F : UnitAddTorus (Fin (n + 1)) → ℂ, Continuous F →
      ∫⁻ x : UnitAddTorus (Fin (n + 1)), ‖F x‖ₑ ^ p.toReal =
        ∫⁻ y : UnitAddTorus (Fin n),
          ∫⁻ t : UnitAddTorus (Fin 1), ‖F (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal := by
    intro F hF
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ UnitAddCircle) i₀
    let g : UnitAddCircle × UnitAddTorus (Fin n) → ℝ≥0∞ :=
      fun z ↦ ‖F (i₀.insertNth z.1 z.2)‖ₑ ^ p.toReal
    have hg_meas : Measurable g :=
      ((hF.comp (by fun_prop)).eNorm.measurable).pow_const p.toReal
    have hcomp : ∀ x : UnitAddTorus (Fin (n + 1)), g (e x) = ‖F x‖ₑ ^ p.toReal := fun x ↦ by
      simp [g, e]
    rw [hvol_eq (n + 1)]
    calc ∫⁻ x, ‖F x‖ₑ ^ p.toReal ∂Measure.pi (fun _ : Fin (n +
      1) ↦ (volume : Measure UnitAddCircle))
        = ∫⁻ x, g (e x) ∂Measure.pi (fun _ : Fin (n + 1) ↦ (volume : Measure UnitAddCircle)) := by
          simp_rw [hcomp]
      _ = ∫⁻ z, g z ∂((volume : Measure UnitAddCircle).prod
            (Measure.pi fun _ : Fin n ↦ (volume : Measure UnitAddCircle))) :=
          hmp.lintegral_comp_emb e.measurableEmbedding g
      _ = ∫⁻ y : UnitAddTorus (Fin n), ∫⁻ u : UnitAddCircle, g (u, y) := by
          rw [← hvol_eq n, MeasureTheory.lintegral_prod_symm _ hg_meas.aemeasurable]
      _ = ∫⁻ y : UnitAddTorus (Fin n),
            ∫⁻ t : UnitAddTorus (Fin 1), ‖F (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal := by
          refine MeasureTheory.lintegral_congr fun y ↦ ?_
          exact (hmp1.lintegral_comp_emb
            (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).measurableEmbedding
            (fun u ↦ g (u, y))).symm
  rw [hsplit_int _ (continuous_torusTrigPoly _ _), hsplit_int _ (continuous_torusTrigPoly _ _)]
  have hinner : ∀ y : UnitAddTorus (Fin n),
      ∫⁻ t : UnitAddTorus (Fin 1),
          ‖torusTrigPoly s (fun k ↦ μ (k i₀) * c k) (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal ≤
        M ^ p.toReal *
          ∫⁻ t : UnitAddTorus (Fin 1),
            ‖torusTrigPoly s c (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal := by
    intro y
    let s₁ : Finset (Fin 1 → ℤ) := s.image (fun k _ ↦ k i₀)
    let c_y : (Fin 1 → ℤ) → ℂ := fun m ↦
      ∑ k ∈ s.filter (fun k ↦ k i₀ = m 0),
        c k * ∏ j : Fin n, AddCircle.fourier (k (i₀.succAbove j)) (y j)
    have hslice : ∀ (w : (Fin (n + 1) → ℤ) → ℂ) (w₁ : (Fin 1 → ℤ) → ℂ),
        (∀ m : Fin 1 → ℤ, w₁ m = ∑ k ∈ s.filter (fun k ↦ k i₀ = m 0),
          w k * ∏ j : Fin n, AddCircle.fourier (k (i₀.succAbove j)) (y j)) →
        ∀ t : UnitAddTorus (Fin 1),
          torusTrigPoly s w (i₀.insertNth (t 0) y) = torusTrigPoly s₁ w₁ t := by
      intro w w₁ hw₁ t
      simp only [torusTrigPoly_apply, hw₁]
      have hmf : ∀ k : Fin (n + 1) → ℤ, mFourier k (i₀.insertNth (t 0) y) =
          (∏ j : Fin n, AddCircle.fourier (k (i₀.succAbove j)) (y j)) *
            mFourier (fun _ : Fin 1 ↦ k i₀) t := fun k ↦ by
        simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_succAbove _ i₀,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.prod_univ_one]; ring
      simp_rw [hmf, ← mul_assoc]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k _ ↦ k i₀) (t := s₁)
        (fun k hk ↦ Finset.mem_image_of_mem _ hk)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr ?_ fun k hk ↦ ?_
      · ext k; simp only [Finset.mem_filter, and_congr_right_iff]
        exact fun _ ↦ ⟨fun h ↦ congr_fun h 0, fun h ↦ by ext i; fin_cases i; exact h⟩
      · have hki : (fun _ : Fin 1 ↦ k i₀) = m :=
          funext fun i ↦ by fin_cases i; exact (Finset.mem_filter.mp hk).2
        rw [hki]
    have h1 := hslice c c_y (fun _ ↦ rfl)
    have h2 : ∀ t, torusTrigPoly s (fun k ↦ μ (k i₀) * c k) (i₀.insertNth (t 0) y) =
        torusTrigPoly s₁ (fun m ↦ μ (m 0) * c_y m) t :=
      hslice _ _ fun m ↦ by
        simp only [c_y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, mul_assoc]
    simp_rw [h1, h2]
    have hbd := hM s₁ c_y
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (continuous_torusTrigPoly _ _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (continuous_torusTrigPoly _ _).aestronglyMeasurable] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd hp_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    exact hpow
  calc
    (∫⁻ y : UnitAddTorus (Fin n), ∫⁻ t : UnitAddTorus (Fin 1),
        ‖torusTrigPoly s (fun k ↦ μ (k i₀) * c k) (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal) ^
        (1 / p.toReal)
        ≤ (∫⁻ y : UnitAddTorus (Fin n), M ^ p.toReal *
            ∫⁻ t : UnitAddTorus (Fin 1),
              ‖torusTrigPoly s c (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow (MeasureTheory.lintegral_mono hinner) (by positivity)
    _ = (M ^ p.toReal *
          ∫⁻ y : UnitAddTorus (Fin n), ∫⁻ t : UnitAddTorus (Fin 1),
            ‖torusTrigPoly s c (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [MeasureTheory.lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hM_top)]
    _ = M * (∫⁻ y : UnitAddTorus (Fin n), ∫⁻ t : UnitAddTorus (Fin 1),
          ‖torusTrigPoly s c (i₀.insertNth (t 0) y)‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

/-- **Multivariate periodic Rademacher multiplier bound**: for $d \ge 1$ and $1 < p < \infty$,
there exists $C > 0$ depending only on $d$ and $p$ such that for every truncation level $J$,
every bounded sequence of coordinate multipliers $|\varepsilon_i(j)| \le 1$, and every
trigonometric polynomial $f$, the randomized mixed dyadic partial sum satisfies
$\|\sum_{j \in [0,J)^d} (\prod_i \varepsilon_i(j_i)) \Delta_j f\|_{L^p(\mathbb{T}^d)}
\le C \|f\|_{L^p(\mathbb{T}^d)}$. -/
theorem exists_rademacher_mixedDyadic_eLpNorm_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (ε : Fin d → ℕ → ℝ), (∀ i j, |ε i j| ≤ 1) →
      ∀ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
        eLpNorm (fun x ↦ ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range J),
            ((∏ i, ε i (j i) : ℝ) : ℂ) *
              mixedDyadicBlock canonicalDyadicUnityDecomp j (torusTrigPoly s c) x) p volume ≤
          ENNReal.ofReal C * eLpNorm (torusTrigPoly s c) p volume := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_rademacher1D_trigPoly_eLpNorm_le isDyadicUnityDecomp_canonical hp hp_top
  refine ⟨C₁ ^ (n + 1), pow_pos hC₁_pos _, fun J ε hε s c ↦ ?_⟩
  let φ := canonicalDyadicUnityDecomp
  let w : Fin (n + 1) → ℤ → ℂ := fun i m ↦
    ∑ j ∈ Finset.range J, ((ε i j * φ j (m : ℝ) : ℝ) : ℂ)
  have hfun : (fun x ↦ ∑ j ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ Finset.range J),
        ((∏ i, ε i (j i) : ℝ) : ℂ) * mixedDyadicBlock φ j (torusTrigPoly s c) x) =
      torusTrigPoly s (fun k ↦ (∏ i : Fin (n + 1), w i (k i)) * c k) := by
    ext x
    simp_rw [mixedDyadicBlock_torusTrigPoly (φ := φ) isDyadicUnityDecomp_canonical,
      torusTrigPoly_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    rw [sum_piFinset_range_eq_univ]
    simp only [w]
    have hprod_fin : ∏ i : Fin (n + 1),
          ∑ j ∈ Finset.range J, ((ε i j * φ j (k i : ℝ) : ℝ) : ℂ) =
        ∏ i : Fin (n + 1), ∑ j : Fin J, ((ε i j.val * φ j.val (k i : ℝ) : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun i _ ↦
        (Fin.sum_univ_eq_sum_range (fun j ↦ ((ε i j * φ j (k i : ℝ) : ℝ) : ℂ)) J).symm
    rw [hprod_fin, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; rw [← Finset.prod_mul_distrib]
  rw [hfun]
  have hind : ∀ m : ℕ, (hm : m ≤ n + 1) →
      eLpNorm (torusTrigPoly s (fun k ↦
          (∏ i : Fin (n + 1), if i.val < m then w i (k i) else 1) * c k)) p volume ≤
        ENNReal.ofReal (C₁ ^ m) * eLpNorm (torusTrigPoly s c) p volume := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      let i₀ : Fin (n + 1) := ⟨m, hm⟩
      let c_prev : (Fin (n + 1) → ℤ) → ℂ := fun k ↦
        (∏ i : Fin (n + 1), if i.val < m then w i (k i) else 1) * c k
      have hstep_eq :
          (fun k ↦ (∏ i : Fin (n + 1), if i.val < m + 1 then w i (k i) else 1) * c k) =
            fun k ↦ w i₀ (k i₀) * c_prev k := by
        ext k
        simp only [c_prev, ← mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [i₀, Nat.lt_succ_self, Nat.lt_irrefl, ite_true, ite_false, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hine : i.val ≠ m := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [show i.val < m + 1 ↔ i.val < m by omega]
      rw [hstep_eq]
      calc
        eLpNorm (torusTrigPoly s (fun k ↦ w i₀ (k i₀) * c_prev k)) p volume
            ≤ ENNReal.ofReal C₁ * eLpNorm (torusTrigPoly s c_prev) p volume :=
              eLpNorm_coord_multiplier_le hp hp_top (w i₀) ENNReal.ofReal_ne_top
                (hC₁ J (ε i₀) (hε i₀)) i₀ s c_prev
        _ ≤ ENNReal.ofReal C₁ *
              (ENNReal.ofReal (C₁ ^ m) * eLpNorm (torusTrigPoly s c) p volume) := by
              gcongr; exact ih (Nat.le_of_succ_le hm)
        _ = ENNReal.ofReal (C₁ ^ (m + 1)) * eLpNorm (torusTrigPoly s c) p volume := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁_pos.le, pow_succ']
  have hfull := hind (n + 1) le_rfl
  convert hfull using 2
  congr 1; ext k; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by simp [i.is_lt]

end MultiDimRademacher

/-! ### 3. Multivariate Khintchine Lower Bound -/

section ProductKhintchine

private lemma card_units_int : Fintype.card ℤˣ = 2 := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  rw [Fintype.card, huniv, Finset.card_pair (by decide : (1 : ℤˣ) ≠ -1)]

private lemma khintchine_1D_pow {J : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (b : Fin J → ℂ) :
    (∑ j : Fin J, ‖b j‖ ^ 2) ^ (p / 2) ≤
      ((TauCeti.kahaneConst p 2 : ℝ) ^ p) * (((2 : ℝ) ^ J)⁻¹ *
        ∑ ε : Fin J → ℤˣ, ‖∑ j : Fin J, (((ε j : ℤ) : ℝ) : ℂ) * b j‖ ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hkh : ‖WithLp.toLp 2 b‖ ≤
      (TauCeti.kahaneConst p 2 : ℝ) * TauCeti.rademacherMoment p b := by
    rw [← TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℂ]
    exact TauCeti.rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment hp_pos b
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hkh hp_pos.le
  rw [Real.mul_rpow (NNReal.coe_nonneg _) (TauCeti.rademacherMoment_nonneg p b),
    TauCeti.rademacherMoment_rpow p b] at hpow
  have hlhs : ‖WithLp.toLp 2 b‖ ^ p = (∑ j : Fin J, ‖b j‖ ^ 2) ^ (p / 2) := by
    rw [PiLp.norm_eq_sum (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    congr 1; ring
  have hrhs : (Finset.univ.expect fun ε : Fin J → ℤˣ ↦ ‖∑ j : Fin J, ε j • b j‖ ^ p) =
      ((2 : ℝ) ^ J)⁻¹ * ∑ ε : Fin J → ℤˣ, ‖∑ j : Fin J, (((ε j : ℤ) : ℝ) : ℂ) * b j‖ ^ p := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, card_units_int, Nat.cast_pow, Nat.cast_ofNat]
    congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_; congr 2
    refine Finset.sum_congr rfl fun j _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rwa [hlhs, hrhs] at hpow

/-- **$d$-fold Khintchine lower bound**: for $1 \le p \le 2$ and any $d$-dimensional complex array
$a : (\mathrm{Fin}\, d \to \mathrm{Fin}\, J) \to \mathbb{C}$,
$\left(\sum_j |a_j|^2\right)^{1/2} \le K(p, 2)^d
\left(2^{-d J} \sum_{\varepsilon} \left|\sum_j (\prod_i \varepsilon_i(j_i))
a_j\right|^p\right)^{1/p}$,
where $K(p, 2) = \mathrm{kahaneConst}\, p\, 2$. -/
theorem product_khintchine_lower_bound {d J : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (a : (Fin d → Fin J) → ℂ) :
    (∑ j : Fin d → Fin J, ‖a j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (TauCeti.kahaneConst p 2 : ℝ) ^ d *
        ((((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε : Fin d → Fin J → ℤˣ,
          ‖∑ j : Fin d → Fin J,
            ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) * a j‖ ^ p)) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  set K : ℝ := (TauCeti.kahaneConst p 2 : ℝ)
  have hK_nonneg : 0 ≤ K := NNReal.coe_nonneg _
  induction d with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, inv_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
      Fin.prod_univ_zero, Complex.ofReal_one]
    rw [← Real.rpow_natCast ‖a default‖ 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul (norm_nonneg _)]
    simp [hp_pos.ne']
  | succ d ih =>
    let b : (Fin d → Fin J → ℤˣ) → Fin J → ℂ := fun ε' k ↦
      ∑ j' : Fin d → Fin J,
        ((∏ i : Fin d, (ε' i (j' i) : ℤ) : ℝ) : ℂ) * a (Fin.cons k j')
    have hsplit_a : ∑ j : Fin (d + 1) → Fin J, ‖a j‖ ^ 2 =
        ∑ k : Fin J, ∑ j' : Fin d → Fin J, ‖a (Fin.cons k j')‖ ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact ((Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin J).sum_comp (fun j ↦ ‖a j‖ ^ 2)).symm
    let r : ℝ := 2 / p
    have hr1 : 1 ≤ r := (one_le_div hp_pos).mpr hp2
    have hr_pos : 0 < r := by linarith
    have : Fact (1 ≤ ENNReal.ofReal r) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1⟩
    let v : (Fin d → Fin J → ℤˣ) → WithLp (ENNReal.ofReal r) (Fin J → ℝ) :=
      fun ε' ↦ WithLp.toLp (ENNReal.ofReal r) (fun k ↦ ‖b ε' k‖ ^ p)
    have hmink : (∑ k : Fin J,
          (((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ, ‖b ε' k‖ ^ p) ^ r) ^ (1 / r) ≤
        ((2 : ℝ) ^ (d * J))⁻¹ *
          ∑ ε' : Fin d → Fin J → ℤˣ, (∑ k : Fin J, ‖b ε' k‖ ^ 2) ^ (p / 2) := by
      have hns : ‖((2 : ℝ) ^ (d * J))⁻¹ • ∑ ε' : Fin d → Fin J → ℤˣ, v ε'‖ ≤
          ((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ, ‖v ε'‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      have htoR : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
      have hl : ‖((2 : ℝ) ^ (d * J))⁻¹ • ∑ ε' : Fin d → Fin J → ℤˣ, v ε'‖ =
          (∑ k : Fin J,
            (((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ, ‖b ε' k‖ ^ p) ^ r) ^ (1 / r) := by
        rw [PiLp.norm_eq_sum (by rw [htoR]; exact hr_pos), htoR]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hc : (((2 : ℝ) ^ (d * J))⁻¹ • ∑ ε' : Fin d → Fin J → ℤˣ, v ε') k =
            ((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ, ‖b ε' k‖ ^ p := by
          simp [v, smul_eq_mul]
        rw [hc, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hv : ∀ ε', ‖v ε'‖ = (∑ k : Fin J, ‖b ε' k‖ ^ 2) ^ (p / 2) := fun ε' ↦ by
        rw [PiLp.norm_eq_sum (by rw [htoR]; exact hr_pos), htoR, show 1 / r = p / 2 by simp [r]]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [v, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hp_pos.ne', Real.rpow_two]
      rw [hl] at hns; simpa only [hv] using hns
    have hstep1 : (∑ j : Fin (d + 1) → Fin J, ‖a j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        K ^ d * (((2 : ℝ) ^ (d * J))⁻¹ *
          ∑ ε' : Fin d → Fin J → ℤˣ, (∑ k : Fin J, ‖b ε' k‖ ^ 2) ^ (p / 2)) ^ (1 / p) := by
      have hsum_le : ∑ j : Fin (d + 1) → Fin J, ‖a j‖ ^ 2 ≤ (K ^ d) ^ 2 *
          ∑ k : Fin J,
            (((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ, ‖b ε' k‖ ^ p) ^ r := by
        rw [hsplit_a, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hsq := pow_le_pow_left₀
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
          (ih (fun j' ↦ a (Fin.cons k j'))) 2
        rw [mul_pow] at hsq
        have hL : ((∑ j' : Fin d → Fin J, ‖a (Fin.cons k j')‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
            ∑ j' : Fin d → Fin J, ‖a (Fin.cons k j')‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          norm_num
        have hR : ((((2 : ℝ) ^ (d * J))⁻¹ *
              ∑ ε' : Fin d → Fin J → ℤˣ, ‖b ε' k‖ ^ p) ^ (1 / p)) ^ 2 =
            (((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ, ‖b ε' k‖ ^ p) ^ r := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; simp only [r]; push_cast; ring
        rwa [hL, hR] at hsq
      have h12 := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_natCast (K ^ d) 2, ← Real.rpow_mul (pow_nonneg hK_nonneg _)] at h12
      norm_num at h12
      have hrp := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) _)
        hmink (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _),
        show (1 / r) * (1 / p) = 1 / 2 by simp only [r]; field_simp] at hrp
      exact h12.trans (mul_le_mul_of_nonneg_left hrp (pow_nonneg hK_nonneg _))
    have hkh_avg : ((2 : ℝ) ^ (d * J))⁻¹ *
          ∑ ε' : Fin d → Fin J → ℤˣ, (∑ k : Fin J, ‖b ε' k‖ ^ 2) ^ (p / 2) ≤
        K ^ p * (((2 : ℝ) ^ ((d + 1) * J))⁻¹ * ∑ ε : Fin (d + 1) → Fin J → ℤˣ,
          ‖∑ j : Fin (d + 1) → Fin J, ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) * a j‖ ^ p) := by
      have hsplit_eps : ∑ ε : Fin (d + 1) → Fin J → ℤˣ,
            ‖∑ j : Fin (d + 1) → Fin J, ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) * a j‖ ^ p =
          ∑ ε' : Fin d → Fin J → ℤˣ, ∑ ε₀ : Fin J → ℤˣ,
            ‖∑ k : Fin J, (((ε₀ k : ℤ) : ℝ) : ℂ) * b ε' k‖ ^ p := by
        rw [← (Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin J → ℤˣ).sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε' _ ↦ Finset.sum_congr rfl fun ε₀ _ ↦ ?_
        congr 2
        rw [← (Fin.consEquiv fun _ : Fin (d + 1) ↦ Fin J).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        push_cast; ring
      rw [hsplit_eps]
      calc ((2 : ℝ) ^ (d * J))⁻¹ *
            ∑ ε' : Fin d → Fin J → ℤˣ, (∑ k : Fin J, ‖b ε' k‖ ^ 2) ^ (p / 2)
          ≤ ((2 : ℝ) ^ (d * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ, K ^ p * (((2 : ℝ) ^ J)⁻¹ *
              ∑ ε₀ : Fin J → ℤˣ, ‖∑ k : Fin J, (((ε₀ k : ℤ) : ℝ) : ℂ) * b ε' k‖ ^ p) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ε' _ ↦ khintchine_1D_pow hp1 (b ε')) (by positivity)
        _ = K ^ p * (((2 : ℝ) ^ ((d + 1) * J))⁻¹ * ∑ ε' : Fin d → Fin J → ℤˣ,
              ∑ ε₀ : Fin J → ℤˣ, ‖∑ k : Fin J, (((ε₀ k : ℤ) : ℝ) : ℂ) * b ε' k‖ ^ p) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum,
              show (2 : ℝ) ^ ((d + 1) * J) = (2 : ℝ) ^ (d * J) * (2 : ℝ) ^ J by
                rw [add_mul, one_mul, pow_add], mul_inv]
            ring
    have hstep2 := Real.rpow_le_rpow (by positivity) hkh_avg (by positivity : (0 : ℝ) ≤ 1 / p)
    conv_rhs at hstep2 =>
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK_nonneg,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    calc (∑ j : Fin (d + 1) → Fin J, ‖a j‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ K ^ d * (K * ((((2 : ℝ) ^ ((d + 1) * J))⁻¹ * ∑ ε : Fin (d + 1) → Fin J → ℤˣ,
            ‖∑ j : Fin (d + 1) → Fin J,
              ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) * a j‖ ^ p)) ^ (1 / p)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (pow_nonneg hK_nonneg _))
      _ = K ^ (d + 1) * ((((2 : ℝ) ^ ((d + 1) * J))⁻¹ * ∑ ε : Fin (d + 1) → Fin J → ℤˣ,
            ‖∑ j : Fin (d + 1) → Fin J,
              ((∏ i, (ε i (j i) : ℤ) : ℝ) : ℂ) * a j‖ ^ p)) ^ (1 / p) := by
          rw [pow_succ, mul_assoc]

end ProductKhintchine

end PaperLib.UnitAddTorus
