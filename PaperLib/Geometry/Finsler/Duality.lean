module

public import PaperLib.Geometry.Finsler.Volume

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Generalized $(\alpha, \beta)$-Metrics, Scaling, and Primal--Dual Conversion

Fiber regularity and strong convexity of generalized $(\alpha, \beta)$-metrics
$F(y) = \alpha(y)\,\Phi(q, \beta(y)/\alpha(y))$, dual norm basic properties, scaling homogeneity
and integral volume formulas for Busemann--Hausdorff and Holmes--Thompson densities, primal--dual
profile conversion $\psi(q, R(q, s)) = E(q, s)^{-1}$, and fiberwise Randers and non-Riemannian
regularity witnesses.

## Main declarations

- **Profile regularity & convexity**: `genAlphaBetaP`, `genAlphaBetaD0`,
  `IsRegularGenAlphaBetaProfile`,
  `isMinkowskiNorm_alphaBetaNorm_one_of_isRegularGenAlphaBetaProfile`,
  `isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile`,
  `isMinkowskiNorm_riemannianNorm`.
- **Dual norm, scaling & BH/HT ratios**: `dualNorm_zero`, `IsMinkowskiNorm.dualNorm_bddAbove`,
  `IsMinkowskiNorm.dualNorm_bounds`, `IsMinkowskiNorm.dualNorm_nonneg`,
  `IsMinkowskiNorm.dualNorm_pos_of_ne_zero`, `IsMinkowskiNorm.dualNorm_eq_zero_iff`,
  `IsMinkowskiNorm.dualNorm_pos_smul`, `IsMinkowskiNorm.inner_le_dualNorm_mul`,
  `IsMinkowskiNorm.holmesThompsonSigma_pos`, `busemannHausdorffSigma_const_mul`,
  `dualNorm_const_mul`, `holmesThompsonSigma_const_mul`, `alphaBetaBHVolumeFactor_const_mul`,
  `alphaBetaT_const_mul`, `alphaBetaHTVolumeFactor_const_mul`, `alphaBetaT_eq_genAlphaBeta`,
  `busemannHausdorffSigma_genAlphaBeta`, `holmesThompsonSigma_genAlphaBeta`.
- **Primal--dual conversion**: `primalDualE`, `primalDualR`, `primalDualE_pos`,
  `sq_primalDualE`, `primalDualE_sqrt`, `primalDualE_neg_sqrt`, `primalDualR_sqrt`,
  `primalDualR_neg_sqrt`, `primalDualR_mem_Icc`, `hasDerivAt_primalDualE`,
  `hasDerivAt_primalDualR`, `strictMonoOn_primalDualR`, `image_primalDualR_Icc`,
  `hasFDerivAt_alphaBetaNorm_one`, `grad_alphaBetaNorm_one`, `legendreMap_eq_smul_gradient`,
  `legendreMap_alphaBetaNorm_one`, `norm_grad_alphaBetaNorm_one`,
  `inner_grad_alphaBetaNorm_one_b`, `genAlphaBetaRegPt`, `genAlphaBetaRegDomain`,
  `genAlphaBetaDualProfile`, `genAlphaBetaDualProfile_comp_primalDualR`,
  `genAlphaBetaDualProfile_pos`, `genAlphaBetaDualProfile_sqrt`,
  `genAlphaBetaDualProfile_neg_sqrt`, `hasDerivAt_genAlphaBetaDualProfile`,
  `dualNorm_alphaBetaNorm_one`, `dualNorm_alphaBetaNorm`.
- **Randers specialization & witnesses**: `isRegularGenAlphaBetaProfile_const_one`,
  `isRegularGenAlphaBetaProfile_randers`, `primalDualE_randers`, `primalDualR_randers`,
  `genAlphaBetaDualProfile_randers`, `isRegularGenAlphaBetaProfile_one_add_sq`,
  `isMinkowskiNorm_alphaBetaNorm_one_add_sq_two`,
  `not_isRegularGenAlphaBetaProfile_one_add_at_one`, `not_isRegularGenAlphaBetaProfile_neg`.

## References

* Yali Chen, *Hypersurface and Foliation Isoparametric Transfer for Generalized
  $(α,β)$-Metrics*, arXiv:2610.40128 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

/-! ### 1. Generalized $(\alpha, \beta)$ Regularity, Strong Convexity, and Scaling -/

section GenAlphaBetaProfile

variable (Φ : ℝ → ℝ → ℝ) (q s : ℝ)

/-- First regularity combination `P(q, s) = Φ(q, s) - s ∂_s Φ(q, s)`. -/
noncomputable def genAlphaBetaP : ℝ := Φ q s - s * deriv (Φ q) s

theorem genAlphaBetaP_def : genAlphaBetaP Φ q s = Φ q s - s * deriv (Φ q) s := rfl

@[simp, grind =] theorem genAlphaBetaP_apply :
    genAlphaBetaP Φ q s = Φ q s - s * deriv (Φ q) s := rfl

/-- Second regularity combination `D₀(q, s) = Φ - s Φ_s + (q - s²) Φ_ss`. -/
noncomputable def genAlphaBetaD0 : ℝ :=
  Φ q s - s * deriv (Φ q) s + (q - s ^ 2) * deriv (deriv (Φ q)) s

theorem genAlphaBetaD0_def :
    genAlphaBetaD0 Φ q s =
      Φ q s - s * deriv (Φ q) s + (q - s ^ 2) * deriv (deriv (Φ q)) s := rfl

@[simp, grind =] theorem genAlphaBetaD0_apply :
    genAlphaBetaD0 Φ q s =
      Φ q s - s * deriv (Φ q) s + (q - s ^ 2) * deriv (deriv (Φ q)) s := rfl

/-- Smooth strong-convexity regularity of a generalized $(\alpha, \beta)$ profile `Φ` at `q`:
`0 ≤ q`, `Φ q` is `C^∞` on `[-√q, √q]`, and `Φ, P, D₀ > 0` on `[-√q, √q]`. -/
def IsRegularGenAlphaBetaProfile (Φ : ℝ → ℝ → ℝ) (q : ℝ) : Prop :=
  0 ≤ q ∧ (∀ s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q), ContDiffAt ℝ ∞ (Φ q) s) ∧
    ∀ s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q),
      0 < Φ q s ∧ 0 < genAlphaBetaP Φ q s ∧ 0 < genAlphaBetaD0 Φ q s

theorem isRegularGenAlphaBetaProfile_def (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    IsRegularGenAlphaBetaProfile Φ q =
      (0 ≤ q ∧ (∀ s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q), ContDiffAt ℝ ∞ (Φ q) s) ∧
        ∀ s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q),
          0 < Φ q s ∧ 0 < genAlphaBetaP Φ q s ∧ 0 < genAlphaBetaD0 Φ q s) := rfl

@[grind =] theorem isRegularGenAlphaBetaProfile_iff {Φ : ℝ → ℝ → ℝ} {q : ℝ} :
    IsRegularGenAlphaBetaProfile Φ q ↔
      0 ≤ q ∧ (∀ s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q), ContDiffAt ℝ ∞ (Φ q) s) ∧
        ∀ s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q),
          0 < Φ q s ∧ 0 < genAlphaBetaP Φ q s ∧ 0 < genAlphaBetaD0 Φ q s := Iff.rfl

end GenAlphaBetaProfile

section RegularProfileLemmas

variable {Φ : ℝ → ℝ → ℝ} {q s : ℝ}

theorem IsRegularGenAlphaBetaProfile.nonneg (hΦ : IsRegularGenAlphaBetaProfile Φ q) : 0 ≤ q :=
  hΦ.1

theorem IsRegularGenAlphaBetaProfile.contDiffAt (hΦ : IsRegularGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : ContDiffAt ℝ ∞ (Φ q) s := hΦ.2.1 s hs

theorem IsRegularGenAlphaBetaProfile.pos (hΦ : IsRegularGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 < Φ q s := (hΦ.2.2 s hs).1

theorem IsRegularGenAlphaBetaProfile.p_pos (hΦ : IsRegularGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 < genAlphaBetaP Φ q s :=
  (hΦ.2.2 s hs).2.1

theorem IsRegularGenAlphaBetaProfile.d0_pos (hΦ : IsRegularGenAlphaBetaProfile Φ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 < genAlphaBetaD0 Φ q s :=
  (hΦ.2.2 s hs).2.2

/-- Positive constant scaling preserves `IsRegularGenAlphaBetaProfile`. -/
theorem IsRegularGenAlphaBetaProfile.const_mul (hΦ : IsRegularGenAlphaBetaProfile Φ q) {A : ℝ}
    (hA : 0 < A) : IsRegularGenAlphaBetaProfile (fun q' s' ↦ A * Φ q' s') q := by
  refine ⟨hΦ.nonneg, fun s hs ↦ contDiffAt_const.mul (hΦ.contDiffAt hs), fun s hs ↦ ?_⟩
  have hd1 : ∀ t, deriv (fun u ↦ A * Φ q u) t = A * deriv (Φ q) t := fun _ ↦
    deriv_const_mul_field A
  have hd2 : deriv (deriv (fun u ↦ A * Φ q u)) s = A * deriv (deriv (Φ q)) s := by
    rw [show deriv (fun u ↦ A * Φ q u) = fun u ↦ A * deriv (Φ q) u from funext hd1]
    exact deriv_const_mul_field A
  have hp := hΦ.p_pos hs; have hd := hΦ.d0_pos hs
  simp only [genAlphaBetaP_apply, genAlphaBetaD0_apply, hd1, hd2] at hp hd ⊢
  exact ⟨mul_pos hA (hΦ.pos hs), by nlinarith, by nlinarith⟩

end RegularProfileLemmas

section StrongConvexity

private lemma inner_div_norm_mem_Icc {n : ℕ} {b y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    {q : ℝ} (hq : ‖b‖ ^ 2 = q) :
    ⟪b, y⟫ / ‖y‖ ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hbn : ‖b‖ = Real.sqrt q := by rw [← hq, Real.sqrt_sq (norm_nonneg b)]
  refine abs_le.mp ?_
  rw [abs_div, abs_of_pos hyn, div_le_iff₀ hyn, ← hbn]; exact abs_real_inner_le_norm b y

/-- **Strong Convexity of Regular Generalized $(\alpha, \beta)$-Norms (`A = 1`).** -/
theorem isMinkowskiNorm_alphaBetaNorm_one_of_isRegularGenAlphaBetaProfile {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n)} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (‖b‖ ^ 2)) :
    IsMinkowskiNorm (alphaBetaNorm 1 b (Φ (‖b‖ ^ 2))) := by
  set q := ‖b‖ ^ 2
  have hs_mem : ∀ {y : EuclideanSpace ℝ (Fin n)}, y ≠ 0 →
      ⟪b, y⟫ / ‖y‖ ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) := fun hy ↦
    inner_div_norm_mem_Icc hy rfl
  have hpos_ne : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      0 < alphaBetaNorm 1 b (Φ q) y := fun y hy ↦ by
    rw [alphaBetaNorm_apply, ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), riemannianNorm_one]
    exact mul_pos (norm_pos_iff.mpr hy) (hΦ.pos (hs_mem hy))
  refine ⟨fun y ↦ by by_cases hy : y = 0 <;> [subst hy; exact (hpos_ne y hy).le]; simp,
    by simp, hpos_ne, isPosHomogeneousOn_alphaBetaNorm 1 b (Φ q), fun y hy ↦
      (contDiffAt_alphaBetaNorm_one le_rfl hy (hΦ.contDiffAt (hs_mem hy))).contDiffWithinAt,
    fun y hy w hw ↦ ?_⟩
  set s := ⟪b, y⟫ / ‖y‖; have hs := hs_mem hy; have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hform := fundamentalTensor_alphaBetaNorm_one_apply_self hy
    ((hΦ.contDiffAt hs).of_le (by simp)) w
  dsimp only at hform; rw [hform]
  set v : EuclideanSpace ℝ (Fin n) := w - (⟪y, w⟫ / ‖y‖ ^ 2) • y
  have hΦ_pos := hΦ.pos hs; have hP_pos := hΦ.p_pos hs; have hD0_pos := hΦ.d0_pos hs
  by_cases hv : v = 0
  · have hc_ne : ⟪y, w⟫ ≠ 0 := fun hc0 ↦ hw (by simpa [v, hc0] using hv)
    have ht1 : 0 < (⟪y, w⟫ / ‖y‖ * Φ q s) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hc_ne hyn.ne') hΦ_pos.ne')
    simp only [hv, inner_zero_right, zero_mul, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    exact ht1
  · have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    set bp : EuclideanSpace ℝ (Fin n) := b - (s / ‖y‖) • y
    have hyv : ⟪y, v⟫ = 0 := by
      simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hyn.ne']; ring
    have hbv : ⟪b, v⟫ = ⟪bp, v⟫ := by
      simp only [bp, inner_sub_left, real_inner_smul_left, hyv, mul_zero, sub_zero]
    have hbperp_sq : ‖bp‖ ^ 2 = q - s ^ 2 := by
      simp only [bp, q, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        mul_pow, sq_abs]
      rw [show ⟪b, y⟫ = s * ‖y‖ from (div_eq_iff hyn.ne').mp rfl]; field_simp [hyn.ne']; ring
    have hcs : ⟪b, v⟫ ^ 2 ≤ (q - s ^ 2) * ‖v‖ ^ 2 := by
      rw [hbv, ← hbperp_sq, ← sq_abs ⟪bp, v⟫, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm bp v) 2
    have hQ : 0 < (Φ q s - s * deriv (Φ q) s) * ‖v‖ ^ 2 +
        deriv (deriv (Φ q)) s * ⟪b, v⟫ ^ 2 := by
      rcases le_or_gt 0 (deriv (deriv (Φ q)) s) with hdd | hdd
      · have hp : 0 < (Φ q s - s * deriv (Φ q) s) * ‖v‖ ^ 2 := by
          simpa [genAlphaBetaP_apply] using mul_pos hP_pos hv_sq
        nlinarith [mul_nonneg hdd (sq_nonneg ⟪b, v⟫)]
      · have hle := mul_le_mul_of_nonpos_left hcs hdd.le
        have hd0 := mul_pos hD0_pos hv_sq; rw [genAlphaBetaD0_apply] at hd0; linarith
    have hmul := mul_pos hΦ_pos hQ
    nlinarith [sq_nonneg (⟪y, w⟫ / ‖y‖ * Φ q s + ⟪b, v⟫ * deriv (Φ q) s)]

/-- **Strong Convexity of Generalized $(\alpha, \beta)$-Metrics.** For positive-definite `A`,
covector `b`, and profile `Φ` regular at `q = covectorNormSq A b`, `alphaBetaNorm A b (Φ q)` is a
Minkowski norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n))
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b)) :
    IsMinkowskiNorm (alphaBetaNorm A b (Φ (covectorNormSq A b))) := by
  by_cases hn : 1 ≤ n
  · obtain ⟨P, hPne, _, _, _, hPred⟩ := exists_alphaBeta_std_reduction hn hA b
    set q := covectorNormSq A b
    set b₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (Real.sqrt q)
    have hb₀_sq : ‖b₀‖ ^ 2 = q := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hΦ.nonneg]
    have hstd : IsMinkowskiNorm (alphaBetaNorm 1 b₀ (Φ q)) :=
      hb₀_sq ▸ isMinkowskiNorm_alphaBetaNorm_one_of_isRegularGenAlphaBetaProfile (hb₀_sq ▸ hΦ)
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
        (P.mulVecLin.comp
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap
    have hL_inj : Function.Injective L := fun u v huv ↦ WithLp.ofLp_injective 2 (by
      have h1 : P *ᵥ u.ofLp = P *ᵥ v.ofLp := congrArg WithLp.ofLp huv
      simpa [mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hPne), one_mulVec]
        using congrArg (P⁻¹ *ᵥ ·) h1)
    have hfun : alphaBetaNorm A b (Φ q) = alphaBetaNorm 1 b₀ (Φ q) ∘ L :=
      funext (hPred (Φ q))
    rw [hfun]; exact hstd.comp_continuousLinearMap hL_inj
  · have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨fun y ↦ by simp [Subsingleton.elim y 0], by simp,
      fun y hy ↦ (hy (Subsingleton.elim y 0)).elim,
      isPosHomogeneousOn_alphaBetaNorm A b (Φ (covectorNormSq A b)),
      fun y hy ↦ (hy (Subsingleton.elim y 0)).elim,
      fun y hy ↦ (hy (Subsingleton.elim y 0)).elim⟩

/-- Every Riemannian norm `riemannianNorm A` for positive-definite `A` is a Minkowski norm. -/
theorem isMinkowskiNorm_riemannianNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsMinkowskiNorm (riemannianNorm A) := by
  have hΦ : IsRegularGenAlphaBetaProfile (fun _ _ ↦ (1 : ℝ)) (covectorNormSq A 0) :=
    ⟨covectorNormSq_nonneg hA 0, fun _ _ ↦ contDiffAt_const, fun s _ ↦ by
      simp [genAlphaBetaP_apply, genAlphaBetaD0_apply, deriv_const']⟩
  simpa only [show alphaBetaNorm A (0 : EuclideanSpace ℝ (Fin n)) (fun _ ↦ 1) =
    riemannianNorm A from funext (alphaBetaNorm_const_one A 0)] using
    isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA 0 hΦ

end StrongConvexity

section DualNormAndScaling

variable {n : ℕ}

@[simp] theorem dualNorm_zero (F : EuclideanSpace ℝ (Fin n) → ℝ) : dualNorm F 0 = 0 := by
  rw [dualNorm_def]
  set S := (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪(0 : _), y⟫) '' {y | F y = 1}
  have him : S ⊆ {0} := by rintro _ ⟨y, _, rfl⟩; simp
  by_cases hne : S.Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hne' : S.Nonempty := ⟨r, hr⟩
    exact le_antisymm (csSup_le hne' fun x hx ↦ (him hx).le)
      (le_csSup ⟨0, fun x hx ↦ (him hx).le⟩ (Set.mem_singleton_iff.mp (him hr) ▸ hr))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- For a Minkowski norm `F`, `{⟪ξ, y⟫ | F y = 1}` is bounded above. -/
theorem IsMinkowskiNorm.dualNorm_bddAbove {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun y ↦ ⟪ξ, y⟫) '' {y | F y = 1}) := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := hF.exists_norm_bounds
  refine ⟨c₁⁻¹ * ‖ξ‖, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy_le : ‖y‖ ≤ c₁⁻¹ := by
    rw [le_inv_comm₀ (norm_pos_iff.mpr (fun h0 ↦ by
      have : F y = 1 := hy; rw [h0, hF.map_zero] at this; norm_num at this)) hc₁]
    have h1 := (hb y).1; rw [show F y = 1 from hy] at h1
    exact (le_div_iff₀ (norm_pos_iff.mpr (fun h0 ↦ by
      have : F y = 1 := hy; rw [h0, hF.map_zero] at this; norm_num at this))).mpr
      (by linarith) |>.trans_eq (one_div _)
  calc ⟪ξ, y⟫ ≤ ‖ξ‖ * ‖y‖ := real_inner_le_norm ξ y
    _ ≤ ‖ξ‖ * c₁⁻¹ := mul_le_mul_of_nonneg_left hy_le (norm_nonneg ξ)
    _ = c₁⁻¹ * ‖ξ‖ := mul_comm _ _

/-- Equivalence of `dualNorm F` and `‖·‖`: `d₁ ‖ξ‖ ≤ dualNorm F ξ ≤ d₂ ‖ξ‖`. -/
theorem IsMinkowskiNorm.dualNorm_bounds {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ ≤ d₂ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        d₁ * ‖ξ‖ ≤ dualNorm F ξ ∧ dualNorm F ξ ≤ d₂ * ‖ξ‖ := by
  obtain ⟨c₁, c₂, hc₁, hle, hb⟩ := hF.exists_norm_bounds
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hle
  refine ⟨c₂⁻¹, c₁⁻¹, inv_pos.mpr hc₂, inv_anti₀ hc₁ hle, fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hFξ : 0 < F ξ := hF.pos_of_ne_zero hξ
  let y₀ : EuclideanSpace ℝ (Fin n) := (F ξ)⁻¹ • ξ
  have hy₀ : F y₀ = 1 := by rw [hF.smul_pos (inv_pos.mpr hFξ), inv_mul_cancel₀ hFξ.ne']
  have hlow_inner : c₂⁻¹ * ‖ξ‖ ≤ ⟪ξ, y₀⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_le_iff₀ hc₂]
    have h1 : ‖ξ‖ * F ξ ≤ c₂ * ‖ξ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hb ξ).2 (norm_nonneg ξ); nlinarith
    linarith [(le_mul_inv_iff₀ hFξ).mpr h1]
  have hupp : dualNorm F ξ ≤ c₁⁻¹ * ‖ξ‖ := by
    rw [dualNorm_def]
    refine csSup_le ⟨⟪ξ, y₀⟫, y₀, hy₀, rfl⟩ fun _ ⟨y, hy, he⟩ ↦ he ▸ ?_
    have hy_le : ‖y‖ ≤ c₁⁻¹ := by
      rw [← mul_le_mul_iff_right₀ hc₁, mul_inv_cancel₀ hc₁.ne']
      linarith [(hb y).1, show F y = 1 from hy]
    nlinarith [real_inner_le_norm ξ y, norm_nonneg ξ]
  exact ⟨hlow_inner.trans (le_csSup (hF.dualNorm_bddAbove ξ) ⟨y₀, hy₀, rfl⟩), hupp⟩

/-- The dual norm of a Minkowski norm is everywhere nonnegative. -/
theorem IsMinkowskiNorm.dualNorm_nonneg {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) : 0 ≤ dualNorm F ξ := by
  obtain ⟨d₁, _, hd₁, _, h⟩ := hF.dualNorm_bounds
  exact (mul_nonneg hd₁.le (norm_nonneg ξ)).trans (h ξ).1

/-- For a Minkowski norm `F`, `dualNorm F ξ > 0` whenever `ξ ≠ 0`. -/
theorem IsMinkowskiNorm.dualNorm_pos_of_ne_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    0 < dualNorm F ξ := by
  obtain ⟨d₁, _, hd₁, _, h⟩ := hF.dualNorm_bounds
  exact (mul_pos hd₁ (norm_pos_iff.mpr hξ)).trans_le (h ξ).1

/-- For a Minkowski norm `F`, `dualNorm F ξ = 0` iff `ξ = 0`. -/
theorem IsMinkowskiNorm.dualNorm_eq_zero_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {ξ : EuclideanSpace ℝ (Fin n)} : dualNorm F ξ = 0 ↔ ξ = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (hF.dualNorm_pos_of_ne_zero hne).ne' h0,
    (· ▸ dualNorm_zero F)⟩

/-- Positive `1`-homogeneity of `dualNorm F` for `0 < t`. -/
theorem IsMinkowskiNorm.dualNorm_pos_smul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm F (t • ξ) = t * dualNorm F ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  have hFξ := hF.pos_of_ne_zero hξ
  have hy₀ : F ((F ξ)⁻¹ • ξ) = 1 := by
    rw [hF.smul_pos (inv_pos.mpr hFξ), inv_mul_cancel₀ hFξ.ne']
  have him_ne : ((fun y ↦ ⟪ξ, y⟫) '' {y | F y = 1}).Nonempty :=
    ⟨⟪ξ, (F ξ)⁻¹ • ξ⟫, (F ξ)⁻¹ • ξ, hy₀, rfl⟩
  have him_eq : (fun y ↦ ⟪t • ξ, y⟫) '' {y | F y = 1} =
      (fun r ↦ t * r) '' ((fun y ↦ ⟪ξ, y⟫) '' {y | F y = 1}) := by
    ext r; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟪ξ, y⟫, ⟨y, hy, rfl⟩, (real_inner_smul_left ξ y t).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, real_inner_smul_left ξ y t⟩
  rw [dualNorm_def, dualNorm_def, him_eq]
  refine le_antisymm (csSup_le (him_ne.image _) fun _ ⟨r, hr, he⟩ ↦
      he ▸ mul_le_mul_of_nonneg_left (le_csSup (hF.dualNorm_bddAbove ξ) hr) ht.le) ?_
  rw [← mul_le_mul_iff_right₀ (inv_pos.mpr ht), inv_mul_cancel_left₀ ht.ne']
  refine csSup_le him_ne fun r hr ↦ ?_
  rw [le_inv_mul_iff₀ ht]; obtain ⟨M, hM⟩ := hF.dualNorm_bddAbove ξ
  exact le_csSup ⟨t * M, fun _ ⟨x, hx, he⟩ ↦
    he ▸ mul_le_mul_of_nonneg_left (hM hx) ht.le⟩ ⟨r, hr, rfl⟩

/-- **Cauchy--Schwarz for `dualNorm`.** `⟪ξ, y⟫ ≤ dualNorm F ξ * F y` for Minkowski `F`. -/
theorem IsMinkowskiNorm.inner_le_dualNorm_mul {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ y : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, y⟫ ≤ dualNorm F ξ * F y := by
  by_cases hy : y = 0
  · subst hy; simp [hF.map_zero]
  have hFy := hF.pos_of_ne_zero hy
  have hu : F ((F y)⁻¹ • y) = 1 := by
    rw [hF.smul_pos (inv_pos.mpr hFy), inv_mul_cancel₀ hFy.ne']
  have hle : ⟪ξ, (F y)⁻¹ • y⟫ ≤ dualNorm F ξ :=
    le_csSup (hF.dualNorm_bddAbove ξ) ⟨(F y)⁻¹ • y, hu, rfl⟩
  rw [real_inner_smul_right, inv_mul_le_iff₀ hFy, mul_comm] at hle; exact hle

/-- Strict positivity of `holmesThompsonSigma F` for any Minkowski norm `F`. -/
theorem IsMinkowskiNorm.holmesThompsonSigma_pos {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : 0 < holmesThompsonSigma F := by
  obtain ⟨d₁, d₂, hd₁, hle, hb⟩ := hF.dualNorm_bounds
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hle
  have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) d₂⁻¹ ⊆ dualIndicatrixBall F :=
    fun ξ hξ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hξ; rw [mem_dualIndicatrixBall]
      calc dualNorm F ξ ≤ d₂ * ‖ξ‖ := (hb ξ).2
        _ < d₂ * d₂⁻¹ := mul_lt_mul_of_pos_left hξ hd₂
        _ = 1 := mul_inv_cancel₀ hd₂.ne'
  have hsub2 : dualIndicatrixBall F ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) d₁⁻¹ :=
    fun ξ hξ ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : d₁ * ‖ξ‖ < 1 := ((hb ξ).1).trans_lt (mem_dualIndicatrixBall.mp hξ)
      rw [← mul_lt_mul_iff_right₀ hd₁, mul_inv_cancel₀ hd₁.ne']; linarith
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (dualIndicatrixBall F) :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (inv_pos.mpr hd₂))
        (measure_mono hsub1)).ne'
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub2))
  exact div_pos hpos (unitBallVolume_pos n)

private lemma smul_one_comp_eq {A : ℝ} (hA : 0 < A) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ A * F y) =
      fun y ↦ F (WithLp.toLp 2 ((A • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec y.ofLp)) :=
  funext fun y ↦ by
    have heq : WithLp.toLp 2
        ((A • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec y.ofLp) = A • y := by
      ext i; simp [Matrix.smul_mulVec]
    rw [heq, hF.smul_pos hA]

private lemma det_smul_one_ne_zero {A : ℝ} (hA : A ≠ 0) :
    (A • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; exact pow_ne_zero n hA

/-- Scaling homogeneity of the Busemann--Hausdorff density. -/
theorem busemannHausdorffSigma_const_mul {A : ℝ} (hA : 0 < A)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F) :
    busemannHausdorffSigma (fun y ↦ A * F y) = A ^ n * busemannHausdorffSigma F := by
  rw [smul_one_comp_eq hA hF, busemannHausdorffSigma_comp_mulVec F (det_smul_one_ne_zero hA.ne'),
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, abs_of_pos (pow_pos hA n)]

/-- Scaling homogeneity of the dual norm. -/
theorem dualNorm_const_mul {A : ℝ} (hA : 0 < A) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) (ξ : EuclideanSpace ℝ (Fin n)) :
    dualNorm (fun y ↦ A * F y) ξ = A⁻¹ * dualNorm F ξ := by
  have hinv : ((A • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ)⁻¹ =
      A⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]; apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hA.ne',
      one_smul]
  have heq : WithLp.toLp 2
      ((A⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec ξ.ofLp) = A⁻¹ • ξ := by
    ext i; simp [Matrix.smul_mulVec]
  rw [smul_one_comp_eq hA hF, dualNorm_comp_mulVec F (det_smul_one_ne_zero hA.ne') ξ, hinv,
    heq, hF.dualNorm_pos_smul (inv_pos.mpr hA)]

/-- Scaling homogeneity of the Holmes--Thompson density. -/
theorem holmesThompsonSigma_const_mul {A : ℝ} (hA : 0 < A)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F) :
    holmesThompsonSigma (fun y ↦ A * F y) = A ^ n * holmesThompsonSigma F := by
  rw [smul_one_comp_eq hA hF, holmesThompsonSigma_comp_mulVec F (det_smul_one_ne_zero hA.ne'),
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, abs_of_pos (pow_pos hA n)]

/-- Scaling homogeneity of `alphaBetaBHVolumeFactor` under multiplying `φ` by `A > 0`. -/
theorem alphaBetaBHVolumeFactor_const_mul (n : ℕ) (b : ℝ) {A : ℝ} (hA : 0 < A)
    (φ : ℝ → ℝ) :
    alphaBetaBHVolumeFactor n b (fun s ↦ A * φ s) = A ^ n * alphaBetaBHVolumeFactor n b φ := by
  rw [alphaBetaBHVolumeFactor_def, alphaBetaBHVolumeFactor_def]
  have hfun : (fun t ↦ Real.sin t ^ (n - 2) / (A * φ (b * Real.cos t)) ^ n) =
      fun t ↦ (A ^ n)⁻¹ * (Real.sin t ^ (n - 2) / φ (b * Real.cos t) ^ n) := by
    ext t; rw [mul_pow, div_mul_eq_div_div, div_right_comm, ← div_eq_inv_mul]
  rw [hfun, intervalIntegral.integral_const_mul]
  by_cases hi : ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (n - 2) / φ (b * Real.cos t) ^ n = 0
  · simp [hi]
  · field_simp [pow_ne_zero n hA.ne', hi]

/-- Scaling homogeneity of `alphaBetaT` for `n ≥ 2` under multiplying `φ` by `A`. -/
theorem alphaBetaT_const_mul {n : ℕ} (hn : 2 ≤ n) (b A : ℝ)
    (φ : ℝ → ℝ) (s : ℝ) :
    alphaBetaT n b (fun t ↦ A * φ t) s = A ^ n * alphaBetaT n b φ s := by
  have hd1 : ∀ t, deriv (fun u ↦ A * φ u) t = A * deriv φ t := fun _ ↦
    deriv_const_mul_field A
  have hd2 : deriv (deriv (fun u ↦ A * φ u)) s = A * deriv (deriv φ) s := by
    rw [show deriv (fun u ↦ A * φ u) = fun u ↦ A * deriv φ u from funext hd1]
    exact deriv_const_mul_field A
  rw [alphaBetaT_def, alphaBetaT_def, hd1 s, hd2]
  have hp : A ^ n = A * A ^ (n - 2) * A := by
    rw [show A * A ^ (n - 2) * A = A ^ (n - 2) * A * A by ring, ← pow_succ, ← pow_succ]
    congr 1; omega
  calc (A * φ s) * (A * φ s - s * (A * deriv φ s)) ^ (n - 2) *
        (A * φ s - s * (A * deriv φ s) + (b ^ 2 - s ^ 2) * (A * deriv (deriv φ) s))
      = (A * φ s) * (A * (φ s - s * deriv φ s)) ^ (n - 2) *
          (A * (φ s - s * deriv φ s + (b ^ 2 - s ^ 2) * deriv (deriv φ) s)) := by
            congr 2 <;> ring
    _ = (A * A ^ (n - 2) * A) * (φ s * (φ s - s * deriv φ s) ^ (n - 2) *
          (φ s - s * deriv φ s + (b ^ 2 - s ^ 2) * deriv (deriv φ) s)) := by
            rw [mul_pow]; ring
    _ = A ^ n * _ := by rw [hp]

/-- Scaling homogeneity of `alphaBetaHTVolumeFactor` for `n ≥ 2` under scaling `φ` by `A`. -/
theorem alphaBetaHTVolumeFactor_const_mul {n : ℕ} (hn : 2 ≤ n) (b A : ℝ)
    (φ : ℝ → ℝ) :
    alphaBetaHTVolumeFactor n b (fun s ↦ A * φ s) = A ^ n * alphaBetaHTVolumeFactor n b φ := by
  rw [alphaBetaHTVolumeFactor_def, alphaBetaHTVolumeFactor_def]
  have hfun : (fun t ↦
        Real.sin t ^ (n - 2) * alphaBetaT n b (fun s ↦ A * φ s) (b * Real.cos t)) =
      fun t ↦ A ^ n * (Real.sin t ^ (n - 2) * alphaBetaT n b φ (b * Real.cos t)) := by
    ext t; rw [alphaBetaT_const_mul hn b A φ]; ring
  rw [hfun, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- Expression of `alphaBetaT n (√q) (Φ q) s` via `genAlphaBetaP` and `genAlphaBetaD0`. -/
theorem alphaBetaT_eq_genAlphaBeta (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (Φ : ℝ → ℝ → ℝ) (s : ℝ) :
    alphaBetaT n (Real.sqrt q) (Φ q) s =
      Φ q s * genAlphaBetaP Φ q s ^ (n - 2) * genAlphaBetaD0 Φ q s := by
  rw [alphaBetaT_def, genAlphaBetaP_apply, genAlphaBetaD0_apply, Real.sq_sqrt hq]

/-- **Generalized $(\alpha, \beta)$ Busemann--Hausdorff Density Ratio.** -/
theorem busemannHausdorffSigma_genAlphaBeta {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n))
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b)) :
    busemannHausdorffSigma (alphaBetaNorm A b (Φ (covectorNormSq A b))) =
      alphaBetaBHVolumeFactor n (Real.sqrt (covectorNormSq A b)) (Φ (covectorNormSq A b)) *
        Real.sqrt A.det :=
  busemannHausdorffSigma_alphaBetaNorm hn hA b
    (fun _ hs ↦ (hΦ.contDiffAt hs).continuousAt.continuousWithinAt) fun _ hs ↦ hΦ.pos hs

/-- **Generalized $(\alpha, \beta)$ Holmes--Thompson Density Ratio.** -/
theorem holmesThompsonSigma_genAlphaBeta {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n))
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b)) :
    holmesThompsonSigma (alphaBetaNorm A b (Φ (covectorNormSq A b))) =
      alphaBetaHTVolumeFactor n (Real.sqrt (covectorNormSq A b)) (Φ (covectorNormSq A b)) *
        Real.sqrt A.det :=
  holmesThompsonSigma_alphaBetaNorm hn hA b
    (isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA b hΦ)
    fun _ hs ↦ (hΦ.contDiffAt hs).of_le (by simp)

end DualNormAndScaling

/-! ### 2. Primal--Dual Conversion and Dual $(\alpha, \beta)$-Profile -/

section PrimalDualConversion

section PrimalDualDefs

variable (Φ : ℝ → ℝ → ℝ) (q s : ℝ)

/-- Primal--dual gradient norm factor `E(q, s) = √(Φ(q, s)² + (q - s²) Φ_s(q, s)²)`. -/
noncomputable def primalDualE : ℝ := Real.sqrt (Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2)

theorem primalDualE_def :
    primalDualE Φ q s = Real.sqrt (Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2) := rfl

@[simp, grind =] theorem primalDualE_apply :
    primalDualE Φ q s = Real.sqrt (Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2) := rfl

/-- Primal--dual angular conversion `R(q, s) = (s Φ(q, s) + (q - s²) Φ_s(q, s)) / E(q, s)`. -/
noncomputable def primalDualR : ℝ :=
  (s * Φ q s + (q - s ^ 2) * deriv (Φ q) s) / primalDualE Φ q s

theorem primalDualR_def :
    primalDualR Φ q s = (s * Φ q s + (q - s ^ 2) * deriv (Φ q) s) / primalDualE Φ q s := rfl

@[simp, grind =] theorem primalDualR_apply :
    primalDualR Φ q s =
      (s * Φ q s + (q - s ^ 2) * deriv (Φ q) s) /
        Real.sqrt (Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2) := rfl

end PrimalDualDefs

section PrimalDualBasic

variable {Φ : ℝ → ℝ → ℝ} {q s : ℝ}

private lemma sub_sq_nonneg_of_mem_Icc (hq : 0 ≤ q)
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 ≤ q - s ^ 2 := by
  have hsq : s ^ 2 ≤ q := by
    simpa [sq_abs, Real.sq_sqrt hq] using pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 2
  linarith

/-- Strict positivity of `primalDualE Φ q s` for `s ∈ [-√q, √q]` when `Φ q s ≠ 0`. -/
theorem primalDualE_pos (hq : 0 ≤ q) (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q))
    (hΦ : Φ q s ≠ 0) : 0 < primalDualE Φ q s := by
  rw [primalDualE_def, Real.sqrt_pos]
  linarith [sq_pos_of_ne_zero hΦ, mul_nonneg (sub_sq_nonneg_of_mem_Icc hq hs)
    (sq_nonneg (deriv (Φ q) s))]

/-- Squaring `primalDualE Φ q s` on `[-√q, √q]`. -/
theorem sq_primalDualE (hq : 0 ≤ q) (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) :
    primalDualE Φ q s ^ 2 = Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2 := by
  rw [primalDualE_def, Real.sq_sqrt]; have := sub_sq_nonneg_of_mem_Icc hq hs; positivity

theorem primalDualE_sqrt (hq : 0 ≤ q) (hΦ : 0 ≤ Φ q (Real.sqrt q)) :
    primalDualE Φ q (Real.sqrt q) = Φ q (Real.sqrt q) := by
  simp [Real.sq_sqrt hq, Real.sqrt_sq hΦ]

theorem primalDualE_neg_sqrt (hq : 0 ≤ q) (hΦ : 0 ≤ Φ q (-Real.sqrt q)) :
    primalDualE Φ q (-Real.sqrt q) = Φ q (-Real.sqrt q) := by
  simp [Real.sq_sqrt hq, Real.sqrt_sq hΦ]

theorem primalDualR_sqrt (hq : 0 ≤ q) (hΦ : 0 < Φ q (Real.sqrt q)) :
    primalDualR Φ q (Real.sqrt q) = Real.sqrt q := by
  rw [primalDualR_def, primalDualE_sqrt hq hΦ.le, Real.sq_sqrt hq]
  simp only [sub_self, zero_mul, add_zero]; exact mul_div_cancel_right₀ _ hΦ.ne'

theorem primalDualR_neg_sqrt (hq : 0 ≤ q) (hΦ : 0 < Φ q (-Real.sqrt q)) :
    primalDualR Φ q (-Real.sqrt q) = -Real.sqrt q := by
  rw [primalDualR_def, primalDualE_neg_sqrt hq hΦ.le, neg_sq, Real.sq_sqrt hq]
  simp only [sub_self, zero_mul, add_zero]; exact mul_div_cancel_right₀ _ hΦ.ne'

/-- `primalDualR Φ q` maps `[-√q, √q]` into `[-√q, √q]` whenever `Φ q s ≠ 0`. -/
theorem primalDualR_mem_Icc (hq : 0 ≤ q) (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q))
    (hΦ : Φ q s ≠ 0) : primalDualR Φ q s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) := by
  have hE_pos := primalDualE_pos hq hs hΦ
  have hE_sq : primalDualE Φ q s ^ 2 = Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2 :=
    sq_primalDualE hq hs
  set N := s * Φ q s + (q - s ^ 2) * deriv (Φ q) s
  have hdiff : q * primalDualE Φ q s ^ 2 - N ^ 2 =
      (q - s ^ 2) * (Φ q s - s * deriv (Φ q) s) ^ 2 := by rw [hE_sq]; ring
  have hR_sq : primalDualR Φ q s ^ 2 ≤ q := by
    rw [primalDualR_def, div_pow, div_le_iff₀ (sq_pos_of_pos hE_pos)]
    linarith [mul_nonneg (sub_sq_nonneg_of_mem_Icc hq hs)
      (sq_nonneg (Φ q s - s * deriv (Φ q) s))]
  exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hR_sq)

private lemma hasDerivAt_primalDualE_of_pos
    (hE2 : 0 < Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2) (hcd : ContDiffAt ℝ 2 (Φ q) s) :
    HasDerivAt (primalDualE Φ q)
      (deriv (Φ q) s * genAlphaBetaD0 Φ q s / primalDualE Φ q s) s := by
  have hd1 := (hcd.differentiableAt two_ne_zero).hasDerivAt
  have hd2 := ((hcd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hq_sub : HasDerivAt (fun t : ℝ ↦ q - t ^ 2) (-2 * s) s := by
    convert (hasDerivAt_pow 2 s).const_sub q using 1; ring
  have hE2_deriv : HasDerivAt (fun t : ℝ ↦ Φ q t ^ 2 + (q - t ^ 2) * deriv (Φ q) t ^ 2)
      (2 * deriv (Φ q) s * genAlphaBetaD0 Φ q s) s := by
    convert (hd1.pow 2).add (hq_sub.mul (hd2.pow 2)) using 1
    simp only [Pi.pow_apply, genAlphaBetaD0_apply]; ring
  convert hE2_deriv.sqrt hE2.ne' using 1
  · ext t; rfl
  · rw [primalDualE_def]; field_simp [(Real.sqrt_pos.mpr hE2).ne']

private lemma hasDerivAt_primalDualR_of_pos
    (hE2 : 0 < Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2) (hcd : ContDiffAt ℝ 2 (Φ q) s) :
    HasDerivAt (primalDualR Φ q)
      (Φ q s * genAlphaBetaP Φ q s * genAlphaBetaD0 Φ q s / primalDualE Φ q s ^ 3) s := by
  have hd1 := (hcd.differentiableAt two_ne_zero).hasDerivAt
  have hd2 := ((hcd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hq_sub : HasDerivAt (fun t : ℝ ↦ q - t ^ 2) (-2 * s) s := by
    convert (hasDerivAt_pow 2 s).const_sub q using 1; ring
  have hN_deriv : HasDerivAt (fun t : ℝ ↦ t * Φ q t + (q - t ^ 2) * deriv (Φ q) t)
      (genAlphaBetaD0 Φ q s) s := by
    convert ((hasDerivAt_id' s).mul hd1).add (hq_sub.mul hd2) using 1
    rw [genAlphaBetaD0_apply]; ring
  have hE_ne : primalDualE Φ q s ≠ 0 := by
    rw [primalDualE_def]; exact (Real.sqrt_pos.mpr hE2).ne'
  have hE_sq : primalDualE Φ q s ^ 2 = Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2 := by
    rw [primalDualE_def, Real.sq_sqrt hE2.le]
  convert hN_deriv.div (hasDerivAt_primalDualE_of_pos hE2 hcd) hE_ne using 1
  · ext t; rfl
  · rw [genAlphaBetaP_apply, show primalDualE Φ q s ^ 3 =
      primalDualE Φ q s ^ 2 * primalDualE Φ q s by ring]
    field_simp [hE_ne]; rw [hE_sq]; ring

/-- Derivative formula `E_s = Φ_s D₀ / E`. -/
theorem hasDerivAt_primalDualE (hq : 0 ≤ q) (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q))
    (hΦ : Φ q s ≠ 0) (hcd : ContDiffAt ℝ 2 (Φ q) s) :
    HasDerivAt (primalDualE Φ q)
      (deriv (Φ q) s * genAlphaBetaD0 Φ q s / primalDualE Φ q s) s :=
  hasDerivAt_primalDualE_of_pos (by
    rw [← sq_primalDualE hq hs]; exact sq_pos_of_pos (primalDualE_pos hq hs hΦ)) hcd

/-- Derivative formula `R_s = Φ P D₀ / E³`. -/
theorem hasDerivAt_primalDualR (hq : 0 ≤ q) (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q))
    (hΦ : Φ q s ≠ 0) (hcd : ContDiffAt ℝ 2 (Φ q) s) :
    HasDerivAt (primalDualR Φ q)
      (Φ q s * genAlphaBetaP Φ q s * genAlphaBetaD0 Φ q s / primalDualE Φ q s ^ 3) s :=
  hasDerivAt_primalDualR_of_pos (by
    rw [← sq_primalDualE hq hs]; exact sq_pos_of_pos (primalDualE_pos hq hs hΦ)) hcd

/-- Monotonicity of `primalDualR Φ q` on `[-√q, √q]` for a regular profile. -/
theorem strictMonoOn_primalDualR (hΦ : IsRegularGenAlphaBetaProfile Φ q) :
    StrictMonoOn (primalDualR Φ q) (Set.Icc (-Real.sqrt q) (Real.sqrt q)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht ↦ ?_) fun t ht ↦ ?_
  · exact (hasDerivAt_primalDualR hΦ.nonneg ht (hΦ.pos ht).ne'
      ((hΦ.contDiffAt ht).of_le (by simp))).continuousAt.continuousWithinAt
  · have ht' : t ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) := by
      rw [interior_Icc] at ht; exact Ioo_subset_Icc_self ht
    rw [(hasDerivAt_primalDualR hΦ.nonneg ht' (hΦ.pos ht').ne'
      ((hΦ.contDiffAt ht').of_le (by simp))).deriv]
    have h1 := hΦ.pos ht'; have h2 := hΦ.p_pos ht'; have h3 := hΦ.d0_pos ht'
    have h4 := primalDualE_pos hΦ.nonneg ht' (hΦ.pos ht').ne'; positivity

/-- Surjectivity onto `[-√q, √q]`: `primalDualR Φ q '' [-√q, √q] = [-√q, √q]`. -/
theorem image_primalDualR_Icc (hΦ : IsRegularGenAlphaBetaProfile Φ q) :
    primalDualR Φ q '' Set.Icc (-Real.sqrt q) (Real.sqrt q) =
      Set.Icc (-Real.sqrt q) (Real.sqrt q) := by
  refine Set.Subset.antisymm (fun _ ⟨_, hs, he⟩ ↦
      he ▸ primalDualR_mem_Icc hΦ.nonneg hs (hΦ.pos hs).ne') fun r hr ↦ ?_
  have hle : -Real.sqrt q ≤ Real.sqrt q := by linarith [Real.sqrt_nonneg q]
  have hcont : ContinuousOn (primalDualR Φ q) (Set.Icc (-Real.sqrt q) (Real.sqrt q)) :=
    fun t ht ↦ (hasDerivAt_primalDualR hΦ.nonneg ht (hΦ.pos ht).ne'
      ((hΦ.contDiffAt ht).of_le (by simp))).continuousAt.continuousWithinAt
  exact intermediate_value_Icc hle hcont (by
    rwa [primalDualR_neg_sqrt hΦ.nonneg (hΦ.pos ⟨le_rfl, hle⟩),
      primalDualR_sqrt hΦ.nonneg (hΦ.pos ⟨hle, le_rfl⟩)])

end PrimalDualBasic

section AlphaBetaGradient

variable {n : ℕ}

private lemma hasFDerivAt_norm_pos {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖)
      ((‖y‖⁻¹) • innerSL ℝ y) y := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
      (2 • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  convert hsq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)) using 1
  · ext z; rw [Real.sqrt_sq (norm_nonneg z)]
  · ext w; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
      Real.sqrt_sq (norm_nonneg y), nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [norm_ne_zero_iff.mpr hy]

/-- Fréchet derivative of `alphaBetaNorm 1 b φ` at `y ≠ 0` when `φ` is differentiable. -/
theorem hasFDerivAt_alphaBetaNorm_one {b y : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    (hy : y ≠ 0) (hφ : DifferentiableAt ℝ φ (⟪b, y⟫ / ‖y‖)) :
    let s := ⟪b, y⟫ / ‖y‖
    HasFDerivAt (alphaBetaNorm 1 b φ)
      (innerSL ℝ ((φ s - s * deriv φ s) • (‖y‖⁻¹ • y) + deriv φ s • b)) y := by
  intro s; have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy; have hnorm := hasFDerivAt_norm_pos hy
  have hinv_norm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖⁻¹)
      ((-‖y‖ ^ 2)⁻¹ • ((‖y‖⁻¹) • innerSL ℝ y)) y := by
    have h1 := (hasDerivAt_inv hyn.ne').comp_hasFDerivAt y hnorm
    convert h1 using 1
    · ext z; rfl
    · ext w
      change (-‖y‖ ^ 2)⁻¹ * (‖y‖⁻¹ * ⟪y, w⟫) = (-(‖y‖ ^ 2)⁻¹) * (‖y‖⁻¹ * ⟪y, w⟫)
      field_simp [hyn.ne']
  have hs_deriv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪b, z⟫ / ‖z‖)
      ((‖y‖⁻¹) • innerSL ℝ b - (s * ‖y‖⁻¹) • ((‖y‖⁻¹) • innerSL ℝ y)) y := by
    have hmul := (innerSL ℝ b).hasFDerivAt.mul hinv_norm
    convert hmul using 1
    · ext z; exact div_eq_mul_inv ⟪b, z⟫ ‖z‖
    · ext w
      change ‖y‖⁻¹ * ⟪b, w⟫ - s * ‖y‖⁻¹ * (‖y‖⁻¹ * ⟪y, w⟫) =
        ⟪b, y⟫ * ((-‖y‖ ^ 2)⁻¹ * (‖y‖⁻¹ * ⟪y, w⟫)) + ‖y‖⁻¹ * ⟪b, w⟫
      dsimp only [s]; field_simp [hyn.ne']; ring
  have hprod : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ * φ (⟪b, z⟫ / ‖z‖))
      (innerSL ℝ ((φ s - s * deriv φ s) • (‖y‖⁻¹ • y) + deriv φ s • b)) y := by
    convert hnorm.mul (hφ.hasDerivAt.comp_hasFDerivAt y hs_deriv) using 1
    · ext z; rfl
    · ext w
      change ⟪(φ s - s * deriv φ s) • ‖y‖⁻¹ • y + deriv φ s • b, w⟫ =
        ‖y‖ * (deriv φ s * (‖y‖⁻¹ * ⟪b, w⟫ - s * ‖y‖⁻¹ * (‖y‖⁻¹ * ⟪y, w⟫))) +
          φ s * (‖y‖⁻¹ * ⟪y, w⟫)
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
      field_simp [hyn.ne']; ring
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
  have hz' : z ≠ 0 := hz; simp only [alphaBetaNorm_apply, hz', ↓reduceIte, riemannianNorm_one]

/-- Gradient of `alphaBetaNorm 1 b φ` at `y ≠ 0`:
`∇F(y) = (φ(s) - s φ'(s)) (y / ‖y‖) + φ'(s) b`. -/
theorem grad_alphaBetaNorm_one {b y : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    (hy : y ≠ 0) (hφ : DifferentiableAt ℝ φ (⟪b, y⟫ / ‖y‖)) :
    let s := ⟪b, y⟫ / ‖y‖
    gradient (alphaBetaNorm 1 b φ) y =
      (φ s - s * deriv φ s) • (‖y‖⁻¹ • y) + deriv φ s • b := by
  intro s; refine ext_inner_right ℝ fun w ↦ ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_alphaBetaNorm_one hy hφ).fderiv]
  rfl

/-- General identity `legendreMap F y = F y • gradient F y` at differentiability points. -/
theorem legendreMap_eq_smul_gradient {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F y) :
    legendreMap F y = F y • gradient F y := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_legendreMap, real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]
  have h1 : HasFDerivAt (halfSq F) (F y • fderiv ℝ F y) y := by
    convert (hF.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ) using 1
    · ext z; rw [halfSq_apply]; ring
    · ext u; simp only [smul_apply, smul_eq_mul]; ring
  rw [h1.fderiv]; rfl

/-- Legendre map formula for `alphaBetaNorm 1 b φ` at `y ≠ 0`:
`ℒ_F(y) = (‖y‖ φ(s)) • ((φ(s) - s φ'(s)) (y / ‖y‖) + φ'(s) b)`. -/
theorem legendreMap_alphaBetaNorm_one {b y : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    (hy : y ≠ 0) (hφ : DifferentiableAt ℝ φ (⟪b, y⟫ / ‖y‖)) :
    let s := ⟪b, y⟫ / ‖y‖
    legendreMap (alphaBetaNorm 1 b φ) y =
      (‖y‖ * φ s) •
        ((φ s - s * deriv φ s) • (‖y‖⁻¹ • y) + deriv φ s • b) := by
  intro s
  rw [legendreMap_eq_smul_gradient (hasFDerivAt_alphaBetaNorm_one hy hφ).differentiableAt,
    grad_alphaBetaNorm_one hy hφ, alphaBetaNorm_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), riemannianNorm_one]

/-- Euclidean norm of `gradient (alphaBetaNorm 1 b (Φ q)) y` equals `primalDualE Φ q s`. -/
theorem norm_grad_alphaBetaNorm_one {b y : EuclideanSpace ℝ (Fin n)} {Φ : ℝ → ℝ → ℝ}
    (hy : y ≠ 0) {q : ℝ} (hq : ‖b‖ ^ 2 = q)
    (hΦ : DifferentiableAt ℝ (Φ q) (⟪b, y⟫ / ‖y‖)) :
    ‖gradient (alphaBetaNorm 1 b (Φ q)) y‖ = primalDualE Φ q (⟪b, y⟫ / ‖y‖) := by
  set s := ⟪b, y⟫ / ‖y‖; have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
  have hu_b : ⟪u, b⟫ = s := by
    rw [real_inner_smul_left, real_inner_comm b y, mul_comm ‖y‖⁻¹, ← div_eq_mul_inv]
  rw [grad_alphaBetaNorm_one hy hΦ, primalDualE_def, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  change ‖(Φ q s - s * deriv (Φ q) s) • u + deriv (Φ q) s • b‖ ^ 2 = _
  rw [norm_add_sq_real]
  have h1 : ‖(Φ q s - s * deriv (Φ q) s) • u‖ = |Φ q s - s * deriv (Φ q) s| := by
    rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  have h2 : ‖deriv (Φ q) s • b‖ ^ 2 = deriv (Φ q) s ^ 2 * q := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq]
  have h3 : ⟪(Φ q s - s * deriv (Φ q) s) • u, deriv (Φ q) s • b⟫ =
      (Φ q s - s * deriv (Φ q) s) * deriv (Φ q) s * s := by
    rw [real_inner_smul_left, real_inner_smul_right, hu_b]; ring
  rw [h1, sq_abs, h2, h3]; ring

/-- Alignment ratio `⟪gradient (alphaBetaNorm 1 b (Φ q)) y, b⟫ / ‖gradient ...‖` equals
`primalDualR Φ q s`. -/
theorem inner_grad_alphaBetaNorm_one_b {b y : EuclideanSpace ℝ (Fin n)} {Φ : ℝ → ℝ → ℝ}
    (hy : y ≠ 0) {q : ℝ} (hq : ‖b‖ ^ 2 = q)
    (hΦ : DifferentiableAt ℝ (Φ q) (⟪b, y⟫ / ‖y‖)) :
    ⟪gradient (alphaBetaNorm 1 b (Φ q)) y, b⟫ / ‖gradient (alphaBetaNorm 1 b (Φ q)) y‖ =
      primalDualR Φ q (⟪b, y⟫ / ‖y‖) := by
  set s := ⟪b, y⟫ / ‖y‖; have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu_b : ‖y‖⁻¹ * ⟪y, b⟫ = s := by
    rw [real_inner_comm b y, mul_comm ‖y‖⁻¹, ← div_eq_mul_inv]
  have hnum : ⟪gradient (alphaBetaNorm 1 b (Φ q)) y, b⟫ =
      s * Φ q s + (q - s ^ 2) * deriv (Φ q) s := by
    rw [grad_alphaBetaNorm_one hy hΦ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hu_b, real_inner_self_eq_norm_sq, hq]
    ring
  rw [hnum, norm_grad_alphaBetaNorm_one hy hq hΦ, primalDualR_def]

end AlphaBetaGradient

section DualProfile

/-- Pointwise `C^2` strong-convexity regularity of a profile `Φ q` at `t`. -/
def genAlphaBetaRegPt (Φ : ℝ → ℝ → ℝ) (q t : ℝ) : Prop :=
  ContDiffAt ℝ 2 (Φ q) t ∧ 0 < Φ q t ∧ 0 < genAlphaBetaP Φ q t ∧
    0 < genAlphaBetaD0 Φ q t ∧ 0 < Φ q t ^ 2 + (q - t ^ 2) * deriv (Φ q) t ^ 2

theorem genAlphaBetaRegPt_def (Φ : ℝ → ℝ → ℝ) (q t : ℝ) :
    genAlphaBetaRegPt Φ q t =
      (ContDiffAt ℝ 2 (Φ q) t ∧ 0 < Φ q t ∧ 0 < genAlphaBetaP Φ q t ∧
        0 < genAlphaBetaD0 Φ q t ∧ 0 < Φ q t ^ 2 + (q - t ^ 2) * deriv (Φ q) t ^ 2) := rfl

private lemma isOpen_genAlphaBetaRegPt (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    IsOpen {t : ℝ | genAlphaBetaRegPt Φ q t} := by
  rw [isOpen_iff_mem_nhds]; intro t ht
  obtain ⟨U, hU_nhds, hU_cd⟩ := ht.1.contDiffOn (m := 2) le_rfl (by simp)
  have hcd_nhds : {u | ContDiffAt ℝ 2 (Φ q) u} ∈ 𝓝 t :=
    Filter.mem_of_superset (interior_mem_nhds.mpr hU_nhds) fun u hu ↦
      hU_cd.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hu) interior_subset)
  have hf := ht.1.continuousAt
  have hd1 := (ht.1.derivWithin (m := 1) (by norm_num)).continuousAt
  have hd2 :=
    ((ht.1.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
  refine Filter.inter_mem hcd_nhds (Filter.inter_mem (hf.eventually (lt_mem_nhds ht.2.1))
    (Filter.inter_mem ((hf.sub (continuousAt_id.mul hd1)).eventually (lt_mem_nhds ht.2.2.1))
      (Filter.inter_mem (((hf.sub (continuousAt_id.mul hd1)).add
          ((continuousAt_const.sub (continuousAt_id.pow 2)).mul hd2)).eventually
          (lt_mem_nhds ht.2.2.2.1))
        (((hf.pow 2).add ((continuousAt_const.sub (continuousAt_id.pow 2)).mul
          (hd1.pow 2))).eventually (lt_mem_nhds ht.2.2.2.2)))))

/-- Open star-shaped domain around `0` on which `Φ q` satisfies `genAlphaBetaRegPt`. -/
def genAlphaBetaRegDomain (Φ : ℝ → ℝ → ℝ) (q : ℝ) : Set ℝ :=
  {s : ℝ | ∀ t ∈ Set.uIcc 0 s, genAlphaBetaRegPt Φ q t}

theorem genAlphaBetaRegDomain_def (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    genAlphaBetaRegDomain Φ q = {s : ℝ | ∀ t ∈ Set.uIcc 0 s, genAlphaBetaRegPt Φ q t} := rfl

private lemma Icc_subset_genAlphaBetaRegDomain {Φ : ℝ → ℝ → ℝ} {q : ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ q) :
    Set.Icc (-Real.sqrt q) (Real.sqrt q) ⊆ genAlphaBetaRegDomain Φ q := fun s hs t ht ↦ by
  have htm : t ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) :=
    Set.ordConnected_Icc.uIcc_subset
      ⟨neg_nonpos.mpr (Real.sqrt_nonneg q), Real.sqrt_nonneg q⟩ hs ht
  refine ⟨(hΦ.contDiffAt htm).of_le (by simp), hΦ.pos htm, hΦ.p_pos htm, hΦ.d0_pos htm, ?_⟩
  rw [← sq_primalDualE hΦ.nonneg htm]
  exact sq_pos_of_pos (primalDualE_pos hΦ.nonneg htm (hΦ.pos htm).ne')

private lemma isOpen_genAlphaBetaRegDomain (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    IsOpen (genAlphaBetaRegDomain Φ q) := by
  rw [Metric.isOpen_iff]; intro s hs
  obtain ⟨δ, hδ, hthick⟩ :=
    isCompact_uIcc.exists_thickening_subset_open (isOpen_genAlphaBetaRegPt Φ q) hs
  refine ⟨δ, hδ, fun s' hs' t ht ↦ ?_⟩
  rcases Set.uIcc_subset_uIcc_union_uIcc (a := 0) (b := s) (c := s') ht with h1 | h2
  · exact hs t h1
  · refine hthick (Metric.mem_thickening_iff.mpr ⟨s, right_mem_uIcc, ?_⟩)
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    rw [Real.dist_eq]
    rcases le_total s s' with hle | hle
    · rw [Set.uIcc_of_le hle] at h2
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hs'
      rw [abs_of_nonneg (sub_nonneg.mpr h2.1)]
      linarith [h2.2]
    · rw [Set.uIcc_of_ge hle] at h2
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hs'
      rw [abs_of_nonpos (sub_nonpos.mpr h2.2)]
      linarith [h2.1]

private lemma convex_genAlphaBetaRegDomain (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    Convex ℝ (genAlphaBetaRegDomain Φ q) := by
  rw [convex_iff_ordConnected]; refine ⟨fun s₁ hs₁ s₂ hs₂ x hx t ht ↦ ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · rcases le_total 0 x with hx0 | hx0
    · rw [Set.uIcc_of_le hx0] at ht
      exact hs₂ t (Set.mem_uIcc.mpr (Or.inl ⟨ht0, ht.2.trans hx.2⟩))
    · rw [Set.uIcc_of_ge hx0] at ht
      have h0 : t = 0 := le_antisymm ht.2 ht0; subst h0; exact hs₁ 0 left_mem_uIcc
  · rcases le_total x 0 with hx0 | hx0
    · rw [Set.uIcc_of_ge hx0] at ht
      exact hs₁ t (Set.mem_uIcc.mpr (Or.inr ⟨hx.1.trans ht.1, ht0⟩))
    · rw [Set.uIcc_of_le hx0] at ht
      have h0 : t = 0 := le_antisymm ht0 ht.1; subst h0; exact hs₁ 0 left_mem_uIcc

private lemma strictMonoOn_primalDualR_regDomain (Φ : ℝ → ℝ → ℝ) (q : ℝ) :
    StrictMonoOn (primalDualR Φ q) (genAlphaBetaRegDomain Φ q) := by
  refine strictMonoOn_of_deriv_pos (convex_genAlphaBetaRegDomain Φ q)
    (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have ht0 := ht t right_mem_uIcc
    exact (hasDerivAt_primalDualR_of_pos ht0.2.2.2.2 ht0.1).continuousAt.continuousWithinAt
  · have ht0 := (interior_subset ht) t right_mem_uIcc
    rw [(hasDerivAt_primalDualR_of_pos ht0.2.2.2.2 ht0.1).deriv]
    have hE : 0 < primalDualE Φ q t := by rw [primalDualE_def, Real.sqrt_pos]; exact ht0.2.2.2.2
    have h1 := ht0.2.1; have h2 := ht0.2.2.1; have h3 := ht0.2.2.2.1; positivity

/-- Dual profile `ψ(q, r)` associated to a generalized $(\alpha, \beta)$ profile `Φ` via the
inverse of `s ↦ primalDualR Φ q s`. -/
noncomputable def genAlphaBetaDualProfile (Φ : ℝ → ℝ → ℝ) (q r : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ s ∈ genAlphaBetaRegDomain Φ q, primalDualR Φ q s = r then
      (primalDualE Φ q h.choose)⁻¹
    else 0

theorem genAlphaBetaDualProfile_def (Φ : ℝ → ℝ → ℝ) (q r : ℝ) :
    genAlphaBetaDualProfile Φ q r =
      (by
        classical
        exact if h : ∃ s ∈ genAlphaBetaRegDomain Φ q, primalDualR Φ q s = r then
          (primalDualE Φ q h.choose)⁻¹
        else 0) := rfl

/-- **Primal--Dual Profile Conversion.** For `s ∈ [-√q, √q]` and a regular profile `Φ`,
`ψ(q, R(q, s)) = E(q, s)⁻¹`. -/
theorem genAlphaBetaDualProfile_comp_primalDualR {Φ : ℝ → ℝ → ℝ} {q : ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ q) {s : ℝ}
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) :
    genAlphaBetaDualProfile Φ q (primalDualR Φ q s) = (primalDualE Φ q s)⁻¹ := by
  classical
  have hs_dom := Icc_subset_genAlphaBetaRegDomain hΦ hs
  have hex : ∃ t ∈ genAlphaBetaRegDomain Φ q, primalDualR Φ q t = primalDualR Φ q s :=
    ⟨s, hs_dom, rfl⟩
  rw [genAlphaBetaDualProfile_def, dite_eq_left hex]
  congr 1
  exact congrArg (primalDualE Φ q)
    ((strictMonoOn_primalDualR_regDomain Φ q).injOn hex.choose_spec.1 hs_dom hex.choose_spec.2)

/-- Positivity of `genAlphaBetaDualProfile Φ q r` on `[-√q, √q]`. -/
theorem genAlphaBetaDualProfile_pos {Φ : ℝ → ℝ → ℝ} {q : ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ q) {r : ℝ}
    (hr : r ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) : 0 < genAlphaBetaDualProfile Φ q r := by
  rw [← image_primalDualR_Icc hΦ] at hr; obtain ⟨s, hs, rfl⟩ := hr
  rw [genAlphaBetaDualProfile_comp_primalDualR hΦ hs, inv_pos]
  exact primalDualE_pos hΦ.nonneg hs (hΦ.pos hs).ne'

theorem genAlphaBetaDualProfile_sqrt {Φ : ℝ → ℝ → ℝ} {q : ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ q) :
    genAlphaBetaDualProfile Φ q (Real.sqrt q) = (Φ q (Real.sqrt q))⁻¹ := by
  have hm : Real.sqrt q ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) :=
    ⟨by linarith [Real.sqrt_nonneg q], le_rfl⟩
  have h1 := genAlphaBetaDualProfile_comp_primalDualR hΦ hm
  rwa [primalDualR_sqrt hΦ.nonneg (hΦ.pos hm), primalDualE_sqrt hΦ.nonneg (hΦ.pos hm).le] at h1

theorem genAlphaBetaDualProfile_neg_sqrt {Φ : ℝ → ℝ → ℝ} {q : ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ q) :
    genAlphaBetaDualProfile Φ q (-Real.sqrt q) = (Φ q (-Real.sqrt q))⁻¹ := by
  have hm : -Real.sqrt q ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) :=
    ⟨le_rfl, by linarith [Real.sqrt_nonneg q]⟩
  have h1 := genAlphaBetaDualProfile_comp_primalDualR hΦ hm
  rwa [primalDualR_neg_sqrt hΦ.nonneg (hΦ.pos hm),
    primalDualE_neg_sqrt hΦ.nonneg (hΦ.pos hm).le] at h1

/-- **Derivative of Dual Profile.** At `r = R(q, s)` for any `s ∈ [-√q, √q]`,
`ψ_r(q, R(q, s)) = -Φ_s(q, s) / (Φ(q, s) P(q, s))`. -/
theorem hasDerivAt_genAlphaBetaDualProfile {Φ : ℝ → ℝ → ℝ} {q : ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ q) {s : ℝ}
    (hs : s ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) :
    HasDerivAt (genAlphaBetaDualProfile Φ q)
      (-deriv (Φ q) s / (Φ q s * genAlphaBetaP Φ q s)) (primalDualR Φ q s) := by
  classical
  set D := genAlphaBetaRegDomain Φ q; set R := primalDualR Φ q
  set R' := Φ q s * genAlphaBetaP Φ q s * genAlphaBetaD0 Φ q s / primalDualE Φ q s ^ 3
  have h1 := hΦ.pos hs; have h2 := hΦ.p_pos hs; have h3 := hΦ.d0_pos hs
  have h4 := primalDualE_pos hΦ.nonneg hs h1.ne'; have hR'_pos : 0 < R' := by positivity
  have hcd_Φ := hΦ.contDiffAt hs
  have hcd_R : ContDiffAt ℝ 1 R s := by
    have hd1 : ContDiffAt ℝ 1 (deriv (Φ q)) s := hcd_Φ.derivWithin (m := 1) (by simp)
    have hE2_pos : Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2 ≠ 0 := by
      rw [← sq_primalDualE hΦ.nonneg hs]; exact (sq_pos_of_pos h4).ne'
    have hE_cd : ContDiffAt ℝ 1 (primalDualE Φ q) s :=
      (((hcd_Φ.of_le (by simp)).pow 2).add
        ((contDiffAt_const.sub (contDiffAt_id.pow 2)).mul (hd1.pow 2))).sqrt hE2_pos
    exact ((contDiffAt_id.mul (hcd_Φ.of_le (by simp))).add
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).mul hd1)).div hE_cd h4.ne'
  have hR_strict : HasStrictDerivAt R R' s := hcd_R.hasStrictDerivAt
    (hasDerivAt_primalDualR hΦ.nonneg hs h1.ne' (hcd_Φ.of_le (by simp))) one_ne_zero
  have hR_equiv := hR_strict.hasStrictFDerivAt_equiv hR'_pos.ne'
  set g := hR_strict.localInverse R R' s hR'_pos.ne'
  have hg_img : g (R s) = s := hR_equiv.localInverse_apply_image
  have hg_mem : ∀ᶠ r in 𝓝 (R s), g r ∈ D := hR_equiv.localInverse_tendsto
    ((isOpen_genAlphaBetaRegDomain Φ q).mem_nhds (Icc_subset_genAlphaBetaRegDomain hΦ hs))
  have hev_eq : genAlphaBetaDualProfile Φ q =ᶠ[𝓝 (R s)]
      fun r ↦ (primalDualE Φ q (g r))⁻¹ := by
    filter_upwards [hg_mem, hR_strict.eventually_right_inverse hR'_pos.ne'] with r hr_mem hr_eq
    have hex : ∃ u ∈ D, R u = r := ⟨g r, hr_mem, hr_eq⟩
    rw [genAlphaBetaDualProfile_def, dite_eq_left hex]
    congr 1
    exact congrArg (primalDualE Φ q)
      ((strictMonoOn_primalDualR_regDomain Φ q).injOn hex.choose_spec.1 hr_mem
        (hex.choose_spec.2.trans hr_eq.symm))
  have hE_deriv :=
    (hasDerivAt_primalDualE hΦ.nonneg hs h1.ne' (hcd_Φ.of_le (by simp))).inv h4.ne'
  have hE_deriv' : HasDerivAt (fun u ↦ (primalDualE Φ q u)⁻¹)
      (-(deriv (Φ q) s * genAlphaBetaD0 Φ q s / primalDualE Φ q s) / primalDualE Φ q s ^ 2)
      (g (R s)) := hg_img.symm ▸ hE_deriv
  have hcomp := hE_deriv'.comp (R s) (hR_strict.to_localInverse hR'_pos.ne').hasDerivAt
  refine (hcomp.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  dsimp only [R']; field_simp [h1.ne', h2.ne', h3.ne', h4.ne']

/-- **Dual Norm of an $(\alpha, \beta)$-Norm (`A = 1`).** -/
theorem dualNorm_alphaBetaNorm_one {n : ℕ} {b : EuclideanSpace ℝ (Fin n)}
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRegularGenAlphaBetaProfile Φ (‖b‖ ^ 2))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    dualNorm (alphaBetaNorm 1 b (Φ (‖b‖ ^ 2))) ξ =
      ‖ξ‖ * genAlphaBetaDualProfile Φ (‖b‖ ^ 2) (⟪ξ, b⟫ / ‖ξ‖) := by
  set q := ‖b‖ ^ 2; set F := alphaBetaNorm 1 b (Φ q)
  have hF := isMinkowskiNorm_alphaBetaNorm_one_of_isRegularGenAlphaBetaProfile hΦ
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ; set r := ⟪ξ, b⟫ / ‖ξ‖
  have hr_mem : r ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q) := by
    rw [show r = ⟪b, ξ⟫ / ‖ξ‖ by simp only [r, real_inner_comm]]
    exact inner_div_norm_mem_Icc hξ rfl
  rw [← image_primalDualR_Icc hΦ] at hr_mem; obtain ⟨s, hs, hrs⟩ := hr_mem
  have hP := hΦ.p_pos hs; have hΦs := hΦ.pos hs
  have hE := primalDualE_pos hΦ.nonneg hs hΦs.ne'
  set ξh : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
  have hξh_norm : ‖ξh‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξn.le), inv_mul_cancel₀ hξn.ne']
  have hξh_b : ⟪ξh, b⟫ = r := by
    rw [real_inner_smul_left, mul_comm ‖ξ‖⁻¹, ← div_eq_mul_inv]
  let u : EuclideanSpace ℝ (Fin n) :=
    (genAlphaBetaP Φ q s)⁻¹ • (primalDualE Φ q s • ξh - deriv (Φ q) s • b)
  have hE_sq : primalDualE Φ q s ^ 2 = Φ q s ^ 2 + (q - s ^ 2) * deriv (Φ q) s ^ 2 :=
    sq_primalDualE hΦ.nonneg hs
  have hEr : primalDualE Φ q s * r = s * Φ q s + (q - s ^ 2) * deriv (Φ q) s := by
    rw [← hrs, primalDualR_def, mul_div_cancel₀ _ hE.ne']
  have hu_norm : ‖u‖ = 1 := by
    rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg u)]; congr 1
    have h1 : ‖primalDualE Φ q s • ξh‖ ^ 2 = primalDualE Φ q s ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hξh_norm, mul_one, sq_abs]
    have h2 : ‖deriv (Φ q) s • b‖ ^ 2 = deriv (Φ q) s ^ 2 * q := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h3 : ⟪primalDualE Φ q s • ξh, deriv (Φ q) s • b⟫ =
        primalDualE Φ q s * deriv (Φ q) s * r := by
      rw [real_inner_smul_left, real_inner_smul_right, hξh_b]; ring
    have hnum : ‖primalDualE Φ q s • ξh - deriv (Φ q) s • b‖ ^ 2 = genAlphaBetaP Φ q s ^ 2 := by
      rw [norm_sub_sq_real, h1, h2, h3, hE_sq,
        show 2 * (primalDualE Φ q s * deriv (Φ q) s * r) =
          2 * deriv (Φ q) s * (primalDualE Φ q s * r) by ring, hEr, genAlphaBetaP_apply]
      ring
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnum, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hP.ne')]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hbu : ⟪b, u⟫ = s := by
    have h1 : ‖ξ‖⁻¹ * ⟪b, ξ⟫ = r := by
      rw [real_inner_comm ξ b, mul_comm ‖ξ‖⁻¹, ← div_eq_mul_inv]
    have hnum : primalDualE Φ q s * r - deriv (Φ q) s * q = genAlphaBetaP Φ q s * s := by
      rw [hEr, genAlphaBetaP_apply]; ring
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, h1, real_inner_self_eq_norm_sq, show ‖b‖ ^ 2 = q from rfl, hnum,
      inv_mul_cancel_left₀ hP.ne']
  have hs_u : ⟪b, u⟫ / ‖u‖ = s := by rw [hbu, hu_norm, div_one]
  have hdiff : DifferentiableAt ℝ (Φ q) (⟪b, u⟫ / ‖u‖) :=
    hs_u.symm ▸ (hΦ.contDiffAt hs).differentiableAt (by simp)
  have hgrad_u : gradient F u = primalDualE Φ q s • ξh := by
    rw [grad_alphaBetaNorm_one hu_ne hdiff, hs_u, hu_norm, inv_one, one_smul,
      ← genAlphaBetaP_apply]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hP.ne', one_smul, sub_add_cancel]
  have hFu : F u = Φ q s := by
    rw [show F u = alphaBetaNorm 1 b (Φ q) u from rfl, alphaBetaNorm_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hu_ne h).elim), riemannianNorm_one, hs_u, hu_norm, one_mul]
  have hleg_u : legendreMap F u = (Φ q s * primalDualE Φ q s) • ξh := by
    rw [legendreMap_eq_smul_gradient (hasFDerivAt_alphaBetaNorm_one hu_ne hdiff).differentiableAt,
      hgrad_u]
    change F u • primalDualE Φ q s • ξh = _
    rw [hFu, smul_smul]
  have hdl := hF.dualNorm_legendreMap hu_ne
  rw [hleg_u, hF.dualNorm_pos_smul (mul_pos hΦs hE)] at hdl
  change Φ q s * primalDualE Φ q s * dualNorm F ξh = F u at hdl
  rw [hFu] at hdl
  have hd_hat : dualNorm F ξh = (primalDualE Φ q s)⁻¹ :=
    eq_inv_of_mul_eq_one_right (mul_left_cancel₀ hΦs.ne' (by linarith))
  have hξ_eq : ξ = ‖ξ‖ • ξh := by simp [ξh, smul_smul, mul_inv_cancel₀ hξn.ne']
  calc dualNorm F ξ = dualNorm F (‖ξ‖ • ξh) := by rw [← hξ_eq]
    _ = ‖ξ‖ * dualNorm F ξh := hF.dualNorm_pos_smul hξn ξh
    _ = ‖ξ‖ * (primalDualE Φ q s)⁻¹ := by rw [hd_hat]
    _ = ‖ξ‖ * genAlphaBetaDualProfile Φ q r := by
        rw [← hrs, genAlphaBetaDualProfile_comp_primalDualR hΦ hs]

/-- **Dual Norm of a Generalized $(\alpha, \beta)$-Norm.** For positive-definite `A`, covector
`b`, regular profile `Φ` at `q = covectorNormSq A b`, and `ξ ≠ 0`:
`F*(ξ) = α*(ξ) ψ(q, ⟪ξ, A⁻¹ b⟫ / α*(ξ))`. -/
theorem dualNorm_alphaBetaNorm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    dualNorm (alphaBetaNorm A b (Φ (covectorNormSq A b))) ξ =
      Real.sqrt (covectorNormSq A ξ) *
        genAlphaBetaDualProfile Φ (covectorNormSq A b)
          (⟪ξ, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫ / Real.sqrt (covectorNormSq A ξ)) := by
  have hn : 1 ≤ n := by
    by_contra hn0; have : n = 0 := by omega
    subst this; exact hξ (Subsingleton.elim ξ 0)
  obtain ⟨P, hPne, _, hPTP, hPb, hPred⟩ := exists_alphaBeta_std_reduction hn hA b
  set q := covectorNormSq A b
  set b₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (Real.sqrt q)
  have hb₀_sq : ‖b₀‖ ^ 2 = q := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hΦ.nonneg]
  have hPT_unit : IsUnit Pᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hPne
  let ξ' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Pᵀ)⁻¹ *ᵥ ξ.ofLp)
  have hξ'_ne : ξ' ≠ 0 := fun h0 ↦ hξ (WithLp.ofLp_injective 2 (by
    have h1 : (Pᵀ)⁻¹ *ᵥ ξ.ofLp = 0 := congrArg WithLp.ofLp h0
    have h2 := congrArg (Pᵀ *ᵥ ·) h1
    simpa [mulVec_mulVec, Matrix.mul_nonsing_inv Pᵀ hPT_unit, one_mulVec] using h2))
  have hAinv : P⁻¹ * (Pᵀ)⁻¹ = A⁻¹ := by rw [← hPTP, Matrix.mul_inv_rev]
  have hPT_inv_T : ((Pᵀ)⁻¹)ᵀ = P⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, transpose_transpose]
  have hnorm_ξ' : ‖ξ'‖ = Real.sqrt (covectorNormSq A ξ) := by
    rw [← Real.sqrt_sq (norm_nonneg ξ')]; congr 1
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, dotProduct_mulVec, ← transpose_transpose (Pᵀ)⁻¹, vecMul_transpose,
      transpose_transpose, hPT_inv_T, mulVec_mulVec, hAinv, dotProduct_comm, covectorNormSq_apply]
  have hinner_ξ' : ⟪ξ', b₀⟫ = ⟪ξ, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫ := by
    have hb₀_eq : b₀.ofLp = (Pᵀ)⁻¹ *ᵥ b.ofLp := by
      have h := congrArg ((Pᵀ)⁻¹ *ᵥ ·) hPb
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul Pᵀ hPT_unit, one_mulVec] at h
    have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      congr 1
      simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hb₀_eq,
      dotProduct_comm ((Pᵀ)⁻¹ *ᵥ b.ofLp), dotProduct_mulVec, ← transpose_transpose (Pᵀ)⁻¹,
      vecMul_transpose, hPT_inv_T, show ξ'.ofLp = (Pᵀ)⁻¹ *ᵥ ξ.ofLp from rfl, mulVec_mulVec,
      hAinv, dotProduct_comm]
    change b.ofLp ⬝ᵥ A⁻¹ *ᵥ ξ.ofLp = A⁻¹ *ᵥ b.ofLp ⬝ᵥ ξ.ofLp
    rw [dotProduct_mulVec, ← transpose_transpose A⁻¹, vecMul_transpose, transpose_transpose,
      hAinv_symm]
  have hfun : alphaBetaNorm A b (Φ q) =
      fun y ↦ alphaBetaNorm 1 b₀ (Φ q) (WithLp.toLp 2 (P.mulVec y.ofLp)) :=
    funext (hPred (Φ q))
  rw [hfun, dualNorm_comp_mulVec _ hPne ξ]
  change dualNorm (alphaBetaNorm 1 b₀ (Φ q)) ξ' = _
  rw [← hb₀_sq, dualNorm_alphaBetaNorm_one (hb₀_sq ▸ hΦ) hξ'_ne, hb₀_sq, hnorm_ξ', hinner_ξ']

end DualProfile

end PrimalDualConversion

/-! ### 3. Randers Specialization and Regularity Witnesses -/

section RandersAndWitnesses

/-- Positive witness: the constant Euclidean profile `Φ(q, s) = 1` is regular for all `q ≥ 0`. -/
theorem isRegularGenAlphaBetaProfile_const_one {q : ℝ} (hq : 0 ≤ q) :
    IsRegularGenAlphaBetaProfile (fun _ _ ↦ (1 : ℝ)) q :=
  ⟨hq, fun _ _ ↦ contDiffAt_const, fun s _ ↦ by
    simp [genAlphaBetaP_apply, genAlphaBetaD0_apply, deriv_const']⟩

/-- **Randers Profile Regularity.** The Randers profile `Φ(q, s) = 1 + s` is regular for all
`0 ≤ q < 1`. -/
theorem isRegularGenAlphaBetaProfile_randers {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    IsRegularGenAlphaBetaProfile (fun _ s ↦ 1 + s) q := by
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ 1 + s) t = 1 := fun t ↦ by
    have h := ((hasDerivAt_id' t).const_add (1 : ℝ)).deriv; simp [h]
  have hd2 : ∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ 1 + s)) t = 0 := fun t ↦ by
    rw [show deriv (fun s : ℝ ↦ 1 + s) = fun _ ↦ (1 : ℝ) from funext hd1, deriv_const']
  refine ⟨hq, fun _ _ ↦ contDiffAt_const.add contDiffAt_id, fun s hs ↦ ?_⟩
  have hsqrt : Real.sqrt q < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq hq1
  refine ⟨by linarith [hs.1], ?_, ?_⟩
  · rw [genAlphaBetaP_apply, hd1 s]; linarith
  · rw [genAlphaBetaD0_apply, hd1 s, hd2 s]; linarith

/-- Closed-form gradient norm factor for Randers: `E(q, s) = √(1 + 2s + q)`. -/
theorem primalDualE_randers (q s : ℝ) :
    primalDualE (fun _ t ↦ 1 + t) q s = Real.sqrt (1 + 2 * s + q) := by
  have hd1 : deriv (fun t : ℝ ↦ 1 + t) s = 1 := by
    have h := ((hasDerivAt_id' s).const_add (1 : ℝ)).deriv; simp [h]
  rw [primalDualE_def, hd1]; congr 1; ring

/-- Closed-form angular conversion for Randers: `R(q, s) = (s + q) / √(1 + 2s + q)`. -/
theorem primalDualR_randers (q s : ℝ) :
    primalDualR (fun _ t ↦ 1 + t) q s = (s + q) / Real.sqrt (1 + 2 * s + q) := by
  have hd1 : deriv (fun t : ℝ ↦ 1 + t) s = 1 := by
    have h := ((hasDerivAt_id' s).const_add (1 : ℝ)).deriv; simp [h]
  rw [primalDualR_def, primalDualE_randers, hd1]; congr 1; ring

/-- **Randers Dual Profile.** For `0 ≤ q < 1` and `r ∈ [-√q, √q]`,
`ψ(q, r) = (√(1 - q + r²) - r) / (1 - q)`. -/
theorem genAlphaBetaDualProfile_randers {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) {r : ℝ}
    (hr : r ∈ Set.Icc (-Real.sqrt q) (Real.sqrt q)) :
    genAlphaBetaDualProfile (fun _ t ↦ 1 + t) q r =
      (Real.sqrt (1 - q + r ^ 2) - r) / (1 - q) := by
  have hΦ := isRegularGenAlphaBetaProfile_randers hq hq1
  have hr' := hr; rw [← image_primalDualR_Icc hΦ] at hr'; obtain ⟨s, hs, hrs⟩ := hr'
  have hE_pos : 0 < Real.sqrt (1 + 2 * s + q) := by
    rw [← primalDualE_randers]; exact primalDualE_pos hq hs (hΦ.pos hs).ne'
  have h1q : 0 < 1 - q := by linarith
  have hrad : 0 < 1 + 2 * s + q := Real.sqrt_pos.mp hE_pos
  have hr_eq : r = (s + q) / Real.sqrt (1 + 2 * s + q) := by
    rw [← hrs, primalDualR_randers]
  have hsq : 1 - q + r ^ 2 = ((1 + s) / Real.sqrt (1 + 2 * s + q)) ^ 2 := by
    rw [hr_eq, div_pow, div_pow, Real.sq_sqrt hrad.le]
    have h1 : (1 - q) * (1 + 2 * s + q) + (s + q) ^ 2 = (1 + s) ^ 2 := by ring
    calc 1 - q + (s + q) ^ 2 / (1 + 2 * s + q)
        = ((1 - q) * (1 + 2 * s + q) + (s + q) ^ 2) / (1 + 2 * s + q) := by
            rw [add_div, mul_div_cancel_right₀ _ hrad.ne']
      _ = (1 + s) ^ 2 / (1 + 2 * s + q) := by rw [h1]
  have hnum_nn : 0 ≤ (1 + s) / Real.sqrt (1 + 2 * s + q) :=
    div_nonneg (hΦ.pos hs).le hE_pos.le
  rw [← hrs, genAlphaBetaDualProfile_comp_primalDualR hΦ hs, primalDualE_randers, hrs, hsq,
    Real.sqrt_sq hnum_nn, hr_eq]
  field_simp [h1q.ne', hE_pos.ne']
  ring

/-- Positive non-Riemannian witness: `Φ(q, s) = 1 + s²` is regular for all `0 ≤ q < 1`. -/
theorem isRegularGenAlphaBetaProfile_one_add_sq {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    IsRegularGenAlphaBetaProfile (fun _ s ↦ 1 + s ^ 2) q := by
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ ↦ 1 + s ^ 2) t = 2 * t := fun t ↦ by
    have h := ((hasDerivAt_pow 2 t).const_add (1 : ℝ)).deriv; simp [h]
  have hd2 : ∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ 1 + s ^ 2)) t = 2 := fun t ↦ by
    rw [show deriv (fun s : ℝ ↦ 1 + s ^ 2) = fun s : ℝ ↦ 2 * s from funext hd1]
    have h := ((hasDerivAt_id' t).const_mul (2 : ℝ)).deriv; simp [h]
  refine ⟨hq, fun _ _ ↦ contDiffAt_const.add (contDiffAt_id.pow 2), fun s hs ↦ ?_⟩
  have hs_sq : s ^ 2 ≤ q := by
    simpa [sq_abs, Real.sq_sqrt hq] using pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 2
  refine ⟨by positivity, ?_, ?_⟩
  · rw [genAlphaBetaP_apply, hd1 s]; nlinarith
  · rw [genAlphaBetaD0_apply, hd1 s, hd2 s]; nlinarith

/-- Concrete `[Nontrivial]` non-Riemannian Minkowski norm witness on `ℝ²` with
`Φ(q, s) = 1 + s²` and `b = (1/2) e₀` (`q = 1/4 < 1`). -/
theorem isMinkowskiNorm_alphaBetaNorm_one_add_sq_two :
    IsMinkowskiNorm (alphaBetaNorm 1
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) (fun s ↦ 1 + s ^ 2)) := by
  have hcov : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 1 / 4 := by
    rw [covectorNormSq_one_single]; norm_num
  have hreg : IsRegularGenAlphaBetaProfile (fun _ s ↦ 1 + s ^ 2)
      (covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ))) := by
    rw [hcov]; exact isRegularGenAlphaBetaProfile_one_add_sq (by norm_num) (by norm_num)
  exact isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile Matrix.PosDef.one _ hreg

/-- Sharpness negative witness: the Randers profile `Φ(q, s) = 1 + s` fails regularity at
`q = 1` because `Φ(1, -1) = 0`. -/
theorem not_isRegularGenAlphaBetaProfile_one_add_at_one :
    ¬ IsRegularGenAlphaBetaProfile (fun _ s ↦ 1 + s) 1 := fun h ↦ by
  have hpos := h.pos (by norm_num : (-1 : ℝ) ∈ Set.Icc (-Real.sqrt 1) (Real.sqrt 1))
  norm_num at hpos

/-- Negative parameter witness: no profile is regular for `q < 0`. -/
theorem not_isRegularGenAlphaBetaProfile_neg {Φ : ℝ → ℝ → ℝ} {q : ℝ} (hq : q < 0) :
    ¬ IsRegularGenAlphaBetaProfile Φ q := fun h ↦ not_le_of_gt hq h.nonneg

end RandersAndWitnesses

end FinslerGeometry
