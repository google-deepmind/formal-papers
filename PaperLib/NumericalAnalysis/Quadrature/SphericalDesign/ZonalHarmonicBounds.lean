module

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
import PaperLib.Analysis.MvPolynomial.CircleZonal
import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
import PaperLib.NumericalAnalysis.SphericalDesign.ValleePoussin
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Zonal Harmonic Oscillation Bounds and Flat-Top Zonal Kernels

This module proves quantitative oscillation estimates for zonal harmonics on the unit sphere
`UnitSphere d`, cumulative lower bounds for the dimensions of spherical harmonic spaces, and
uniformly `L¹`-bounded flat-top zonal kernels in every dimension `d ≥ 1`.

All results are proved under standard Lean axioms.

## Main results

- `PaperLib.Quadrature.finrank_sub_zonalHarmonic_nonneg`: nonnegativity of
  `dim H_m(S^d) - Z_m(x, y)`.
- `PaperLib.Quadrature.finrank_sub_zonalHarmonic_le`: quadratic oscillation bound
  `dim H_m(S^d) - Z_m(x, y) ≤ dim H_m(S^d) * m² * d_S(x, y)²` for `d ≥ 1`, `m ≥ 1`.
- `PaperLib.Quadrature.sum_finrank_harmonicSubmodule_ge`: cumulative harmonic dimension lower bound
  `L^d / d! ≤ ∑_{m=1}^L dim H_m(S^d)` for `d ≥ 1`, `L ≥ 1`.
- `PaperLib.Quadrature.exists_flatTop_zonalKernel_l1_bound`: existence of flat-top zonal kernels
  supported on degrees `[1, 2L]` with uniform `L¹(σ_d)` bound for every `d ≥ 1`.

## References

- F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer Monographs in Mathematics, Springer (2013), doi:10.1007/978-1-4614-6660-4.
- J. S. Brauchart, E. B. Saff, I. H. Sloan, and R. S. Womersley,
  *QMC designs: optimal order Quasi Monte Carlo integration schemes on the sphere*,
  Math. Comp. **83** (2014), no. 290, 2821–2851, doi:10.1090/S0025-5718-2014-02839-1.
* Weibo Fu, Guanyang Wang, Jun Yan, *On the Minimax Spherical Designs*, arXiv:2102.04599 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Nat
open MeasureTheory Finset Quadrature

namespace PaperLib.Quadrature

/-! ### Private auxiliary lemmas -/

private lemma inner_eq_cos_sphericalDist {d : ℕ} (x y : UnitSphere d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      Real.cos (Metric.sphericalDist x y) := by
  rw [Metric.sphericalDist_eq_angle, InnerProductGeometry.cos_angle,
    mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property, mul_one,
        div_one]

private lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (u / 2)
    have hpyth := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at hcos; linarith
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := u / 2)) 2
  linarith

private lemma eval_one_gegenbauerPoly_succ_ratio {d k : ℕ} (hd : 2 ≤ d) :
    2 * (((d : ℝ) - 1) / 2) *
        (Polynomial.gegenbauerPoly ℝ ((((d : ℝ) - 1) / 2) + 1) k).eval 1 =
      (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / (d : ℝ)) *
        (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 1) / 2) (k + 1)).eval 1 := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hlam1 : (0 : ℝ) < (((d : ℝ) - 1) / 2) + 1 := by linarith
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam1 k,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam (k + 1)]
  have hg1 : Real.Gamma ((k : ℝ) + 2 * ((((d : ℝ) - 1) / 2) + 1)) =
      (((k + 1 : ℕ) : ℝ) + 2 * (((d : ℝ) - 1) / 2)) *
        Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 * (((d : ℝ) - 1) / 2)) := by
    rw [show (k : ℝ) + 2 * ((((d : ℝ) - 1) / 2) + 1) =
      (((k + 1 : ℕ) : ℝ) + 2 * (((d : ℝ) - 1) / 2)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  have hg2 : Real.Gamma (2 * ((((d : ℝ) - 1) / 2) + 1)) =
      (2 * (((d : ℝ) - 1) / 2) + 1) * (2 * (((d : ℝ) - 1) / 2)) *
        Real.Gamma (2 * (((d : ℝ) - 1) / 2)) := by
    rw [show 2 * ((((d : ℝ) - 1) / 2) + 1) = (2 * (((d : ℝ) - 1) / 2) + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]; ring
  rw [hg1, hg2, Nat.factorial_succ, Nat.cast_mul]
  have hGne : Real.Gamma (2 * (((d : ℝ) - 1) / 2)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hkne : (k ! : ℝ) ≠ 0 := by positivity
  have hdne : (d : ℝ) ≠ 0 := by linarith
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hGne, hkne, hdne, hdm1, hk1ne]; push_cast; ring

private lemma pow_le_add_descFactorial (m k : ℕ) :
    m ^ k ≤ (m + k).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.succ_descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

private lemma sub_pow_le_mul_pow_pred {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (m : ℝ) ^ d - ((m - 1 : ℕ) : ℝ) ^ d ≤ (d : ℝ) * (m : ℝ) ^ (d - 1) := by
  have hsub : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
    have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hm).symm
    linarith
  have hfac := geom_sum₂_mul (m : ℝ) ((m - 1 : ℕ) : ℝ) d
  rw [hsub, mul_one] at hfac; rw [← hfac]
  calc ∑ i ∈ range d, (m : ℝ) ^ i * ((m - 1 : ℕ) : ℝ) ^ (d - 1 - i)
      ≤ ∑ _i ∈ range d, (m : ℝ) ^ (d - 1) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi' : i < d := mem_range.mp hi
        have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        calc (m : ℝ) ^ i * ((m - 1 : ℕ) : ℝ) ^ (d - 1 - i)
            ≤ (m : ℝ) ^ i * (m : ℝ) ^ (d - 1 - i) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) (by positivity)
          _ = (m : ℝ) ^ (d - 1) := by rw [← pow_add, show i + (d - 1 - i) = d - 1 by omega]
    _ = (d : ℝ) * (m : ℝ) ^ (d - 1) := by simp [sum_const, nsmul_eq_mul]

private lemma inner_circleSphereHomeomorph_real (α β : ℝ) :
    ⟪(TauCeti.circleSphereHomeomorph (α : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2)),
      (TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2))⟫ =
      Real.cos (α - β) := by
  rw [TauCeti.circleSphereHomeomorph_coe, TauCeti.circleSphereHomeomorph_coe,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
  ring

private lemma deLaValleePoussinKernel_eq_one_add_sum {L : ℕ} (hL : 1 ≤ L) (ψ : ℝ) :
    deLaValleePoussinKernel L ψ =
      1 + ∑ m ∈ Icc 1 (2 * L),
        (if m ≤ L then (1 : ℝ) else if m < 2 * L then 2 - (m : ℝ) / (L : ℝ) else 0) *
          (2 * Real.cos ((m : ℝ) * ψ)) := by
  have hLne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [deLaValleePoussinKernel_def, trigFejerKernel_eq_sum_cos (by omega : 1 ≤ 2 * L),
    trigFejerKernel_eq_sum_cos hL]
  have hsplit1 :
      ∑ k ∈ Ico 1 (2 * L), (((2 * L : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) =
        ∑ k ∈ Ico 1 L, (((2 * L : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) +
          ∑ k ∈ Ico L (2 * L), (((2 * L : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) :=
    (sum_Ico_consecutive _ hL (by omega : L ≤ 2 * L)).symm
  have hsplit2 :
      ∑ m ∈ Icc 1 (2 * L),
          (if m ≤ L then (1 : ℝ) else if m < 2 * L then 2 - (m : ℝ) / (L : ℝ) else 0) *
            (2 * Real.cos ((m : ℝ) * ψ)) =
        ∑ m ∈ Ico 1 L, 2 * Real.cos ((m : ℝ) * ψ) +
          ∑ m ∈ Ico L (2 * L), (2 - (m : ℝ) / (L : ℝ)) * (2 * Real.cos ((m : ℝ) * ψ)) := by
    rw [show Icc 1 (2 * L) = Ico 1 (2 * L + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
      sum_Ico_succ_top (by omega : 1 ≤ 2 * L)]
    have htop : ¬ (2 * L ≤ L) ∧ ¬ (2 * L < 2 * L) := ⟨by omega, lt_irrefl _⟩
    simp only [htop.1, htop.2, ↓reduceIte, zero_mul, add_zero]
    rw [← sum_Ico_consecutive _ hL (by omega : L ≤ 2 * L)]
    congr 1
    · refine sum_congr rfl fun m hm ↦ ?_
      simp [le_of_lt (mem_Ico.mp hm).2]
    · refine sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hLm, hm2L⟩ := mem_Ico.mp hm
      by_cases hle : m ≤ L
      · obtain rfl : m = L := le_antisymm hle hLm; simp [div_self hLne]; ring
      · simp [hle, hm2L]
  rw [hsplit2, hsplit1]
  have hlhs1 :
      2 * (2 * ((2 * L : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Ico 1 L, (((2 * L : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) -
        2 * (L : ℝ)⁻¹ * ∑ k ∈ Ico 1 L, ((L : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ) =
        ∑ m ∈ Ico 1 L, 2 * Real.cos ((m : ℝ) * ψ) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ ↦ by push_cast; field_simp [hLne]; ring
  have hlhs2 :
      2 * (2 * ((2 * L : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Ico L (2 * L), (((2 * L : ℕ) : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * ψ)) =
        ∑ m ∈ Ico L (2 * L), (2 - (m : ℝ) / (L : ℝ)) * (2 * Real.cos ((m : ℝ) * ψ)) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun m _ ↦ by push_cast; field_simp [hLne]
  linarith

private lemma flatTop_zonalKernel_d1 :
    ∃ C > 0, ∃ c : ℕ → ℕ → ℝ, ∀ {L : ℕ}, 1 ≤ L →
      (∀ m, 0 ≤ c L m ∧ c L m ≤ 1) ∧
      (∀ m, m ≤ L → c L m = 1) ∧
      (∀ m, 2 * L ≤ m → c L m = 0) ∧
      ∀ x : UnitSphere 1,
        ∫ y, |∑ m ∈ Icc 1 (2 * L),
          c L m * (MvPolynomial.zonalHarmonic (σ := Fin 2) m x : C(UnitSphere 1, ℝ)) y|
            ∂(sphereProbMeasure 1) ≤ C := by
  let c : ℕ → ℕ → ℝ := fun L m ↦
    if m ≤ L then 1 else if m < 2 * L then 2 - (m : ℝ) / (L : ℝ) else 0
  refine ⟨4, by norm_num, c, fun {L} hL ↦ ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun m ↦ ?_, fun m hm ↦ by simp [c, hm], fun m hm ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [c]; split_ifs with h1 h2
    · exact ⟨by norm_num, le_rfl⟩
    · have hd1 : 1 ≤ (m : ℝ) / (L : ℝ) :=
        (one_le_div hLpos).mpr (by exact_mod_cast (not_le.mp h1).le)
      have hd2 : (m : ℝ) / (L : ℝ) ≤ 2 := (div_le_iff₀ hLpos).mpr (by exact_mod_cast h2.le)
      constructor <;> linarith
    · exact ⟨le_rfl, by norm_num⟩
  · have h1 : ¬ (m ≤ L) := by omega
    have h2 : ¬ (m < 2 * L) := by omega
    simp [c, h1, h2]
  · obtain ⟨α_ac, hα_ac⟩ := TauCeti.circleSphereHomeomorph.surjective x
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective α_ac
    rw [sphereProbMeasure_def, MvPolynomial.integral_uniformSphereMeasure_fin_two_eq]
    have hpoint : ∀ β : ℝ,
        ∑ m ∈ Icc 1 (2 * L),
          c L m * (MvPolynomial.zonalHarmonic (σ := Fin 2) m x : C(UnitSphere 1, ℝ))
            (TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi))) =
          deLaValleePoussinKernel L (β - α) - 1 := fun β ↦ by
      have hsum :
          ∑ m ∈ Icc 1 (2 * L),
            c L m * (MvPolynomial.zonalHarmonic (σ := Fin 2) m x : C(UnitSphere 1, ℝ))
              (TauCeti.circleSphereHomeomorph (β : AddCircle (2 * Real.pi))) =
          ∑ m ∈ Icc 1 (2 * L), c L m * (2 * Real.cos ((m : ℝ) * (β - α))) := by
        refine sum_congr rfl fun m hm ↦ ?_
        have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
        rw [← hα_ac, MvPolynomial.zonalHarmonic_fin_two_apply, ite_eq_right_iff.mpr (by omega),
          inner_circleSphereHomeomorph_real, ← Real.cos_neg, neg_sub,
          Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      rw [hsum, deLaValleePoussinKernel_eq_one_add_sum hL (β - α)]; ring
    simp_rw [hpoint]
    have hcontV : Continuous (fun β : ℝ ↦ |deLaValleePoussinKernel L (β - α)|) :=
      ((continuous_deLaValleePoussinKernel L).comp (continuous_id.sub continuous_const)).abs
    have hcontSub : Continuous (fun β : ℝ ↦ |deLaValleePoussinKernel L (β - α) - 1|) :=
      (((continuous_deLaValleePoussinKernel L).comp
        (continuous_id.sub continuous_const)).sub continuous_const).abs
    have hle1 :
        ∫ β in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel L (β - α) - 1| ≤
          ∫ β in (0 : ℝ)..(2 * Real.pi), (|deLaValleePoussinKernel L (β - α)| + 1) := by
      refine intervalIntegral.integral_mono_on (by positivity)
        (hcontSub.intervalIntegrable _ _) ((hcontV.add continuous_const).intervalIntegrable _ _)
        fun β _ ↦ ?_
      simpa only [sub_eq_add_neg, abs_neg, abs_one] using
        abs_add_le (deLaValleePoussinKernel L (β - α)) (-1)
    have hshift :
        ∫ β in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel L (β - α)| =
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel L ψ| := by
      have hper : Function.Periodic (fun ψ ↦ |deLaValleePoussinKernel L ψ|) (2 * Real.pi) :=
        fun ψ ↦ by dsimp only; rw [deLaValleePoussinKernel_add_two_pi]
      rw [intervalIntegral.integral_comp_sub_right (fun ψ ↦ |deLaValleePoussinKernel L ψ|) α,
        show (2 * Real.pi) - α = (-α) + 2 * Real.pi by ring, zero_sub]
      exact (hper.intervalIntegral_add_eq (-α) 0).trans (by rw [zero_add])
    have hadd :
        ∫ β in (0 : ℝ)..(2 * Real.pi), (|deLaValleePoussinKernel L (β - α)| + 1) =
          (∫ ψ in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel L ψ|) + 2 * Real.pi := by
      rw [intervalIntegral.integral_add (hcontV.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), hshift, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one]
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ∫ β in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel L (β - α) - 1|
        ≤ (2 * Real.pi)⁻¹ *
            ((∫ ψ in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel L ψ|) + 2 * Real.pi) := by
          rw [← hadd]; exact mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (2 * Real.pi)⁻¹ * (∫ ψ in (0 : ℝ)..(2 * Real.pi), |deLaValleePoussinKernel L ψ|) + 1 := by
          rw [mul_add, inv_mul_cancel₀ hpi.ne']
      _ ≤ 4 := by linarith [integral_abs_deLaValleePoussinKernel_le hL]

private lemma flatTop_zonalKernel_ge_two {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∃ c : ℕ → ℕ → ℝ, ∀ {L : ℕ}, 1 ≤ L →
      (∀ m, 0 ≤ c L m ∧ c L m ≤ 1) ∧
      (∀ m, m ≤ L → c L m = 1) ∧
      (∀ m, 2 * L ≤ m → c L m = 0) ∧
      ∀ x : UnitSphere d,
        ∫ y, |∑ m ∈ Icc 1 (2 * L),
          c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y|
            ∂(sphereProbMeasure d) ≤ C := by
  let η : ℝ → ℝ := fun t ↦ 1 - Real.smoothTransition (t - 1)
  have hη_bounds : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1 := fun t ↦
    ⟨by linarith [Real.smoothTransition.le_one (x := t - 1)],
     by linarith [Real.smoothTransition.nonneg (x := t - 1)]⟩
  have hη_le_one : ∀ t ≤ 1, η t = 1 := fun t ht ↦ by
    dsimp only [η]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hη_ge_two : ∀ t ≥ 2, η t = 0 := fun t ht ↦ by
    dsimp only [η]; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hη_smooth : ContDiff ℝ ((2 * (((d + 1) + 1) / 2) : ℕ)) η :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := MeasureTheory.integral_abs_zonalKernel_le (d := d + 1) (by omega)
    (δ := 1) (B := 2) (c₀ := 1) zero_lt_one (by norm_num) hη_smooth
    (fun t ht ↦ hη_le_one t ht.2) hη_ge_two
  refine ⟨C₀ + 1, by linarith, fun L m ↦ η ((m : ℝ) / (L : ℝ)), fun {L} hL ↦ ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun m ↦ hη_bounds _,
    fun m hm ↦ hη_le_one _ ((div_le_one hLpos).mpr (by exact_mod_cast hm)),
    fun m hm ↦ hη_ge_two _ ((le_div_iff₀ hLpos).mpr (by exact_mod_cast hm)),
    fun x ↦ ?_⟩
  have hpoint : ∀ y : UnitSphere d,
      ∑ m ∈ Icc 1 (2 * L),
        η ((m : ℝ) / (L : ℝ)) *
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y =
        MeasureTheory.zonalKernel (d + 1) η L
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ - 1 := by
    intro y
    rw [MeasureTheory.zonalKernel_eq_sum (B := 2) hη_ge_two hL]
    have hceil : Nat.ceil (max (2 : ℝ) 0 * (L : ℝ)) = 2 * L := by
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * (L : ℝ) = ((2 * L : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
    rw [hceil, range_eq_Ico,
      ← sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ 2 * L + 1)]
    have hdm1 : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hterm0 :
        ∑ n ∈ Ico (0 : ℕ) 1,
          ((2 * (n : ℝ) + ((d + 1 : ℕ) : ℝ) - 2) / (((d + 1 : ℕ) : ℝ) - 2)) *
            η ((n : ℝ) / (L : ℝ)) *
            (Polynomial.gegenbauerPoly ℝ ((((d + 1 : ℕ) : ℝ) - 2) / 2) n).eval
              ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 1 := by
      simp only [Nat.Ico_succ_singleton, sum_singleton, Nat.cast_zero, mul_zero, zero_add,
        zero_div, hη_le_one 0 (by norm_num), mul_one, Polynomial.gegenbauerPoly_zero,
        Polynomial.eval_one]
      push_cast; rw [show (d : ℝ) + 1 - 2 = (d : ℝ) - 1 by ring, div_self hdm1]
    have hterm_pos :
        ∑ n ∈ Ico 1 (2 * L + 1),
          ((2 * (n : ℝ) + ((d + 1 : ℕ) : ℝ) - 2) / (((d + 1 : ℕ) : ℝ) - 2)) *
            η ((n : ℝ) / (L : ℝ)) *
            (Polynomial.gegenbauerPoly ℝ ((((d + 1 : ℕ) : ℝ) - 2) / 2) n).eval
              ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
        ∑ m ∈ Icc 1 (2 * L),
          η ((m : ℝ) / (L : ℝ)) *
            (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y := by
      rw [show Ico 1 (2 * L + 1) = Icc 1 (2 * L) by ext; simp only [mem_Ico, mem_Icc]; omega]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.zonalHarmonic_fin_succ_apply hd m x y]; push_cast
      rw [show 2 * (m : ℝ) + ((d : ℝ) + 1) - 2 = 2 * (m : ℝ) + (d : ℝ) - 1 by ring,
        show ((d : ℝ) + 1 - 2) = (d : ℝ) - 1 by ring]; ring
    rw [hterm0, hterm_pos]; ring
  simp_rw [hpoint]
  let g : UnitSphere d → ℝ := fun y ↦
    MeasureTheory.zonalKernel (d + 1) η L
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫
  have hg_cont : Continuous g :=
    (MeasureTheory.continuous_zonalKernel (d := d + 1) (B := 2) hη_ge_two hL).comp
      (continuous_const.inner continuous_subtypeVal)
  have hint1 : Integrable (fun y : UnitSphere d ↦ |g y - 1|) (sphereProbMeasure d) :=
    (hg_cont.sub continuous_const).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun y : UnitSphere d ↦ |g y|) (sphereProbMeasure d) :=
    hg_cont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ y, |g y - 1| ∂(sphereProbMeasure d)
      ≤ ∫ y, (|g y| + 1) ∂(sphereProbMeasure d) := by
        refine integral_mono hint1 (hint2.add (integrable_const 1)) fun y ↦ ?_
        simpa only [sub_eq_add_neg, abs_neg, abs_one] using abs_add_le (g y) (-1)
    _ = (∫ y, |g y| ∂(sphereProbMeasure d)) + 1 := by
        rw [integral_add hint2 (integrable_const 1), integral_const, probReal_univ,
          smul_eq_mul, mul_one]
    _ ≤ C₀ + 1 := by rw [sphereProbMeasure_def]; linarith [hC₀ L hL x]

/-! ### Main theorems -/

/-- The diagonal value `dim H_m(S^d)` dominates the zonal harmonic `Z_m(x, y)`. -/
theorem finrank_sub_zonalHarmonic_nonneg (d m : ℕ) (x y : UnitSphere d) :
    0 ≤ (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
      (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y := by
  linarith [MvPolynomial.abs_zonalHarmonic_apply_le m x y,
    le_abs_self ((MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)]

/-- Quadratic oscillation bound for zonal harmonics on `UnitSphere d` (`d ≥ 1`, `m ≥ 1`). -/
theorem finrank_sub_zonalHarmonic_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (x y : UnitSphere d) :
    (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
      (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y ≤
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) *
        (m : ℝ) ^ 2 * Metric.sphericalDist x y ^ 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hm0 : m ≠ 0 := by omega
    rw [MvPolynomial.finrank_harmonicSubmodule_fin_two, ite_eq_right_iff.mpr (by omega),
      MvPolynomial.zonalHarmonic_fin_two_apply, ite_eq_right_iff.mpr (by omega),
      inner_eq_cos_sphericalDist, Polynomial.Chebyshev.T_real_cos]
    have hcos := one_sub_cos_le_half_sq ((m : ℝ) * Metric.sphericalDist x y)
    have hsq : 0 ≤ (m : ℝ) ^ 2 * Metric.sphericalDist x y ^ 2 := by positivity
    push_cast; nlinarith
  · have hd2' : 2 ≤ d := hd2
    have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2'
    have hlam : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
    have hlam1 : (0 : ℝ) < (((d : ℝ) - 1) / 2) + 1 := by linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [MvPolynomial.finrank_harmonicSubmodule_fin_succ_eq_eval_one_gegenbauerPoly hd2' (k + 1),
      MvPolynomial.zonalHarmonic_fin_succ_apply hd2' (k + 1) x y, inner_eq_cos_sphericalDist]
    set θ := Metric.sphericalDist x y
    set lam := ((d : ℝ) - 1) / 2
    set α := (2 * ((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / ((d : ℝ) - 1)
    have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
    have hdiff :
        (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 -
          (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval (Real.cos θ) ≤
          (1 - Real.cos θ) * (2 * lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) k).eval 1) := by
      rcases eq_or_lt_of_le (Real.cos_le_one θ) with hcos1 | hcoslt
      · rw [hcos1, sub_self, sub_self, zero_mul]
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun s : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval s)
          (fun s : ℝ ↦ (Polynomial.gegenbauerPoly ℝ lam (k + 1)).derivative.eval s) hcoslt
          (Polynomial.gegenbauerPoly ℝ lam (k + 1)).continuous.continuousOn
          fun c _ ↦ (Polynomial.gegenbauerPoly ℝ lam (k + 1)).hasDerivAt c
        have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨le_trans (Real.neg_one_le_cos θ) hc.1.le, hc.2.le⟩
        have hderiv_le :
            (Polynomial.gegenbauerPoly ℝ lam (k + 1)).derivative.eval c ≤
              2 * lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) k).eval 1 := by
          rw [Polynomial.derivative_gegenbauerPoly, Polynomial.eval_mul, Polynomial.eval_C]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
            (Polynomial.abs_gegenbauerPoly_eval_le_eval_one hlam1 k hc_mem)) (by linarith)
        have hpos : 0 < 1 - Real.cos θ := sub_pos.mpr hcoslt
        rw [show (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 -
              (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval (Real.cos θ) =
            (1 - Real.cos θ) * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).derivative.eval c by
          rw [hslope, mul_div_cancel₀ _ hpos.ne']]
        exact mul_le_mul_of_nonneg_left hderiv_le hpos.le
    have hratio := eval_one_gegenbauerPoly_succ_ratio (k := k) hd2'
    have hcos_le := one_sub_cos_le_half_sq θ
    have hC_pos := Polynomial.eval_one_gegenbauerPoly_pos hlam (k + 1)
    have hnum_nn :
        0 ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / (d : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have hcoeff_le :
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / (2 * (d : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hm1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
      have hlin : ((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1 ≤ 2 * (d : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
    calc α * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 -
          α * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval (Real.cos θ)
        = α * ((Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 -
            (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval (Real.cos θ)) := by ring
      _ ≤ α * ((1 - Real.cos θ) *
            (2 * lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) k).eval 1)) :=
          mul_le_mul_of_nonneg_left hdiff hα_pos.le
      _ = (1 - Real.cos θ) *
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / (d : ℝ)) *
            (α * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1) := by rw [hratio]; ring
      _ ≤ (θ ^ 2 / 2) *
            (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / (d : ℝ)) *
            (α * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1) := by gcongr
      _ = (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + (d : ℝ) - 1) / (2 * (d : ℝ))) *
            (α * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1) * θ ^ 2 := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 *
            (α * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1) * θ ^ 2 := by gcongr
      _ = α * (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1 *
            ((k + 1 : ℕ) : ℝ) ^ 2 * θ ^ 2 := by ring

/-- Cumulative lower bound on the dimensions of spherical harmonic spaces up to degree `L`. -/
theorem sum_finrank_harmonicSubmodule_ge {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (L : ℝ) ^ d / (d ! : ℝ) ≤
      ∑ m ∈ Icc 1 L, (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hcongr :
        ∑ m ∈ Icc 1 L,
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ m) : ℝ) =
          ∑ _m ∈ Icc 1 L, (2 : ℝ) := by
      refine sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
      rw [MvPolynomial.finrank_harmonicSubmodule_fin_two, ite_eq_right_iff.mpr (by omega)]
      norm_num
    rw [hcongr, sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  · have hd2' : 2 ≤ d := hd2
    have hpoint : ∀ m ∈ Icc 1 L,
        (m : ℝ) ^ (d - 1) ≤
          ((d - 1)! : ℝ) *
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
      intro m _
      have hfac : (d - 1)! = (d - 1) * (d - 2)! := by
        simpa only [show d - 1 - 1 = d - 2 by omega] using
          (Nat.mul_factorial_pred (by omega : d - 1 ≠ 0)).symm
      have hpow : m ^ (d - 2) ≤ (m + d - 2).descFactorial (d - 2) := by
        simpa only [show m + (d - 2) = m + d - 2 by omega] using
          pow_le_add_descFactorial m (d - 2)
      have hnat : m ^ (d - 1) ≤
          (d - 1)! * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) :=
        calc m ^ (d - 1)
            = m * m ^ (d - 2) := by rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
          _ ≤ (2 * m + d - 1) * (m + d - 2).descFactorial (d - 2) :=
              Nat.mul_le_mul (by omega) hpow
          _ = (2 * m + d - 1) * ((d - 2)! * (m + d - 2).choose (d - 2)) := by
              rw [← Nat.descFactorial_eq_factorial_mul_choose]
          _ = (d - 2)! * ((2 * m + d - 1) * (m + d - 2).choose m) := by
              rw [Nat.choose_symm_of_eq_add (by omega : m + d - 2 = (d - 2) + m)]; ring
          _ = (d - 2)! * ((d - 1) *
                Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m)) := by
              rw [MvPolynomial.finrank_harmonicSubmodule_fin_succ hd2' m]
          _ = (d - 1)! * Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) := by
              rw [hfac]; ring
      exact_mod_cast hnat
    have htele : ∀ n : ℕ,
        (n : ℝ) ^ d = ∑ m ∈ Icc 1 n, ((m : ℝ) ^ d - ((m - 1 : ℕ) : ℝ) ^ d) := fun n ↦ by
      induction n with
      | zero => simp [zero_pow (by omega : d ≠ 0)]
      | succ n ih =>
        rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by
          ext k; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp), ← ih]
        simp
    have hdfac : (d ! : ℝ) = (d : ℝ) * ((d - 1)! : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
    rw [div_le_iff₀ (by positivity)]
    calc (L : ℝ) ^ d
        = ∑ m ∈ Icc 1 L, ((m : ℝ) ^ d - ((m - 1 : ℕ) : ℝ) ^ d) := htele L
      _ ≤ ∑ m ∈ Icc 1 L, (d : ℝ) * (m : ℝ) ^ (d - 1) :=
          sum_le_sum fun m hm ↦ sub_pow_le_mul_pow_pred hd (mem_Icc.mp hm).1
      _ = (d : ℝ) * ∑ m ∈ Icc 1 L, (m : ℝ) ^ (d - 1) := (mul_sum _ _ _).symm
      _ ≤ (d : ℝ) * ∑ m ∈ Icc 1 L, ((d - 1)! : ℝ) *
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hpoint) (Nat.cast_nonneg d)
      _ = (∑ m ∈ Icc 1 L,
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)) *
            (d ! : ℝ) := by rw [← mul_sum, hdfac]; ring

/-- Existence of flat-top zonal kernels supported on degrees `1 ≤ m ≤ 2L` with uniform `L¹`
bound on `UnitSphere d` for every `d ≥ 1`. -/
theorem exists_flatTop_zonalKernel_l1_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∃ c : ℕ → ℕ → ℝ, ∀ {L : ℕ}, 1 ≤ L →
      (∀ m, 0 ≤ c L m ∧ c L m ≤ 1) ∧
      (∀ m, m ≤ L → c L m = 1) ∧
      (∀ m, 2 * L ≤ m → c L m = 0) ∧
      ∀ x : UnitSphere d,
        ∫ y, |∑ m ∈ Icc 1 (2 * L),
          c L m * (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y|
            ∂(sphereProbMeasure d) ≤ C := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact flatTop_zonalKernel_d1
  · exact flatTop_zonalKernel_ge_two hd2

/-- Concrete non-vacuity witness at `d = 1`, `m = 1` for orthogonal points on the unit circle. -/
private theorem finrank_sub_zonalHarmonic_one_one_witness :
    ∃ x y : UnitSphere 1,
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ 1) : ℝ) -
        (MvPolynomial.zonalHarmonic (σ := Fin 2) 1 x : C(UnitSphere 1, ℝ)) y = 2 ∧
      0 < (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ 1) : ℝ) -
        (MvPolynomial.zonalHarmonic (σ := Fin 2) 1 x : C(UnitSphere 1, ℝ)) y := by
  refine ⟨TauCeti.circleSphereHomeomorph (0 : AddCircle (2 * Real.pi)),
    TauCeti.circleSphereHomeomorph ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)), ?_⟩
  have hval :
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 2) ℝ 1) : ℝ) -
        (MvPolynomial.zonalHarmonic (σ := Fin 2) 1
          (TauCeti.circleSphereHomeomorph (0 : AddCircle (2 * Real.pi))) : C(UnitSphere 1, ℝ))
          (TauCeti.circleSphereHomeomorph ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) = 2 := by
    rw [MvPolynomial.finrank_harmonicSubmodule_fin_two, ite_eq_right_iff.mpr (by omega),
      MvPolynomial.zonalHarmonic_fin_two_apply, ite_eq_right_iff.mpr (by omega)]
    have h0 : (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := rfl
    rw [h0, inner_circleSphereHomeomorph_real]
    simp [Real.cos_pi_div_two]
  exact ⟨hval, by linarith⟩

end PaperLib.Quadrature

end
