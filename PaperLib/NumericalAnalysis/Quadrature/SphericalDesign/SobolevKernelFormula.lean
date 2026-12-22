module

public import PaperLib.NumericalAnalysis.SphericalDesign.SphereSobolevWce

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.Variance

/-!
# Reproducing-Kernel Series for Spherical Sobolev Worst-Case Error and Jittered RMSE

Establishes the zonal-harmonic reproducing-kernel series representations of the squared worst-case
quadrature error `Quadrature.sphereSobolevWceSq` and the squared jittered quasi-Monte Carlo
root-mean-square error `Quadrature.qmcJitteredRmse ^ 2` on the unit sphere $S^d$ for $d \ge 1$ and
$s > d / 2$, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Quadrature.sphereSobolevModeErrorSq`: degree-$m$ zonal-harmonic squared quadrature
  error at node configuration `u : Fin N → UnitSphere d`.
* `PaperLib.Quadrature.sphereSobolevModeRmseSq`: degree-$m$ jittered root-mean-square quadrature
  error over an area-regular partition `R`.

## Main results

* `PaperLib.Quadrature.sphereSobolevModeErrorSq_def`,
  `PaperLib.Quadrature.sphereSobolevModeErrorSq_nonneg`,
  `PaperLib.Quadrature.sphereSobolevModeErrorSq_zero`,
  `PaperLib.Quadrature.sphereSobolevModeErrorSq_le_finrank`,
  `PaperLib.Quadrature.summable_sphereSobolevModeErrorSq`,
  `PaperLib.Quadrature.sphereSobolevWceSq_eq_tsum`.
* `PaperLib.Quadrature.sphereSobolevModeRmseSq_def`,
  `PaperLib.Quadrature.sphereSobolevModeRmseSq_nonneg`,
  `PaperLib.Quadrature.sphereSobolevModeRmseSq_zero`,
  `PaperLib.Quadrature.sphereSobolevModeRmseSq_eq_sub`,
  `PaperLib.Quadrature.sphereSobolevModeRmseSq_le_two_mul_finrank_div`,
  `PaperLib.Quadrature.integral_sphereSobolevModeErrorSq`,
  `PaperLib.Quadrature.summable_sphereSobolevModeRmseSq`,
  `PaperLib.Quadrature.qmcJitteredRmse_sq_eq_tsum`.

## References

* J. S. Brauchart, E. B. Saff, I. H. Sloan, and R. S. Womersley,
  *QMC designs: optimal order Quasi Monte Carlo integration schemes on the sphere*,
  Math. Comp. **83** (2014), no. 290, 2821–2851, doi:10.1090/S0025-5718-2014-02839-1.
* Weibo Fu, Guanyang Wang, Jun Yan, *On the Minimax Spherical Designs*, arXiv:2102.04599 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Metric ProbabilityTheory Quadrature Set TauCeti TauCeti.Probability
open scoped ENNReal MvPolynomial RealInnerProductSpace Topology

namespace PaperLib.Quadrature

/-! ### 1. Degree-$m$ Reproducing-Kernel Mode Error and Worst-Case Series -/

section ModeError

/-- Degree-$m$ zonal-harmonic squared quadrature error at node configuration
`u : Fin N → UnitSphere d`, equal to $N^{-2} \sum_{i, k} Z_m(u_i, u_k)$. -/
def sphereSobolevModeErrorSq (d N m : ℕ) (u : Fin N → UnitSphere d) : ℝ :=
  (N : ℝ)⁻¹ ^ 2 *
    ∑ i : Fin N, ∑ k : Fin N,
      (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m (u i) : C(UnitSphere d, ℝ)) (u k)

/-- Definitional unfolding of `Quadrature.sphereSobolevModeErrorSq`. -/
theorem sphereSobolevModeErrorSq_def (d N m : ℕ) (u : Fin N → UnitSphere d) :
    sphereSobolevModeErrorSq d N m u =
      (N : ℝ)⁻¹ ^ 2 *
        ∑ i : Fin N, ∑ k : Fin N,
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m (u i) : C(UnitSphere d, ℝ)) (u k) := by
  rfl

private def modeRep (d N m : ℕ) (u : Fin N → UnitSphere d) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m (u i)

private lemma inner_equivLp_modeRep (d N m : ℕ) (u : Fin N → UnitSphere d)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
    ⟪MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u),
        MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m Y⟫ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Y : C(UnitSphere d, ℝ)) (u i) := by
  dsimp only [modeRep]
  rw [map_smul, map_sum, inner_smul_left, RCLike.conj_to_real, sum_inner]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic m (u i) Y)

private lemma modeRep_apply (d N m : ℕ) (u : Fin N → UnitSphere d) (x : UnitSphere d) :
    (modeRep d N m u : C(UnitSphere d, ℝ)) x =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m (u i) : C(UnitSphere d, ℝ)) x := by
  dsimp only [modeRep]
  simp only [Submodule.coe_smul, Submodule.coe_sum, FunLike.coe_smul,
    FunLike.coe_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

private lemma norm_sq_equivLp_modeRep (d N m : ℕ) (u : Fin N → UnitSphere d) :
    ‖MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u)‖ ^ 2 =
      sphereSobolevModeErrorSq d N m u := by
  rw [← real_inner_self_eq_norm_sq, inner_equivLp_modeRep, sphereSobolevModeErrorSq_def]
  simp_rw [modeRep_apply, ← Finset.mul_sum]
  rw [← mul_assoc, ← sq, Finset.sum_comm]

/-- Nonnegativity of `Quadrature.sphereSobolevModeErrorSq`. -/
theorem sphereSobolevModeErrorSq_nonneg (d N m : ℕ) (u : Fin N → UnitSphere d) :
    0 ≤ sphereSobolevModeErrorSq d N m u := by
  rw [← norm_sq_equivLp_modeRep]
  exact sq_nonneg _

/-- Degree-$0$ witness: for $N \ge 1$, the degree-$0$ mode error equals $1$. -/
@[simp]
theorem sphereSobolevModeErrorSq_zero {d N : ℕ} (hN : 1 ≤ N) (u : Fin N → UnitSphere d) :
    sphereSobolevModeErrorSq d N 0 u = 1 := by
  rw [sphereSobolevModeErrorSq_def]
  simp_rw [MvPolynomial.zonalHarmonic_zero, one_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]

/-- Pointwise upper bound on the degree-$m$ mode error by $\dim \mathcal{H}_m(\mathbb{R}^{d+1})$. -/
theorem sphereSobolevModeErrorSq_le_finrank {d N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (u : Fin N → UnitSphere d) :
    sphereSobolevModeErrorSq d N m u ≤
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
  rw [sphereSobolevModeErrorSq_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ k : Fin N,
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m (u i) : C(UnitSphere d, ℝ)) (u k)
      ≤ (N : ℝ)⁻¹ ^ 2 * ∑ _i : Fin N, ∑ _k : Fin N,
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
            (le_abs_self _).trans (MvPolynomial.abs_zonalHarmonic_apply_le m (u i) (u k)))
          (sq_nonneg _)
    _ = (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_ne]

private lemma summable_weight_inv_mul_finrank {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) :
    Summable fun m : ℕ ↦
      ((m : ℝ) ^ (2 * s) + 1)⁻¹ *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
  let p : ℝ := 2 * s - ((d : ℝ) - 1)
  have hp_sum : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ p)⁻¹ :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by dsimp only [p]; linarith))
  let C : ℝ := 2 * ((d : ℝ) + 1) ^ (d - 1) * (2 : ℝ) ^ (2 * s)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hp_sum.mul_left C)
  have hs_pos : 0 < 2 * s := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hwt : ((m + 1 : ℕ) : ℝ) ^ (2 * s) ≤ (2 : ℝ) ^ (2 * s) * ((m : ℝ) ^ (2 * s) + 1) := by
    rcases m with _ | m
    · simp only [Nat.cast_zero, zero_add, Nat.cast_one, Real.one_rpow,
        Real.zero_rpow hs_pos.ne', mul_one]
      exact Real.one_le_rpow (by norm_num) hs_pos.le
    · have hrp := Real.rpow_le_rpow (by positivity)
        (show ((m + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) by push_cast; linarith) hs_pos.le
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hrp
      exact hrp.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hinv_le : ((m : ℝ) ^ (2 * s) + 1)⁻¹ ≤
      (2 : ℝ) ^ (2 * s) * (((m + 1 : ℕ) : ℝ) ^ (2 * s))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ (2 * s) + 1), mul_assoc,
      ← div_eq_inv_mul, ← mul_div_assoc, one_le_div (Real.rpow_pos_of_pos hm1_pos _)]
    exact hwt
  have hfin : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) ≤
      2 * ((d : ℝ) + 1) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1) := by
    exact_mod_cast harmonics_finrank_le hd m
  have hpow_split :
      (((m + 1 : ℕ) : ℝ) ^ (2 * s))⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (d - 1) =
        (((m + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
    rw [← Real.rpow_natCast ((m + 1 : ℕ) : ℝ) (d - 1), ← Real.rpow_neg hm1_pos.le,
      ← Real.rpow_neg hm1_pos.le, ← Real.rpow_add hm1_pos]
    congr 1; dsimp only [p]; rw [Nat.cast_sub hd, Nat.cast_one]; ring
  calc ((m : ℝ) ^ (2 * s) + 1)⁻¹ *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)
      ≤ ((2 : ℝ) ^ (2 * s) * (((m + 1 : ℕ) : ℝ) ^ (2 * s))⁻¹) *
          (2 * ((d : ℝ) + 1) ^ (d - 1) * ((m + 1 : ℕ) : ℝ) ^ (d - 1)) :=
        mul_le_mul hinv_le hfin (Nat.cast_nonneg _) (by positivity)
    _ = C * ((((m + 1 : ℕ) : ℝ) ^ (2 * s))⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (d - 1)) := by
        dsimp only [C]; ring
    _ = C * (((m + 1 : ℕ) : ℝ) ^ p)⁻¹ := by rw [hpow_split]

/-- Summability of the Sobolev-weighted mode error series for $d \ge 1$, $s > d / 2$, and
$N \ge 1$. -/
theorem summable_sphereSobolevModeErrorSq {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hN : 1 ≤ N) (u : Fin N → UnitSphere d) :
    Summable fun m : ℕ ↦
      if m = 0 then 0 else ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    (summable_weight_inv_mul_finrank hd hs)
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (sphereSobolevModeErrorSq_nonneg d N m u)
  · split_ifs
    · positivity
    · exact mul_le_mul_of_nonneg_left (sphereSobolevModeErrorSq_le_finrank hN m u) (by positivity)

private lemma sqrt_mul_eq_weighted_sqrt {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x * y = Real.sqrt (w⁻¹ * x) * Real.sqrt (w * y ^ 2) := by
  rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hw.le) hx), ← Real.sqrt_sq hy, ← Real.sqrt_mul hx]
  congr 1
  rw [Real.sq_sqrt (sq_nonneg y)]
  field_simp [hw.ne']

private lemma sqrt_mul_le_weighted_avg {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt x * y ≤ (w⁻¹ * x + w * y ^ 2) / 2 := by
  rw [sqrt_mul_eq_weighted_sqrt hw hx hy]
  have h1 := sq_nonneg (Real.sqrt (w⁻¹ * x) - Real.sqrt (w * y ^ 2))
  rw [sub_sq, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hw.le) hx),
    Real.sq_sqrt (mul_nonneg hw.le (sq_nonneg y))] at h1
  linarith

private def harmonicPieceSub {d : ℕ} (g : C(UnitSphere d, ℝ)) (m : ℕ) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m :=
  (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m).symm
    ⟨MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g),
      MvPolynomial.sphereHarmonicProj_apply_mem m _⟩

private lemma toLp_harmonicPieceSub {d : ℕ} (g : C(UnitSphere d, ℝ)) (m : ℕ) :
    ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (harmonicPieceSub g m : C(UnitSphere d, ℝ)) =
      MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) := by
  dsimp only [harmonicPieceSub]
  rw [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply, LinearEquiv.apply_symm_apply]

private lemma norm_equivLp_harmonicPieceSub {d : ℕ} (g : C(UnitSphere d, ℝ)) (m : ℕ) :
    ‖MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (harmonicPieceSub g m)‖ =
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)‖ := by
  dsimp only [harmonicPieceSub]; rw [LinearEquiv.apply_symm_apply]; rfl

private lemma hasSum_harmonicPieceSub {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {g : C(UnitSphere d, ℝ)}
    (hg : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)) :
    HasSum (fun m : ℕ ↦ (harmonicPieceSub g m : C(UnitSphere d, ℝ))) g := by
  have hsum_dom : Summable fun m : ℕ ↦
      (((m : ℝ) ^ (2 * s) + 1)⁻¹ *
          (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) +
        ((m : ℝ) ^ (2 * s) + 1) *
          ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
            (ContinuousMap.toLp 2
              (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)‖ ^ 2) / 2 :=
    ((summable_weight_inv_mul_finrank hd hs).add
      (MvPolynomial.hasSphereSobolev_iff_add_one.mp hg)).div_const 2
  have hnorm_sum : Summable fun m : ℕ ↦ ‖(harmonicPieceSub g m : C(UnitSphere d, ℝ))‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_dom
    have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp m (harmonicPieceSub g m)
    rw [toLp_harmonicPieceSub] at hnik
    exact hnik.trans (sqrt_mul_le_weighted_avg
      (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (Nat.cast_nonneg m) _) zero_lt_one)
      (Nat.cast_nonneg _) (norm_nonneg _))
  exact ContinuousMap.hasSum_of_hasSum_Lp hnorm_sum.of_norm
    ((MvPolynomial.hasSum_sphereHarmonicProj _).congr_fun fun m ↦ toLp_harmonicPieceSub g m)

private lemma harmonicPieceSub_zero_apply {d : ℕ} (g : C(UnitSphere d, ℝ)) (x : UnitSphere d) :
    (harmonicPieceSub g 0 : C(UnitSphere d, ℝ)) x = ∫ y, g y ∂(sphereProbMeasure d) := by
  let Z0 := MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) 0 x
  have h1 := (MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic 0 x
    (harmonicPieceSub g 0)).symm
  have h2 : ⟪MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) 0 Z0,
      MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) 0 (harmonicPieceSub g 0)⟫ =
      ⟪(MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) 0 Z0 :
          Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))),
        MvPolynomial.sphereHarmonicProj (Fin (d + 1)) 0
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)⟫ := by
    rw [Submodule.coe_inner, MvPolynomial.coe_sphericalHarmonicEquivLp_apply,
      MvPolynomial.coe_sphericalHarmonicEquivLp_apply, toLp_harmonicPieceSub]
  have h3 : ⟪(MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) 0 Z0 :
        Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))),
      MvPolynomial.sphereHarmonicProj (Fin (d + 1)) 0
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)⟫ =
      ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
          (Z0 : C(UnitSphere d, ℝ)),
        ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g⟫ := by
    rw [← MvPolynomial.inner_sphereHarmonicProj_left,
      MvPolynomial.sphereHarmonicProj_of_mem
        (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) 0 Z0).property,
      MvPolynomial.coe_sphericalHarmonicEquivLp_apply]
  rw [h1, h2, h3, L2.inner_def, sphereProbMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (p := 2) (𝕜 := ℝ) (Z0 : C(UnitSphere d, ℝ)),
    ContinuousMap.coeFn_toLp (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (p := 2) (𝕜 := ℝ) g] with y hy1 hy2
  rw [hy1, hy2, RCLike.inner_apply, conj_trivial]
  dsimp only [Z0]
  rw [MvPolynomial.zonalHarmonic_zero, one_apply, mul_one]

private lemma integral_harmonic_eq_zero {d m : ℕ} (hm : 1 ≤ m)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
    ∫ y, (Y : C(UnitSphere d, ℝ)) y ∂(sphereProbMeasure d) = 0 := by
  have hx0 : UnitSphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  let Z0 := MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) 0 hx0
  have horth : ⟪(MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) 0 Z0 :
        Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))),
      (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m Y :
        Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))⟫ = 0 :=
    MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule (by omega)
      (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) 0 Z0)
      (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m Y)
  rw [MvPolynomial.coe_sphericalHarmonicEquivLp_apply,
    MvPolynomial.coe_sphericalHarmonicEquivLp_apply, L2.inner_def] at horth
  rw [sphereProbMeasure_def, ← horth]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (p := 2) (𝕜 := ℝ) (Z0 : C(UnitSphere d, ℝ)),
    ContinuousMap.coeFn_toLp (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (p := 2) (𝕜 := ℝ) (Y : C(UnitSphere d, ℝ))] with y hy1 hy2
  rw [hy1, hy2, RCLike.inner_apply, conj_trivial]
  dsimp only [Z0]
  rw [MvPolynomial.zonalHarmonic_zero, one_apply, mul_one]

private lemma tsum_mul_le_sqrt_mul_one {a b : ℕ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (ha_nn : ∀ m, 0 ≤ a m) (hb_nn : ∀ m, 0 ≤ b m)
    (ha_sum : Summable fun m ↦ a m ^ 2) (hb_sum : Summable fun m ↦ b m ^ 2)
    (ha_le : ∑' m, a m ^ 2 ≤ S) (hb_le : ∑' m, b m ^ 2 ≤ 1) :
    Summable (fun m ↦ a m * b m) ∧ ∑' m, a m * b m ≤ Real.sqrt S := by
  have hab : Summable fun m ↦ a m * b m :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha_nn m) (hb_nn m))
      (fun m ↦ by nlinarith [sq_nonneg (a m - b m)]) ((ha_sum.add hb_sum).div_const 2)
  refine ⟨hab, hab.tsum_le_of_sum_range_le fun K ↦ ?_⟩
  have hsq : (∑ m ∈ Finset.range K, a m * b m) ^ 2 ≤ (Real.sqrt S) ^ 2 := by
    rw [Real.sq_sqrt hS]
    calc (∑ m ∈ Finset.range K, a m * b m) ^ 2
        ≤ (∑ m ∈ Finset.range K, a m ^ 2) * (∑ m ∈ Finset.range K, b m ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ a b
      _ ≤ S * 1 := mul_le_mul
          ((ha_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans ha_le)
          ((hb_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hb_le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS
      _ = S := mul_one S
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg S))

private lemma sphereSobolevWceSq_le_tsum {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hN : 1 ≤ N) (u : Fin N → UnitSphere d) :
    sphereSobolevWceSq d N s u ≤
      ∑' m : ℕ, if m = 0 then 0 else
        ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u := by
  let S : ℝ := ∑' m : ℕ, if m = 0 then 0 else
    ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u
  have hS_sum := summable_sphereSobolevModeErrorSq hd hs hN u
  have hS_nn : 0 ≤ S := tsum_nonneg fun m ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity)
      (sphereSobolevModeErrorSq_nonneg d N m u)]
  rw [sphereSobolevWceSq_def]
  have hne : { e : ℝ | ∃ g : C(UnitSphere d, ℝ),
      MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ∧
      MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 ∧
      e = ((N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)) ^ 2 }.Nonempty :=
    ⟨0, 0, by simpa using MvPolynomial.HasSphereSobolev.zero (σ := Fin (d + 1)) s,
      by simp [MvPolynomial.sphereSobolevNorm_zero], by simp⟩
  refine csSup_le hne ?_
  rintro e ⟨g, hg_sob, hg_norm, rfl⟩
  have hhas_avg : HasSum (fun m : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      (harmonicPieceSub g m : C(UnitSphere d, ℝ)) (u i))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, g (u i)) :=
    (hasSum_sum fun i _ ↦ (ContinuousMap.evalCLM ℝ (u i)).hasSum
      (hasSum_harmonicPieceSub hd hs hg_sob)).mul_left (N : ℝ)⁻¹
  have h0_eq : (N : ℝ)⁻¹ * ∑ i : Fin N, (harmonicPieceSub g 0 : C(UnitSphere d, ℝ)) (u i) =
      ∫ y, g y ∂(sphereProbMeasure d) := by
    simp_rw [harmonicPieceSub_zero_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne]
  let c : ℕ → ℝ := fun m ↦ if m = 0 then 0 else
    (N : ℝ)⁻¹ * ∑ i : Fin N, (harmonicPieceSub g m : C(UnitSphere d, ℝ)) (u i)
  have hdiff_eq : (N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d) =
      ∑' m : ℕ, c m := by
    have hc_sum : Summable c := (summable_nat_add_iff 1).mp
      (((summable_nat_add_iff 1).mpr hhas_avg.summable).congr fun k ↦ by simp [c])
    rw [← hhas_avg.tsum_eq, hhas_avg.summable.tsum_eq_zero_add, h0_eq, add_sub_cancel_left,
      hc_sum.tsum_eq_zero_add]
    simp [c]
  let a : ℕ → ℝ := fun m ↦ if m = 0 then 0 else
    Real.sqrt (((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u)
  let b : ℕ → ℝ := fun m ↦ if m = 0 then 0 else
    Real.sqrt (((m : ℝ) ^ (2 * s) + 1) *
      ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)‖ ^ 2)
  have hc_le (m : ℕ) : |c m| ≤ a m * b m := by
    by_cases hm : m = 0
    · simp [c, a, b, hm]
    · simp only [c, a, b, hm, ↓reduceIte]
      rw [← inner_equivLp_modeRep d N m u (harmonicPieceSub g m)]
      have hcs := abs_real_inner_le_norm
        (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u))
        (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (harmonicPieceSub g m))
      rw [← Real.sqrt_sq (norm_nonneg (MvPolynomial.sphericalHarmonicEquivLp m (modeRep d N m u))),
        norm_sq_equivLp_modeRep, norm_equivLp_harmonicPieceSub] at hcs
      exact hcs.trans_eq (sqrt_mul_eq_weighted_sqrt
        (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (Nat.cast_nonneg m) _) zero_lt_one)
        (sphereSobolevModeErrorSq_nonneg d N m u) (norm_nonneg _))
  have ha_sq (m : ℕ) : a m ^ 2 = if m = 0 then 0 else
      ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u := by
    by_cases hm : m = 0
    · simp [a, hm]
    · simp only [a, hm, ↓reduceIte]
      exact Real.sq_sqrt (mul_nonneg (by positivity) (sphereSobolevModeErrorSq_nonneg d N m u))
  have hb_sq (m : ℕ) : b m ^ 2 = if m = 0 then 0 else
      ((m : ℝ) ^ (2 * s) + 1) *
        ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) m
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d +
            1)))) ℝ g)‖ ^ 2 := by
    by_cases hm : m = 0
    · simp [b, hm]
    · simp only [b, hm, ↓reduceIte]
      exact Real.sq_sqrt (mul_nonneg (by positivity) (sq_nonneg _))
  have ha_sum : Summable fun m : ℕ ↦ a m ^ 2 := hS_sum.congr fun m ↦ (ha_sq m).symm
  have hb_sum : Summable fun m : ℕ ↦ b m ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun m ↦ by rw [hb_sq m]; split_ifs <;> [positivity; exact le_rfl])
      (MvPolynomial.hasSphereSobolev_iff_add_one.mp hg_sob)
  have hb_le : ∑' m : ℕ, b m ^ 2 ≤ 1 := by
    have h1 : ∑' m : ℕ, b m ^ 2 ≤ MvPolynomial.sphereSobolevNormSq (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) := by
      rw [MvPolynomial.sphereSobolevNormSq_def]
      refine Summable.tsum_le_tsum
        (fun m ↦ by rw [hb_sq m]; split_ifs <;> [positivity; exact le_rfl])
        hb_sum (MvPolynomial.hasSphereSobolev_iff_add_one.mp hg_sob)
    have h2 : MvPolynomial.sphereSobolevNormSq (Fin (d + 1)) s
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 := by
      rw [MvPolynomial.sphereSobolevNorm_def] at hg_norm
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_norm 2
      rwa [Real.sq_sqrt (MvPolynomial.sphereSobolevNormSq_nonneg s _), one_pow] at this
    exact h1.trans h2
  obtain ⟨hab_sum, hab_le⟩ := tsum_mul_le_sqrt_mul_one hS_nn
    (fun m ↦ by dsimp only [a]; split_ifs <;> positivity)
    (fun m ↦ by dsimp only [b]; split_ifs <;> positivity)
    ha_sum hb_sum (tsum_congr ha_sq).le hb_le
  have hc_abs_sum : Summable fun m : ℕ ↦ |c m| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hc_le hab_sum
  have hdiff_abs : |(N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) - ∫ y, g y ∂(sphereProbMeasure d)| ≤
      Real.sqrt S := by
    rw [hdiff_eq]
    calc |∑' m : ℕ, c m|
        ≤ ∑' m : ℕ, |c m| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := c)
            (by simpa only [Real.norm_eq_abs] using hc_abs_sum)
      _ ≤ ∑' m : ℕ, a m * b m := Summable.tsum_le_tsum hc_le hc_abs_sum hab_sum
      _ ≤ Real.sqrt S := hab_le
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2).trans_eq (Real.sq_sqrt hS_nn)

private lemma partial_sum_le_sphereSobolevWceSq {d N : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : (d : ℝ) / 2 < s) (u : Fin N → UnitSphere d) (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M,
      ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u) ≤
      sphereSobolevWceSq d N s u := by
  let P : ℝ := ∑ m ∈ Finset.Icc 1 M,
    ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun m _ ↦
    mul_nonneg (by positivity) (sphereSobolevModeErrorSq_nonneg d N m u)
  rcases hP_nn.eq_or_lt with hP0 | hP_pos
  · exact hP0.symm.le.trans (sphereSobolevWceSq_nonneg d N s u)
  let G : C(UnitSphere d, ℝ) :=
    ∑ m ∈ Finset.Icc 1 M,
      ((m : ℝ) ^ (2 * s) + 1)⁻¹ • (modeRep d N m u : C(UnitSphere d, ℝ))
  have htoLp_G :
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ G =
        ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ (2 * s) + 1)⁻¹ •
          (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u) :
            Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
    dsimp only [G]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_smul, MvPolynomial.coe_sphericalHarmonicEquivLp_apply]
  have hproj_G (k : ℕ) :
      MvPolynomial.sphereHarmonicProj (Fin (d + 1)) k
          (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ G) =
        if k ∈ Finset.Icc 1 M then ((k : ℝ) ^ (2 * s) + 1)⁻¹ •
          (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) k (modeRep d N k u) :
            Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) else 0 := by
    rw [htoLp_G, map_sum]
    have hterm (m : ℕ) :
        MvPolynomial.sphereHarmonicProj (Fin (d + 1)) k
          (((m : ℝ) ^ (2 * s) + 1)⁻¹ •
            (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u) :
              Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))) =
          if m = k then ((m : ℝ) ^ (2 * s) + 1)⁻¹ •
            (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u) :
              Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) else 0 := by
      rw [map_smul]
      split_ifs with hmk
      · subst hmk
        rw [MvPolynomial.sphereHarmonicProj_of_mem
          (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u)).property]
      · rw [MvPolynomial.sphereHarmonicProj_of_mem_of_ne (Ne.symm hmk)
          (MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m (modeRep d N m u)).property,
          smul_zero]
    simp_rw [hterm, Finset.sum_ite_eq']
  have hG_sob : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ G) := by
    rw [MvPolynomial.hasSphereSobolev_def]
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 M) fun k hk ↦ ?_
    simp only [hproj_G k, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hG_normSq : MvPolynomial.sphereSobolevNormSq (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ G) = P := by
    rw [MvPolynomial.sphereSobolevNormSq_def, tsum_eq_sum (s := Finset.Icc 1 M)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [hproj_G k, hk, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k : ℝ) ^ (2 * s) + 1)⁻¹), mul_pow]
      have hnorm_sub :
          ‖(MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) k (modeRep d N k u) :
            Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))‖ ^ 2 =
            sphereSobolevModeErrorSq d N k u :=
        norm_sq_equivLp_modeRep d N k u
      rw [hnorm_sub]
      have hw_ne : ((k : ℝ) ^ (2 * s) + 1) ≠ 0 := by positivity
      field_simp [hw_ne]
    · intro k hk
      simp only [hproj_G k, hk, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hG_int : ∫ y, G y ∂(sphereProbMeasure d) = 0 := by
    have hfun : (G : UnitSphere d → ℝ) = fun y ↦ ∑ m ∈ Finset.Icc 1 M,
        ((m : ℝ) ^ (2 * s) + 1)⁻¹ * (modeRep d N m u : C(UnitSphere d, ℝ)) y := by
      ext y; simp [G]
    rw [hfun, integral_finsetSum _ fun m _ ↦
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [integral_const_mul, integral_harmonic_eq_zero (Finset.mem_Icc.mp hm).1, mul_zero]
  have hG_avg : (N : ℝ)⁻¹ * ∑ i : Fin N, G (u i) = P := by
    have hG_eval (i : Fin N) : G (u i) = ∑ m ∈ Finset.Icc 1 M,
        ((m : ℝ) ^ (2 * s) + 1)⁻¹ * (modeRep d N m u : C(UnitSphere d, ℝ)) (u i) := by
      simp [G]
    simp_rw [hG_eval]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]
    congr 1
    rw [← inner_equivLp_modeRep d N m u (modeRep d N m u), real_inner_self_eq_norm_sq,
      norm_sq_equivLp_modeRep]
  let c : ℝ := (Real.sqrt P)⁻¹
  let g : C(UnitSphere d, ℝ) := c • G
  have hg_toLp := map_smul
    (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ) c G
  have hg_sob : MvPolynomial.HasSphereSobolev (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) := by
    rw [hg_toLp]; exact hG_sob.smul c
  have hg_norm : MvPolynomial.sphereSobolevNorm (Fin (d + 1)) s
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) ≤ 1 := by
    rw [hg_toLp, MvPolynomial.sphereSobolevNorm_smul, MvPolynomial.sphereSobolevNorm_def,
      hG_normSq, abs_of_nonneg (by positivity)]
    exact (inv_mul_cancel₀ (Real.sqrt_pos.mpr hP_pos).ne').le
  have hle := le_sphereSobolevWceSq_of_mem hd hs (u := u) hg_sob hg_norm
  have hg_int : ∫ y, g y ∂(sphereProbMeasure d) = 0 := by
    change ∫ y, c * G y ∂(sphereProbMeasure d) = 0
    rw [integral_const_mul, hG_int, mul_zero]
  have hg_avg : (N : ℝ)⁻¹ * ∑ i : Fin N, g (u i) = c * P := by
    change (N : ℝ)⁻¹ * ∑ i : Fin N, c * G (u i) = c * P
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (N : ℝ)⁻¹ c, mul_assoc, hG_avg]
  rw [hg_int, hg_avg, sub_zero] at hle
  have hsq_eq : (c * P) ^ 2 = P := by
    dsimp only [c]; rw [mul_pow, inv_pow, Real.sq_sqrt hP_pos.le]; field_simp [hP_pos.ne']
  rwa [hsq_eq] at hle

/-- **Reproducing-kernel series for worst-case spherical Sobolev error**: for $d \ge 1$,
$s > d / 2$, and $N \ge 1$,
$\mathrm{WCE}_{d, N, s}^2(u) = \sum_{m = 1}^{\infty} (m^{2s} + 1)^{-1}
N^{-2} \sum_{i, k} Z_m(u_i, u_k)$. -/
theorem sphereSobolevWceSq_eq_tsum {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (hN : 1 ≤ N) (u : Fin N → UnitSphere d) :
    sphereSobolevWceSq d N s u =
      ∑' m : ℕ, if m = 0 then 0 else
        ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u := by
  refine le_antisymm (sphereSobolevWceSq_le_tsum hd hs hN u) ?_
  refine (summable_sphereSobolevModeErrorSq hd hs hN u).tsum_le_of_sum_range_le fun K ↦ ?_
  rcases K with _ | M
  · simp [sphereSobolevWceSq_nonneg]
  · have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp only [↓reduceIte, zero_add]
    have hsum_eq :
        (∑ m ∈ Finset.Icc 1 M, if m = 0 then 0 else
            ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u) =
          ∑ m ∈ Finset.Icc 1 M,
            ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        simp [hm0]
    rw [hsum_eq]
    exact partial_sum_le_sphereSobolevWceSq hd hs u M

end ModeError

/-! ### 2. Degree-$m$ Jittered Mode RMSE and Expectation Series -/

section ModeRmse

/-- Degree-$m$ zonal-harmonic contribution to the squared jittered RMSE over a cell family
`R : Fin N → Set (UnitSphere d)`. -/
def sphereSobolevModeRmseSq (d N m : ℕ) (R : Fin N → Set (UnitSphere d)) : ℝ :=
  ∑ i : Fin N,
    ∫ x in R i,
      (∫ y in R i,
        ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
        ∂(sphereProbMeasure d))
      ∂(sphereProbMeasure d)

/-- Definitional unfolding of `Quadrature.sphereSobolevModeRmseSq`. -/
theorem sphereSobolevModeRmseSq_def (d N m : ℕ) (R : Fin N → Set (UnitSphere d)) :
    sphereSobolevModeRmseSq d N m R =
      ∑ i : Fin N,
        ∫ x in R i,
          (∫ y in R i,
            ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
              (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d))
          ∂(sphereProbMeasure d) := by
  rfl

/-- Nonnegativity of `Quadrature.sphereSobolevModeRmseSq`. -/
theorem sphereSobolevModeRmseSq_nonneg (d N m : ℕ) (R : Fin N → Set (UnitSphere d)) :
    0 ≤ sphereSobolevModeRmseSq d N m R := by
  rw [sphereSobolevModeRmseSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun x ↦ integral_nonneg fun y ↦
    sub_nonneg.mpr ((le_abs_self _).trans (MvPolynomial.abs_zonalHarmonic_apply_le m x y))

/-- Degree-$0$ witness: the degree-$0$ jittered mode RMSE vanishes identically. -/
@[simp]
theorem sphereSobolevModeRmseSq_zero (d N : ℕ) (R : Fin N → Set (UnitSphere d)) :
    sphereSobolevModeRmseSq d N 0 R = 0 := by
  rw [sphereSobolevModeRmseSq_def]
  have hfin0 : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 0) = 1 := by
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Nat.multichoose_zero_right]
  simp [hfin0, MvPolynomial.zonalHarmonic_zero]

private def harmonicONB (d m : ℕ) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)))
      ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m) :=
  stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m)

private def harmonicONBFun (d m : ℕ)
    (j : Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))) :
    C(UnitSphere d, ℝ) :=
  ((MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m).symm (harmonicONB d m j) :
    C(UnitSphere d, ℝ))

private lemma zonalHarmonic_eq_sum_harmonicONBFun (d m : ℕ) (x y : UnitSphere d) :
    (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y =
      ∑ j, harmonicONBFun d m j x * harmonicONBFun d m j y := by
  rw [MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis m (harmonicONB d m) x y]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma setIntegral_zonalHarmonic_eq_sum (d m : ℕ) (S : Set (UnitSphere d))
    (x : UnitSphere d) :
    ∫ y in S, (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
        ∂(sphereProbMeasure d) =
      ∑ j, harmonicONBFun d m j x *
        ∫ y in S, harmonicONBFun d m j y ∂(sphereProbMeasure d) := by
  simp_rw [zonalHarmonic_eq_sum_harmonicONBFun]
  rw [integral_finsetSum _ fun j _ ↦
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private lemma double_setIntegral_zonalHarmonic_eq_sum_sq (d m : ℕ) (S : Set (UnitSphere d)) :
    ∫ x in S, (∫ y in S,
        (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
        ∂(sphereProbMeasure d)) ∂(sphereProbMeasure d) =
      ∑ j, (∫ x in S, harmonicONBFun d m j x ∂(sphereProbMeasure d)) ^ 2 := by
  simp_rw [setIntegral_zonalHarmonic_eq_sum]
  rw [integral_finsetSum _ fun j _ ↦
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_mul_const, sq]

private lemma sphereSobolevModeErrorSq_eq_sum_onb (d N m : ℕ) (u : Fin N → UnitSphere d) :
    sphereSobolevModeErrorSq d N m u =
      ∑ j, ((N : ℝ)⁻¹ * ∑ i : Fin N, harmonicONBFun d m j (u i)) ^ 2 := by
  rw [sphereSobolevModeErrorSq_def]
  simp_rw [zonalHarmonic_eq_sum_harmonicONBFun]
  have hswap :
      (∑ i : Fin N, ∑ k : Fin N,
          ∑ j, harmonicONBFun d m j (u i) * harmonicONBFun d m j (u k)) =
        ∑ j, ∑ i : Fin N, ∑ k : Fin N,
          harmonicONBFun d m j (u i) * harmonicONBFun d m j (u k) := by
    calc ∑ i : Fin N, ∑ k : Fin N,
            ∑ j, harmonicONBFun d m j (u i) * harmonicONBFun d m j (u k)
        = ∑ i : Fin N, ∑ j, ∑ k : Fin N,
            harmonicONBFun d m j (u i) * harmonicONBFun d m j (u k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ i : Fin N, ∑ k : Fin N,
            harmonicONBFun d m j (u i) * harmonicONBFun d m j (u k) := Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_pow, sq (∑ i : Fin N, harmonicONBFun d m j (u i)), Finset.sum_mul_sum]

/-- Difference decomposition of `Quadrature.sphereSobolevModeRmseSq` for an area-regular
partition. -/
theorem sphereSobolevModeRmseSq_eq_sub {d N : ℕ} (m : ℕ) {R : Fin N → Set (UnitSphere d)}
    (hR : IsAreaRegularPartition d N R) :
    sphereSobolevModeRmseSq d N m R =
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) / (N : ℝ) -
        ∑ i : Fin N,
          ∫ x in R i,
            (∫ y in R i,
              (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
              ∂(sphereProbMeasure d))
            ∂(sphereProbMeasure d) := by
  rw [sphereSobolevModeRmseSq_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hR.one_le; omega)
  have hcell (i : Fin N) :
      ∫ x in R i,
          (∫ y in R i,
            ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
              (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d))
          ∂(sphereProbMeasure d) =
        (N : ℝ)⁻¹ ^ 2 *
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
          ∫ x in R i,
            (∫ y in R i,
              (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
              ∂(sphereProbMeasure d))
            ∂(sphereProbMeasure d) := by
    have hinner (x : UnitSphere d) :
        ∫ y in R i,
            ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
              (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y)
            ∂(sphereProbMeasure d) =
          (N : ℝ)⁻¹ * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) -
            ∫ y in R i,
              (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
              ∂(sphereProbMeasure d) := by
      rw [integral_sub (integrable_const _)
        ((MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)).continuous
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        setIntegral_const, smul_eq_mul, hR.measureReal_eq i]
    simp_rw [hinner]
    have hcont : Continuous fun x : UnitSphere d ↦
        ∫ y in R i, (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
          ∂(sphereProbMeasure d) := by
      simp_rw [setIntegral_zonalHarmonic_eq_sum]; fun_prop
    rw [integral_sub (integrable_const _)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      setIntegral_const, smul_eq_mul, hR.measureReal_eq i]
    ring
  simp_rw [hcell, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1; field_simp [hN_ne]

/-- Upper bound on the degree-$m$ jittered mode RMSE by $2 \dim \mathcal{H}_m / N$. -/
theorem sphereSobolevModeRmseSq_le_two_mul_finrank_div {d N : ℕ} (m : ℕ)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R) :
    sphereSobolevModeRmseSq d N m R ≤
      2 * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) / (N : ℝ) := by
  rw [sphereSobolevModeRmseSq_eq_sub m hR, mul_div_assoc]
  have hsum_nn : 0 ≤ ∑ i : Fin N,
      ∫ x in R i,
        (∫ y in R i,
          (MvPolynomial.zonalHarmonic (σ := Fin (d + 1)) m x : C(UnitSphere d, ℝ)) y
          ∂(sphereProbMeasure d))
        ∂(sphereProbMeasure d) :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [double_setIntegral_zonalHarmonic_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_nn : 0 ≤ (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) /
      (N : ℝ) := by positivity
  linarith

private lemma isProbabilityMeasure_cond_cell {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (hR : IsAreaRegularPartition d N R) (i : Fin N) :
    IsProbabilityMeasure (ProbabilityTheory.cond (sphereProbMeasure d) (R i)) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ ?_
  have hreal := hR.measureReal_eq i
  rw [Measure.real, h0, ENNReal.toReal_zero] at hreal
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hR.one_le)
  linarith

private lemma integral_cond_cell_eq {d N : ℕ} {R : Fin N → Set (UnitSphere d)}
    (hR : IsAreaRegularPartition d N R) (i : Fin N) (f : UnitSphere d → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.cond (sphereProbMeasure d) (R i)) =
      (N : ℝ) * ∫ x in R i, f x ∂(sphereProbMeasure d) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    show ((sphereProbMeasure d) (R i)).toReal = (N : ℝ)⁻¹ from hR.measureReal_eq i, inv_inv]

/-- Exact expectation of the degree-$m$ mode error under the jittered sampling measure for
$m \ge 1$. -/
theorem integral_sphereSobolevModeErrorSq {d N m : ℕ} (hm : 1 ≤ m)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R) :
    ∫ u, sphereSobolevModeErrorSq d N m u ∂(jitteredSampleMeasure d N R) =
      sphereSobolevModeRmseSq d N m R := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hR.one_le; omega)
  let μJ : Measure (Fin N → UnitSphere d) := jitteredSampleMeasure d N R
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_jitteredSampleMeasure hR
  have (i : Fin N) : IsProbabilityMeasure (ProbabilityTheory.cond (sphereProbMeasure d) (R i)) :=
    isProbabilityMeasure_cond_cell hR i
  simp_rw [sphereSobolevModeErrorSq_eq_sum_onb]
  rw [integral_finsetSum _ fun j _ ↦
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _))]
  have hmode_j (j : Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) m))) :
      ∫ u, ((N : ℝ)⁻¹ * ∑ i : Fin N, harmonicONBFun d m j (u i)) ^ 2 ∂μJ =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
            ∫ x in R i, (harmonicONBFun d m j x) ^ 2 ∂(sphereProbMeasure d) -
          ∑ i : Fin N, (∫ x in R i, harmonicONBFun d m j x ∂(sphereProbMeasure d)) ^ 2 := by
    let Z : (Fin N → UnitSphere d) → ℝ := fun u ↦
      (N : ℝ)⁻¹ * ∑ i : Fin N, harmonicONBFun d m j (u i)
    have hZ_mean : ∫ u, Z u ∂μJ = 0 := by
      dsimp only [Z]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
        (Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _))]
      have hcoord (i : Fin N) :
          ∫ u, harmonicONBFun d m j (u i) ∂μJ =
            (N : ℝ) * ∫ x in R i, harmonicONBFun d m j x ∂(sphereProbMeasure d) := by
        dsimp only [μJ]; rw [jitteredSampleMeasure_def]
        have hmap : Measure.map (Function.eval i)
            (Measure.pi fun k : Fin N ↦ ProbabilityTheory.cond (sphereProbMeasure d) (R k)) =
            ProbabilityTheory.cond (sphereProbMeasure d) (R i) :=
          (MeasureTheory.measurePreserving_eval
            (fun k : Fin N ↦ ProbabilityTheory.cond (sphereProbMeasure d) (R k)) i).map_eq
        have hint := MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
          (f := harmonicONBFun d m j)
          (by rw [hmap]; exact (harmonicONBFun d m j).continuous.aestronglyMeasurable)
        rw [hmap] at hint
        rw [← hint]
        exact integral_cond_cell_eq hR i _
      simp_rw [hcoord, ← Finset.mul_sum]
      rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul,
        hR.sum_setIntegral_eq (harmonicONBFun d m j).continuous]
      exact integral_harmonic_eq_zero hm
        ((MvPolynomial.sphericalHarmonicEquivLp (σ := Fin (d + 1)) m).symm (harmonicONB d m j))
    have hZ_sq : ∫ u, Z u ^ 2 ∂μJ = Var[Z; μJ] := by
      rw [ProbabilityTheory.variance_eq_sub (Continuous.memLp_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)), hZ_mean, zero_pow two_ne_zero, sub_zero]
      simp only [Pi.pow_apply]
    have hvar_pi : Var[Z; μJ] = (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N,
        Var[(harmonicONBFun d m j : UnitSphere d → ℝ);
          ProbabilityTheory.cond (sphereProbMeasure d) (R i)] := by
      rw [show Z = fun u ↦ (N : ℝ)⁻¹ *
          (∑ i : Fin N, fun v : Fin N → UnitSphere d ↦ harmonicONBFun d m j (v i)) u by
          ext u; simp [Z], ProbabilityTheory.variance_const_mul]
      congr 1; dsimp only [μJ]; rw [jitteredSampleMeasure_def]
      exact ProbabilityTheory.variance_sum_pi fun _ ↦
        (harmonicONBFun d m j).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [show (∫ u, ((N : ℝ)⁻¹ * ∑ i : Fin N, harmonicONBFun d m j (u i)) ^ 2 ∂μJ) =
        ∫ u, Z u ^ 2 ∂μJ from rfl, hZ_sq, hvar_pi]
    have hvar_cell (i : Fin N) :
        Var[(harmonicONBFun d m j : UnitSphere d → ℝ);
            ProbabilityTheory.cond (sphereProbMeasure d) (R i)] =
          (N : ℝ) * ∫ x in R i, (harmonicONBFun d m j x) ^ 2 ∂(sphereProbMeasure d) -
            (N : ℝ) ^ 2 * (∫ x in R i, harmonicONBFun d m j x ∂(sphereProbMeasure d)) ^ 2 := by
      rw [ProbabilityTheory.variance_eq_sub
        ((harmonicONBFun d m j).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp only [Pi.pow_apply]
      rw [integral_cond_cell_eq hR i (fun x ↦ (harmonicONBFun d m j x) ^ 2),
        integral_cond_cell_eq hR i (harmonicONBFun d m j), mul_pow]
    simp_rw [hvar_cell, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_sub]; congr 1 <;> field_simp [hN_ne]
  rw [Finset.sum_congr rfl fun j _ ↦ hmode_j j, Finset.sum_sub_distrib]
  rw [sphereSobolevModeRmseSq_eq_sub m hR]
  congr 1
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have hcell_diag (i : Fin N) :
        ∑ j, ∫ x in R i, (harmonicONBFun d m j x) ^ 2 ∂(sphereProbMeasure d) =
          (N : ℝ)⁻¹ *
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
      rw [← integral_finsetSum _ fun j _ ↦
        (Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _))]
      have hsum_sq (x : UnitSphere d) :
          ∑ j, (harmonicONBFun d m j x) ^ 2 =
            (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) := by
        simp_rw [sq, ← zonalHarmonic_eq_sum_harmonicONBFun, MvPolynomial.zonalHarmonic_apply_self]
      simp_rw [hsum_sq, setIntegral_const, smul_eq_mul, hR.measureReal_eq i]
    simp_rw [hcell_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (double_setIntegral_zonalHarmonic_eq_sum_sq d m (R i)).symm

/-- Summability of the Sobolev-weighted jittered mode RMSE series for $d \ge 1$, $s > d / 2$, and
any area-regular partition `R`. -/
theorem summable_sphereSobolevModeRmseSq {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R) :
    Summable fun m : ℕ ↦
      if m = 0 then 0 else ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeRmseSq d N m R := by
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    ((summable_weight_inv_mul_finrank hd hs).mul_left (2 / (N : ℝ)))
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (sphereSobolevModeRmseSq_nonneg d N m R)
  · split_ifs
    · positivity
    · calc ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeRmseSq d N m R
          ≤ ((m : ℝ) ^ (2 * s) + 1)⁻¹ *
              (2 * (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ) /
                (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sphereSobolevModeRmseSq_le_two_mul_finrank_div m hR)
              (by positivity)
        _ = (2 / (N : ℝ)) * (((m : ℝ) ^ (2 * s) + 1)⁻¹ *
              (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)) := by
            ring

/-- **Reproducing-kernel series for squared jittered QMC RMSE**: for $d \ge 1$, $s > d / 2$, and
every area-regular partition `R` of $S^d$,
$\mathrm{RMSE}_{d, N, s}(R)^2 = \sum_{m = 1}^{\infty} (m^{2s} + 1)^{-1}
\sum_{i = 0}^{N - 1} \int_{R_i} \int_{R_i} (\dim \mathcal{H}_m - Z_m(x, y))
\,\mathrm{d}\mu_d(y)\,\mathrm{d}\mu_d(x)$. -/
theorem qmcJitteredRmse_sq_eq_tsum {d N : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {R : Fin N → Set (UnitSphere d)} (hR : IsAreaRegularPartition d N R) :
    qmcJitteredRmse d N s R ^ 2 =
      ∑' m : ℕ, if m = 0 then 0 else
        ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeRmseSq d N m R := by
  let μJ : Measure (Fin N → UnitSphere d) := jitteredSampleMeasure d N R
  have : IsProbabilityMeasure μJ := isProbabilityMeasure_jitteredSampleMeasure hR
  rw [qmcJitteredRmse_sq_eq_integral]
  simp_rw [sphereSobolevWceSq_eq_tsum hd hs hR.one_le]
  let f : ℕ → (Fin N → UnitSphere d) → ℝ := fun m u ↦
    if m = 0 then 0 else ((m : ℝ) ^ (2 * s) + 1)⁻¹ * sphereSobolevModeErrorSq d N m u
  have hf_meas (m : ℕ) : AEStronglyMeasurable (f m) μJ := by
    dsimp only [f]
    split_ifs
    · exact aestronglyMeasurable_const
    · have hcont : Continuous (sphereSobolevModeErrorSq d N m) := by
        have heq : sphereSobolevModeErrorSq d N m = fun u ↦
            ∑ j, ((N : ℝ)⁻¹ * ∑ i : Fin N, harmonicONBFun d m j (u i)) ^ 2 :=
          funext (sphereSobolevModeErrorSq_eq_sum_onb d N m)
        rw [heq]; fun_prop
      exact (continuous_const.mul hcont).aestronglyMeasurable
  have hf_lt_top : ∑' m : ℕ, ∫⁻ u, ‖f m u‖ₑ ∂μJ ≠ ⊤ := by
    let g : ℕ → ℝ := fun m ↦ ((m : ℝ) ^ (2 * s) + 1)⁻¹ *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ m) : ℝ)
    have hle_m (m : ℕ) : ∫⁻ u, ‖f m u‖ₑ ∂μJ ≤ ENNReal.ofReal (g m) := by
      calc ∫⁻ u, ‖f m u‖ₑ ∂μJ
          ≤ ∫⁻ _u, ENNReal.ofReal (g m) ∂μJ := by
            refine lintegral_mono fun u ↦ ?_
            rw [← ofReal_norm, Real.norm_eq_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [f, g]
            split_ifs
            · simp only [abs_zero]; positivity
            · rw [abs_of_nonneg (mul_nonneg (by positivity)
                (sphereSobolevModeErrorSq_nonneg d N m u))]
              exact mul_le_mul_of_nonneg_left (sphereSobolevModeErrorSq_le_finrank hR.one_le m u)
                (by positivity)
        _ = ENNReal.ofReal (g m) := by simp
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_m)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
      (summable_weight_inv_mul_finrank hd hs)]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hf_meas hf_lt_top]
  refine tsum_congr fun m ↦ ?_
  dsimp only [f]
  split_ifs with hm
  · simp
  · rw [integral_const_mul, integral_sphereSobolevModeErrorSq (by omega) hR]

end ModeRmse

end PaperLib.Quadrature

end
end
