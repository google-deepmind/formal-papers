/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RiemannSurfaceIntegral
public import PaperLib.Analysis.Complex.SuperellipticCurve
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Exact Residues and Differential Identities on Superelliptic Riemann Surfaces
For positive integers `m, N > 0` and pairwise distinct `a : Fin N → ℂ`, this module develops the
calculus of Cauchy-type meromorphic `1`-forms `ω_{k,c} = (w ^ k / (ζ - c)) dζ` and
`η_{k,c} = (w ^ k / (ζ - c) ^ 2) dζ` on `RiemannSurface.SuperellipticSurface hm hN ha`:
1. Taylor-coefficient extraction for products and composed power series.
2. Global meromorphy, affine holomorphy, and branch-point/infinity order and holomorphy criteria.
3. Exact differential identities for `d(w ^ k)` and `d(w ^ k / (ζ - c))` and cycle-integral
   corollaries on the affine unbranched locus.
4. Closed-form residues and uniform small chart circles at affine points, points `∞_α` over
   infinity (`k ≥ 0`), and finite branch points `P_{a_ν}` (`k ≤ 0`).

## Main declarations
* `RiemannSurface.superellipticForm`, `RiemannSurface.superellipticFormSq`,
  `RiemannSurface.holomorphicAt_superellipticForm_affineIncl`,
  `RiemannSurface.holomorphicAt_superellipticFormSq_affineIncl`,
  `RiemannSurface.meromorphicAt_superellipticForm`,
  `RiemannSurface.meromorphicAt_superellipticFormSq`
* `RiemannSurface.order_nonneg_superellipticForm_finiteBranchPt_of_pos`,
  `RiemannSurface.residue_superellipticForm_finiteBranchPt_of_pos`,
  `RiemannSurface.holomorphicAt_superellipticForm_finiteBranchPt_of_pos`,
  `RiemannSurface.order_nonneg_superellipticForm_inftyPt_of_neg`,
  `RiemannSurface.residue_superellipticForm_inftyPt_of_neg`,
  `RiemannSurface.holomorphicAt_superellipticForm_inftyPt_of_neg`
* `RiemannSurface.mvfderiv_wFun_zpow_affineIncl`,
  `RiemannSurface.mvfderiv_wFun_zpow_div_sub_affineIncl`,
  `RiemannSurface.sum_integral_superellipticForm_eq_zero`,
  `RiemannSurface.integral_superellipticForm_exact_identity`
* `RiemannSurface.residue_superellipticForm_affineIncl`,
  `RiemannSurface.residue_superellipticForm_affineIncl_ne`,
  `RiemannSurface.exists_smallCircle_affineIncl`
* `RiemannSurface.inftyResidueFactor`, `RiemannSurface.inftyResidueFactor_ne_zero`,
  `RiemannSurface.inftyResiduePoly`,
  `RiemannSurface.residue_superellipticForm_inftyPt_of_not_dvd`,
  `RiemannSurface.residue_superellipticForm_inftyPt_of_dvd`,
  `RiemannSurface.exists_smallCircle_inftyPt`
* `RiemannSurface.finiteResidueNeSum`, `RiemannSurface.finiteResidueEqSum`,
  `RiemannSurface.residue_superellipticForm_finiteBranchPt_of_not_dvd`,
  `RiemannSurface.residue_superellipticForm_finiteBranchPt_ne`,
  `RiemannSurface.residue_superellipticForm_finiteBranchPt_eq`,
  `RiemannSurface.exists_smallCircle_finiteBranchPt`

## References
* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §9–§10.
* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter IV.
* Anwar Al Ghabra, Benjamin Piché, Vasilisa Shramchenko, *Triangular isomonodromic solutions to
  a Fuchsian system from superelliptic curves*, arXiv:2507.10692 (2026) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Function IsManifold Metric Set Topology
open TauCeti.RiemannSurface (OneForm)
open scoped BigOperators Manifold
namespace RiemannSurface

/-! ### 1. Taylor-coefficient extraction helpers -/

section TaylorHelpers
private lemma piAntidiag_univ_eq_finAntidiagonal (N r : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin N)) r = Finset.finAntidiagonal N r := by
  ext f; simp [Finset.mem_piAntidiag, Finset.mem_finAntidiagonal]
private lemma eventuallyEq_nhds_of_nhdsNE_and_eq {f g : ℂ → ℂ} {z₀ : ℂ}
    (hne : f =ᶠ[𝓝[≠] z₀] g) (h0 : f z₀ = g z₀) : f =ᶠ[𝓝 z₀] g := by
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with z hz; rcases eq_or_ne z z₀ with rfl | h; exacts [h0, hz h]
private lemma taylorSeries_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    TauCeti.taylorSeries (fun z ↦ ∏ i ∈ s, f i z) z₀ = ∏ i ∈ s, TauCeti.taylorSeries (f i) z₀ := by
  rw [← TauCeti.taylorSeries_prod s hf]; congr 1; ext z; simp [Finset.prod_apply]
private lemma coeff_finset_prod_powerSeries {N : ℕ} (s : Finset (Fin N))
    (F : Fin N → PowerSeries ℂ) (r : ℕ) :
    PowerSeries.coeff r (∏ i ∈ s, F i) =
      ∑ k ∈ Finset.piAntidiag s r, ∏ i ∈ s, PowerSeries.coeff (k i) (F i) := by
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_equiv (Finsupp.equivFunOnFinite : (Fin N →₀ ℕ) ≃ (Fin N → ℕ)) (fun l ↦ ?_)
    (fun _ _ ↦ rfl)
  simp [Finset.mem_finsuppAntidiag, Finset.mem_piAntidiag, Finset.subset_iff]
private lemma residue_comp_pow_div_pow_zero {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    {d : ℕ} (hd : 0 < d) (k : ℕ) :
    TauCeti.Contour.residue (fun z ↦ G (z ^ d) / z ^ (k + 1)) 0 =
      if d ∣ k then PowerSeries.coeff (k / d) (TauCeti.taylorSeries G 0) else 0 := by
  have hG_ps := hG.hasFPowerSeriesAt; obtain ⟨r, hr⟩ := hG.hasFPowerSeriesAt
  have hcomp := (hr.mono (lt_min hr.r_pos one_pos) (min_le_left r 1)).comp_pow_ofScalars
    (min_le_right r 1) hd
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt hcomp.analyticAt k
  simp only [sub_zero] at hres; rw [hres, ← FormalMultilinearSeries.coeff_ofScalars (𝕜 := ℂ)
    (p := fun n ↦ iteratedDeriv n (fun z : ℂ ↦ G (z ^ d)) 0 / (n.factorial : ℂ)) (n := k),
    ← hcomp.analyticAt.hasFPowerSeriesAt.coeff_taylorSeries,
    hcomp.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  split_ifs
  · rw [hG_ps.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  · rfl
private lemma coeff_ofScalars_compCLM (c : ℕ → ℂ) (b : ℂ) (n : ℕ) :
    ((FormalMultilinearSeries.ofScalars ℂ c).compContinuousLinearMap
      (b • ContinuousLinearMap.id ℂ ℂ)).coeff n = c n * b ^ n := by
  rw [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply]
  simp [FormalMultilinearSeries.ofScalars, List.prod_ofFn]
private lemma hasFPowerSeriesAt_comp_smul_id {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (b : ℂ) :
    HasFPowerSeriesAt (fun u : ℂ ↦ f (b * u))
      (p.compContinuousLinearMap (b • ContinuousLinearMap.id ℂ ℂ)) 0 := by
  have hp' : HasFPowerSeriesAt f p ((b • ContinuousLinearMap.id ℂ ℂ) 0) := by simpa using hp
  simpa [Function.comp_def] using hp'.compContinuousLinearMap
private lemma analyticAt_one_add_mul_cpow (b α : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ (1 + b * u) ^ α) 0 :=
  (hasFPowerSeriesAt_comp_smul_id Complex.one_add_cpow_hasFPowerSeriesAt_zero b).analyticAt
private lemma coeff_taylorSeries_one_add_mul_cpow (b α : ℂ) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (fun u : ℂ ↦ (1 + b * u) ^ α) 0) =
      Ring.choose α n * b ^ n := by
  rw [(hasFPowerSeriesAt_comp_smul_id
    Complex.one_add_cpow_hasFPowerSeriesAt_zero b).coeff_taylorSeries, binomialSeries,
    coeff_ofScalars_compCLM]
private lemma analyticAt_one_div_one_sub_mul (b : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ 1 / (1 - b * u)) 0 :=
  (hasFPowerSeriesAt_comp_smul_id
    Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero.hasFPowerSeriesAt b).analyticAt
private lemma coeff_taylorSeries_one_div_one_sub_mul (b : ℂ) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (fun u : ℂ ↦ 1 / (1 - b * u)) 0) = b ^ n := by
  rw [(hasFPowerSeriesAt_comp_smul_id
    Complex.one_div_one_sub_hasFPowerSeriesOnBall_zero.hasFPowerSeriesAt b).coeff_taylorSeries,
    coeff_ofScalars_compCLM]; simp
private lemma analyticAt_one_div_add_mul {A : ℂ} (hA : A ≠ 0) (b : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ 1 / (A + b * u)) 0 := by
  simpa [sub_eq_add_neg] using (hasFPowerSeriesAt_comp_smul_id
    (Complex.one_div_sub_hasFPowerSeriesOnBall_zero hA).hasFPowerSeriesAt (-b)).analyticAt
private lemma coeff_taylorSeries_one_div_add_mul {A : ℂ} (hA : A ≠ 0) (b : ℂ) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (fun u : ℂ ↦ 1 / (A + b * u)) 0) =
      (-1 : ℂ) ^ n * b ^ n / A ^ (n + 1) := by
  have hp : HasFPowerSeriesAt (fun u : ℂ ↦ 1 / (A + b * u))
      ((FormalMultilinearSeries.ofScalars ℂ fun k ↦ (A ^ (k + 1))⁻¹).compContinuousLinearMap
        ((-b) • ContinuousLinearMap.id ℂ ℂ)) 0 := by
    simpa [sub_eq_add_neg] using hasFPowerSeriesAt_comp_smul_id
      (Complex.one_div_sub_hasFPowerSeriesOnBall_zero hA).hasFPowerSeriesAt (-b)
  rw [hp.coeff_taylorSeries, coeff_ofScalars_compCLM, neg_eq_neg_one_mul b, mul_pow,
    div_eq_inv_mul]
end TaylorHelpers

/-! ### 2. Superelliptic meromorphic `1`-forms and regularity -/

section Forms
variable {m N : ℕ} {a : Fin N → ℂ}
/-- The Cauchy-type meromorphic `1`-form `(w ^ k / (ζ - c)) dζ` on
`SuperellipticSurface hm hN ha`. -/
def superellipticForm (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (k : ℤ) (c : ℂ) :
    OneForm (SuperellipticSurface hm hN ha) :=
  (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - c)) •
    mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
theorem superellipticForm_def (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : ℤ) (c : ℂ) : superellipticForm hm hN ha k c =
    (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - c)) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) := by rfl
@[simp] theorem superellipticForm_apply (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : ℤ) (c : ℂ) (P : SuperellipticSurface hm hN ha) :
    superellipticForm hm hN ha k c P = (wFun P ^ k / (zeta P - c)) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) P := by rfl
/-- The squared-pole meromorphic `1`-form `(w ^ k / (ζ - c) ^ 2) dζ` on
`SuperellipticSurface hm hN ha`. -/
def superellipticFormSq (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a) (k : ℤ) (c : ℂ) :
    OneForm (SuperellipticSurface hm hN ha) :=
  (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - c) ^ 2) •
    mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)
theorem superellipticFormSq_def (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : ℤ) (c : ℂ) : superellipticFormSq hm hN ha k c =
    (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - c) ^ 2) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) := by rfl
@[simp] theorem superellipticFormSq_apply (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (k : ℤ) (c : ℂ) (P : SuperellipticSurface hm hN ha) :
    superellipticFormSq hm hN ha k c P = (wFun P ^ k / (zeta P - c) ^ 2) •
      mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) P := by rfl
section Regularity
variable {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
private lemma m₁_pos (hm : 0 < m) (N : ℕ) : 0 < m / Nat.gcd m N :=
  Nat.div_pos (Nat.gcd_le_left N hm) (Nat.gcd_pos_of_pos_left N hm)
private lemma N₁_pos (m : ℕ) (hN : 0 < N) : 0 < N / Nat.gcd m N :=
  Nat.div_pos (Nat.gcd_le_right m hN) (Nat.gcd_pos_of_pos_right m hN)
private lemma m_mul_N₁_eq (m N : ℕ) : m * (N / Nat.gcd m N) = (m / Nat.gcd m N) * N := by
  rw [show m * (N / Nat.gcd m N) = (Nat.gcd m N * (m / Nat.gcd m N)) * (N / Nat.gcd m N) by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)],
    show (Nat.gcd m N * (m / Nat.gcd m N)) * (N / Nat.gcd m N) =
      (m / Nat.gcd m N) * (Nat.gcd m N * (N / Nat.gcd m N)) by ring,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)]
private def finiteHolFactor (m : ℕ) (ha : Function.Injective a) (ν : Fin N) (z : ℂ) : ℂ :=
  ∏ h ∈ Finset.univ.erase ν, Complex.exp ((1 / (m : ℂ)) *
    Complex.log (1 + (finiteRadius ha : ℂ) * z ^ m / (a ν - a h)))
private def inftyHolFactor (m : ℕ) (a : Fin N → ℂ) (α : Fin (Nat.gcd m N)) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) *
    Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) *
    ∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
      Complex.log (1 - a h / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N)))
private def finiteBinomProd (ha : Function.Injective a) (ν : Fin N) (α u : ℂ) : ℂ :=
  ∏ h ∈ Finset.univ.erase ν, (1 + ((finiteRadius ha : ℂ) / (a ν - a h)) * u) ^ α
private def inftyBinomProd (a : Fin N → ℂ) (α u : ℂ) : ℂ :=
  ∏ h : Fin N, (1 + (-(a h / (inftyRadius a : ℂ))) * u) ^ α
private lemma chartAt_affineIncl_target_mem (q : affineSuperelliptic m a) :
    (q.val.1 : ℂ) ∈ (chartAt ℂ (affineIncl hm hN ha q)).target := by
  simpa [chartAt_affineIncl_eq, zeta_affineIncl] using
    (chartAt ℂ (affineIncl hm hN ha q)).map_source (mem_chart_source ℂ _)
private lemma chartAt_affineIncl_symm_self (q : affineSuperelliptic m a) :
    (chartAt ℂ (affineIncl hm hN ha q)).symm (q.val.1 : ℂ) = affineIncl hm hN ha q := by
  simpa [chartAt_affineIncl_eq, zeta_affineIncl] using
    (chartAt ℂ (affineIncl hm hN ha q)).left_inv (mem_chart_source ℂ _)
private lemma chartAt_affineIncl_symm_mem_range (q : affineSuperelliptic m a) {z : ℂ}
    (hz : z ∈ (chartAt ℂ (affineIncl hm hN ha q)).target) :
    (chartAt ℂ (affineIncl hm hN ha q)).symm z ∈ Set.range (affineIncl hm hN ha) := by
  have hsrc := (chartAt ℂ (affineIncl hm hN ha q)).map_target hz
  rw [chartAt_affineIncl_source] at hsrc; rcases hsrc with ⟨q', -, hq'⟩; exact ⟨q', hq'⟩
private lemma chartAt_affineIncl_symm_zeta (q : affineSuperelliptic m a) {z : ℂ}
    (hz : z ∈ (chartAt ℂ (affineIncl hm hN ha q)).target) :
    zeta ((chartAt ℂ (affineIncl hm hN ha q)).symm z) = z := by
  obtain ⟨q', hq'⟩ := chartAt_affineIncl_symm_mem_range (hm := hm) (hN := hN) (ha := ha) q hz
  have hright := (chartAt ℂ (affineIncl hm hN ha q)).right_inv hz
  rw [← hq', chartAt_affineIncl_eq] at hright; rw [← hq', hright]
private lemma chartAt_finiteBranchPt_symm_mem_range (ν : Fin N) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    (chartAt ℂ (finiteBranchPt hm hN ha ν)).symm z ∈ Set.range (affineIncl hm hN ha) := by
  have hζ := chartAt_finiteBranchPt_symm_zeta (hm := hm) (hN := hN) (ha := ha) ν hz.1
  have hw := chartAt_finiteBranchPt_symm_wFun (hm := hm) (hN := hN) (ha := ha) ν hz.1
  generalize (chartAt ℂ (finiteBranchPt hm hN ha ν)).symm z = P at hζ hw ⊢
  induction P using RiemannSurface.induction with
  | affineIncl q => exact ⟨q, rfl⟩
  | finiteBranchPt k =>
    rw [zeta_finiteBranchPt] at hζ
    rcases eq_or_ne k ν with rfl | hkν
    · exact False.elim ((mul_eq_zero.mp (by linear_combination -hζ :
        (finiteRadius ha : ℂ) * z ^ m = 0)).elim
        (fun hr ↦ absurd (ofReal_eq_zero.mp hr) (finiteRadius_pos ha).ne')
        (fun hz0 ↦ absurd hz0 (pow_ne_zero m hz.2)))
    · have hnorm : ‖a k - a ν‖ = finiteRadius ha * ‖z‖ ^ m := by
        rw [show a k - a ν = (finiteRadius ha : ℂ) * z ^ m by linear_combination hζ, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le, norm_pow]
      linarith [two_mul_finiteRadius_lt ha hkν, finiteRadius_pos ha, mul_lt_of_lt_one_right
        (finiteRadius_pos ha) (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz.1) hm.ne')]
  | inftyPt α =>
    rw [wFun_inftyPt] at hw; exact absurd hw.symm (mul_ne_zero (mul_ne_zero hz.2
      (finiteBranchCoeff_ne_zero hm ha ν)) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ exp_ne_zero _))
private lemma chartAt_inftyPt_symm_mem_range (α : Fin (Nat.gcd m N)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    (chartAt ℂ (inftyPt hm hN ha α)).symm z ∈ Set.range (affineIncl hm hN ha) := by
  have hζ := chartAt_inftyPt_symm_zeta (hm := hm) (hN := hN) (ha := ha) α hz
  generalize (chartAt ℂ (inftyPt hm hN ha α)).symm z = P at hζ ⊢
  induction P using RiemannSurface.induction with
  | affineIncl q => exact ⟨q, rfl⟩
  | finiteBranchPt k =>
    rw [zeta_finiteBranchPt] at hζ
    have hbig : inftyRadius a < ‖a k‖ := by
      rw [hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg (inftyRadius_pos a).le, norm_pow,
        lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hz.2) _)]
      exact mul_lt_of_lt_one_right (inftyRadius_pos a)
        (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz.1) (m₁_pos hm N).ne')
    linarith [norm_add_two_lt_inftyRadius a k]
  | inftyPt β =>
    rw [zeta_inftyPt] at hζ
    exact absurd hζ.symm (div_ne_zero (ofReal_ne_zero.mpr (inftyRadius_pos a).ne')
      (pow_ne_zero _ hz.2))
private lemma coeff_mvfderiv_zeta_affineIncl_eventuallyEq (q : affineSuperelliptic m a) :
    OneForm.coeff (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ))
      (chartAt ℂ (affineIncl hm hN ha q)) =ᶠ[𝓝 (q.val.1 : ℂ)] fun _ ↦ (1 : ℂ) := by
  filter_upwards [(chartAt ℂ (affineIncl hm hN ha q)).open_target.mem_nhds
    (chartAt_affineIncl_target_mem q)] with z hz
  have hζ : (zeta ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [(chartAt ℂ (affineIncl hm hN ha q)).open_target.mem_nhds hz] with w hw
    exact chartAt_affineIncl_symm_zeta (hm := hm) (hN := hN) (ha := ha) q hw
  rw [OneForm.coeff_mvfderiv (chart_mem_maximalAtlas _) hz, hζ.deriv_eq, deriv_id']
private lemma analyticAt_wFun_comp_chartAt_affineIncl (q : affineSuperelliptic m a) :
    AnalyticAt ℂ (wFun ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) (q.val.1 : ℂ) := by
  rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q, ← chartAt_affineIncl_eq]
  exact TauCeti.analyticAt_comp_chartAt_symm (by
    filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds
      (Set.mem_range_self q)] with P ⟨q', hq'⟩
    subst hq'; exact mdifferentiableAt_wFun_affineIncl q')
private lemma analyticAt_zeta_comp_chartAt_affineIncl (q : affineSuperelliptic m a) :
    AnalyticAt ℂ (zeta ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) (q.val.1 : ℂ) := by
  refine analyticAt_id.congr ?_
  filter_upwards [(chartAt ℂ (affineIncl hm hN ha q)).open_target.mem_nhds
    (chartAt_affineIncl_target_mem q)] with z hz
  exact (chartAt_affineIncl_symm_zeta (hm := hm) (hN := hN) (ha := ha) q hz).symm
private lemma mdifferentiableAt_of_comp_chartAt_affineIncl (q : affineSuperelliptic m a)
    {f : SuperellipticSurface hm hN ha → ℂ}
    (hf : DifferentiableAt ℂ (f ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) (q.val.1 : ℂ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (affineIncl hm hN ha q) := by
  simpa [chartAt_affineIncl_symm_self] using TauCeti.mdifferentiableAt_of_differentiableAt_comp_symm
    (g := f) (chart_mem_maximalAtlas _) (chartAt_affineIncl_target_mem q) hf
private lemma holomorphicAt_wFun_zpow_div_sub_pow_affineIncl (q : affineSuperelliptic m a)
    (k : ℤ) (n : ℕ) {c : ℂ} (hc : (q.val.1 : ℂ) ≠ c) :
    OneForm.HolomorphicAt
      ((fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - c) ^ n) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ))
      (affineIncl hm hN ha q) := by
  rw [OneForm.holomorphicAt_def, OneForm.coeff_smul, chartAt_affineIncl_eq, zeta_affineIncl]
  exact (((analyticAt_wFun_comp_chartAt_affineIncl q).zpow (n := k) (by
      simp only [Function.comp_apply, chartAt_affineIncl_symm_self]
      exact wFun_ne_zero_affineIncl q)).div
    (((analyticAt_zeta_comp_chartAt_affineIncl q).sub analyticAt_const).pow n) (by
      simp only [Pi.pow_apply, Pi.sub_apply, Function.comp_apply, chartAt_affineIncl_symm_self,
        zeta_affineIncl]; exact pow_ne_zero n (sub_ne_zero.mpr hc))).mul
    (analyticAt_const.congr (coeff_mvfderiv_zeta_affineIncl_eventuallyEq q).symm)
/-- `superellipticForm` is holomorphic at every affine point with `ζ ≠ c`. -/
theorem holomorphicAt_superellipticForm_affineIncl (q : affineSuperelliptic m a) (k : ℤ)
    {c : ℂ} (hc : (q.val.1 : ℂ) ≠ c) :
    (superellipticForm hm hN ha k c).HolomorphicAt (affineIncl hm hN ha q) := by
  simpa only [superellipticForm_def, pow_one] using
    holomorphicAt_wFun_zpow_div_sub_pow_affineIncl (hm := hm) (hN := hN) (ha := ha) q k 1 hc
/-- `superellipticFormSq` is holomorphic at every affine point with `ζ ≠ c`. -/
theorem holomorphicAt_superellipticFormSq_affineIncl (q : affineSuperelliptic m a) (k : ℤ)
    {c : ℂ} (hc : (q.val.1 : ℂ) ≠ c) :
    (superellipticFormSq hm hN ha k c).HolomorphicAt (affineIncl hm hN ha q) := by
  simpa only [superellipticFormSq_def] using
    holomorphicAt_wFun_zpow_div_sub_pow_affineIncl (hm := hm) (hN := hN) (ha := ha) q k 2 hc
private lemma meromorphicAt_wFun_zpow_div_sub_pow (P : SuperellipticSurface hm hN ha)
    (k : ℤ) (n : ℕ) (c : ℂ) :
    OneForm.MeromorphicAt
      ((fun Q : SuperellipticSurface hm hN ha ↦ wFun Q ^ k / (zeta Q - c) ^ n) •
        mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ)) P :=
  OneForm.MeromorphicAt.smul ((TauCeti.RiemannSurface.meromorphicAt_def _ _).mpr
    (((TauCeti.RiemannSurface.meromorphicAt_def _ _).mp (meromorphicAt_wFun P)).fun_zpow k
      |>.fun_div ((((TauCeti.RiemannSurface.meromorphicAt_def _ _).mp
        (meromorphicAt_zeta P)).fun_sub (_root_.MeromorphicAt.const c _)).fun_pow n)))
    (OneForm.meromorphicAt_mvfderiv (meromorphicAt_zeta P))
/-- `superellipticForm` is globally meromorphic on `SuperellipticSurface hm hN ha`. -/
theorem meromorphicAt_superellipticForm (P : SuperellipticSurface hm hN ha) (k : ℤ) (c : ℂ) :
    (superellipticForm hm hN ha k c).MeromorphicAt P := by
  simpa only [superellipticForm_def, pow_one] using meromorphicAt_wFun_zpow_div_sub_pow P k 1 c
/-- `superellipticFormSq` is globally meromorphic on `SuperellipticSurface hm hN ha`. -/
theorem meromorphicAt_superellipticFormSq (P : SuperellipticSurface hm hN ha) (k : ℤ) (c : ℂ) :
    (superellipticFormSq hm hN ha k c).MeromorphicAt P := by
  simpa only [superellipticFormSq_def] using meromorphicAt_wFun_zpow_div_sub_pow P k 2 c
private lemma finiteSlit_mem (hm : 0 < m) (ha : Function.Injective a) (ν h : Fin N)
    (hν : h ≠ ν) {z : ℂ} (hz : ‖z‖ < 1) :
    1 + (finiteRadius ha : ℂ) * z ^ m / (a ν - a h) ∈ slitPlane := by
  refine TauCeti.one_add_div_mem_slitPlane ?_
  have hsep := two_mul_finiteRadius_lt ha hν.symm
  have hpow : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz hm.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (finiteRadius_pos ha).le, norm_pow]
  nlinarith [finiteRadius_pos ha]
private lemma inftySlit_mem (m : ℕ) (a : Fin N → ℂ) (h : Fin N) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - a h / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N) ∈ slitPlane := by
  rw [sub_eq_add_neg]; refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_neg, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (inftyRadius_pos a).le, norm_pow]
  have h1 := norm_div_inftyRadius_lt_one a h
  have h2 : ‖z‖ ^ (m / Nat.gcd m N) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz.le
  nlinarith [div_nonneg (norm_nonneg (a h)) (inftyRadius_pos a).le]
private lemma coeff_mvfderiv_zeta_finiteBranchPt_eventuallyEq (ν : Fin N) :
    OneForm.coeff (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ))
      (chartAt ℂ (finiteBranchPt hm hN ha ν)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z : ℂ ↦ (finiteRadius ha : ℂ) * (m : ℂ) * z ^ (m - 1) := by
  have hev1 := OneForm.coeff_mvfderiv_eventuallyEq
    (f := (zeta : SuperellipticSurface hm hN ha → ℂ)) (x := finiteBranchPt hm hN ha ν)
  rw [chartAt_finiteBranchPt_apply_center] at hev1
  filter_upwards [hev1.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz1 hz2
  have hζ : (zeta ∘ (chartAt ℂ (finiteBranchPt hm hN ha ν)).symm) =ᶠ[𝓝 z]
      fun w : ℂ ↦ a ν + (finiteRadius ha : ℂ) * w ^ m := by
    filter_upwards [isOpen_ball.mem_nhds hz2] with w hw
    exact chartAt_finiteBranchPt_symm_zeta ν hw
  rw [hz1, hζ.deriv_eq,
    (((hasDerivAt_pow m z).const_mul (finiteRadius ha : ℂ)).const_add (a ν)).deriv, mul_assoc]
private lemma coeff_mvfderiv_zeta_inftyPt_eventuallyEq (α : Fin (Nat.gcd m N)) :
    OneForm.coeff (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ))
      (chartAt ℂ (inftyPt hm hN ha α)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z : ℂ ↦
        -((m / Nat.gcd m N : ℕ) : ℂ) * (inftyRadius a : ℂ) / z ^ (m / Nat.gcd m N + 1) := by
  let m₁ := m / Nat.gcd m N
  have hev1 := OneForm.coeff_mvfderiv_eventuallyEq
    (f := (zeta : SuperellipticSurface hm hN ha → ℂ)) (x := inftyPt hm hN ha α)
  rw [chartAt_inftyPt_apply_center] at hev1
  filter_upwards [hev1.filter_mono nhdsWithin_le_nhds,
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)) self_mem_nhdsWithin]
    with z hz1 hz2
  have hζ : (zeta ∘ (chartAt ℂ (inftyPt hm hN ha α)).symm) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (inftyRadius a : ℂ) * w ^ (-(m₁ : ℤ)) := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz2] with w hw
    simp only [m₁, Function.comp_apply, chartAt_inftyPt_symm_zeta α hw, div_eq_mul_inv,
      ← zpow_natCast, ← zpow_neg]
  rw [hz1, hζ.deriv_eq,
    ((hasDerivAt_zpow (-(m₁ : ℤ)) z (Or.inl hz2.2)).const_mul (inftyRadius a : ℂ)).deriv,
    show z ^ (-(m₁ : ℤ) - 1) = (z ^ (m₁ + 1))⁻¹ by
      rw [show -(m₁ : ℤ) - 1 = -((m₁ + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]]
  push_cast; ring
private lemma analyticAt_finiteHolFactor_zpow (hm : 0 < m) (ha : Function.Injective a)
    (ν : Fin N) (k : ℤ) : AnalyticAt ℂ (fun z : ℂ ↦ finiteHolFactor m ha ν z ^ k) 0 :=
  (Finset.analyticAt_fun_prod _ fun h hh ↦ AnalyticAt.cexp' (analyticAt_const.mul
    ((analyticAt_const.add ((analyticAt_const.mul (analyticAt_id.pow m)).mul analyticAt_const)).clog
      (finiteSlit_mem hm ha ν h (Finset.ne_of_mem_erase hh) (by norm_num))))).zpow
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _)
private lemma analyticAt_finitePosEq (hm : 0 < m) (ha : Function.Injective a) (ν : Fin N)
    (k : ℤ) : AnalyticAt ℂ (fun z : ℂ ↦ (m : ℂ) * finiteBranchCoeff hm ha ν ^ k *
      z ^ (k.toNat - 1) * finiteHolFactor m ha ν z ^ k) 0 :=
  ((analyticAt_const.mul (analyticAt_id.pow (k.toNat - 1))).mul
    (analyticAt_finiteHolFactor_zpow hm ha ν k))
private lemma analyticAt_finitePosNe (hm : 0 < m) (ha : Function.Injective a) (ν : Fin N)
    (k : ℤ) {c : ℂ} (hc : c ≠ a ν) :
    AnalyticAt ℂ (fun z : ℂ ↦ (finiteRadius ha : ℂ) * (m : ℂ) * finiteBranchCoeff hm ha ν ^ k *
      z ^ (k.toNat + (m - 1)) * finiteHolFactor m ha ν z ^ k /
      (a ν - c + (finiteRadius ha : ℂ) * z ^ m)) 0 :=
  (((analyticAt_const.mul (analyticAt_id.pow (k.toNat + (m - 1)))).mul
    (analyticAt_finiteHolFactor_zpow hm ha ν k)).div
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow m)))
    (by rw [zero_pow hm.ne', mul_zero, add_zero]; exact sub_ne_zero.mpr (Ne.symm hc)))
private lemma coeff_superellipticForm_finiteBranchPt_pos_eq {k : ℤ} (hk : 0 < k) (ν : Fin N) :
    (superellipticForm hm hN ha k (a ν)).coeff (chartAt ℂ (finiteBranchPt hm hN ha ν))
      =ᶠ[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦ (m : ℂ) * finiteBranchCoeff hm ha ν ^ k * z ^ (k.toNat - 1) *
          finiteHolFactor m ha ν z ^ k := by
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
  filter_upwards [coeff_mvfderiv_zeta_finiteBranchPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
    ν, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)) self_mem_nhdsWithin]
    with z hdz hz
  rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
    chartAt_finiteBranchPt_symm_zeta ν hz.1, chartAt_finiteBranchPt_symm_wFun ν hz.1, hdz,
    add_sub_cancel_left, mul_zpow, mul_zpow]
  have hzpow : z ^ k * z ^ (m - 1) / z ^ m = z ^ (k.toNat - 1) := by
    rw [show z ^ k = z ^ k.toNat by rw [← zpow_natCast, hk_eq], ← pow_add,
      show k.toNat + (m - 1) = (k.toNat - 1) + m by omega, pow_add,
      mul_div_cancel_right₀ _ (pow_ne_zero m hz.2)]
  change z ^ k * finiteBranchCoeff hm ha ν ^ k * finiteHolFactor m ha ν z ^ k /
      ((finiteRadius ha : ℂ) * z ^ m) * ((finiteRadius ha : ℂ) * (m : ℂ) * z ^ (m - 1)) = _
  rw [← hzpow]; field_simp [ofReal_ne_zero.mpr (finiteRadius_pos ha).ne', pow_ne_zero m hz.2]
private lemma coeff_superellipticForm_finiteBranchPt_pos_ne {k : ℤ} (hk : 0 < k) (ν : Fin N)
    (c : ℂ) :
    (superellipticForm hm hN ha k c).coeff (chartAt ℂ (finiteBranchPt hm hN ha ν))
      =ᶠ[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦
        (finiteRadius ha : ℂ) * (m : ℂ) * finiteBranchCoeff hm ha ν ^ k *
          z ^ (k.toNat + (m - 1)) * finiteHolFactor m ha ν z ^ k /
          (a ν - c + (finiteRadius ha : ℂ) * z ^ m) := by
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.le
  filter_upwards [coeff_mvfderiv_zeta_finiteBranchPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
    ν, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)) self_mem_nhdsWithin]
    with z hdz hz
  rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
    chartAt_finiteBranchPt_symm_zeta ν hz.1, chartAt_finiteBranchPt_symm_wFun ν hz.1, hdz,
    mul_zpow, mul_zpow]
  change z ^ k * finiteBranchCoeff hm ha ν ^ k * finiteHolFactor m ha ν z ^ k /
      (a ν + (finiteRadius ha : ℂ) * z ^ m - c) *
      ((finiteRadius ha : ℂ) * (m : ℂ) * z ^ (m - 1)) = _
  rw [show z ^ k = z ^ k.toNat by rw [← zpow_natCast, hk_eq], pow_add,
    show a ν + (finiteRadius ha : ℂ) * z ^ m - c = a ν - c + (finiteRadius ha : ℂ) * z ^ m by ring]
  ring
/-- For every integer `k > 0` and every `c : ℂ`, `superellipticForm hm hN ha k c` has
nonnegative order at every finite branch point `finiteBranchPt hm hN ha ν`. -/
theorem order_nonneg_superellipticForm_finiteBranchPt_of_pos {k : ℤ} (hk : 0 < k)
    (ν : Fin N) (c : ℂ) :
    0 ≤ (superellipticForm hm hN ha k c).order (finiteBranchPt hm hN ha ν) := by
  rw [OneForm.order_def, chartAt_finiteBranchPt_apply_center]
  by_cases hc : c = a ν
  · subst hc
    rw [_root_.meromorphicOrderAt_congr (coeff_superellipticForm_finiteBranchPt_pos_eq hk ν)]
    exact (analyticAt_finitePosEq hm ha ν k).meromorphicOrderAt_nonneg
  · rw [_root_.meromorphicOrderAt_congr (coeff_superellipticForm_finiteBranchPt_pos_ne hk ν c)]
    exact (analyticAt_finitePosNe hm ha ν k hc).meromorphicOrderAt_nonneg
/-- For every integer `k > 0` and every `c : ℂ`, `superellipticForm hm hN ha k c` has zero
residue at every finite branch point `finiteBranchPt hm hN ha ν`. -/
theorem residue_superellipticForm_finiteBranchPt_of_pos {k : ℤ} (hk : 0 < k)
    (ν : Fin N) (c : ℂ) :
    (superellipticForm hm hN ha k c).residue (finiteBranchPt hm hN ha ν) = 0 :=
  OneForm.residue_eq_zero_of_order_nonneg
    (meromorphicAt_superellipticForm (finiteBranchPt hm hN ha ν) k c)
    (order_nonneg_superellipticForm_finiteBranchPt_of_pos hk ν c)
/-- For `k > 0` with `c ≠ a ν ∨ 1 < k`, `superellipticForm hm hN ha k c` is holomorphic at
`finiteBranchPt hm hN ha ν`. -/
theorem holomorphicAt_superellipticForm_finiteBranchPt_of_pos {k : ℤ} (hk : 0 < k)
    (ν : Fin N) {c : ℂ} (hc : c ≠ a ν ∨ 1 < k) :
    (superellipticForm hm hN ha k c).HolomorphicAt (finiteBranchPt hm hN ha ν) := by
  rw [OneForm.holomorphicAt_def, chartAt_finiteBranchPt_apply_center]
  have h0_val : (superellipticForm hm hN ha k c).coeff
      (chartAt ℂ (finiteBranchPt hm hN ha ν)) 0 = 0 := by
    rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
      show (chartAt ℂ (finiteBranchPt hm hN ha ν)).symm 0 = finiteBranchPt hm hN ha ν by
        simpa [chartAt_finiteBranchPt_apply_center] using
          (chartAt ℂ (finiteBranchPt hm hN ha ν)).left_inv (mem_chart_source ℂ _),
      wFun_finiteBranchPt, zero_zpow _ hk.ne', zero_div, zero_mul]
  by_cases hca : c = a ν
  · subst hca; have hk1 : 1 < k := hc.resolve_left (not_not.mpr rfl)
    refine (analyticAt_finitePosEq hm ha ν k).congr (eventuallyEq_nhds_of_nhdsNE_and_eq
        (coeff_superellipticForm_finiteBranchPt_pos_eq hk ν).symm ?_)
    simp [zero_pow (show k.toNat - 1 ≠ 0 by omega), h0_val]
  · refine (analyticAt_finitePosNe hm ha ν k hca).congr
      (eventuallyEq_nhds_of_nhdsNE_and_eq
        (coeff_superellipticForm_finiteBranchPt_pos_ne hk ν c).symm ?_)
    simp [zero_pow (show k.toNat + (m - 1) ≠ 0 by omega), h0_val]
private lemma analyticAt_inftyNeg (hm : 0 < m) (a : Fin N → ℂ) (α : Fin (Nat.gcd m N))
    (k : ℤ) (c : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦
      -((m / Nat.gcd m N : ℕ) : ℂ) * z ^ ((-k).toNat * (N / Nat.gcd m N) - 1) *
        inftyHolFactor m a α z ^ k /
        (1 - c / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N))) 0 := by
  have hhol : AnalyticAt ℂ (fun z : ℂ ↦ inftyHolFactor m a α z ^ k) 0 :=
    ((analyticAt_const.mul analyticAt_const).mul (Finset.analyticAt_fun_prod _ fun h _ ↦
      AnalyticAt.cexp' (analyticAt_const.mul ((analyticAt_const.sub
        (analyticAt_const.mul (analyticAt_id.pow _))).clog
        (inftySlit_mem m a h (by norm_num)))))).zpow
      (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _))
  exact (((analyticAt_const.mul (analyticAt_id.pow ((-k).toNat * (N / Nat.gcd m N) - 1))).mul
    hhol).div (analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow _)))
    (by rw [zero_pow (m₁_pos hm N).ne', mul_zero, sub_zero]; exact one_ne_zero))
private lemma coeff_superellipticForm_inftyPt_neg {k : ℤ} (hk : k < 0)
    (α : Fin (Nat.gcd m N)) (c : ℂ) :
    (superellipticForm hm hN ha k c).coeff (chartAt ℂ (inftyPt hm hN ha α)) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun z : ℂ ↦ -((m / Nat.gcd m N : ℕ) : ℂ) * z ^ ((-k).toNat * (N / Nat.gcd m N) - 1) *
          inftyHolFactor m a α z ^ k / (1 - c / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N)) := by
  let m₁ := m / Nat.gcd m N; let N₁ := N / Nat.gcd m N
  have hk_eq : -((-k).toNat : ℤ) = k := by omega
  have hKN₁ : 1 ≤ (-k).toNat * N₁ := Nat.mul_pos (by omega) (N₁_pos m hN)
  have hden0 : 1 - c / (inftyRadius a : ℂ) * (0 : ℂ) ^ m₁ ≠ 0 := by
    rw [zero_pow (m₁_pos hm N).ne', mul_zero, sub_zero]; exact one_ne_zero
  filter_upwards [coeff_mvfderiv_zeta_inftyPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha) α,
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)) self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((continuousAt_const.sub
      (continuousAt_const.mul (continuousAt_id.pow m₁))).eventually_ne hden0)] with z hdz hz hne
  rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
    chartAt_inftyPt_symm_zeta α hz, chartAt_inftyPt_symm_wFun α hz, hdz]
  have hR0 : (inftyRadius a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inftyRadius_pos a).ne'
  have hzm₁ : z ^ m₁ ≠ 0 := pow_ne_zero m₁ hz.2
  have hsub : (inftyRadius a : ℂ) / z ^ m₁ - c =
      (inftyRadius a : ℂ) / z ^ m₁ * (1 - c / (inftyRadius a : ℂ) * z ^ m₁) := by
    field_simp [hR0, hzm₁]
  have hre : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) / m) *
      Complex.exp ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) * z ^ (-(N₁ : ℤ)) *
      ∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
        Complex.log (1 - a h / (inftyRadius a : ℂ) * z ^ m₁)) =
      z ^ (-(N₁ : ℤ)) * inftyHolFactor m a α z := by dsimp only [inftyHolFactor, m₁]; ring
  have hw_eq : (z ^ (-(N₁ : ℤ))) ^ k = z ^ ((-k).toNat * N₁ - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel hKN₁, ← zpow_mul, ← zpow_natCast]
    congr 1; rw [Nat.cast_mul]; nlinarith [hk_eq]
  dsimp only [m₁, N₁] at hsub hre hw_eq hzm₁ hne ⊢; rw [hre, mul_zpow, hw_eq, hsub, pow_succ]
  rw [show z ^ ((-k).toNat * (N / Nat.gcd m N) - 1) * z * inftyHolFactor m a α z ^ k /
        ((inftyRadius a : ℂ) / z ^ (m / Nat.gcd m N) *
          (1 - c / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N))) *
        (-↑(m / Nat.gcd m N) * (inftyRadius a : ℂ) / (z ^ (m / Nat.gcd m N) * z)) =
      (z / z) * (-↑(m / Nat.gcd m N) * z ^ ((-k).toNat * (N / Nat.gcd m N) - 1) *
        inftyHolFactor m a α z ^ k / (1 - c / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N))) by
      field_simp [hR0, hzm₁, hz.2, hne], div_self hz.2, one_mul]
/-- For every integer `k < 0` and every `c : ℂ`, `superellipticForm hm hN ha k c` has
nonnegative order at every point `inftyPt hm hN ha α` over infinity. -/
theorem order_nonneg_superellipticForm_inftyPt_of_neg {k : ℤ} (hk : k < 0)
    (α : Fin (Nat.gcd m N)) (c : ℂ) :
    0 ≤ (superellipticForm hm hN ha k c).order (inftyPt hm hN ha α) := by
  rw [OneForm.order_def, chartAt_inftyPt_apply_center,
    _root_.meromorphicOrderAt_congr (coeff_superellipticForm_inftyPt_neg hk α c)]
  exact (analyticAt_inftyNeg hm a α k c).meromorphicOrderAt_nonneg
/-- For every integer `k < 0` and every `c : ℂ`, `superellipticForm hm hN ha k c` has zero
residue at every point `inftyPt hm hN ha α` over infinity. -/
theorem residue_superellipticForm_inftyPt_of_neg {k : ℤ} (hk : k < 0)
    (α : Fin (Nat.gcd m N)) (c : ℂ) :
    (superellipticForm hm hN ha k c).residue (inftyPt hm hN ha α) = 0 :=
  OneForm.residue_eq_zero_of_order_nonneg
    (meromorphicAt_superellipticForm (inftyPt hm hN ha α) k c)
    (order_nonneg_superellipticForm_inftyPt_of_neg hk α c)
/-- For `k < 0` with `1 < (-k).toNat * (N / Nat.gcd m N)`, `superellipticForm hm hN ha k c` is
holomorphic at `inftyPt hm hN ha α`. -/
theorem holomorphicAt_superellipticForm_inftyPt_of_neg {k : ℤ} (hk : k < 0)
    (α : Fin (Nat.gcd m N)) (c : ℂ) (hord : 1 < (-k).toNat * (N / Nat.gcd m N)) :
    (superellipticForm hm hN ha k c).HolomorphicAt (inftyPt hm hN ha α) := by
  rw [OneForm.holomorphicAt_def, chartAt_inftyPt_apply_center]
  have h0_val : (superellipticForm hm hN ha k c).coeff (chartAt ℂ (inftyPt hm hN ha α)) 0 = 0 := by
    rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
      show (chartAt ℂ (inftyPt hm hN ha α)).symm 0 = inftyPt hm hN ha α by
        simpa [chartAt_inftyPt_apply_center] using
          (chartAt ℂ (inftyPt hm hN ha α)).left_inv (mem_chart_source ℂ _),
      wFun_inftyPt, zero_zpow _ hk.ne, zero_div, zero_mul]
  refine (analyticAt_inftyNeg hm a α k c).congr
    (eventuallyEq_nhds_of_nhdsNE_and_eq (coeff_superellipticForm_inftyPt_neg hk α c).symm ?_)
  simp [zero_pow (Nat.sub_ne_zero_of_lt hord), h0_val]
end Regularity
end Forms

/-! ### 3. Exact differential identities and cycle integrals -/

section ExactIdentities
variable {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
private lemma deriv_wFun_comp_chartAt_affineIncl (q : affineSuperelliptic m a) :
    deriv (wFun ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) (q.val.1 : ℂ) =
      (wFun (affineIncl hm hN ha q) / (m : ℂ)) * ∑ i : Fin N, ((q.val.1 : ℂ) - a i)⁻¹ := by
  let W : ℂ → ℂ := wFun ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm
  have hWm_eq : (fun z ↦ W z ^ m) =ᶠ[𝓝 (q.val.1 : ℂ)] fun z ↦ ∏ i : Fin N, (z - a i) := by
    filter_upwards [(chartAt ℂ (affineIncl hm hN ha q)).open_target.mem_nhds
      (chartAt_affineIncl_target_mem q)] with z hz
    obtain ⟨q', hq'⟩ := chartAt_affineIncl_symm_mem_range (hm := hm) (hN := hN) (ha := ha) q hz
    have hζz : zeta (affineIncl hm hN ha q') = z := hq' ▸ chartAt_affineIncl_symm_zeta q hz
    change wFun ((chartAt ℂ (affineIncl hm hN ha q)).symm z) ^ m = _
    rw [← hq', wFun_pow_m_affineIncl q', hζz]
  have hderiv_eq := (((analyticAt_wFun_comp_chartAt_affineIncl
    (hm := hm) (hN := hN) (ha := ha) q).differentiableAt.hasDerivAt).pow m).deriv.symm.trans
    (hWm_eq.deriv_eq.trans (by simpa using (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun (i : Fin N) (z : ℂ) ↦ z - a i) (f' := fun _ ↦ (1 : ℂ))
      fun i _ ↦ (hasDerivAt_id (q.val.1 : ℂ)).sub_const (a i)).deriv))
  have hsum_eq : ∑ i : Fin N, ∏ j ∈ Finset.univ.erase i, ((q.val.1 : ℂ) - a j) =
      wFun (affineIncl hm hN ha q) ^ m * ∑ i : Fin N, ((q.val.1 : ℂ) - a i)⁻¹ := by
    rw [Finset.mul_sum, wFun_pow_m_affineIncl q]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : (q.val.1 : ℂ) - a i ≠ 0 := sub_ne_zero.mpr (by
      rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q]; exact zeta_ne_a_affineIncl q i)
    rw [zeta_affineIncl, ← Finset.mul_prod_erase Finset.univ (fun j ↦ (q.val.1 : ℂ) - a j)
      (Finset.mem_univ i), mul_comm ((q.val.1 : ℂ) - a i), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  simp only [Function.comp_apply, chartAt_affineIncl_symm_self] at hderiv_eq
  rw [hsum_eq, show wFun (affineIncl hm hN ha q) ^ m =
    wFun (affineIncl hm hN ha q) ^ (m - 1) * wFun (affineIncl hm hN ha q) by
    rw [← pow_succ, Nat.sub_add_cancel hm], mul_comm (m : ℂ)] at hderiv_eq
  have hcancel : (m : ℂ) * deriv (wFun ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) (q.val.1 : ℂ) =
      wFun (affineIncl hm hN ha q) * ∑ i : Fin N, ((q.val.1 : ℂ) - a i)⁻¹ :=
    mul_left_cancel₀ (pow_ne_zero (m - 1) (wFun_ne_zero_affineIncl q))
      (by linear_combination hderiv_eq)
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr hm.ne')]; linear_combination hcancel
private lemma mvfderiv_zeta_eq_mvfderiv_chartAt_affineIncl (q : affineSuperelliptic m a) :
    mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) =
      mvfderiv 𝓘(ℂ) (chartAt ℂ (affineIncl hm hN ha q)) (affineIncl hm hN ha q) := by
  have hcoeff := (OneForm.coeff_eq_iff (mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ))
    (chart_mem_maximalAtlas _) (mem_chart_source ℂ (affineIncl hm hN ha q))).mp rfl
  rw [chartAt_affineIncl_eq, zeta_affineIncl, (coeff_mvfderiv_zeta_affineIncl_eventuallyEq
    (hm := hm) (hN := hN) (ha := ha) q).self_of_nhds, one_smul] at hcoeff; exact hcoeff.symm
private lemma mvfderiv_eq_smul_mvfderiv_zeta_affineIncl (q : affineSuperelliptic m a)
    {f : SuperellipticSurface hm hN ha → ℂ} {v : ℂ}
    (hd : HasDerivAt (f ∘ (chartAt ℂ (affineIncl hm hN ha q)).symm) v (q.val.1 : ℂ)) :
    mvfderiv 𝓘(ℂ) f (affineIncl hm hN ha q) =
      v • mvfderiv 𝓘(ℂ) (zeta : SuperellipticSurface hm hN ha → ℂ) (affineIncl hm hN ha q) := by
  have hcoeff := (OneForm.coeff_eq_iff (mvfderiv 𝓘(ℂ) f) (chart_mem_maximalAtlas _)
    (mem_chart_source ℂ (affineIncl hm hN ha q))).mp rfl
  rw [chartAt_affineIncl_eq, zeta_affineIncl, OneForm.coeff_mvfderiv (chart_mem_maximalAtlas _)
    (chartAt_affineIncl_target_mem q), hd.deriv] at hcoeff
  rw [← hcoeff, mvfderiv_zeta_eq_mvfderiv_chartAt_affineIncl q]
private lemma hasDerivAt_wFun_zpow_comp_affineIncl (q : affineSuperelliptic m a) (k : ℤ) :
    HasDerivAt ((fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k) ∘
        (chartAt ℂ (affineIncl hm hN ha q)).symm)
      (((k : ℂ) / (m : ℂ)) *
        ∑ i : Fin N, wFun (affineIncl hm hN ha q) ^ k / ((q.val.1 : ℂ) - a i)) (q.val.1 : ℂ) := by
  refine ((hasDerivAt_zpow k _ (Or.inl (by
      simp only [Function.comp_apply, chartAt_affineIncl_symm_self]
      exact wFun_ne_zero_affineIncl q))).comp (q.val.1 : ℂ)
    (analyticAt_wFun_comp_chartAt_affineIncl
      (hm := hm) (hN := hN) (ha := ha) q).differentiableAt.hasDerivAt).congr_deriv ?_
  rw [deriv_wFun_comp_chartAt_affineIncl q]
  simp only [Function.comp_apply, chartAt_affineIncl_symm_self,
    zpow_sub_one₀ (wFun_ne_zero_affineIncl q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hza : (q.val.1 : ℂ) - a i ≠ 0 := sub_ne_zero.mpr (by
    rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q]; exact zeta_ne_a_affineIncl q i)
  field_simp [wFun_ne_zero_affineIncl q, Nat.cast_ne_zero.mpr hm.ne', hza]
  exact mul_div_cancel_right₀ _ (wFun_ne_zero_affineIncl q)
/-- **Exact differential identity for `w ^ k`** on the affine unbranched locus:
`d(w ^ k) = (k / m) ∑_i (w ^ k / (ζ - a_i)) dζ`. -/
theorem mvfderiv_wFun_zpow_affineIncl (q : affineSuperelliptic m a) (k : ℤ) :
    mvfderiv 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k) (affineIncl hm hN ha q) =
      ((k : ℂ) / (m : ℂ)) •
        ∑ i : Fin N, superellipticForm hm hN ha k (a i) (affineIncl hm hN ha q) := by
  rw [mvfderiv_eq_smul_mvfderiv_zeta_affineIncl q
    (hasDerivAt_wFun_zpow_comp_affineIncl (hm := hm) (hN := hN) (ha := ha) q k), mul_smul,
    Finset.sum_smul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [superellipticForm_apply, zeta_affineIncl]
/-- **Exact differential identity for `w ^ k / (ζ - c)`** on the affine unbranched locus away
from `ζ = c`. -/
theorem mvfderiv_wFun_zpow_div_sub_affineIncl (q : affineSuperelliptic m a) (k : ℤ) {c : ℂ}
    (hc : (q.val.1 : ℂ) ≠ c) :
    mvfderiv 𝓘(ℂ) (fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - c))
        (affineIncl hm hN ha q) =
      ((k : ℂ) / (m : ℂ)) • (∑ i : Fin N, (zeta (affineIncl hm hN ha q) - a i)⁻¹ •
          superellipticForm hm hN ha k c (affineIncl hm hN ha q)) -
      superellipticFormSq hm hN ha k c (affineIncl hm hN ha q) := by
  have hsub0 : (q.val.1 : ℂ) - c ≠ 0 := sub_ne_zero.mpr hc
  have hge_eq : ((fun P : SuperellipticSurface hm hN ha ↦ wFun P ^ k / (zeta P - c)) ∘
      (chartAt ℂ (affineIncl hm hN ha q)).symm) =ᶠ[𝓝 (q.val.1 : ℂ)]
      fun z : ℂ ↦ wFun ((chartAt ℂ (affineIncl hm hN ha q)).symm z) ^ k / (z - c) := by
    filter_upwards [(chartAt ℂ (affineIncl hm hN ha q)).open_target.mem_nhds
      (chartAt_affineIncl_target_mem q)] with z hz
    change wFun ((chartAt ℂ (affineIncl hm hN ha q)).symm z) ^ k /
      (zeta ((chartAt ℂ (affineIncl hm hN ha q)).symm z) - c) = _
    rw [chartAt_affineIncl_symm_zeta q hz]
  have hdiv_hd := ((hasDerivAt_wFun_zpow_comp_affineIncl (hm := hm) (hN := hN) (ha := ha) q k).div
    ((hasDerivAt_id (q.val.1 : ℂ)).sub_const c) hsub0).congr_of_eventuallyEq hge_eq
  simp only [Function.comp_apply, id_eq, chartAt_affineIncl_symm_self] at hdiv_hd
  have hsum : (∑ i : Fin N, wFun (affineIncl hm hN ha q) ^ k / ((q.val.1 : ℂ) - a i)) /
      ((q.val.1 : ℂ) - c) = ∑ i : Fin N, ((q.val.1 : ℂ) - a i)⁻¹ *
        (wFun (affineIncl hm hN ha q) ^ k / ((q.val.1 : ℂ) - c)) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [mvfderiv_eq_smul_mvfderiv_zeta_affineIncl q hdiv_hd,
    show (((k : ℂ) / (m : ℂ) *
          ∑ i : Fin N, wFun (affineIncl hm hN ha q) ^ k / ((q.val.1 : ℂ) -
              a i)) * ((q.val.1 : ℂ) - c) -
        wFun (affineIncl hm hN ha q) ^ k * 1) / ((q.val.1 : ℂ) - c) ^ 2 =
      ((k : ℂ) / (m : ℂ)) * (∑ i : Fin N, ((q.val.1 : ℂ) - a i)⁻¹ *
          (wFun (affineIncl hm hN ha q) ^ k / ((q.val.1 : ℂ) - c))) -
      wFun (affineIncl hm hN ha q) ^ k / ((q.val.1 : ℂ) - c) ^ 2 by rw [← hsum]; field_simp [hsub0],
    sub_smul, mul_smul, Finset.sum_smul]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [superellipticForm_apply, zeta_affineIncl, smul_smul]
  · simp [superellipticFormSq_apply, zeta_affineIncl]
/-- **Sum identity for branch-point contour integrals**: for any complex `1`-cycle `Γ` in the
affine unbranched locus and any nonzero integer `k`,
`∑_i ∫_Γ (w ^ k / (ζ - a_i)) dζ = 0`. -/
theorem sum_integral_superellipticForm_eq_zero
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha))
    (hΓ : Γ.trace ⊆ Set.range (affineIncl hm hN ha)) {k : ℤ} (hk : k ≠ 0) :
    ∑ i : Fin N, ComplexCycle.integral (superellipticForm hm hN ha k (a i)) Γ = 0 := by
  let f : SuperellipticSurface hm hN ha → ℂ := fun P ↦ wFun P ^ k
  have hzero := Γ.integral_mvfderiv_eq_zero_of_mdifferentiableOn
    (isOpenEmbedding_affineIncl hm hN ha).isOpen_range hΓ (by
      rintro _ ⟨q, rfl⟩; exact (mdifferentiableAt_of_comp_chartAt_affineIncl q (f := f)
        (hasDerivAt_wFun_zpow_comp_affineIncl q k).differentiableAt).mdifferentiableWithinAt)
  have hcongr : ComplexCycle.integral (mvfderiv 𝓘(ℂ) f) Γ =
      ComplexCycle.integral (((k : ℂ) / (m : ℂ)) •
        ∑ i : Fin N, superellipticForm hm hN ha k (a i)) Γ := by
    refine ComplexCycle.integral_congr fun P hP ↦ ?_; obtain ⟨q, rfl⟩ := hΓ hP
    simpa [Finset.sum_apply] using
      mvfderiv_wFun_zpow_affineIncl (hm := hm) (hN := hN) (ha := ha) q k
  have hhol : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ P ∈ Γ.trace,
      (superellipticForm hm hN ha k (a i)).HolomorphicAt P := fun i _ P hP ↦ by
    obtain ⟨q, rfl⟩ := hΓ hP; exact holomorphicAt_superellipticForm_affineIncl q k (by
      rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q]; exact zeta_ne_a_affineIncl q i)
  rw [hcongr, ComplexCycle.integral_const_smul, ComplexCycle.integral_sum _ _ _ hhol] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (div_ne_zero (Int.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hm.ne'))
/-- **Exact Cauchy-kernel differential identity for cycle integrals**: for any complex `1`-cycle
`Γ` in the affine unbranched locus, `c ∉ zeta '' Γ.trace`, `c ∉ Set.range a`, and any `k : ℤ`,
`(k/m) (∑_i (c - a_i)⁻¹) ∫_Γ ω_{k,c} - ∫_Γ η_{k,c} = (k/m) ∑_i (c - a_i)⁻¹ ∫_Γ ω_{k,a_i}`. -/
theorem integral_superellipticForm_exact_identity
    (Γ : ComplexCycle (SuperellipticSurface hm hN ha))
    (hΓ : Γ.trace ⊆ Set.range (affineIncl hm hN ha))
    {c : ℂ} (hc_tr : c ∉ zeta '' Γ.trace) (hc_a : c ∉ Set.range a) (k : ℤ) :
    ((k : ℂ) / (m : ℂ)) * (∑ i : Fin N, (c - a i)⁻¹) *
        ComplexCycle.integral (superellipticForm hm hN ha k c) Γ -
      ComplexCycle.integral (superellipticFormSq hm hN ha k c) Γ =
    ((k : ℂ) / (m : ℂ)) * ∑ i : Fin N, (c - a i)⁻¹ *
        ComplexCycle.integral (superellipticForm hm hN ha k (a i)) Γ := by
  let g : SuperellipticSurface hm hN ha → ℂ := fun P ↦ wFun P ^ k / (zeta P - c)
  have hzero : ComplexCycle.integral (mvfderiv 𝓘(ℂ) g) Γ = 0 := Γ.integral_mvfderiv_eq_zero
    (fun P hP ↦ by
      obtain ⟨q, rfl⟩ := hΓ hP
      filter_upwards [(isOpenEmbedding_affineIncl hm hN ha).isOpen_range.mem_nhds
        (Set.mem_range_self q), (mdifferentiableAt_zeta_affineIncl q).continuousAt.eventually_ne
        (fun h ↦ hc_tr ⟨_, hP, h⟩)] with Q ⟨q', hq'⟩ hQc
      subst hq'; exact mdifferentiableAt_of_comp_chartAt_affineIncl q' (f := g)
        ((((analyticAt_wFun_comp_chartAt_affineIncl q').zpow (n := k) (by
            simp only [Function.comp_apply, chartAt_affineIncl_symm_self]
            exact wFun_ne_zero_affineIncl q')).div
          ((analyticAt_zeta_comp_chartAt_affineIncl q').sub analyticAt_const) (by
            simp only [Pi.sub_apply, Function.comp_apply, chartAt_affineIncl_symm_self]
            exact sub_ne_zero.mpr hQc)).differentiableAt))
  have hcongr : ComplexCycle.integral (mvfderiv 𝓘(ℂ) g) Γ = ComplexCycle.integral
      ((((k : ℂ) / (m : ℂ)) * ∑ i : Fin N, (c - a i)⁻¹) • superellipticForm hm hN ha k c -
        superellipticFormSq hm hN ha k c -
        ((k : ℂ) / (m : ℂ)) • ∑ i : Fin N, (c - a i)⁻¹ • superellipticForm hm hN ha k (a i)) Γ := by
    refine ComplexCycle.integral_congr fun P hP ↦ ?_; obtain ⟨q, rfl⟩ := hΓ hP
    have hqc : (q.val.1 : ℂ) ≠ c := fun h ↦ hc_tr ⟨_, hP, by rw [zeta_affineIncl, h]⟩
    rw [mvfderiv_wFun_zpow_div_sub_affineIncl q k hqc]
    have hpf : ∀ i : Fin N, (zeta (affineIncl hm hN ha q) - a i)⁻¹ •
          superellipticForm hm hN ha k c (affineIncl hm hN ha q) =
        (c - a i)⁻¹ • superellipticForm hm hN ha k c (affineIncl hm hN ha q) -
          (c - a i)⁻¹ • superellipticForm hm hN ha k (a i) (affineIncl hm hN ha q) := fun i ↦ by
      have hca : c - a i ≠ 0 := sub_ne_zero.mpr fun h ↦ hc_a ⟨i, h.symm⟩
      have hza : (q.val.1 : ℂ) - a i ≠ 0 := sub_ne_zero.mpr (by
        rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q]; exact zeta_ne_a_affineIncl q i)
      simp only [superellipticForm_apply, zeta_affineIncl, smul_smul]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hca, hza, sub_ne_zero.mpr hqc]; ring
    simp_rw [hpf, Finset.sum_sub_distrib, smul_sub, ← Finset.sum_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, div_eq_mul_inv, mul_smul]; abel
  have hhol_a : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ P ∈ Γ.trace,
      ((c - a i)⁻¹ • superellipticForm hm hN ha k (a i)).HolomorphicAt P := fun i _ P hP ↦ by
    obtain ⟨q, rfl⟩ := hΓ hP; exact (holomorphicAt_superellipticForm_affineIncl q k (by
      rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q]
      exact zeta_ne_a_affineIncl q i)).const_smul _
  have hhol_c : ∀ P ∈ Γ.trace, (superellipticForm hm hN ha k c).HolomorphicAt P := fun P hP ↦ by
    obtain ⟨q, rfl⟩ := hΓ hP; exact holomorphicAt_superellipticForm_affineIncl q k fun h ↦
      hc_tr ⟨_, hP, by rw [zeta_affineIncl, h]⟩
  rw [hcongr, ComplexCycle.integral_sub (fun P hP ↦ ((hhol_c P hP).const_smul _).sub (by
      obtain ⟨q, rfl⟩ := hΓ hP; exact holomorphicAt_superellipticFormSq_affineIncl q k fun h ↦
        hc_tr ⟨_, hP, by rw [zeta_affineIncl, h]⟩))
    (fun P hP ↦ (Finset.sum_induction (fun i ↦ (c - a i)⁻¹ • superellipticForm hm hN ha k (a i))
      (fun η : OneForm (SuperellipticSurface hm hN ha) ↦ η.HolomorphicAt P)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) (OneForm.holomorphicAt_zero P)
      (fun i hi ↦ hhol_a i hi P hP)).const_smul _),
    ComplexCycle.integral_sub (fun P hP ↦ (hhol_c P hP).const_smul _) (fun P hP ↦ by
      obtain ⟨q, rfl⟩ := hΓ hP; exact holomorphicAt_superellipticFormSq_affineIncl q k fun h ↦
        hc_tr ⟨_, hP, by rw [zeta_affineIncl, h]⟩)] at hzero
  have heq := sub_eq_zero.mp hzero; simp only [ComplexCycle.integral_const_smul] at heq
  rw [ComplexCycle.integral_sum _ _ _ hhol_a] at heq
  simpa only [ComplexCycle.integral_const_smul] using heq
end ExactIdentities

/-! ### 4. Residue and small chart circle at affine fiber points -/

section AffineResidue
private lemma forall_mem_ofChartCircle_trace {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ}
    (hr : 0 < r) (hball : closedBall (e x₀) r ⊆ e.target) {P : X → Prop}
    (h : ∀ z ∈ sphere (e x₀) r, P (e.symm z)) :
    ∀ x ∈ (ClosedCurve.ofChartCircle e he hr hball).trace, P x := by
  rintro x hx; rw [ClosedCurve.ofChartCircle_trace] at hx; rcases hx with ⟨z, hz, rfl⟩; exact h z hz
variable {m N : ℕ} {a : Fin N → ℂ} {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
private lemma exists_chartCircle_centered_zero {x₀ : SuperellipticSurface hm hN ha}
    (hx₀ : chartAt ℂ x₀ x₀ = 0) (htgt : (chartAt ℂ x₀).target = ball 0 1)
    (hrange : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      (chartAt ℂ x₀).symm z ∈ Set.range (affineIncl hm hN ha))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt_one : ρ < 1)
    {P : SuperellipticSurface hm hN ha → Prop}
    (hP : ∀ z ∈ closedBall (0 : ℂ) ρ \ {0}, P ((chartAt ℂ x₀).symm z)) :
    ∃ γ : ClosedCurve (SuperellipticSurface hm hN ha), γ.trace ⊆ Set.range (affineIncl hm hN ha) ∧
      (∀ Q ∈ γ.trace, P Q) ∧
      (∀ (k : ℤ) {c : ℂ}, (∀ q' : affineSuperelliptic m a, P (affineIncl hm hN ha q') →
        (q'.val.1 : ℂ) ≠ c) → γ.integral (superellipticForm hm hN ha k c) =
          2 * Real.pi * Complex.I * (superellipticForm hm hN ha k c).residue x₀) := by
  let e := chartAt ℂ x₀
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 (SuperellipticSurface hm hN ha) := chart_mem_maximalAtlas _
  have hball : closedBall (e x₀) ρ ⊆ e.target := by
    rw [hx₀, htgt]; exact Metric.closedBall_subset_ball hρ_lt_one
  refine ⟨ClosedCurve.ofChartCircle e he hρ_pos hball,
    forall_mem_ofChartCircle_trace he hρ_pos hball fun z hz ↦ ?_,
    forall_mem_ofChartCircle_trace (P := P) he hρ_pos hball fun z hz ↦ ?_,
    fun k c hc ↦ ClosedCurve.integral_ofChartCircle_eq_two_pi_I_mul_residue e he
      (mem_chart_source ℂ _) hρ_pos hball (meromorphicAt_superellipticForm _ k c) ?_⟩
  · rw [hx₀] at hz; exact hrange z ⟨Metric.closedBall_subset_ball hρ_lt_one
      (Metric.sphere_subset_closedBall hz),
      fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith⟩
  · rw [hx₀] at hz; exact hP z ⟨Metric.sphere_subset_closedBall hz,
      fun h0 ↦ by rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith⟩
  · rintro y ⟨z, hz, rfl⟩; rw [hx₀] at hz
    obtain ⟨q', hq'⟩ := hrange z ⟨Metric.closedBall_subset_ball hρ_lt_one hz.1, hz.2⟩
    have hPq' := hP z hz; rw [← hq'] at hPq' ⊢
    exact holomorphicAt_superellipticForm_affineIncl q' k (hc q' hPq')
/-- **Residue at a regular fiber point**: `(w ^ k / (ζ - ζ(q))) dζ` has residue `w(q) ^ k` at
`affineIncl hm hN ha q`. -/
theorem residue_superellipticForm_affineIncl (q : affineSuperelliptic m a) (k : ℤ) :
    (superellipticForm hm hN ha k (q.val.1 : ℂ)).residue (affineIncl hm hN ha q) =
      wFun (affineIncl hm hN ha q) ^ k := by
  rw [OneForm.residue_def, chartAt_affineIncl_eq, zeta_affineIncl]
  let g : ℂ → ℂ := fun z ↦ wFun ((chartAt ℂ (affineIncl hm hN ha q)).symm z) ^ k
  have hg : AnalyticAt ℂ g (q.val.1 : ℂ) := (analyticAt_wFun_comp_chartAt_affineIncl q).zpow (by
    simp only [Function.comp_apply, chartAt_affineIncl_symm_self]; exact wFun_ne_zero_affineIncl q)
  have hcongr : (superellipticForm hm hN ha k (q.val.1 : ℂ)).coeff
      (chartAt ℂ (affineIncl hm hN ha q)) =ᶠ[𝓝[≠] (q.val.1 : ℂ)]
      fun z ↦ g z / (z - (q.val.1 : ℂ)) ^ (0 + 1) := by
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ (affineIncl hm hN ha q)).open_target.mem_nhds
      (chartAt_affineIncl_target_mem q)),
      nhdsWithin_le_nhds (coeff_mvfderiv_zeta_affineIncl_eventuallyEq q)] with z hz hdz
    rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply, hdz,
      mul_one, chartAt_affineIncl_symm_zeta q hz]; simp [g]
  rw [TauCeti.Contour.residue_congr_nhdsNE hcongr,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg 0]; simp [g, chartAt_affineIncl_symm_self]
/-- Off `ζ = c`, `superellipticForm` has zero residue at `affineIncl hm hN ha q`. -/
theorem residue_superellipticForm_affineIncl_ne (q : affineSuperelliptic m a) (k : ℤ)
    {c : ℂ} (hc : (q.val.1 : ℂ) ≠ c) :
    (superellipticForm hm hN ha k c).residue (affineIncl hm hN ha q) = 0 :=
  (holomorphicAt_superellipticForm_affineIncl q k hc).residue_eq_zero
/-- **Small chart circle around an affine fiber point**: given `q` and `δ > 0`, there is a
positively oriented chart circle `γ` in the affine locus with `‖ζ(P) - ζ(q)‖ < δ` on `γ.trace`
whose integrals vanish for all `ω_{k, a_i}` and all `ω_{k, c}` with `δ ≤ ‖c - ζ(q)‖`, while
`∫_γ ω_{k, ζ(q)} = 2πi w(q) ^ k` for every `k : ℤ`. -/
theorem exists_smallCircle_affineIncl (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (q : affineSuperelliptic m a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ClosedCurve (SuperellipticSurface hm hN ha), γ.trace ⊆ Set.range (affineIncl hm hN ha) ∧
      (∀ P ∈ γ.trace, ‖zeta P - (q.val.1 : ℂ)‖ < δ) ∧ (q.val.1 : ℂ) ∉ zeta '' γ.trace ∧
      (∀ (k : ℤ) (i : Fin N), γ.integral (superellipticForm hm hN ha k (a i)) = 0) ∧
      (∀ (k : ℤ) {c : ℂ}, δ ≤ ‖c - (q.val.1 : ℂ)‖ →
        γ.integral (superellipticForm hm hN ha k c) = 0) ∧
      (∀ k : ℤ, γ.integral (superellipticForm hm hN ha k (q.val.1 : ℂ)) =
        2 * Real.pi * Complex.I * wFun (affineIncl hm hN ha q) ^ k) := by
  let e := chartAt ℂ (affineIncl hm hN ha q)
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 (SuperellipticSurface hm hN ha) := chart_mem_maximalAtlas _
  have heq : e (affineIncl hm hN ha q) = (q.val.1 : ℂ) := by
    rw [chartAt_affineIncl_eq, zeta_affineIncl]
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp e.open_target (q.val.1 : ℂ)
    (chartAt_affineIncl_target_mem q)
  let r : ℝ := min (r₀ / 2) (δ / 2); have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hδ)
  have hball : closedBall (e (affineIncl hm hN ha q)) r ⊆ e.target := by
    rw [heq]; exact (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt
      (half_lt_self hr₀))).trans hr₀_sub
  have hint_of_ne : ∀ (k : ℤ) (c : ℂ), (∀ z ∈ closedBall (q.val.1 : ℂ) r \ {(q.val.1 : ℂ)}, z ≠ c) →
      (ClosedCurve.ofChartCircle e he hr_pos hball).integral (superellipticForm hm hN ha k c) =
        2 * Real.pi * Complex.I *
          (superellipticForm hm hN ha k c).residue (affineIncl hm hN ha q) :=
    fun k c hnc ↦ ClosedCurve.integral_ofChartCircle_eq_two_pi_I_mul_residue e he
      (mem_chart_source ℂ _) hr_pos hball (meromorphicAt_superellipticForm _ k c) (by
        rintro y ⟨z, hz, rfl⟩
        obtain ⟨q', hq'⟩ := chartAt_affineIncl_symm_mem_range (hm := hm) (hN := hN) (ha := ha) q
          (hball hz.1)
        have hz_eq : (q'.val.1 : ℂ) = z := by
          rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q', hq']
          exact chartAt_affineIncl_symm_zeta q (hball hz.1)
        rw [← hq']; exact holomorphicAt_superellipticForm_affineIncl q' k
          (hz_eq ▸ hnc z (by rwa [heq] at hz)))
  have hdist : ∀ P ∈ (ClosedCurve.ofChartCircle e he hr_pos hball).trace,
      ‖zeta P - (q.val.1 : ℂ)‖ = r :=
    forall_mem_ofChartCircle_trace (P := fun Q ↦ ‖zeta Q - (q.val.1 : ℂ)‖ = r) he hr_pos hball
      fun z hz ↦ by
        have hzt := hball (Metric.sphere_subset_closedBall hz)
        rw [heq, mem_sphere_iff_norm] at hz
        dsimp only [e] at hzt ⊢
        rw [chartAt_affineIncl_symm_zeta (hm := hm) (hN := hN) (ha := ha) q hzt]; exact hz
  refine ⟨ClosedCurve.ofChartCircle e he hr_pos hball,
    forall_mem_ofChartCircle_trace he hr_pos hball fun z hz ↦
      chartAt_affineIncl_symm_mem_range q (hball (Metric.sphere_subset_closedBall hz)),
    fun P hP ↦ by
      rw [hdist P hP]; exact (min_le_right (r₀ / 2) (δ / 2)).trans_lt (half_lt_self hδ),
    fun ⟨P, hP, hPz⟩ ↦ by have h := hdist P hP; rw [hPz, sub_self, norm_zero] at h; linarith,
    fun k i ↦ ?_, fun k c hc ↦ ?_, fun k ↦ ?_⟩
  · rw [hint_of_ne k (a i) fun z hz ↦ by
      obtain ⟨q', hq'⟩ := chartAt_affineIncl_symm_mem_range (hm := hm) (hN := hN) (ha := ha) q
        (hball (heq.symm ▸ hz.1))
      have hz_eq : zeta (affineIncl hm hN ha q') = z :=
        hq' ▸ chartAt_affineIncl_symm_zeta q (hball (heq.symm ▸ hz.1))
      rw [← hz_eq]; exact zeta_ne_a_affineIncl q' i, residue_superellipticForm_affineIncl_ne q k (by
        rw [← zeta_affineIncl (hm := hm) (hN := hN) (ha := ha) q]
        exact zeta_ne_a_affineIncl q i), mul_zero]
  · rw [hint_of_ne k c fun z hz hzc ↦ by
      have hm := mem_closedBall_iff_norm.mp hz.1; rw [hzc] at hm
      linarith [(min_le_right (r₀ / 2) (δ / 2)).trans_lt (half_lt_self hδ)],
      residue_superellipticForm_affineIncl_ne q k fun h ↦ by
        rw [h, sub_self, norm_zero] at hc; linarith, mul_zero]
  · rw [hint_of_ne k (q.val.1 : ℂ) fun _ hz ↦ hz.2, residue_superellipticForm_affineIncl q k]
end AffineResidue

/-! ### 5. Exact residue and small chart circle at infinity -/

section InftyResidue
variable {m N : ℕ} {a : Fin N → ℂ}
/-- Leading nonzero prefactor in the residue of `(w ^ K / (ζ - c)) dζ` at `∞_α`. -/
def inftyResidueFactor (m N K : ℕ) (α : Fin (Nat.gcd m N)) : ℂ :=
  (-1 : ℂ) ^ (K * (N / Nat.gcd m N) / (m / Nat.gcd m N)) * (-(↑(m / Nat.gcd m N) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (α : ℂ) / (m : ℂ)))
theorem inftyResidueFactor_def (m N K : ℕ) (α : Fin (Nat.gcd m N)) :
    inftyResidueFactor m N K α = (-1 : ℂ) ^ (K * (N / Nat.gcd m N) / (m / Nat.gcd m N)) *
        (-(↑(m / Nat.gcd m N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (α : ℂ) / (m : ℂ))) := by rfl
/-- `inftyResidueFactor m N K α` is nonzero whenever `0 < m`. -/
theorem inftyResidueFactor_ne_zero (hm : 0 < m) (K : ℕ) (α : Fin (Nat.gcd m N)) :
    inftyResidueFactor m N K α ≠ 0 := by
  rw [inftyResidueFactor_def]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (m₁_pos hm N).ne'))
      (Complex.exp_ne_zero _))
/-- Polynomial factor in `c` appearing in the residue of `(w ^ K / (ζ - c)) dζ` at `∞_α`. -/
def inftyResiduePoly (m : ℕ) (a : Fin N → ℂ) (K r : ℕ) (c : ℂ) : ℂ :=
  ∑ t ∈ Finset.range (r + 1), ∑ k ∈ Finset.finAntidiagonal N (r - t), (-1 : ℂ) ^ t *
      (∏ h : Fin N, Ring.choose ((K : ℂ) / (m : ℂ)) (k h) * a h ^ (k h)) * c ^ t
theorem inftyResiduePoly_def (m : ℕ) (a : Fin N → ℂ) (K r : ℕ) (c : ℂ) :
    inftyResiduePoly m a K r c =
      ∑ t ∈ Finset.range (r + 1), ∑ k ∈ Finset.finAntidiagonal N (r - t),
        (-1 : ℂ) ^ t *
          (∏ h : Fin N, Ring.choose ((K : ℂ) / (m : ℂ)) (k h) * a h ^ (k h)) * c ^ t := by rfl
section InftyTheorems
variable {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
private lemma coeff_superellipticForm_inftyPt_eventuallyEq (K : ℕ) (α : Fin (Nat.gcd m N))
    (c : ℂ) :
    (superellipticForm hm hN ha (K : ℤ) c).coeff (chartAt ℂ (inftyPt hm hN ha α))
      =ᶠ[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦ (-(↑(m / Nat.gcd m N) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (α : ℂ) / (m : ℂ)) *
          Complex.exp ((K : ℂ) * (N : ℂ) / (m : ℂ) * Complex.log (inftyRadius a : ℂ))) *
        (((1 / (1 - c / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N))) *
          inftyBinomProd a ((K : ℂ) / (m : ℂ)) (z ^ (m / Nat.gcd m N))) /
          z ^ (K * (N / Nat.gcd m N) + 1)) := by
  let m₁ := m / Nat.gcd m N; let N₁ := N / Nat.gcd m N
  have hden0 : 1 - c / (inftyRadius a : ℂ) * (0 : ℂ) ^ m₁ ≠ 0 := by
    rw [zero_pow (m₁_pos hm N).ne', mul_zero, sub_zero]; exact one_ne_zero
  filter_upwards [coeff_mvfderiv_zeta_inftyPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha) α,
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)) self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((continuousAt_const.sub
      (continuousAt_const.mul (continuousAt_id.pow m₁))).eventually_ne hden0)] with z hdz hz hne
  rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
    chartAt_inftyPt_symm_zeta α hz, chartAt_inftyPt_symm_wFun α hz, hdz]
  have hR0 : (inftyRadius a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inftyRadius_pos a).ne'
  have hzm₁ : z ^ m₁ ≠ 0 := pow_ne_zero m₁ hz.2
  have hsub : (inftyRadius a : ℂ) / z ^ m₁ - c =
      (inftyRadius a : ℂ) / z ^ m₁ * (1 - c / (inftyRadius a : ℂ) * z ^ m₁) := by
    field_simp [hR0, hzm₁]
  have hprod : (∏ h : Fin N, Complex.exp ((1 / (m : ℂ)) *
      Complex.log (1 - a h / (inftyRadius a : ℂ) * z ^ m₁))) ^ K =
      inftyBinomProd a ((K : ℂ) / (m : ℂ)) (z ^ m₁) := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun h _ ↦ ?_
    have harg : 1 - a h / (inftyRadius a : ℂ) * z ^ m₁ =
        1 + (-(a h / (inftyRadius a : ℂ))) * z ^ m₁ := by ring
    rw [← exp_natCast_mul, harg, Complex.cpow_def_of_ne_zero
      (harg ▸ slitPlane_ne_zero (inftySlit_mem m a h (mem_ball_zero_iff.mp hz.1)))]
    congr 1; ring
  dsimp only [m₁, N₁] at hsub hprod hzm₁ hne ⊢
  rw [zpow_natCast, mul_pow, mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul,
    show (K : ℂ) * (2 * Real.pi * Complex.I * (α : ℂ) / m) =
      2 * Real.pi * Complex.I * (K : ℂ) * (α : ℂ) / (m : ℂ) by ring,
    show (K : ℂ) * ((N : ℂ) / m * Complex.log (inftyRadius a : ℂ)) =
      (K : ℂ) * (N : ℂ) / (m : ℂ) * Complex.log (inftyRadius a : ℂ) by ring,
    ← zpow_natCast, ← zpow_mul, neg_mul,
    show (↑(N / Nat.gcd m N) : ℤ) * (K : ℤ) = ↑(K * (N / Nat.gcd m N)) by
      rw [Nat.cast_mul, mul_comm],
    zpow_neg, zpow_natCast, hprod, hsub, pow_succ, pow_succ]
  set D := 1 - c / (inftyRadius a : ℂ) * z ^ (m / Nat.gcd m N); field_simp [hR0, hzm₁, hz.2, hne]
/-- **Vanishing of the residue at infinity when `m / gcd(m, N) ∤ K * (N / gcd(m, N))`**. -/
theorem residue_superellipticForm_inftyPt_of_not_dvd (K : ℕ) (α : Fin (Nat.gcd m N)) (c : ℂ)
    (hdvd : ¬ (m / Nat.gcd m N) ∣ K * (N / Nat.gcd m N)) :
    (superellipticForm hm hN ha (K : ℤ) c).residue (inftyPt hm hN ha α) = 0 := by
  rw [OneForm.residue_def, chartAt_inftyPt_apply_center]
  have hG : AnalyticAt ℂ (fun u ↦ (1 / (1 - c / (inftyRadius a : ℂ) * u)) *
      inftyBinomProd a ((K : ℂ) / (m : ℂ)) u) 0 :=
    (analyticAt_one_div_one_sub_mul _).mul
      (Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_one_add_mul_cpow _ _)
  rw [TauCeti.Contour.residue_congr_nhdsNE
      (coeff_superellipticForm_inftyPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha) K α c),
    TauCeti.Contour.residue_const_mul,
    residue_comp_pow_div_pow_zero hG (m₁_pos hm N) (K * (N / Nat.gcd m N))]; simp [hdvd]
/-- **Exact residue formula at `∞_α` when `m / gcd(m, N) ∣ K * (N / gcd(m, N))`**. -/
theorem residue_superellipticForm_inftyPt_of_dvd (K : ℕ) (α : Fin (Nat.gcd m N)) (c : ℂ)
    (hdvd : (m / Nat.gcd m N) ∣ K * (N / Nat.gcd m N)) :
    (superellipticForm hm hN ha (K : ℤ) c).residue (inftyPt hm hN ha α) =
      inftyResidueFactor m N K α *
        inftyResiduePoly m a K (K * (N / Nat.gcd m N) / (m / Nat.gcd m N)) c := by
  rw [OneForm.residue_def, chartAt_inftyPt_apply_center]
  let m₁ := m / Nat.gcd m N; let N₁ := N / Nat.gcd m N; let r := K * N₁ / m₁
  let R : ℂ := (inftyRadius a : ℂ); have hR0 : R ≠ 0 := ofReal_ne_zero.mpr (inftyRadius_pos a).ne'
  let f₀ : ℂ → ℂ := fun u ↦ 1 / (1 - c / R * u)
  let fP : ℂ → ℂ := inftyBinomProd a ((K : ℂ) / (m : ℂ))
  have hf₀ : AnalyticAt ℂ f₀ 0 := analyticAt_one_div_one_sub_mul (c / R)
  have hfP : AnalyticAt ℂ fP 0 :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_one_add_mul_cpow _ _
  rw [TauCeti.Contour.residue_congr_nhdsNE
      (coeff_superellipticForm_inftyPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha) K α c),
    TauCeti.Contour.residue_const_mul,
    show (fun z : ℂ ↦ ((1 / (1 - c / R * z ^ m₁)) * fP (z ^ m₁)) / z ^ (K * N₁ + 1)) =
      fun z ↦ (f₀ * fP) (z ^ m₁) / z ^ (K * N₁ + 1) from rfl,
    residue_comp_pow_div_pow_zero (hf₀.mul hfP) (m₁_pos hm N) (K * N₁)]
  dsimp only [N₁]; simp only [hdvd, ↓reduceIte]
  have hKN_eq : (K : ℂ) * (N : ℂ) / (m : ℂ) = (r : ℂ) := by
    have hmul1 : (m : ℂ) * (N₁ : ℂ) = (m₁ : ℂ) * (N : ℂ) := by exact_mod_cast m_mul_N₁_eq m N
    have hmul2 : (m₁ : ℂ) * (r : ℂ) = (K : ℂ) * (N₁ : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hm.ne')]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (m₁_pos hm N).ne')
      (by linear_combination (K : ℂ) * (-hmul1) + (m : ℂ) * (-hmul2))
  have hcoeff_G : PowerSeries.coeff r (TauCeti.taylorSeries (f₀ * fP) 0) =
      ((-1 : ℂ) ^ r / R ^ r) * inftyResiduePoly m a K r c := by
    rw [TauCeti.taylorSeries_mul hf₀ hfP, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun t j ↦ PowerSeries.coeff t (TauCeti.taylorSeries f₀ 0) *
          PowerSeries.coeff j (TauCeti.taylorSeries fP 0)), inftyResiduePoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    dsimp only [fP]; unfold inftyBinomProd; rw [coeff_taylorSeries_one_div_one_sub_mul (c / R) t,
      taylorSeries_finset_prod Finset.univ fun _ _ ↦ analyticAt_one_add_mul_cpow _ _,
      coeff_finset_prod_powerSeries, piAntidiag_univ_eq_finAntidiagonal, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hterm (h : Fin N) : PowerSeries.coeff (k h) (TauCeti.taylorSeries (fun z ↦
          (1 + -(a h / R) * z) ^ ((K : ℂ) / (m : ℂ))) 0) =
        ((-1 : ℂ) ^ (k h) / R ^ (k h)) * (Ring.choose ((K : ℂ) / (m : ℂ)) (k h) * a h ^ (k h)) := by
      rw [coeff_taylorSeries_one_add_mul_cpow, neg_eq_neg_one_mul, mul_pow, div_pow]; ring
    rw [Finset.prod_congr rfl fun h _ ↦ hterm h, Finset.prod_mul_distrib, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.mem_finAntidiagonal.mp hk,
      ← show (-1 : ℂ) ^ r * (-1 : ℂ) ^ t = (-1 : ℂ) ^ (r - t) by
        rw [← pow_add, show r + t = (r - t) + 2 * t by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one],
      ← show R ^ t * R ^ (r - t) = R ^ r by rw [← pow_add, Nat.add_sub_of_le htr]]; ring
  change (-(m₁ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (K : ℂ) * (α : ℂ) / (m : ℂ)) *
      Complex.exp ((K : ℂ) * (N : ℂ) / (m : ℂ) * Complex.log R)) *
      PowerSeries.coeff r (TauCeti.taylorSeries (f₀ * fP) 0) = _
  rw [hKN_eq, exp_natCast_mul, Complex.exp_log hR0, hcoeff_G, inftyResidueFactor_def]
  dsimp only [m₁, N₁, r]; field_simp [pow_ne_zero r hR0]
/-- **Uniform small chart circle around `∞_α`**: for any `M : ℝ`, there exists a chart circle `γ`
around `inftyPt hm hN ha α` in the affine locus with `M < ‖ζ(P)‖` on `γ.trace`, such that for
every integer `k` and every `c` with `‖c‖ ≤ M`,
`∫_γ ω_{k,c} = 2πi Res_{∞_α}(ω_{k,c})`. -/
theorem exists_smallCircle_inftyPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (α : Fin (Nat.gcd m N)) (M : ℝ) :
    ∃ γ : ClosedCurve (SuperellipticSurface hm hN ha), γ.trace ⊆ Set.range (affineIncl hm hN ha) ∧
      (∀ P ∈ γ.trace, M < ‖zeta P‖) ∧
      (∀ (k : ℤ) {c : ℂ}, ‖c‖ ≤ M → γ.integral (superellipticForm hm hN ha k c) =
          2 * Real.pi * Complex.I *
            (superellipticForm hm hN ha k c).residue (inftyPt hm hN ha α)) := by
  let m₁ := m / Nat.gcd m N; have hm₁ : 0 < m₁ := m₁_pos hm N
  let R := inftyRadius a; have hR_pos : 0 < R := inftyRadius_pos a
  let ρ : ℝ := min (1 / 2) (R / (2 * (max M 0 + R)))
  have hρ_lt_one : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨γ, htr, hP, hint⟩ := exists_chartCircle_centered_zero (hm := hm) (hN := hN) (ha := ha)
    (chartAt_inftyPt_apply_center hm hN ha α) (chartAt_inftyPt_target hm hN ha α)
    (fun _ hz ↦ chartAt_inftyPt_symm_mem_range α hz)
    (lt_min (by norm_num) (div_pos hR_pos (by positivity))) hρ_lt_one
    (P := fun Q ↦ M < ‖zeta Q‖) (fun z hz ↦ by
      rw [chartAt_inftyPt_symm_zeta α ⟨Metric.closedBall_subset_ball hρ_lt_one hz.1, hz.2⟩,
        norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, norm_pow]
      have hz_le : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz.1
      have h1 := mul_le_mul_of_nonneg_left
        ((pow_le_of_le_one (norm_nonneg z) (hz_le.trans hρ_lt_one.le) hm₁.ne').trans
          (hz_le.trans (min_le_right _ _))) (show 0 ≤ max M 0 + R by positivity)
      have h2 : (max M 0 + R) * (R / (2 * (max M 0 + R))) = R / 2 := by
        have hpos : max M 0 + R ≠ 0 := by positivity
        field_simp [hpos]
      linarith [le_max_left M 0, (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hz.2) m₁)).mpr
        (by linarith : (max M 0 + R) * ‖z‖ ^ m₁ < R)])
  exact ⟨γ, htr, hP, fun k c hc ↦ hint k fun q' hPq' ↦ by
    rw [zeta_affineIncl] at hPq'; intro h; rw [h] at hPq'; linarith⟩

end InftyTheorems

end InftyResidue

/-! ### 6. Exact residue and small chart circle at finite branch points -/

section FiniteBranchResidue

variable {m N : ℕ} {a : Fin N → ℂ}

/-- Explicit rational sum giving the residue of `(w ^ (-(q * m)) / (ζ - c)) dζ` at `P_{a_ν}`
when `c ≠ a ν`. -/
def finiteResidueNeSum (m : ℕ) (a : Fin N → ℂ) (ν : Fin N) (q : ℕ) (c : ℂ) : ℂ :=
  (m : ℂ) * ∑ k ∈ Finset.finAntidiagonal N (q - 1), ((-1 : ℂ) ^ (k ν) / (a ν - c) ^ (k ν + 1)) *
      ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h + q))
theorem finiteResidueNeSum_def (m : ℕ) (a : Fin N → ℂ) (ν : Fin N) (q : ℕ) (c : ℂ) :
    finiteResidueNeSum m a ν q c = (m : ℂ) * ∑ k ∈ Finset.finAntidiagonal N (q - 1),
        ((-1 : ℂ) ^ (k ν) / (a ν - c) ^ (k ν + 1)) *
          ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h + q)) := by
  rfl

/-- Explicit rational sum giving the residue of `(w ^ (-(q * m)) / (ζ - a_ν)) dζ` at `P_{a_ν}`. -/
def finiteResidueEqSum (m : ℕ) (a : Fin N → ℂ) (ν : Fin N) (q : ℕ) : ℂ :=
  (m : ℂ) * ∑ k ∈ Finset.piAntidiag (Finset.univ.erase ν) q,
    ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h + q))
theorem finiteResidueEqSum_def (m : ℕ) (a : Fin N → ℂ) (ν : Fin N) (q : ℕ) :
    finiteResidueEqSum m a ν q = (m : ℂ) * ∑ k ∈ Finset.piAntidiag (Finset.univ.erase ν) q,
        ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h + q)) := by
  rfl

section FiniteBranchTheorems

variable {hm : 0 < m} {hN : 0 < N} {ha : Function.Injective a}
private lemma finiteBranch_wFun_neg_pow (K : ℕ) (ν : Fin N) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 \ {0}) :
    wFun ((chartAt ℂ (finiteBranchPt hm hN ha ν)).symm z) ^ (-(K : ℤ)) =
      (z ^ K)⁻¹ * (finiteBranchCoeff hm ha ν ^ K)⁻¹ *
        finiteBinomProd ha ν (-(K : ℂ) / (m : ℂ)) (z ^ m) := by
  rw [chartAt_finiteBranchPt_symm_wFun ν hz.1, zpow_neg, zpow_natCast, mul_pow, mul_pow,
    mul_inv, mul_inv, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  congr 1; refine Finset.prod_congr rfl fun h hh ↦ ?_
  have hslit := finiteSlit_mem hm ha ν h (Finset.ne_of_mem_erase hh) (mem_ball_zero_iff.mp hz.1)
  have harg : 1 + (finiteRadius ha : ℂ) * z ^ m / (a ν - a h) =
      1 + ((finiteRadius ha : ℂ) / (a ν - a h)) * z ^ m := by ring
  rw [← exp_natCast_mul, ← Complex.exp_neg, harg,
    Complex.cpow_def_of_ne_zero (harg ▸ slitPlane_ne_zero hslit)]; congr 1; ring
private lemma coeff_superellipticForm_finiteBranchPt_eq_eventuallyEq (K : ℕ) (ν : Fin N) :
    (superellipticForm hm hN ha (-(K : ℤ)) (a ν)).coeff
        (chartAt ℂ (finiteBranchPt hm hN ha ν)) =ᶠ[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦
      ((m : ℂ) * (finiteBranchCoeff hm ha ν ^ K)⁻¹) *
        (finiteBinomProd ha ν (-(K : ℂ) / (m : ℂ)) (z ^ m) / z ^ (K + 1)) := by
  filter_upwards [coeff_mvfderiv_zeta_finiteBranchPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
    ν, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)) self_mem_nhdsWithin]
    with z hdz hz
  rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
    chartAt_finiteBranchPt_symm_zeta ν hz.1, add_sub_cancel_left,
    finiteBranch_wFun_neg_pow K ν hz, hdz]
  have hr0 : (finiteRadius ha : ℂ) ≠ 0 := ofReal_ne_zero.mpr (finiteRadius_pos ha).ne'
  have hzm : z ^ m = z ^ (m - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hm]
  set P := finiteBinomProd ha ν (-(K : ℂ) / (m : ℂ)) (z ^ m)
  rw [hzm, pow_succ]; field_simp [hr0, hz.2, pow_ne_zero (m - 1) hz.2, pow_ne_zero K hz.2]
private lemma coeff_superellipticForm_finiteBranchPt_ne_eventuallyEq {K : ℕ} (hmK : m ≤ K)
    (ν : Fin N) {c : ℂ} (hc : c ≠ a ν) :
    (superellipticForm hm hN ha (-(K : ℤ)) c).coeff
        (chartAt ℂ (finiteBranchPt hm hN ha ν)) =ᶠ[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦
      ((m : ℂ) * (finiteRadius ha : ℂ) * (finiteBranchCoeff hm ha ν ^ K)⁻¹) *
        (((1 / ((a ν - c) + (finiteRadius ha : ℂ) * z ^ m)) *
          finiteBinomProd ha ν (-(K : ℂ) / (m : ℂ)) (z ^ m)) / z ^ ((K - m) + 1)) := by
  have hden0 : a ν - c + (finiteRadius ha : ℂ) * (0 : ℂ) ^ m ≠ 0 := by
    rw [zero_pow hm.ne', mul_zero, add_zero]; exact sub_ne_zero.mpr (Ne.symm hc)
  filter_upwards [coeff_mvfderiv_zeta_finiteBranchPt_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
    ν, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)) self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((continuousAt_const.add
      (continuousAt_const.mul (continuousAt_id.pow m))).eventually_ne hden0)] with z hdz hz hne
  rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
    chartAt_finiteBranchPt_symm_zeta ν hz.1, finiteBranch_wFun_neg_pow K ν hz, hdz]
  have hzK : z ^ K = z ^ (m - 1) * z ^ ((K - m) + 1) := by rw [← pow_add]; congr 1; omega
  rw [show a ν + (finiteRadius ha : ℂ) * z ^ m - c = a ν - c + (finiteRadius ha : ℂ) * z ^ m by
    ring, hzK]
  set D := a ν - c + (finiteRadius ha : ℂ) * z ^ m
  field_simp [hne, pow_ne_zero (m - 1) hz.2, pow_ne_zero ((K - m) + 1) hz.2]
private lemma finiteBranchCoeff_pow_qm_inv (hm : 0 < m) (ha : Function.Injective a)
    (ν : Fin N) (q : ℕ) :
    (finiteBranchCoeff hm ha ν ^ (q * m))⁻¹ =
      ((finiteRadius ha : ℂ) ^ q)⁻¹ * (∏ h ∈ Finset.univ.erase ν, (a ν - a h) ^ q)⁻¹ := by
  rw [mul_comm q m, pow_mul, finiteBranchCoeff_pow_m hm ha ν, mul_pow, Finset.prod_pow, mul_inv]
private lemma finiteBranch_prod_merge (a : Fin N → ℂ) (ν : Fin N) (q : ℕ) (k : Fin N → ℕ) :
    (∏ h ∈ Finset.univ.erase ν, (a ν - a h) ^ q)⁻¹ *
      ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h)) =
      ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h + q)) := by
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun h _ ↦ by rw [pow_add]; ring
private lemma neg_mul_div_self {m : ℕ} (hm : 0 < m) (q : ℕ) :
    -(↑(q * m) : ℂ) / (m : ℂ) = -(q : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; push_cast; field_simp [hm0]
private lemma inv_pow_mul_pow_mul {r : ℂ} (hr : r ≠ 0) (q : ℕ) (A B : ℂ) :
    (r ^ q)⁻¹ * A * (r ^ q * B) = A * B := by
  rw [← mul_assoc, mul_comm ((r ^ q)⁻¹ * A), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero q hr),
    one_mul]

/-- **Vanishing of the residue at a finite branch point when `m ∤ K`**. -/
theorem residue_superellipticForm_finiteBranchPt_of_not_dvd (K : ℕ) (ν : Fin N) (c : ℂ)
    (hdvd : ¬ m ∣ K) :
    (superellipticForm hm hN ha (-(K : ℤ)) c).residue (finiteBranchPt hm hN ha ν) = 0 := by
  rw [OneForm.residue_def, chartAt_finiteBranchPt_apply_center]
  by_cases hc : c = a ν
  · subst hc
    have hG : AnalyticAt ℂ (finiteBinomProd ha ν (-(K : ℂ) / (m : ℂ))) 0 :=
      Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_one_add_mul_cpow _ _
    rw [TauCeti.Contour.residue_congr_nhdsNE
        (coeff_superellipticForm_finiteBranchPt_eq_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
          K ν), TauCeti.Contour.residue_const_mul, residue_comp_pow_div_pow_zero hG hm K]
    simp [hdvd]
  · by_cases hmK : m ≤ K
    · have hndvd : ¬ m ∣ K - m := fun ⟨t, ht⟩ ↦
        hdvd ⟨t + 1, by rw [mul_add, mul_one, ← ht, Nat.sub_add_cancel hmK]⟩
      have hG : AnalyticAt ℂ (fun u ↦ (1 / ((a ν - c) + (finiteRadius ha : ℂ) * u)) *
          finiteBinomProd ha ν (-(K : ℂ) / (m : ℂ)) u) 0 :=
        (analyticAt_one_div_add_mul (sub_ne_zero.mpr (Ne.symm hc)) _).mul
          (Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_one_add_mul_cpow _ _)
      rw [TauCeti.Contour.residue_congr_nhdsNE
          (coeff_superellipticForm_finiteBranchPt_ne_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
            hmK ν hc), TauCeti.Contour.residue_const_mul,
        residue_comp_pow_div_pow_zero hG hm (K - m)]; simp [hndvd]
    · have hKm : K < m := lt_of_not_ge hmK
      have hden0 : a ν - c + (finiteRadius ha : ℂ) * (0 : ℂ) ^ m ≠ 0 := by
        rw [zero_pow hm.ne', mul_zero, add_zero]; exact sub_ne_zero.mpr (Ne.symm hc)
      let g : ℂ → ℂ := fun z ↦ (m : ℂ) * (finiteRadius ha : ℂ) *
        (finiteBranchCoeff hm ha ν ^ K)⁻¹ * z ^ (m - 1 - K) *
        (1 / ((a ν - c) + (finiteRadius ha : ℂ) * z ^ m)) *
        finiteBinomProd ha ν (-(K : ℂ) / (m : ℂ)) (z ^ m)
      have hzm : AnalyticAt ℂ (fun z : ℂ ↦ z ^ m) 0 := (analyticAt_id (𝕜 := ℂ) (z := 0)).pow m
      have hg : AnalyticAt ℂ g 0 := ((analyticAt_const.mul (analyticAt_id.pow (m - 1 - K))).mul
          ((analyticAt_one_div_add_mul (sub_ne_zero.mpr (Ne.symm hc))
            (finiteRadius ha : ℂ)).comp_of_eq hzm (zero_pow hm.ne'))).mul
          (Finset.analyticAt_fun_prod _ fun _ _ ↦
            (analyticAt_one_add_mul_cpow _ _).comp_of_eq hzm (zero_pow hm.ne'))
      have hcongr : (superellipticForm hm hN ha (-(K : ℤ)) c).coeff
          (chartAt ℂ (finiteBranchPt hm hN ha ν)) =ᶠ[𝓝[≠] (0 : ℂ)] g := by
        filter_upwards [coeff_mvfderiv_zeta_finiteBranchPt_eventuallyEq (hm := hm) (hN := hN)
          (ha := ha) ν, inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos))
          self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuousAt_const.add
          (continuousAt_const.mul (continuousAt_id.pow m))).eventually_ne hden0)] with z hdz hz hne
        rw [superellipticForm_def, OneForm.coeff_smul, Pi.mul_apply, Function.comp_apply,
          chartAt_finiteBranchPt_symm_zeta ν hz.1, finiteBranch_wFun_neg_pow K ν hz, hdz]
        have hpow : z ^ (m - 1) = z ^ K * z ^ (m - 1 - K) := by rw [← pow_add]; congr 1; omega
        dsimp only [g]
        rw [show a ν + (finiteRadius ha : ℂ) * z ^ m - c = a ν - c + (finiteRadius ha : ℂ) * z ^ m
          by ring, hpow]; field_simp [pow_ne_zero K hz.2, hne]
      rw [TauCeti.Contour.residue_congr_nhdsNE hcongr]
      exact TauCeti.Contour.residue_eq_zero_of_analyticAt hg

/-- **Exact residue formula at `P_{a_ν}` for `k = -(q * m)` (`q > 0`) when `c ≠ a ν`**. -/
theorem residue_superellipticForm_finiteBranchPt_ne (q : ℕ) (hq : 0 < q) (ν : Fin N)
    {c : ℂ} (hc : c ≠ a ν) :
    (superellipticForm hm hN ha (-(↑(q * m) : ℤ)) c).residue (finiteBranchPt hm hN ha ν) =
      finiteResidueNeSum m a ν q c := by
  rw [OneForm.residue_def, chartAt_finiteBranchPt_apply_center]
  let rC : ℂ := (finiteRadius ha : ℂ)
  have hr0 : rC ≠ 0 := ofReal_ne_zero.mpr (finiteRadius_pos ha).ne'
  have hsub_eq : q * m - m = m * (q - 1) := by
    rw [show q * m - m = q * m - 1 * m by rw [one_mul], ← Nat.sub_mul, mul_comm]
  have hdvd' : m ∣ q * m - m := ⟨q - 1, hsub_eq⟩
  let F : Fin N → ℂ → ℂ := fun i u ↦
    if i = ν then 1 / ((a ν - c) + rC * u) else (1 + (rC / (a ν - a i)) * u) ^ (-(q : ℂ))
  have hF_ana : ∀ i ∈ (Finset.univ : Finset (Fin N)), AnalyticAt ℂ (F i) 0 := fun i _ ↦ by
    by_cases hi : i = ν
    · simp only [F, hi, ↓reduceIte]
      exact analyticAt_one_div_add_mul (sub_ne_zero.mpr (Ne.symm hc)) rC
    · simp only [F, hi, ↓reduceIte]; exact analyticAt_one_add_mul_cpow _ _
  have hG_eq : (fun u ↦ ∏ i : Fin N, F i u) = fun u ↦ (1 / ((a ν - c) + rC * u)) *
      finiteBinomProd ha ν (-(↑(q * m) : ℂ) / (m : ℂ)) u := by
    ext u; dsimp only [finiteBinomProd]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ F i u) (Finset.mem_univ ν)]
    simp only [F, ↓reduceIte, neg_mul_div_self hm q]; congr 1
    exact Finset.prod_congr rfl fun h hh ↦ by simp only [Finset.ne_of_mem_erase hh, ↓reduceIte, rC]
  rw [TauCeti.Contour.residue_congr_nhdsNE
      (coeff_superellipticForm_finiteBranchPt_ne_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
        (Nat.le_mul_of_pos_left m hq) ν hc), TauCeti.Contour.residue_const_mul,
    show (fun z : ℂ ↦ ((1 / ((a ν - c) + rC * z ^ m)) *
        finiteBinomProd ha ν (-(↑(q * m) : ℂ) / (m : ℂ)) (z ^ m)) / z ^ ((q * m - m) + 1)) =
      fun z ↦ (fun u ↦ ∏ i : Fin N, F i u) (z ^ m) / z ^ ((q * m - m) + 1) by ext z; rw [hG_eq],
    residue_comp_pow_div_pow_zero (Finset.analyticAt_fun_prod _ hF_ana) hm (q * m - m)]
  simp only [hdvd', ↓reduceIte]
  rw [hsub_eq, Nat.mul_div_cancel_left _ hm, taylorSeries_finset_prod Finset.univ hF_ana,
    coeff_finset_prod_powerSeries, piAntidiag_univ_eq_finAntidiagonal,
    finiteBranchCoeff_pow_qm_inv hm ha ν q, finiteResidueNeSum_def, mul_assoc (m : ℂ),
    mul_assoc (m : ℂ), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i ↦ PowerSeries.coeff (k i) (TauCeti.taylorSeries (F i) 0)) (Finset.mem_univ ν)]
  have hν_coeff : PowerSeries.coeff (k ν) (TauCeti.taylorSeries (F ν) 0) =
      rC ^ (k ν) * ((-1 : ℂ) ^ (k ν) / (a ν - c) ^ (k ν + 1)) := by
    simp only [F, ↓reduceIte]
    rw [coeff_taylorSeries_one_div_add_mul (A := a ν - c) (sub_ne_zero.mpr (Ne.symm hc)) rC (k ν)]
    ring
  have hrest_coeff : ∏ h ∈ Finset.univ.erase ν, PowerSeries.coeff (k h)
      (TauCeti.taylorSeries (F h) 0) = (∏ h ∈ Finset.univ.erase ν, rC ^ (k h)) *
        ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun h hh ↦ ?_
    simp only [F, Finset.ne_of_mem_erase hh, ↓reduceIte]
    rw [coeff_taylorSeries_one_add_mul_cpow, div_pow]; ring
  have hr_sum : rC * (rC ^ (k ν) * ∏ h ∈ Finset.univ.erase ν, rC ^ (k h)) = rC ^ q := by
    rw [Finset.mul_prod_erase Finset.univ (fun i : Fin N ↦ rC ^ (k i)) (Finset.mem_univ ν),
      Finset.prod_pow_eq_pow_sum, Finset.mem_finAntidiagonal.mp hk, ← pow_succ',
      Nat.sub_add_cancel hq]
  rw [hν_coeff, hrest_coeff, ← finiteBranch_prod_merge a ν q k,
    show rC * ((rC ^ q)⁻¹ * (∏ h ∈ Finset.univ.erase ν, (a ν - a h) ^ q)⁻¹) *
        (rC ^ (k ν) * ((-1 : ℂ) ^ (k ν) / (a ν - c) ^ (k ν + 1)) *
          ((∏ h ∈ Finset.univ.erase ν, rC ^ (k h)) *
            ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h)))) =
      (rC ^ q)⁻¹ * ((∏ h ∈ Finset.univ.erase ν, (a ν - a h) ^ q)⁻¹ *
          ((-1 : ℂ) ^ (k ν) / (a ν - c) ^ (k ν + 1))) *
        ((rC * (rC ^ (k ν) * ∏ h ∈ Finset.univ.erase ν, rC ^ (k h))) *
          ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h))) by
      ring, hr_sum, inv_pow_mul_pow_mul hr0 q _ _]; ring

/-- **Exact residue formula at `P_{a_ν}` for `k = -(q * m)` when `c = a ν`**. -/
theorem residue_superellipticForm_finiteBranchPt_eq (q : ℕ) (ν : Fin N) :
    (superellipticForm hm hN ha (-(↑(q * m) : ℤ)) (a ν)).residue (finiteBranchPt hm hN ha ν) =
      finiteResidueEqSum m a ν q := by
  rw [OneForm.residue_def, chartAt_finiteBranchPt_apply_center]
  let rC : ℂ := (finiteRadius ha : ℂ)
  have hr0 : rC ≠ 0 := ofReal_ne_zero.mpr (finiteRadius_pos ha).ne'
  have hdvd' : m ∣ q * m := ⟨q, mul_comm q m⟩
  let F : Fin N → ℂ → ℂ := fun h u ↦ (1 + (rC / (a ν - a h)) * u) ^ (-(q : ℂ))
  have hF_ana : ∀ h ∈ Finset.univ.erase ν, AnalyticAt ℂ (F h) 0 := fun _ _ ↦
    analyticAt_one_add_mul_cpow _ _
  rw [TauCeti.Contour.residue_congr_nhdsNE
      (coeff_superellipticForm_finiteBranchPt_eq_eventuallyEq (hm := hm) (hN := hN) (ha := ha)
        (q * m) ν), TauCeti.Contour.residue_const_mul,
    show (fun z : ℂ ↦ finiteBinomProd ha ν (-(↑(q * m) : ℂ) / (m : ℂ)) (z ^ m) / z ^ (q * m + 1)) =
      fun z ↦ (fun u ↦ ∏ h ∈ Finset.univ.erase ν, F h u) (z ^ m) / z ^ (q * m + 1) by
      ext z; simp only [F, finiteBinomProd, neg_mul_div_self hm q, rC],
    residue_comp_pow_div_pow_zero (Finset.analyticAt_fun_prod _ hF_ana) hm (q * m)]
  simp only [hdvd', ↓reduceIte]
  rw [Nat.mul_div_cancel q hm, taylorSeries_finset_prod (Finset.univ.erase ν) hF_ana,
    coeff_finset_prod_powerSeries, finiteBranchCoeff_pow_qm_inv hm ha ν q, finiteResidueEqSum_def,
    mul_assoc (m : ℂ), Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hrq : ∏ h ∈ Finset.univ.erase ν, rC ^ (k h) = rC ^ q := by
    rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.mp hk).1]
  have hrest_coeff : ∏ h ∈ Finset.univ.erase ν, PowerSeries.coeff (k h)
      (TauCeti.taylorSeries (F h) 0) =
      rC ^ q * ∏ h ∈ Finset.univ.erase ν, (Ring.choose (-(q : ℂ)) (k h) / (a ν - a h) ^ (k h)) := by
    rw [← hrq, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun h _ ↦ ?_
    simp only [F]; rw [coeff_taylorSeries_one_add_mul_cpow, div_pow]; ring
  rw [hrest_coeff, ← finiteBranch_prod_merge a ν q k, inv_pow_mul_pow_mul hr0 q]

/-- **Uniform small chart circle around `P_{a_ν}`**: given `δ > 0`, there exists a chart circle
`γ` around `finiteBranchPt hm hN ha ν` in the affine locus with `‖ζ(P) - a_ν‖ < δ` on `γ.trace`,
such that for every integer `k` and every `c` with `c = a ν ∨ δ ≤ ‖c - a ν‖`,
`∫_γ ω_{k,c} = 2πi Res_{P_{a_ν}}(ω_{k,c})`. -/
theorem exists_smallCircle_finiteBranchPt (hm : 0 < m) (hN : 0 < N) (ha : Function.Injective a)
    (ν : Fin N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ClosedCurve (SuperellipticSurface hm hN ha), γ.trace ⊆ Set.range (affineIncl hm hN ha) ∧
      (∀ P ∈ γ.trace, ‖zeta P - a ν‖ < δ) ∧ (∀ (k : ℤ) {c : ℂ}, (c = a ν ∨ δ ≤ ‖c - a ν‖) →
        γ.integral (superellipticForm hm hN ha k c) = 2 * Real.pi * Complex.I *
            (superellipticForm hm hN ha k c).residue (finiteBranchPt hm hN ha ν)) := by
  let r := finiteRadius ha; have hr_pos : 0 < r := finiteRadius_pos ha
  let ρ : ℝ := min (1 / 2) (δ / (2 * r))
  have hρ_lt_one : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨γ, htr, hP, hint⟩ := exists_chartCircle_centered_zero (hm := hm) (hN := hN) (ha := ha)
    (chartAt_finiteBranchPt_apply_center hm hN ha ν) (chartAt_finiteBranchPt_target hm hN ha ν)
    (fun _ hz ↦ chartAt_finiteBranchPt_symm_mem_range ν hz)
    (lt_min (by norm_num) (div_pos hδ (by positivity))) hρ_lt_one
    (P := fun Q ↦ ‖zeta Q - a ν‖ < δ) (fun z hz ↦ by
      rw [chartAt_finiteBranchPt_symm_zeta ν (Metric.closedBall_subset_ball hρ_lt_one hz.1),
        add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_pow]
      have hz_le : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp hz.1
      have hmul := mul_le_mul_of_nonneg_left
        ((pow_le_of_le_one (norm_nonneg z) (hz_le.trans hρ_lt_one.le) hm.ne').trans
          (hz_le.trans (min_le_right _ _))) hr_pos.le
      have hsimp : r * (δ / (2 * r)) = δ / 2 := by field_simp [hr_pos.ne']
      linarith)
  exact ⟨γ, htr, hP, fun k c hc ↦ hint k fun q' hPq' ↦ by
    rcases hc with rfl | hδc
    · simpa [zeta_affineIncl] using zeta_ne_a_affineIncl (hm := hm) (hN := hN) (ha := ha) q' ν
    · rw [zeta_affineIncl] at hPq'; intro h; rw [h] at hPq'; linarith⟩

end FiniteBranchTheorems

end FiniteBranchResidue

end RiemannSurface

end
