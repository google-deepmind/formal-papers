module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WilsonAlgebra
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WilsonContour
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GammaPairResidues
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Rectangle Contour Residue Evaluation for the Complex de Branges--Wilson Integrand

This module evaluates the real-line integral of the regularized complex de Branges--Wilson
integrand `Complex.deBrangesWilsonIntegrandPos` as the limit of its lower-half-plane simple-pole
residue sums over expanding plain rectangles, under standard Lean axioms.

## Main declarations

* `Complex.meromorphicAt_deBrangesWilsonIntegrandPos_pole`: meromorphicity of
  `z ↦ deBrangesWilsonIntegrandPos c u y z` at every lower-half-plane simple pole
  `c k - (m + mt) * I` (`(m : ℤ) - (mt : ℤ) = u k - y`) when `(c j).im < 0` and the real parts
  `(c j).re` are pairwise distinct.
* `Complex.residue_deBrangesWilsonIntegrandPos_pole`: exact residue identification
  `-2 * π * I * residue (deBrangesWilsonIntegrandPos c u y) (c k - (m + mt) * I) =
  wilsonPoleTerm c u k m mt`.
* `Complex.tendsto_sum_wilsonPoleTerm_eq_integral`: convergence of the four-family finite
  residue sums up to height `2 * N` to `∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)` on
  the generic box `‖c k - ((2 * k + 1) - (1 / 8) * I)‖ < 1 / 16`.
* `Complex.exists_wilsonRectangle_box_params`: non-vacuity witness for the box condition.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Topology Set MeasureTheory
open scoped Real

/-! ### Section 1: Box Geometry and Pole-Lattice Helpers -/

section BoxAndPoles

private lemma box_re_bounds {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (k : Fin 4) :
    2 * (k : ℝ) + 15 / 16 < (c k).re ∧ (c k).re < 2 * (k : ℝ) + 17 / 16 := by
  have h1 := lt_of_le_of_lt (abs_re_le_norm _) (hc k)
  have hre : (c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)).re =
      (c k).re - (2 * (k : ℝ) + 1) := by
    simp [sub_re, add_re, mul_re, natCast_re]
  rw [hre, abs_lt] at h1
  constructor <;> linarith

private lemma box_im_bounds {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (k : Fin 4) :
    -3 / 16 < (c k).im ∧ (c k).im < -1 / 16 := by
  have h1 := lt_of_le_of_lt (abs_im_le_norm _) (hc k)
  have him : (c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)).im =
      (c k).im + 1 / 8 := by
    simp [sub_im, add_im, mul_im, natCast_im]
  rw [him, abs_lt] at h1
  constructor <;> linarith

private lemma box_re_lt_eight {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (k : Fin 4) :
    0 < (c k).re ∧ (c k).re < 8 := by
  have h := box_re_bounds hc k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor <;> linarith

private lemma box_re_ne {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    {j k : Fin 4} (hjk : j ≠ k) :
    (c j).re ≠ (c k).re := by
  have hj := box_re_bounds hc j
  have hk := box_re_bounds hc k
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
    linarith
  · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
    linarith

private lemma box_sum_im_bounds {c : Fin 4 → ℂ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) :
    -3 / 4 < ∑ k : Fin 4, (c k).im ∧ ∑ k : Fin 4, (c k).im < -1 / 4 := by
  rw [Fin.sum_univ_four]
  have h0 := box_im_bounds hc 0
  have h1 := box_im_bounds hc 1
  have h2 := box_im_bounds hc 2
  have h3 := box_im_bounds hc 3
  constructor <;> linarith

private def wilsonPoleCount (d : ℤ) (N : ℕ) : ℕ :=
  if d.natAbs ≤ 2 * N then (2 * N - d.natAbs) / 2 + 1 else 0

private lemma lt_wilsonPoleCount_iff (d : ℤ) (N r : ℕ) :
    r < wilsonPoleCount d N ↔ wilsonPoleM d r + wilsonPoleMt d r ≤ 2 * N := by
  rw [wilsonPoleM_add_wilsonPoleMt, wilsonPoleCount]
  split_ifs <;> omega

private noncomputable def wilsonPolePt (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (k : Fin 4) (r : ℕ) : ℂ :=
  c k - (((wilsonPoleM (u k - y) r : ℂ) + (wilsonPoleMt (u k - y) r : ℂ)) * I)

private lemma wilsonPolePt_re (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (k : Fin 4) (r : ℕ) :
    (wilsonPolePt c u y k r).re = (c k).re := by
  simp only [wilsonPolePt, sub_re, mul_re, add_re, natCast_re, I_re, mul_zero, add_im, natCast_im,
    I_im, mul_one, add_zero, sub_self, sub_zero]

private lemma wilsonPolePt_im (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (k : Fin 4) (r : ℕ) :
    (wilsonPolePt c u y k r).im =
      (c k).im - ((wilsonPoleM (u k - y) r : ℝ) + (wilsonPoleMt (u k - y) r : ℝ)) := by
  simp only [wilsonPolePt, sub_im, mul_im, add_re, natCast_re, I_im, mul_one, add_im, natCast_im,
    I_re, mul_zero, add_zero]

private lemma wilsonPolePt_inj_right (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ) (k : Fin 4) :
    Function.Injective (wilsonPolePt c u y k) := by
  intro r₁ r₂ h
  have him := congrArg Complex.im h
  rw [wilsonPolePt_im, wilsonPolePt_im] at him
  have hnat : wilsonPoleM (u k - y) r₁ + wilsonPoleMt (u k - y) r₁ =
      wilsonPoleM (u k - y) r₂ + wilsonPoleMt (u k - y) r₂ := by
    exact_mod_cast (show (wilsonPoleM (u k - y) r₁ : ℝ) + (wilsonPoleMt (u k - y) r₁ : ℝ) =
      (wilsonPoleM (u k - y) r₂ : ℝ) + (wilsonPoleMt (u k - y) r₂ : ℝ) by linarith)
  rw [wilsonPoleM_add_wilsonPoleMt, wilsonPoleM_add_wilsonPoleMt] at hnat
  omega

private noncomputable def wilsonPoleFinset (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (N : ℕ) : Finset ℂ := by
  classical
  exact Finset.univ.biUnion fun k : Fin 4 ↦
    (Finset.range (wilsonPoleCount (u k - y) N)).image (wilsonPolePt c u y k)

private lemma mem_wilsonPoleFinset_iff {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ} {N : ℕ} {p : ℂ} :
    p ∈ wilsonPoleFinset c u y N ↔
      ∃ k : Fin 4, ∃ r < wilsonPoleCount (u k - y) N, p = wilsonPolePt c u y k r := by
  classical
  simp [wilsonPoleFinset, eq_comm]

private lemma sum_wilsonPoleFinset {c : Fin 4 → ℂ}
    (hc_re : ∀ j k : Fin 4, j ≠ k → (c j).re ≠ (c k).re)
    (u : Fin 4 → ℤ) (y : ℤ) (N : ℕ) (F : ℂ → ℂ) :
    ∑ p ∈ wilsonPoleFinset c u y N, F p =
      ∑ k : Fin 4, ∑ r ∈ Finset.range (wilsonPoleCount (u k - y) N),
        F (wilsonPolePt c u y k r) := by
  classical
  unfold wilsonPoleFinset
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ wilsonPolePt_inj_right c u y k h)]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨r₂, _, hp₂⟩ := Finset.mem_image.mp hp₂
    have hre := congrArg Complex.re hp₂
    rw [wilsonPolePt_re, wilsonPolePt_re] at hre
    exact hc_re k₂ k₁ hne.symm hre

end BoxAndPoles

/-! ### Section 2: Meromorphicity and Simple-Pole Residue Formula -/

section PoleResidue

private noncomputable def wilsonOtherFactors (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (k : Fin 4) (z : ℂ) : ℂ :=
  ((z ^ 2 + (y : ℂ) ^ 2) * complexPairGammaPos (c k + z) (u k + y) *
    ∏ j ∈ Finset.univ.erase k,
      (complexPairGammaPos (c j + z) (u j + y) * complexPairGammaPos (c j - z) (u j - y))) /
    (8 * Real.pi)

private lemma deBrangesWilsonIntegrandPos_eq_other_mul (c : Fin 4 → ℂ) (u : Fin 4 → ℤ) (y : ℤ)
    (k : Fin 4) (z : ℂ) :
    deBrangesWilsonIntegrandPos c u y z =
      wilsonOtherFactors c u y k z * complexPairGammaPos (c k - z) (u k - y) := by
  rw [deBrangesWilsonIntegrandPos_apply, wilsonOtherFactors,
    ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ complexPairGammaPos (c j + z) (u j + y) *
        complexPairGammaPos (c j - z) (u j - y))
      (Finset.mem_univ k)]
  ring

private lemma analyticAt_wilsonOtherFactors {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ}
    (hc_im : ∀ j : Fin 4, (c j).im < 0)
    (hc_re : ∀ j k : Fin 4, j ≠ k → (c j).re ≠ (c k).re)
    (k : Fin 4) (m mt : ℕ) :
    AnalyticAt ℂ (wilsonOtherFactors c u y k) (c k - (((m : ℂ) + (mt : ℂ)) * I)) := by
  set z₀ : ℂ := c k - (((m : ℂ) + (mt : ℂ)) * I)
  have hz₀_im : z₀.im < 0 := by
    have : z₀.im = (c k).im - ((m : ℝ) + (mt : ℝ)) := by simp [z₀]
    linarith [hc_im k, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) mt]
  have hadd : ∀ j : Fin 4, AnalyticAt ℂ (fun z : ℂ ↦ complexPairGammaPos (c j + z) (u j + y)) z₀ :=
    fun j ↦ analyticAt_complexPairGammaPos_add (c j) (u j + y) fun m' mt' _ heq ↦ by
      have him := congrArg Complex.im heq
      simp only [add_im, add_re, neg_im, mul_im, natCast_re, natCast_im, I_re, I_im, mul_zero,
        mul_one, add_zero] at him
      linarith [hc_im j, Nat.cast_nonneg (α := ℝ) m', Nat.cast_nonneg (α := ℝ) mt']
  have hsub : ∀ j ∈ Finset.univ.erase k,
      AnalyticAt ℂ (fun z : ℂ ↦ complexPairGammaPos (c j - z) (u j - y)) z₀ := by
    intro j hj
    refine analyticAt_complexPairGammaPos_sub (c j) (u j - y) fun m' mt' _ heq ↦ ?_
    have hre := congrArg Complex.re heq
    have hz₀_re : z₀.re = (c k).re := by simp [z₀]
    rw [hz₀_re] at hre
    simp only [sub_re, mul_re, add_re, natCast_re, I_re, mul_zero, add_im, natCast_im, I_im,
      mul_one, add_zero, sub_self, sub_zero] at hre
    exact hc_re j k (Finset.ne_of_mem_erase hj) hre.symm
  have hpoly : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2 + (y : ℂ) ^ 2) z₀ :=
    (analyticAt_id.pow 2).add analyticAt_const
  have hprod : AnalyticAt ℂ
      (fun z : ℂ ↦ ∏ j ∈ Finset.univ.erase k,
        (complexPairGammaPos (c j + z) (u j + y) * complexPairGammaPos (c j - z) (u j - y)))
      z₀ :=
    Finset.analyticAt_fun_prod _ fun j hj ↦ (hadd j).mul (hsub j hj)
  have hden : (8 : ℂ) * Real.pi ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact ((hpoly.mul (hadd k)).mul hprod).div analyticAt_const hden

/-- `z ↦ deBrangesWilsonIntegrandPos c u y z` is meromorphic at each lower-half-plane simple pole
`c k - (m + mt) * I` (`(m : ℤ) - (mt : ℤ) = u k - y`) whenever `(c j).im < 0` for all `j` and the
real parts `(c j).re` are pairwise distinct. -/
theorem meromorphicAt_deBrangesWilsonIntegrandPos_pole
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ}
    (hc_im : ∀ j : Fin 4, (c j).im < 0)
    (hc_re : ∀ j k : Fin 4, j ≠ k → (c j).re ≠ (c k).re)
    (k : Fin 4) {m mt : ℕ} (hmn : (m : ℤ) - (mt : ℤ) = u k - y) :
    MeromorphicAt (deBrangesWilsonIntegrandPos c u y) (c k - (((m : ℂ) + (mt : ℂ)) * I)) := by
  have hfn : deBrangesWilsonIntegrandPos c u y =
      fun z ↦ wilsonOtherFactors c u y k z * complexPairGammaPos (c k - z) (u k - y) :=
    funext (deBrangesWilsonIntegrandPos_eq_other_mul c u y k)
  rw [hfn]
  have hg := (analyticAt_wilsonOtherFactors (u := u) (y := y) hc_im hc_re k m mt).meromorphicAt
  have hk : MeromorphicAt (fun z : ℂ ↦ complexPairGammaPos (c k - z) (u k - y))
      (c k - (((m : ℂ) + (mt : ℂ)) * I)) := by
    rw [← hmn]
    exact meromorphicAt_complexPairGammaPos_sub_pole (c k) m mt
  exact hg.mul hk

/-- Exact simple-pole residue identity for the regularized complex de Branges--Wilson integrand:
`-2 * π * I * residue (deBrangesWilsonIntegrandPos c u y) (c k - (m + mt) * I) =
wilsonPoleTerm c u k m mt` whenever `(m : ℤ) - (mt : ℤ) = u k - y`. -/
theorem residue_deBrangesWilsonIntegrandPos_pole
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ}
    (hc_im : ∀ j : Fin 4, (c j).im < 0)
    (hc_re : ∀ j k : Fin 4, j ≠ k → (c j).re ≠ (c k).re)
    (k : Fin 4) {m mt : ℕ} (hmn : (m : ℤ) - (mt : ℤ) = u k - y) :
    -2 * (Real.pi : ℂ) * I *
        TauCeti.Contour.residue (deBrangesWilsonIntegrandPos c u y)
          (c k - (((m : ℂ) + (mt : ℂ)) * I)) =
      wilsonPoleTerm c u k m mt := by
  set z₀ : ℂ := c k - (((m : ℂ) + (mt : ℂ)) * I)
  have hmero := meromorphicAt_deBrangesWilsonIntegrandPos_pole hc_im hc_re k hmn
  have hg := analyticAt_wilsonOtherFactors (u := u) (y := y) hc_im hc_re k m mt
  have hk_lim : Tendsto
      (fun z : ℂ ↦ (z - z₀) * complexPairGammaPos (c k - z) (u k - y))
      (𝓝[≠] z₀)
      (𝓝 (2 * I * (-1 : ℂ) ^ mt / ((mt.factorial : ℂ) * (m.factorial : ℂ)))) := by
    rw [← hmn]
    exact tendsto_sub_mul_complexPairGammaPos_sub (c k) m mt
  have hlim : Tendsto
      (fun z : ℂ ↦ (z - z₀) * deBrangesWilsonIntegrandPos c u y z)
      (𝓝[≠] z₀)
      (𝓝 (wilsonOtherFactors c u y k z₀ *
        (2 * I * (-1 : ℂ) ^ mt / ((mt.factorial : ℂ) * (m.factorial : ℂ))))) := by
    have hfun : (fun z : ℂ ↦ (z - z₀) * deBrangesWilsonIntegrandPos c u y z) =
        fun z ↦ wilsonOtherFactors c u y k z *
          ((z - z₀) * complexPairGammaPos (c k - z) (u k - y)) := by
      ext z
      rw [deBrangesWilsonIntegrandPos_eq_other_mul c u y k z]
      ring
    rw [hfun]
    exact (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hk_lim
  have hres := TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim
  rw [hres, wilsonOtherFactors, wilsonPoleTerm_apply]
  have hy_eq : u k - ((m : ℤ) - (mt : ℤ)) = y := by omega
  simp only [hy_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have halg : ∀ q b P s f1 f2 : ℂ,
      -2 * (Real.pi : ℂ) * I * ((q * b * P) / (8 * (Real.pi : ℂ)) * (2 * I * s / (f2 * f1))) =
        (q * s / (2 * f1 * f2)) * b * P := by
    intro q b P s f1 f2
    have hconst : (-2 * (Real.pi : ℂ) * I) * (2 * I) / (8 * (Real.pi : ℂ)) = 1 / 2 := by
      have h1 : (-2 * (Real.pi : ℂ) * I) * (2 * I) = 4 * (Real.pi : ℂ) := by
        linear_combination -4 * (Real.pi : ℂ) * I_sq
      rw [h1]
      field_simp [hpi]
      norm_num
    calc -2 * (Real.pi : ℂ) * I * ((q * b * P) / (8 * (Real.pi : ℂ)) * (2 * I * s / (f2 * f1)))
        = ((-2 * (Real.pi : ℂ) * I) * (2 * I) / (8 * (Real.pi : ℂ))) *
            ((q * s / (f1 * f2)) * b * P) := by ring
      _ = (1 / 2) * ((q * s / (f1 * f2)) * b * P) := by rw [hconst]
      _ = (q * s / (2 * f1 * f2)) * b * P := by ring
  exact halg (z₀ ^ 2 + (y : ℂ) ^ 2) (complexPairGammaPos (c k + z₀) (u k + y))
    (∏ j ∈ Finset.univ.erase k,
      (complexPairGammaPos (c j + z₀) (u j + y) * complexPairGammaPos (c j - z₀) (u j - y)))
    ((-1 : ℂ) ^ mt) (m.factorial : ℂ) (mt.factorial : ℂ)

end PoleResidue

/-! ### Section 3: Plain Rectangle Contour Residue Identity -/

section RectangleIdentity

private def wilsonStrip (N : ℕ) : Set ℂ :=
  {z : ℂ | -(2 * (N : ℝ) + 5 / 8) < z.im ∧ z.im < 1 / 32}

private lemma isOpen_wilsonStrip (N : ℕ) : IsOpen (wilsonStrip N) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

private lemma analyticAt_deBrangesWilsonIntegrandPos_of_mem_strip
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ} {N : ℕ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    {z : ℂ} (hzU : z ∈ wilsonStrip N) (hzS : z ∉ wilsonPoleFinset c u y N) :
    AnalyticAt ℂ (deBrangesWilsonIntegrandPos c u y) z := by
  have hadd : ∀ j : Fin 4,
      AnalyticAt ℂ (fun w : ℂ ↦ complexPairGammaPos (c j + w) (u j + y)) z :=
    fun j ↦ analyticAt_complexPairGammaPos_add (c j) (u j + y) fun m mt _ heq ↦ by
      have him := congrArg Complex.im heq
      simp only [add_im, add_re, neg_im, mul_im, natCast_re, natCast_im, I_re, I_im, mul_zero,
        mul_one, add_zero] at him
      linarith [(box_im_bounds hc j).2, hzU.2, Nat.cast_nonneg (α := ℝ) m,
        Nat.cast_nonneg (α := ℝ) mt]
  have hsub : ∀ j : Fin 4,
      AnalyticAt ℂ (fun w : ℂ ↦ complexPairGammaPos (c j - w) (u j - y)) z := by
    intro j
    refine analyticAt_complexPairGammaPos_sub (c j) (u j - y) fun m mt hmn heq ↦ ?_
    have him := congrArg Complex.im heq
    simp only [sub_im, mul_im, add_re, natCast_re, I_im, mul_one, add_im, natCast_im, I_re,
      mul_zero, add_zero] at him
    have hsum_lt : (m : ℝ) + (mt : ℝ) < 2 * (N : ℝ) + 1 := by
      linarith [(box_im_bounds hc j).2, hzU.1]
    have hsum_le : m + mt ≤ 2 * N := by
      have hlt : m + mt < 2 * N + 1 := by exact_mod_cast hsum_lt
      omega
    set r : ℕ := min m mt
    have heq_m : wilsonPoleM (u j - y) r = m := by
      simp only [wilsonPoleM_apply, r]; split_ifs <;> omega
    have heq_mt : wilsonPoleMt (u j - y) r = mt := by
      simp only [wilsonPoleMt_apply, r]; split_ifs <;> omega
    have hr_lt : r < wilsonPoleCount (u j - y) N :=
      (lt_wilsonPoleCount_iff (u j - y) N r).mpr (by rw [heq_m, heq_mt]; exact hsum_le)
    refine hzS (mem_wilsonPoleFinset_iff.mpr ⟨j, r, hr_lt, ?_⟩)
    rw [heq, wilsonPolePt, heq_m, heq_mt]
  have hfn : deBrangesWilsonIntegrandPos c u y =
      fun w ↦ ((w ^ 2 + (y : ℂ) ^ 2) *
        ∏ j : Fin 4,
          complexPairGammaPos (c j + w) (u j + y) * complexPairGammaPos (c j - w) (u j - y)) /
        (8 * Real.pi) :=
    funext (deBrangesWilsonIntegrandPos_apply c u y)
  rw [hfn]
  have hden : (8 : ℂ) * Real.pi ≠ 0 :=
    mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (((analyticAt_id.pow 2).add analyticAt_const).mul
    (Finset.analyticAt_fun_prod _ fun j _ ↦ (hadd j).mul (hsub j))).div analyticAt_const hden

private lemma pole_mem_rect_interior
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ} {N : ℕ} {X : ℝ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (hX : 10 ≤ X) {p : ℂ} (hp : p ∈ wilsonPoleFinset c u y N) :
    p ∈ Ioo (-(X : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I).re (X : ℂ).re ×ℂ
        Ioo (-(X : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I).im (X : ℂ).im := by
  obtain ⟨k, r, hr, rfl⟩ := mem_wilsonPoleFinset_iff.mp hp
  have hsum : (wilsonPoleM (u k - y) r : ℝ) + (wilsonPoleMt (u k - y) r : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (lt_wilsonPoleCount_iff (u k - y) N r).mp hr
  have hre := box_re_lt_eight hc k
  have him := box_im_bounds hc k
  refine ⟨?_, ?_⟩
  · rw [Set.mem_preimage, Set.mem_Ioo, wilsonPolePt_re]
    simp only [sub_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, sub_zero]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.mem_preimage, Set.mem_Ioo, wilsonPolePt_im]
    simp only [sub_im, neg_im, ofReal_im, neg_zero, mul_im, ofReal_re, I_im, mul_one,
      I_re, mul_zero, add_zero, zero_sub]
    exact ⟨by linarith, by
      linarith [Nat.cast_nonneg (α := ℝ) (wilsonPoleM (u k - y) r),
        Nat.cast_nonneg (α := ℝ) (wilsonPoleMt (u k - y) r)]⟩

private lemma rectangle_residue_identity
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (N : ℕ) {X : ℝ} (hX : 10 ≤ X) :
    let H : ℝ := 2 * (N : ℝ) + 1 / 2
    (∫ x : ℝ in (-X)..X, deBrangesWilsonIntegrandPos c u y (x : ℂ)) =
      (∫ x : ℝ in (-X)..X, deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)) +
        (∑ k : Fin 4, ∑ r ∈ Finset.range (wilsonPoleCount (u k - y) N),
          wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)) +
        I • (∫ t : ℝ in (-H)..0, deBrangesWilsonIntegrandPos c u y ((X : ℂ) + (t : ℂ) * I)) -
        I • (∫ t : ℝ in (-H)..0, deBrangesWilsonIntegrandPos c u y (-(X : ℂ) + (t : ℂ) * I)) := by
  intro H
  set z_lo : ℂ := -(X : ℂ) - (H : ℂ) * I
  set z_hi : ℂ := (X : ℂ)
  set S : Finset ℂ := wilsonPoleFinset c u y N
  set U : Set ℂ := wilsonStrip N
  have hz_lo_re : z_lo.re = -X := by simp [z_lo]
  have hz_lo_im : z_lo.im = -H := by simp [z_lo]
  have hz_hi_re : z_hi.re = X := by simp [z_hi]
  have hz_hi_im : z_hi.im = 0 := by simp [z_hi]
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hre_le : z_lo.re ≤ z_hi.re := by rw [hz_lo_re, hz_hi_re]; linarith
  have him_le : z_lo.im ≤ z_hi.im := by rw [hz_lo_im, hz_hi_im]; linarith
  have hRectU : Rectangle z_lo z_hi ⊆ U := by
    intro z hz
    rw [Complex.mem_rectangle_iff hre_le him_le, hz_lo_im, hz_hi_im] at hz
    exact ⟨by dsimp [H] at hz; linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hfr_not_S : ∀ z ∈ frontier (Rectangle z_lo z_hi), z ∉ (↑S : Set ℂ) := by
    intro z hfr hzS
    have hint : z ∈ interior (Rectangle z_lo z_hi) := by
      rw [Complex.interior_rectangle hre_le him_le]
      exact pole_mem_rect_interior hc hX (Finset.mem_coe.mp hzS)
    exact hfr.2 hint
  have hfr_sub : frontier (Rectangle z_lo z_hi) ⊆ U \ (↑S : Set ℂ) := fun z hz ↦
    ⟨hRectU ((isClosed_rectangle z_lo z_hi).frontier_subset hz), hfr_not_S z hz⟩
  have hdiff : DifferentiableOn ℂ (deBrangesWilsonIntegrandPos c u y) (U \ (↑S : Set ℂ)) :=
    fun z hz ↦ (analyticAt_deBrangesWilsonIntegrandPos_of_mem_strip hc hz.1
      (fun h ↦ hz.2 (Finset.mem_coe.mpr h))).differentiableAt.differentiableWithinAt
  have hcont_fr : ContinuousOn (deBrangesWilsonIntegrandPos c u y) (frontier (Rectangle z_lo z_hi))
    :=
    (hdiff.continuousOn).mono hfr_sub
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := deBrangesWilsonIntegrandPos c u y) (S := S) (U := U)
    (isOpen_wilsonStrip N) hdiff
    (isPiecewiseC1On_rectBoundary z_lo z_hi).absolutelyContinuousOnInterval
    (fun t _ ↦ hRectU (rectBoundary_mem_rectangle t))
    (by rw [rectBoundary_zero, rectBoundary_four])
    (fun t _ ↦ hfr_not_S _ (rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRectU)
  rw [Complex.integral_rectBoundary hcont_fr] at hres_thm
  have hsum_wind :
      (2 * (Real.pi : ℂ) * I) •
          ∑ p ∈ S, TauCeti.Contour.windingNumber (rectBoundary z_lo z_hi) 0 4 p •
            TauCeti.Contour.residue (deBrangesWilsonIntegrandPos c u y) p =
        -(∑ k : Fin 4, ∑ r ∈ Finset.range (wilsonPoleCount (u k - y) N),
          wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)) := by
    simp only [smul_eq_mul]
    have h1 : ∀ p ∈ S,
        TauCeti.Contour.windingNumber (rectBoundary z_lo z_hi) 0 4 p *
            TauCeti.Contour.residue (deBrangesWilsonIntegrandPos c u y) p =
          TauCeti.Contour.residue (deBrangesWilsonIntegrandPos c u y) p := by
      intro p hp
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (pole_mem_rect_interior hc hX hp),
        one_mul]
    rw [Finset.sum_congr rfl h1,
      show 2 * (Real.pi : ℂ) * I * ∑ p ∈ S,
          TauCeti.Contour.residue (deBrangesWilsonIntegrandPos c u y) p =
        -(∑ p ∈ S, -2 * (Real.pi : ℂ) * I *
          TauCeti.Contour.residue (deBrangesWilsonIntegrandPos c u y) p) by
        rw [← Finset.mul_sum]; ring]
    congr 1
    rw [sum_wilsonPoleFinset (fun j l hjl ↦ box_re_ne hc hjl) u y N]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    exact residue_deBrangesWilsonIntegrandPos_pole
      (fun j ↦ by linarith [(box_im_bounds hc j).2])
      (fun j l hjl ↦ box_re_ne hc hjl) k
      (wilsonPoleM_sub_wilsonPoleMt (u k - y) r)
  rw [hsum_wind, hz_lo_re, hz_lo_im, hz_hi_re, hz_hi_im] at hres_thm
  have htop : (fun x : ℝ ↦ deBrangesWilsonIntegrandPos c u y ((x : ℂ) + (0 : ℝ) * I)) =
      fun x : ℝ ↦ deBrangesWilsonIntegrandPos c u y (x : ℂ) := by
    ext x; simp
  have hbot : (fun x : ℝ ↦ deBrangesWilsonIntegrandPos c u y ((x : ℂ) + ((-H : ℝ) : ℂ) * I)) =
      fun x : ℝ ↦ deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I) := by
    ext x; congr 1; push_cast; ring
  have hleft : (fun t : ℝ ↦ deBrangesWilsonIntegrandPos c u y (((-X : ℝ) : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ ↦ deBrangesWilsonIntegrandPos c u y (-(X : ℂ) + (t : ℂ) * I) := by
    ext t; congr 1; push_cast; ring
  rw [htop, hbot, hleft] at hres_thm
  linear_combination -hres_thm

end RectangleIdentity

/-! ### Section 4: Vertical and Lower-Half-Plane Decay Estimates -/

section ContourDecay

private lemma norm_poly_le_mul (y : ℤ) (x t : ℝ) :
    ‖((x : ℂ) + (t : ℂ) * I) ^ 2 + (y : ℂ) ^ 2‖ ≤
      (1 + (y : ℝ) ^ 2) * (1 + x ^ 2 + t ^ 2) := by
  have hsq : ‖(x : ℂ) + (t : ℂ) * I‖ ^ 2 = x ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  calc ‖((x : ℂ) + (t : ℂ) * I) ^ 2 + (y : ℂ) ^ 2‖
      ≤ ‖((x : ℂ) + (t : ℂ) * I) ^ 2‖ + ‖(y : ℂ) ^ 2‖ := norm_add_le _ _
    _ = (x ^ 2 + t ^ 2) + (y : ℝ) ^ 2 := by
        rw [norm_pow, norm_pow, hsq, norm_intCast, sq_abs]
    _ ≤ (1 + (y : ℝ) ^ 2) * (1 + x ^ 2 + t ^ 2) := by
        nlinarith [sq_nonneg x, sq_nonneg t, sq_nonneg (y : ℝ)]

private lemma exists_vertical_bound_deBrangesWilsonIntegrandPos
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} (y : ℤ)
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) :
    ∃ C > 0, ∃ R₀ : ℝ, 10 ≤ R₀ ∧ ∀ (x t : ℝ), R₀ ≤ |x| → t ≤ 0 →
      ‖deBrangesWilsonIntegrandPos c u y ((x : ℂ) + (t : ℂ) * I)‖ ≤
        C * (1 + x ^ 2)⁻¹ := by
  have hvert : ∀ k : Fin 4, ∃ Ck > 0, ∃ Rk ≥ 1, ∀ (x t : ℝ), Rk ≤ |x| → t ≤ 0 →
      ‖complexPairGamma (c k + ((x : ℂ) + (t : ℂ) * I)) (u k + y) *
          complexPairGamma (c k - ((x : ℂ) + (t : ℂ) * I)) (u k - y)‖ ≤
        Ck * (1 + x ^ 2 + t ^ 2) ^ (-1 - (c k).im) :=
    fun k ↦ exists_norm_complexPairGamma_pair_vertical_le (c k) (u k) y
  choose Ck hCk_pos Rk hRk_ge hRk using hvert
  set R₀ : ℝ := 10 + ∑ k : Fin 4, Rk k
  set C : ℝ := ((1 + (y : ℝ) ^ 2) * ∏ k : Fin 4, Ck k) / (8 * Real.pi)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (by positivity) (Finset.prod_pos fun k _ ↦ hCk_pos k)) (by positivity)
  have hR₀_ge : 10 ≤ R₀ := by
    dsimp [R₀]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      le_trans zero_le_one (hRk_ge k)]
  refine ⟨C, hC_pos, R₀, hR₀_ge, fun x t hx ht ↦ ?_⟩
  have hx10 : 10 ≤ |x| := le_trans hR₀_ge hx
  have hpos_base : 0 < 1 + x ^ 2 + t ^ 2 := by positivity
  have hge1_base : 1 ≤ 1 + x ^ 2 + t ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg t]
  have hpair : ∀ k : Fin 4,
      ‖complexPairGammaPos (c k + ((x : ℂ) + (t : ℂ) * I)) (u k + y) *
          complexPairGammaPos (c k - ((x : ℂ) + (t : ℂ) * I)) (u k - y)‖ ≤
        Ck k * (1 + x ^ 2 + t ^ 2) ^ (-1 - (c k).im) := by
    intro k
    have hcre := box_re_lt_eight hc k
    have hre1 : (c k + ((x : ℂ) + (t : ℂ) * I)).re ≠ 0 := by
      intro h0
      have : (c k).re + x = 0 := by simpa [add_re, mul_re, I_re, I_im] using h0
      have : |x| = |(c k).re| := by rw [show x = -(c k).re by linarith, abs_neg]
      rw [abs_of_pos hcre.1] at this; linarith
    have hre2 : (c k - ((x : ℂ) + (t : ℂ) * I)).re ≠ 0 := by
      intro h0
      have : (c k).re - x = 0 := by simpa [sub_re, add_re, mul_re, I_re, I_im] using h0
      have : |x| = |(c k).re| := by rw [show x = (c k).re by linarith]
      rw [abs_of_pos hcre.1] at this; linarith
    rw [complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hre1,
      complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hre2]
    have hRk_le : Rk k ≤ |x| := by
      have hle : Rk k ≤ ∑ j : Fin 4, Rk j :=
        Finset.single_le_sum (fun j _ ↦ le_trans zero_le_one (hRk_ge j)) (Finset.mem_univ k)
      linarith
    exact hRk k x t hRk_le ht
  have hprod :
      ‖∏ k : Fin 4,
          complexPairGammaPos (c k + ((x : ℂ) + (t : ℂ) * I)) (u k + y) *
            complexPairGammaPos (c k - ((x : ℂ) + (t : ℂ) * I)) (u k - y)‖ ≤
        (∏ k : Fin 4, Ck k) * (1 + x ^ 2 + t ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im) := by
    rw [norm_prod]
    calc ∏ k : Fin 4,
            ‖complexPairGammaPos (c k + ((x : ℂ) + (t : ℂ) * I)) (u k + y) *
              complexPairGammaPos (c k - ((x : ℂ) + (t : ℂ) * I)) (u k - y)‖
        ≤ ∏ k : Fin 4, (Ck k * (1 + x ^ 2 + t ^ 2) ^ (-1 - (c k).im)) := by
          gcongr with k _; exact hpair k
      _ = (∏ k : Fin 4, Ck k) * ∏ k : Fin 4, (1 + x ^ 2 + t ^ 2) ^ (-1 - (c k).im) :=
          Finset.prod_mul_distrib
      _ = (∏ k : Fin 4, Ck k) * (1 + x ^ 2 + t ^ 2) ^ (∑ k : Fin 4, (-1 - (c k).im)) := by
          rw [← Real.rpow_sum_of_pos hpos_base]
      _ = (∏ k : Fin 4, Ck k) * (1 + x ^ 2 + t ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im) := by
          congr 2; simp [Finset.sum_sub_distrib]
  have hden : ‖(8 : ℂ) * Real.pi‖ = 8 * Real.pi := by
    rw [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsum_im := box_sum_im_bounds hc
  rw [deBrangesWilsonIntegrandPos_apply, norm_div, norm_mul, hden]
  calc ‖((x : ℂ) + (t : ℂ) * I) ^ 2 + (y : ℂ) ^ 2‖ *
        ‖∏ k : Fin 4,
            complexPairGammaPos (c k + ((x : ℂ) + (t : ℂ) * I)) (u k + y) *
              complexPairGammaPos (c k - ((x : ℂ) + (t : ℂ) * I)) (u k - y)‖ / (8 * Real.pi)
      ≤ (((1 + (y : ℝ) ^ 2) * (1 + x ^ 2 + t ^ 2)) *
          ((∏ k : Fin 4, Ck k) * (1 + x ^ 2 + t ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im))) /
          (8 * Real.pi) := by gcongr; exact norm_poly_le_mul y x t
    _ = C * ((1 + x ^ 2 + t ^ 2) ^ (1 : ℝ) *
          (1 + x ^ 2 + t ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im)) := by
        rw [Real.rpow_one]; dsimp [C]; ring
    _ = C * (1 + x ^ 2 + t ^ 2) ^ (-3 - ∑ k : Fin 4, (c k).im) := by
        rw [← Real.rpow_add hpos_base]; congr 2; ring
    _ ≤ C * (1 + x ^ 2 + t ^ 2) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hge1_base (by linarith [hsum_im.1])) hC_pos.le
    _ = C * (1 + x ^ 2 + t ^ 2)⁻¹ := by rw [Real.rpow_neg_one]
    _ ≤ C * (1 + x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith [sq_nonneg t])) hC_pos.le

private lemma horizontal_im_not_int {a : ℂ} (ha : -3 / 16 < a.im ∧ a.im < -1 / 16)
    (N : ℕ) (x : ℝ) :
    (∀ m : ℤ, (a + ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im ≠ (m : ℝ)) ∧
    (∀ m : ℤ, (a - ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im ≠ (m : ℝ)) := by
  constructor
  · intro m hm
    have h1 : a.im - (2 * (N : ℝ) + 1 / 2) = (m : ℝ) := by
      simp only [add_im, sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_sub] at hm
      linarith
    have hlt1 : (0 : ℝ) < ((m + 2 * (N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith [ha.1]
    have hlt2 : ((m + 2 * (N : ℤ) + 1 : ℤ) : ℝ) < 1 := by push_cast; linarith [ha.2]
    have hi1 : (0 : ℤ) < m + 2 * (N : ℤ) + 1 := by exact_mod_cast hlt1
    have hi2 : m + 2 * (N : ℤ) + 1 < 1 := by exact_mod_cast hlt2
    omega
  · intro m hm
    have h1 : a.im + (2 * (N : ℝ) + 1 / 2) = (m : ℝ) := by
      simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_sub] at hm
      linarith
    have hlt1 : (0 : ℝ) < ((m - 2 * (N : ℤ) : ℤ) : ℝ) := by push_cast; linarith [ha.1]
    have hlt2 : ((m - 2 * (N : ℤ) : ℤ) : ℝ) < 1 := by push_cast; linarith [ha.2]
    have hi1 : (0 : ℤ) < m - 2 * (N : ℤ) := by exact_mod_cast hlt1
    have hi2 : m - 2 * (N : ℤ) < 1 := by exact_mod_cast hlt2
    omega

private lemma horizontal_dist_lattice {a : ℂ} (ha : -3 / 16 < a.im ∧ a.im < -1 / 16)
    (d : ℤ) (N : ℕ) (m : ℤ) :
    (1 / 8 : ℝ) ≤ |((d : ℝ) - a.im - (2 * (N : ℝ) + 1 / 2)) / 2 - (m : ℝ)| := by
  set q : ℤ := d - 2 * (N : ℤ) - 2 * m
  have heq : ((d : ℝ) - a.im - (2 * (N : ℝ) + 1 / 2)) / 2 - (m : ℝ) =
      (q : ℝ) / 2 + (-1 / 4 - a.im / 2) := by
    simp only [q]; push_cast; ring
  rw [heq]
  rcases le_or_gt q 0 with hq | hq
  · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    have hneg : (q : ℝ) / 2 + (-1 / 4 - a.im / 2) < -1 / 8 := by linarith [ha.2]
    rw [abs_of_neg (by linarith)]; linarith
  · have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
    have hpos : 1 / 8 < (q : ℝ) / 2 + (-1 / 4 - a.im / 2) := by linarith [ha.1]
    rw [abs_of_pos (by linarith)]; linarith

private lemma exists_horizontal_bound_deBrangesWilsonIntegrandPos
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} (y : ℤ)
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) :
    ∃ C > 0, ∃ H₀ ≥ 1, ∀ (N : ℕ), H₀ ≤ 2 * (N : ℝ) + 1 / 2 → ∀ x : ℝ,
      ‖deBrangesWilsonIntegrandPos c u y ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ≤
        C * (1 + (2 * (N : ℝ) + 1 / 2) ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by
  have hhor : ∀ k : Fin 4, ∃ Ck > 0, ∃ Hk ≥ 1, ∀ (x H : ℝ), Hk ≤ H →
      (∀ m : ℤ, (1 / 8 : ℝ) ≤ |((u k - y : ℝ) - (c k).im - H) / 2 - (m : ℝ)|) →
      ‖complexPairGamma (c k + ((x : ℂ) - (H : ℂ) * I)) (u k + y) *
          complexPairGamma (c k - ((x : ℂ) - (H : ℂ) * I)) (u k - y)‖ ≤
        Ck * (1 + H ^ 2 + x ^ 2) ^ (-1 - (c k).im) :=
    fun k ↦ exists_norm_complexPairGamma_pair_lowerHalfPlane_le (c k) (u k) y (1 / 8) (by norm_num)
  choose Ck hCk_pos Hk hHk_ge hHk using hhor
  set H₀ : ℝ := max 1 (∑ k : Fin 4, Hk k)
  set C : ℝ := ((1 + (y : ℝ) ^ 2) * ∏ k : Fin 4, Ck k) / (8 * Real.pi)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (by positivity) (Finset.prod_pos fun k _ ↦ hCk_pos k)) (by positivity)
  refine ⟨C, hC_pos, H₀, le_max_left _ _, fun N hN x ↦ ?_⟩
  set H : ℝ := 2 * (N : ℝ) + 1 / 2
  have hpos_base : 0 < 1 + H ^ 2 + x ^ 2 := by positivity
  have hge1_base : 1 ≤ 1 + H ^ 2 + x ^ 2 := by nlinarith [sq_nonneg H, sq_nonneg x]
  have hpair : ∀ k : Fin 4,
      ‖complexPairGammaPos (c k + ((x : ℂ) - (H : ℂ) * I)) (u k + y) *
          complexPairGammaPos (c k - ((x : ℂ) - (H : ℂ) * I)) (u k - y)‖ ≤
        Ck k * (1 + H ^ 2 + x ^ 2) ^ (-1 - (c k).im) := by
    intro k
    have him_not := horizontal_im_not_int (box_im_bounds hc k) N x
    rw [complexPairGammaPos_eq_complexPairGamma_of_im_not_int him_not.1,
      complexPairGammaPos_eq_complexPairGamma_of_im_not_int him_not.2]
    have hHk_le : Hk k ≤ H := by
      have hle : Hk k ≤ ∑ j : Fin 4, Hk j :=
        Finset.single_le_sum (fun j _ ↦ le_trans zero_le_one (hHk_ge j)) (Finset.mem_univ k)
      exact le_trans hle (le_trans (le_max_right _ _) hN)
    refine hHk k x H hHk_le fun m ↦ ?_
    simpa [H, Int.cast_sub] using horizontal_dist_lattice (box_im_bounds hc k) (u k - y) N m
  have hprod :
      ‖∏ k : Fin 4,
          complexPairGammaPos (c k + ((x : ℂ) - (H : ℂ) * I)) (u k + y) *
            complexPairGammaPos (c k - ((x : ℂ) - (H : ℂ) * I)) (u k - y)‖ ≤
        (∏ k : Fin 4, Ck k) * (1 + H ^ 2 + x ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im) := by
    rw [norm_prod]
    calc ∏ k : Fin 4,
            ‖complexPairGammaPos (c k + ((x : ℂ) - (H : ℂ) * I)) (u k + y) *
              complexPairGammaPos (c k - ((x : ℂ) - (H : ℂ) * I)) (u k - y)‖
        ≤ ∏ k : Fin 4, (Ck k * (1 + H ^ 2 + x ^ 2) ^ (-1 - (c k).im)) := by
          gcongr with k _; exact hpair k
      _ = (∏ k : Fin 4, Ck k) * ∏ k : Fin 4, (1 + H ^ 2 + x ^ 2) ^ (-1 - (c k).im) :=
          Finset.prod_mul_distrib
      _ = (∏ k : Fin 4, Ck k) * (1 + H ^ 2 + x ^ 2) ^ (∑ k : Fin 4, (-1 - (c k).im)) := by
          rw [← Real.rpow_sum_of_pos hpos_base]
      _ = (∏ k : Fin 4, Ck k) * (1 + H ^ 2 + x ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im) := by
          congr 2; simp [Finset.sum_sub_distrib]
  have hpoly : ‖((x : ℂ) - (H : ℂ) * I) ^ 2 + (y : ℂ) ^ 2‖ ≤
      (1 + (y : ℝ) ^ 2) * (1 + H ^ 2 + x ^ 2) := by
    have h := norm_poly_le_mul y x (-H)
    rw [show (x : ℂ) + ((-H : ℝ) : ℂ) * I = (x : ℂ) - (H : ℂ) * I by push_cast; ring,
      show 1 + x ^ 2 + (-H) ^ 2 = 1 + H ^ 2 + x ^ 2 by ring] at h
    exact h
  have hden : ‖(8 : ℂ) * Real.pi‖ = 8 * Real.pi := by
    rw [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsum_im := box_sum_im_bounds hc
  have hsplit : (1 + H ^ 2 + x ^ 2) ^ (-2 : ℝ) ≤ (1 + H ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos_base.le,
      Real.rpow_natCast, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg H, sq_nonneg x]
  rw [deBrangesWilsonIntegrandPos_apply, norm_div, norm_mul, hden]
  calc ‖((x : ℂ) - (H : ℂ) * I) ^ 2 + (y : ℂ) ^ 2‖ *
        ‖∏ k : Fin 4,
            complexPairGammaPos (c k + ((x : ℂ) - (H : ℂ) * I)) (u k + y) *
              complexPairGammaPos (c k - ((x : ℂ) - (H : ℂ) * I)) (u k - y)‖ / (8 * Real.pi)
      ≤ (((1 + (y : ℝ) ^ 2) * (1 + H ^ 2 + x ^ 2)) *
          ((∏ k : Fin 4, Ck k) * (1 + H ^ 2 + x ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im))) /
          (8 * Real.pi) := by gcongr
    _ = C * ((1 + H ^ 2 + x ^ 2) ^ (1 : ℝ) *
          (1 + H ^ 2 + x ^ 2) ^ (-4 - ∑ k : Fin 4, (c k).im)) := by
        rw [Real.rpow_one]; dsimp [C]; ring
    _ = C * (1 + H ^ 2 + x ^ 2) ^ (-3 - ∑ k : Fin 4, (c k).im) := by
        rw [← Real.rpow_add hpos_base]; congr 2; ring
    _ ≤ C * (1 + H ^ 2 + x ^ 2) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hge1_base (by linarith [hsum_im.1])) hC_pos.le
    _ ≤ C * ((1 + H ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) := by gcongr
    _ = C * (1 + H ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by ring

private lemma continuous_shifted_integrand
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (N : ℕ) :
    Continuous (fun x : ℝ ↦
      deBrangesWilsonIntegrandPos c u y ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I)) := by
  set H : ℝ := 2 * (N : ℝ) + 1 / 2
  rw [continuous_iff_continuousAt]
  intro x
  have hzU : (x : ℂ) - (H : ℂ) * I ∈ wilsonStrip N := by
    refine ⟨?_, ?_⟩
    · simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_sub, H]
      linarith
    · simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_sub, H]
      linarith [Nat.cast_nonneg (α := ℝ) N]
  have hzS : (x : ℂ) - (H : ℂ) * I ∉ wilsonPoleFinset c u y N := by
    intro hmem
    obtain ⟨k, r, hr, heq⟩ := mem_wilsonPoleFinset_iff.mp hmem
    have hsum : (wilsonPoleM (u k - y) r : ℝ) + (wilsonPoleMt (u k - y) r : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (lt_wilsonPoleCount_iff (u k - y) N r).mp hr
    have him := congrArg Complex.im heq
    rw [wilsonPolePt_im] at him
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_sub, H] at him
    linarith [(box_im_bounds hc k).1]
  have ha := analyticAt_deBrangesWilsonIntegrandPos_of_mem_strip hc hzU hzS
  have hsh : ContinuousAt (fun t : ℝ ↦ (t : ℂ) - (H : ℂ) * I) x := by fun_prop
  exact ContinuousAt.comp (g := deBrangesWilsonIntegrandPos c u y) ha.continuousAt hsh

private lemma tendsto_inv_one_add_sq_atTop :
    Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp ?_
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  exact tendsto_atTop_add_const_left atTop 1 hsq

private lemma integral_eq_shifted_add_poleSum
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} {y : ℤ}
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16)
    (N : ℕ)
    (hint_bot : Integrable (fun x : ℝ ↦
      deBrangesWilsonIntegrandPos c u y ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I))) :
    (∫ x : ℝ, deBrangesWilsonIntegrandPos c u y (x : ℂ)) =
      (∫ x : ℝ,
        deBrangesWilsonIntegrandPos c u y ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I)) +
      ∑ k : Fin 4, ∑ r ∈ Finset.range (wilsonPoleCount (u k - y) N),
        wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r) := by
  set H : ℝ := 2 * (N : ℝ) + 1 / 2
  set P : ℂ := ∑ k : Fin 4, ∑ r ∈ Finset.range (wilsonPoleCount (u k - y) N),
    wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)
  have hint_top : Integrable (fun x : ℝ ↦ deBrangesWilsonIntegrandPos c u y (x : ℂ)) :=
    integrable_deBrangesWilsonIntegrandPos
      (fun j ↦ by linarith [(box_im_bounds hc j).2])
      (by linarith [(box_sum_im_bounds hc).1]) y
  have htop_lim : Tendsto
      (fun X : ℝ ↦ ∫ x : ℝ in (-X)..X, deBrangesWilsonIntegrandPos c u y (x : ℂ))
      atTop (𝓝 (∫ x : ℝ, deBrangesWilsonIntegrandPos c u y (x : ℂ))) :=
    intervalIntegral_tendsto_integral hint_top tendsto_neg_atTop_atBot tendsto_id
  have hbot_lim : Tendsto
      (fun X : ℝ ↦ ∫ x : ℝ in (-X)..X,
        deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I))
      atTop (𝓝 (∫ x : ℝ, deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint_bot tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨C, hC_pos, R₀, hR₀_ge, hvert⟩ := exists_vertical_bound_deBrangesWilsonIntegrandPos y hc
  have hH_pos : 0 < H := by dsimp [H]; positivity
  have hvert_lim : ∀ σ : ℝ, |σ| = 1 → Tendsto
      (fun X : ℝ ↦ I • ∫ t : ℝ in (-H)..0,
        deBrangesWilsonIntegrandPos c u y (((σ * X : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
    intro σ hσ
    refine squeeze_zero_norm' ?_ (by
      simpa using tendsto_inv_one_add_sq_atTop.const_mul (C * H))
    filter_upwards [eventually_ge_atTop R₀] with X hX
    have hX_pos : 0 < X := lt_of_lt_of_le (by linarith) hX
    have habs : |σ * X| = X := by rw [abs_mul, hσ, one_mul, abs_of_pos hX_pos]
    rw [norm_smul, norm_I, one_mul]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -H) (b := 0) (C := C * (1 + X ^ 2)⁻¹)
      (f := fun t : ℝ ↦ deBrangesWilsonIntegrandPos c u y (((σ * X : ℝ) : ℂ) + (t : ℂ) * I))
      (fun t ht ↦ by
        have ht0 : t ≤ 0 := by
          rw [Set.uIoc_of_le (by linarith : -H ≤ 0)] at ht
          exact ht.2
        have hb := hvert (σ * X) t (by rw [habs]; exact hX) ht0
        have hsq : (σ * X) ^ 2 = X ^ 2 := by
          rw [mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
        rwa [hsq] at hb)
    have hlen : |(0 : ℝ) - (-H)| = H := by rw [sub_neg_eq_add, zero_add, abs_of_pos hH_pos]
    rw [hlen] at hle
    exact le_trans hle (le_of_eq (by ring))
  have hright_lim : Tendsto
      (fun X : ℝ ↦ I • ∫ t : ℝ in (-H)..0,
        deBrangesWilsonIntegrandPos c u y ((X : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
    simpa using hvert_lim 1 (by norm_num)
  have hleft_lim : Tendsto
      (fun X : ℝ ↦ I • ∫ t : ℝ in (-H)..0,
        deBrangesWilsonIntegrandPos c u y (-(X : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [neg_one_mul, ofReal_neg] using hvert_lim (-1) (by norm_num)
  have hrhs_lim : Tendsto
      (fun X : ℝ ↦
        (∫ x : ℝ in (-X)..X, deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)) + P +
          I • (∫ t : ℝ in (-H)..0, deBrangesWilsonIntegrandPos c u y ((X : ℂ) + (t : ℂ) * I)) -
          I • (∫ t : ℝ in (-H)..0, deBrangesWilsonIntegrandPos c u y (-(X : ℂ) + (t : ℂ) * I)))
      atTop
      (𝓝 ((∫ x : ℝ, deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)) + P)) := by
    simpa using ((hbot_lim.add tendsto_const_nhds).add hright_lim).sub hleft_lim
  have hev : (fun X : ℝ ↦ ∫ x : ℝ in (-X)..X, deBrangesWilsonIntegrandPos c u y (x : ℂ)) =ᶠ[atTop]
      fun X : ℝ ↦
        (∫ x : ℝ in (-X)..X, deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)) + P +
          I • (∫ t : ℝ in (-H)..0, deBrangesWilsonIntegrandPos c u y ((X : ℂ) + (t : ℂ) * I)) -
          I • (∫ t : ℝ in (-H)..0, deBrangesWilsonIntegrandPos c u y (-(X : ℂ) + (t : ℂ) * I)) := by
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with X hX
    exact rectangle_residue_identity hc N hX
  exact tendsto_nhds_unique (htop_lim.congr' hev) hrhs_lim

end ContourDecay

/-! ### Section 5: Main Theorem and Non-Vacuity Witness -/

/-- **Rectangle contour residue evaluation for the complex de Branges--Wilson integrand**:
for parameters `c : Fin 4 → ℂ` in the generic box
`‖c k - ((2 * k + 1) - (1 / 8) * I)‖ < 1 / 16` and arbitrary discrete indices `u : Fin 4 → ℤ`,
`y : ℤ`, the sum of the lower-half-plane simple-pole residues up to height `2 * N` converges as
`N → ∞` to the real-line integral `∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)`. -/
theorem tendsto_sum_wilsonPoleTerm_eq_integral
    {c : Fin 4 → ℂ} {u : Fin 4 → ℤ} (y : ℤ)
    (hc : ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∑ k : Fin 4,
          ∑ r ∈ Finset.range
            (if (u k - y).natAbs ≤ 2 * N then (2 * N - (u k - y).natAbs) / 2 + 1 else 0),
            wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r))
      Filter.atTop
      (nhds (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ))) := by
  obtain ⟨C, hC_pos, H₀, _, hhor⟩ := exists_horizontal_bound_deBrangesWilsonIntegrandPos y hc
  set I₀ : ℝ := ∫ x : ℝ, (1 + x ^ 2)⁻¹
  have hH_atTop : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1 / 2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds)
  have hbot_zero : Tendsto
      (fun N : ℕ ↦ ∫ x : ℝ,
        deBrangesWilsonIntegrandPos c u y ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (tendsto_inv_one_add_sq_atTop.comp hH_atTop).const_mul (C * I₀))
    filter_upwards [hH_atTop.eventually (eventually_ge_atTop H₀)] with N hN
    set H : ℝ := 2 * (N : ℝ) + 1 / 2
    have hdom : Integrable (fun x : ℝ ↦ C * (1 + H ^ 2)⁻¹ * (1 + x ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    calc ‖∫ x : ℝ, deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)‖
        ≤ ∫ x : ℝ, ‖deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, C * (1 + H ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
            (ae_of_all _ fun x ↦ hhor N hN x)
      _ = C * I₀ * (1 + (2 * (N : ℝ) + 2⁻¹) ^ 2)⁻¹ := by
          rw [integral_const_mul]; dsimp [I₀, H]; rw [one_div]; ring
  have hlim : Tendsto
      (fun N : ℕ ↦
        (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)) -
        (∫ x : ℝ,
          deBrangesWilsonIntegrandPos c u y ((x : ℂ) - ((2 * (N : ℝ) + 1 / 2 : ℝ) : ℂ) * I)))
      atTop (𝓝 (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ))) := by
    simpa using tendsto_const_nhds.sub hbot_zero
  refine hlim.congr' ?_
  filter_upwards [hH_atTop.eventually (eventually_ge_atTop H₀)] with N hN
  set H : ℝ := 2 * (N : ℝ) + 1 / 2
  have hint_bot : Integrable (fun x : ℝ ↦
      deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)) :=
    (integrable_inv_one_add_sq.const_mul (C * (1 + H ^ 2)⁻¹)).mono'
      (continuous_shifted_integrand hc N).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hhor N hN x)
  have heq := integral_eq_shifted_add_poleSum hc N hint_bot
  change (∫ z : ℝ, deBrangesWilsonIntegrandPos c u y (z : ℂ)) -
      (∫ x : ℝ, deBrangesWilsonIntegrandPos c u y ((x : ℂ) - (H : ℂ) * I)) =
    ∑ k : Fin 4, ∑ r ∈ Finset.range (wilsonPoleCount (u k - y) N),
      wilsonPoleTerm c u k (wilsonPoleM (u k - y) r) (wilsonPoleMt (u k - y) r)
  linear_combination heq

/-- Non-vacuity witness showing the generic box hypothesis of
`tendsto_sum_wilsonPoleTerm_eq_integral` is inhabited. -/
theorem exists_wilsonRectangle_box_params :
    ∃ c : Fin 4 → ℂ,
      ∀ k : Fin 4, ‖c k - (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I)‖ < 1 / 16 :=
  ⟨fun k ↦ (((2 * (k : ℕ) + 1 : ℕ) : ℂ) - (1 / 8 : ℂ) * I), fun k ↦ by
    rw [sub_self, norm_zero]; norm_num⟩

end Complex

end
