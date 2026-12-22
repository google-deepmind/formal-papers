module

public import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Subordination Majorization, Area–Parseval Power Series, and the Bohr Phenomenon

This module develops quantitative subordination majorization, circle $L^2$ Parseval and planar area
power-series identities, and the classical Bohr phenomenon on `Metric.ball (0 : ℂ) 1`: closed-disc
characterizations of `Complex.IsSchwarzMap` and `Complex.IsSubordinate`, scalar disc Möbius
automorphisms `Complex.discMoebius` (`(z - a) / (1 - conj a * z)`) and `(z ± a) / (1 ± a z)` with
Taylor expansions, rotated subordination of bounded holomorphic functions, circle $L^2$ Parseval and
planar Dirichlet-area series, Littlewood's $L^p$ radial/boundary subordination theorems,
Rogosinski's partial-sum and Goluzin's weighted subordination inequalities, Bohr's `1 / 3`
power-series inequality with sharpness on `(1 / 3, 1)`, and the canonical `Prop` statement of
Khasyanov's derivative Bohr radius conjecture.

## Main declarations

- `Complex.isSchwarzMap_iff_mapsTo_closedBall`, `Complex.IsSubordinate.differentiableOn`,
  `Complex.isSubordinate_iff_exists_mapsTo_closedBall`, `Complex.discMoebius`,
  `Complex.taylorCoeffZero_discMoebius_of_one_le`,
  `Complex.exists_norm_eq_one_isSubordinate_add_div_one_add_mul`.
- `Complex.tsum_norm_taylorCoeffZero_sq_mul_pow`,
  `Complex.tsum_norm_taylorCoeffZero_sq_le_of_norm_le`,
  `Complex.setIntegral_ball_norm_deriv_sq`, `Complex.setIntegral_ball_norm_deriv_sq_eq_tsum_succ`.
- `Complex.IsSubordinate.intervalIntegral_norm_rpow_le`,
  `Complex.IsSubordinate.intervalIntegral_norm_rpow_unitCircle_le`,
  `Complex.IsSubordinate.tsum_norm_taylorCoeffZero_sq_mul_pow_le`,
  `Complex.IsSubordinate.sum_Icc_norm_taylorCoeffZero_sq_le`,
  `Complex.IsSubordinate.tsum_ofReal_mul_norm_taylorCoeffZero_sq_le`,
  `Complex.IsSubordinate.tsum_mul_norm_taylorCoeffZero_sq_le`.
- `Complex.tsum_norm_taylorCoeffZero_discMoebius_mul_pow`,
  `Complex.tsum_norm_taylorCoeffZero_mul_pow_le_one`,
  `Complex.tsum_norm_taylorCoeffZero_mul_pow_le_sSup`,
  `Complex.exists_gt_one_tsum_norm_taylorCoeffZero_mul_pow_of_lt`,
  `Complex.KhasyanovDerivBohrConjecture`.

## References

* R.S. Khasyanov, *Area functional and majorant series estimates in the class of bounded
  functions in the disk*, arXiv:2503.16313 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### 1. Schwarz Closed-Ball Equivalence, Disc Möbius Maps, and Bounded Subordination -/

section SchwarzAndMoebius

/-- Closed-ball target characterization of `Complex.IsSchwarzMap`: by Schwarz's lemma, a holomorphic
map on `Metric.ball (0 : ℂ) 1` fixing `0` maps into `Metric.ball (0 : ℂ) 1` if and only if it maps
into `Metric.closedBall (0 : ℂ) 1`. -/
theorem isSchwarzMap_iff_mapsTo_closedBall {ω : ℂ → ℂ} :
    IsSchwarzMap ω ↔ DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
      Set.MapsTo ω (Metric.ball 0 1) (Metric.closedBall 0 1) ∧ ω 0 = 0 := by
  rw [isSchwarzMap_iff]
  refine ⟨fun ⟨hd, hm, h0⟩ ↦ ⟨hd, hm.mono_right ball_subset_closedBall, h0⟩,
    fun ⟨hd, hm, h0⟩ ↦ ⟨hd, fun z hz ↦ ?_, h0⟩⟩
  rw [mem_ball_zero_iff] at hz ⊢
  exact (norm_le_norm_of_mapsTo_ball hd hm h0 hz).trans_lt hz

/-- Closed-ball target characterization of Lindelöf subordination `Complex.IsSubordinate`. -/
theorem isSubordinate_iff_exists_mapsTo_closedBall {f g : ℂ → ℂ} :
    IsSubordinate f g ↔ ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
      Set.MapsTo ω (Metric.ball 0 1) (Metric.closedBall 0 1) ∧ ω 0 = 0 ∧
      Set.EqOn f (g ∘ ω) (Metric.ball 0 1) := by
  simp_rw [isSubordinate_iff, isSchwarzMap_iff_mapsTo_closedBall, and_assoc]

/-- Any function subordinate to a holomorphic function on `Metric.ball (0 : ℂ) 1` is itself
holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSubordinate.differentiableOn {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp h
  exact (hg.comp hω.differentiableOn hω.mapsTo).congr heq

/-- Scalar unit-disc Möbius transformation `(z - a) / (1 - conj a * z)` sending `a` to `0`. -/
noncomputable def discMoebius (a z : ℂ) : ℂ := (z - a) / (1 - starRingEnd ℂ a * z)

/-- Definitional formula for `Complex.discMoebius a` as a function `ℂ → ℂ`. -/
theorem discMoebius_def (a : ℂ) :
    discMoebius a = fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z) := by
  ext z; rw [discMoebius]

/-- Pointwise evaluation formula for `Complex.discMoebius`. -/
@[simp, grind =] theorem discMoebius_apply (a z : ℂ) :
    discMoebius a z = (z - a) / (1 - starRingEnd ℂ a * z) := by rw [discMoebius]

/-- At center `0`, `Complex.discMoebius` is the identity map. -/
theorem discMoebius_zero_left (z : ℂ) : discMoebius 0 z = z := by simp

/-- Evaluation of `Complex.discMoebius a` at `0` equals `-a`. -/
theorem discMoebius_zero_right (a : ℂ) : discMoebius a 0 = -a := by simp

/-- `Complex.discMoebius a` maps `a` to `0`. -/
theorem discMoebius_self (a : ℂ) : discMoebius a a = 0 := by simp

/-- Real-center specialization `discMoebius (a : ℂ) z = (z - a) / (1 - a * z)`. -/
theorem discMoebius_ofReal (a : ℝ) (z : ℂ) :
    discMoebius (a : ℂ) z = (z - (a : ℂ)) / (1 - (a : ℂ) * z) := by simp

/-- Negative real-center specialization `discMoebius (-(a : ℂ)) z = (z + a) / (1 + a * z)`. -/
theorem discMoebius_neg_ofReal (a : ℝ) (z : ℂ) :
    discMoebius (-(a : ℂ)) z = (z + (a : ℂ)) / (1 + (a : ℂ) * z) := by simp [sub_neg_eq_add]

/-- For `‖a‖ < 1`, `Complex.discMoebius a` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_discMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (discMoebius a) (Metric.ball 0 1) := by
  rw [discMoebius_def]
  exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha

/-- For `‖a‖ < 1`, `Complex.discMoebius a` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_discMoebius_ball {a : ℂ} (ha : ‖a‖ < 1) :
    Set.MapsTo (discMoebius a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  rw [discMoebius_def]
  exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha

/-- For `‖a‖ < 1`, `Complex.discMoebius a` maps `Metric.closedBall (0 : ℂ) 1` into itself. -/
theorem mapsTo_discMoebius_closedBall {a : ℂ} (ha : ‖a‖ < 1) :
    Set.MapsTo (discMoebius a) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz ↦ by
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [discMoebius_apply, norm_div]
  have hprod : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hz).trans_lt ha
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z), norm_one (α := ℂ)]
  rw [div_le_one hden_pos]
  have hsq : ‖z - a‖ ^ 2 ≤ ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_sub, normSq_sub, normSq_one, normSq_mul,
      normSq_conj]
    have hre : (1 * starRingEnd ℂ (starRingEnd ℂ a * z)).re = (z * starRingEnd ℂ a).re := by
      have hc : 1 * starRingEnd ℂ (starRingEnd ℂ a * z) = starRingEnd ℂ (z * starRingEnd ℂ a) := by
        simp [mul_comm]
      rw [hc, conj_re]
    have ha2 : normSq a < 1 := by rwa [normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg a)]
    have hz2 : normSq z ≤ 1 := by rwa [normSq_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg z)]
    rw [hre]; nlinarith
  nlinarith [norm_nonneg (z - a)]

/-- On `Metric.ball (0 : ℂ) 1`, `discMoebius (-a)` is a left inverse of `discMoebius a` whenever
`‖a‖ < 1`. -/
theorem leftInvOn_discMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    Set.LeftInvOn (discMoebius (-a)) (discMoebius a) (Metric.ball 0 1) := by
  rw [discMoebius_def, discMoebius_def]
  exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha

/-- For `‖a‖ < 1`, `Complex.discMoebius a` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_discMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    Set.InjOn (discMoebius a) (Metric.ball 0 1) := (leftInvOn_discMoebius ha).injOn

/-- For `‖a‖ < 1`, `Complex.discMoebius a` maps `Metric.ball (0 : ℂ) 1` bijectively onto itself. -/
theorem bijOn_discMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    Set.BijOn (discMoebius a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  have hna : ‖-a‖ < 1 := by simpa using ha
  refine ⟨mapsTo_discMoebius_ball ha, injOn_discMoebius ha, fun w hw ↦
    ⟨discMoebius (-a) w, mapsTo_discMoebius_ball hna hw,
      by simpa using leftInvOn_discMoebius hna hw⟩⟩

/-- Convergent power series of `Complex.discMoebius a` on `Metric.ball (0 : ℂ) 1` for `‖a‖ < 1`. -/
theorem hasSum_discMoebius {a : ℂ} (ha : ‖a‖ < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then -a else
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ a) ^ (n - 1)) * z ^ n) (discMoebius a z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hprod : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hz1.le).trans_lt ha
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    linarith [congrArg norm h, norm_one (α := ℂ)]
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ite_true, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ite_false, Nat.add_sub_cancel]
  have hgeom := (hasSum_geometric_of_norm_lt_one hprod).mul_left (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * z)
  have hval : discMoebius a z - -a =
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * z) * (1 - starRingEnd ℂ a * z)⁻¹ := by
    have hconj : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := by
      rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    rw [discMoebius_apply, sub_neg_eq_add, ← div_eq_mul_inv, div_add' _ _ _ hden,
      div_eq_div_iff hden hden]
    push_cast; linear_combination -z * (1 - starRingEnd ℂ a * z) * hconj
  rw [hval]
  exact hgeom.congr_fun fun k ↦ by rw [mul_pow]; ring

/-- Zeroth Taylor coefficient of `Complex.discMoebius a`. -/
theorem taylorCoeffZero_discMoebius_zero (a : ℂ) :
    taylorCoeffZero (discMoebius a) 0 = -a := by simp [taylorCoeffZero_zero]

/-- Explicit `n`-th Taylor coefficient (`1 ≤ n`) of `Complex.discMoebius a` for `‖a‖ < 1`. -/
theorem taylorCoeffZero_discMoebius_of_one_le {a : ℂ} (ha : ‖a‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (discMoebius a) n = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ a) ^ (n - 1) := by
  rw [taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_discMoebius ha hz) n]
  simp [Nat.one_le_iff_ne_zero.mp hn]

/-- Norm of the `n`-th Taylor coefficient (`1 ≤ n`) of `Complex.discMoebius a` for `‖a‖ < 1`. -/
theorem norm_taylorCoeffZero_discMoebius_of_one_le {a : ℂ} (ha : ‖a‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (discMoebius a) n‖ = (1 - ‖a‖ ^ 2) * ‖a‖ ^ (n - 1) := by
  have hpos : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [taylorCoeffZero_discMoebius_of_one_le ha hn, norm_mul, norm_real, Real.norm_of_nonneg hpos,
    norm_pow, norm_conj]

private lemma norm_ofReal_lt_one {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) : ‖(a : ℂ)‖ < 1 := by
  simp [Real.norm_of_nonneg ha.1, ha.2]

/-- Zeroth Taylor coefficient of `z ↦ (z + a) / (1 + a * z)`. -/
theorem taylorCoeffZero_add_div_one_add_mul_zero (a : ℝ) :
    taylorCoeffZero (fun z : ℂ ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)) 0 = (a : ℂ) := by simp

/-- Explicit `n`-th Taylor coefficient (`1 ≤ n`) of `z ↦ (z + a) / (1 + a * z)` for `a ∈ [0, 1)`.
-/
theorem taylorCoeffZero_add_div_one_add_mul_of_one_le {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (fun z : ℂ ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)) n =
      (-1 : ℂ) ^ (n - 1) * ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (n - 1) := by
  have hfn : (fun z : ℂ ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)) = discMoebius (-(a : ℂ)) :=
    funext fun z ↦ (discMoebius_neg_ofReal a z).symm
  rw [hfn, taylorCoeffZero_discMoebius_of_one_le (by simpa using norm_ofReal_lt_one ha) hn]
  simp only [norm_neg, norm_real, Real.norm_of_nonneg ha.1, map_neg, conj_ofReal]
  rw [show (-(a : ℂ)) ^ (n - 1) = (-1 : ℂ) ^ (n - 1) * (a : ℂ) ^ (n - 1) by
    rw [← mul_pow]; congr 1; ring]
  ring

/-- Norm of the `n`-th Taylor coefficient (`1 ≤ n`) of `z ↦ (z + a) / (1 + a * z)` for
`a ∈ [0, 1)`. -/
theorem norm_taylorCoeffZero_add_div_one_add_mul_of_one_le {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (fun z : ℂ ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)) n‖ =
      (1 - a ^ 2) * a ^ (n - 1) := by
  have hfn : (fun z : ℂ ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)) = discMoebius (-(a : ℂ)) :=
    funext fun z ↦ (discMoebius_neg_ofReal a z).symm
  rw [hfn, norm_taylorCoeffZero_discMoebius_of_one_le (by simpa using norm_ofReal_lt_one ha) hn]
  simp [Real.norm_of_nonneg ha.1]

/-- Zeroth Taylor coefficient of `z ↦ (z - a) / (1 - a * z)`. -/
theorem taylorCoeffZero_sub_div_one_sub_mul_zero (a : ℝ) :
    taylorCoeffZero (fun z : ℂ ↦ (z - (a : ℂ)) / (1 - (a : ℂ) * z)) 0 = -(a : ℂ) := by simp

/-- Explicit `n`-th Taylor coefficient (`1 ≤ n`) of `z ↦ (z - a) / (1 - a * z)` for `a ∈ [0, 1)`.
-/
theorem taylorCoeffZero_sub_div_one_sub_mul_of_one_le {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (fun z : ℂ ↦ (z - (a : ℂ)) / (1 - (a : ℂ) * z)) n =
      ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (n - 1) := by
  have hfn : (fun z : ℂ ↦ (z - (a : ℂ)) / (1 - (a : ℂ) * z)) = discMoebius (a : ℂ) :=
    funext fun z ↦ (discMoebius_ofReal a z).symm
  rw [hfn, taylorCoeffZero_discMoebius_of_one_le (norm_ofReal_lt_one ha) hn]
  simp [Real.norm_of_nonneg ha.1]

/-- Norm of the `n`-th Taylor coefficient (`1 ≤ n`) of `z ↦ (z - a) / (1 - a * z)` for
`a ∈ [0, 1)`. -/
theorem norm_taylorCoeffZero_sub_div_one_sub_mul_of_one_le {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (fun z : ℂ ↦ (z - (a : ℂ)) / (1 - (a : ℂ) * z)) n‖ =
      (1 - a ^ 2) * a ^ (n - 1) := by
  have hfn : (fun z : ℂ ↦ (z - (a : ℂ)) / (1 - (a : ℂ) * z)) = discMoebius (a : ℂ) :=
    funext fun z ↦ (discMoebius_ofReal a z).symm
  rw [hfn, norm_taylorCoeffZero_discMoebius_of_one_le (norm_ofReal_lt_one ha) hn]
  simp [Real.norm_of_nonneg ha.1]

/-- Unimodular scalar multiplication preserves the norm of every Taylor coefficient at `0`. -/
theorem norm_taylorCoeffZero_const_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (f : ℂ → ℂ)
    (n : ℕ) :
    ‖taylorCoeffZero (fun z ↦ u * f z) n‖ = ‖taylorCoeffZero f n‖ := by
  rw [taylorCoeffZero_const_mul, norm_mul, hu, one_mul]

/-- **Subordination of bounded analytic functions to `Complex.discMoebius`.** If `f` is complex
differentiable on `Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1` throughout `Metric.ball (0 : ℂ) 1` and
`‖f 0‖ < 1`, then there exists a unimodular scalar `u : ℂ` (`‖u‖ = 1`) such that `z ↦ u * f z` is
subordinate to `discMoebius (-(‖f 0‖ : ℂ))`. -/
theorem exists_norm_eq_one_isSubordinate_discMoebius {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hf0 : ‖f 0‖ < 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ IsSubordinate (fun z ↦ u * f z) (discMoebius (-(‖f 0‖ : ℂ))) := by
  have hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1 := fun z hz ↦ by
    refine lt_of_le_of_ne (hb z hz) fun heq ↦ ?_
    have hismax : IsMaxOn (norm ∘ f) (Metric.ball 0 1) z := fun w hw ↦ by
      simpa [Function.comp_apply, heq] using hb w hw
    have hconst := eq_const_of_exists_max hf hz hismax (mem_ball_self one_pos)
    simp only [Function.const_apply] at hconst
    exact hf0.ne (hconst ▸ heq)
  obtain ⟨u, hu1, hu0⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * f 0 = (‖f 0‖ : ℂ) := by
    by_cases h0 : f 0 = 0
    · exact ⟨1, norm_one, by simp [h0]⟩
    · refine ⟨(‖f 0‖ : ℂ) / f 0, ?_, div_mul_cancel₀ _ h0⟩
      rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hna : ‖-(‖f 0‖ : ℂ)‖ < 1 := by simp [hf0]
  refine ⟨u, hu1, isSubordinate_of_injOn (hf.const_mul u) (differentiableOn_discMoebius hna)
    (injOn_discMoebius hna) (by simpa using hu0) ?_⟩
  rw [(bijOn_discMoebius hna).image_eq]
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_ball_zero_iff, norm_mul, hu1, one_mul]
  exact hlt z hz

/-- **Subordination of bounded analytic functions to real-center disc automorphisms.** If `f` is
complex differentiable on `Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1` and
`‖f 0‖ < 1`, then there exists `u : ℂ` with `‖u‖ = 1` such that `z ↦ u * f z` is subordinate to
`z ↦ (z + ‖f 0‖) / (1 + ‖f 0‖ * z)`. -/
theorem exists_norm_eq_one_isSubordinate_add_div_one_add_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hf0 : ‖f 0‖ < 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ IsSubordinate (fun z ↦ u * f z)
      (fun z ↦ (z + (‖f 0‖ : ℂ)) / (1 + (‖f 0‖ : ℂ) * z)) := by
  obtain ⟨u, hu, hsub⟩ := exists_norm_eq_one_isSubordinate_discMoebius hf hb hf0
  exact ⟨u, hu, hsub.congr_right fun z _ ↦ discMoebius_neg_ofReal ‖f 0‖ z⟩

private lemma exists_differentiableOn_taylor_remainder {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (m : ℕ) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧ H 0 = taylorCoeffZero g m ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        z ^ m * H z = g z - ∑ j ∈ Finset.range m, taylorCoeffZero g j * z ^ j := by
  let ps : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun k ↦ taylorCoeffZero g (k + m))
  have hps_rad : (1 : ℝ≥0∞) ≤ ps.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    obtain ⟨C, _, hC⟩ := (FormalMultilinearSeries.ofScalars ℂ
      (taylorCoeffZero g)).norm_mul_pow_le_of_lt_radius
      (hρ.trans_le (hasFPowerSeriesOnBall_taylorCoeffZero hg).r_le)
    by_cases hρ0 : (ρ : ℝ) = 0
    · refine FormalMultilinearSeries.le_radius_of_bound _ ‖taylorCoeffZero g m‖ fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, hρ0]
      rcases k with _ | k <;> simp [zero_pow, norm_nonneg]
    · have hρ_pos : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.coe_nonneg (Ne.symm hρ0)
      refine FormalMultilinearSeries.le_radius_of_bound _ (C / (ρ : ℝ) ^ m) fun k ↦ ?_
      have hk := hC (k + m)
      rw [FormalMultilinearSeries.ofScalars_norm, pow_add] at hk
      rw [FormalMultilinearSeries.ofScalars_norm, le_div_iff₀ (pow_pos hρ_pos m)]
      linarith
  have hps_ball : HasFPowerSeriesOnBall ps.sum ps 0 1 :=
    (ps.hasFPowerSeriesOnBall (zero_lt_one.trans_le hps_rad)).mono zero_lt_one hps_rad
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1)
  refine ⟨ps.sum, heball ▸ hps_ball.differentiableOn, ?_, fun z hz ↦ ?_⟩
  · have h0 := hps_ball.hasSum (y := 0) (by simp)
    rw [zero_add] at h0
    have hs0 := hasSum_single 0 (f := fun k : ℕ ↦ ps k fun _ ↦ (0 : ℂ)) fun k hk ↦ by
      simp [ps, zero_pow hk]
    exact h0.unique (by simpa [ps] using hs0)
  · have h1 := (hasSum_nat_add_iff' m).mpr (hasSum_taylorCoeffZero_mul_pow hg hz)
    have h2 := (hps_ball.hasSum (y := z) (heball.symm ▸ hz)).mul_left (z ^ m)
    rw [zero_add] at h2
    exact (h2.congr_fun fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, pow_add]; ring).unique h1

end SchwarzAndMoebius

/-! ### 2. Circle $L^2$ Parseval and Disc Area Power-Series Identities -/

section ParsevalAndArea

/-- **Circle $L^2$ Parseval identity (`tsum` form).** -/
theorem tsum_norm_taylorCoeffZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
  (hasSum_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr1).tsum_eq.trans <|
    congrArg ((2 * Real.pi)⁻¹ * ·) <| intervalIntegral.integral_congr fun θ _ ↦ by
      rw [mul_comm Complex.I (θ : ℂ)]

private lemma sum_range_norm_taylorCoeffZero_sq_le_of_norm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {M : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖taylorCoeffZero f n‖ ^ 2 ≤ M ^ 2 := by
  have htend : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, ‖taylorCoeffZero f n‖ ^ 2)) := by
    simpa using ((by fun_prop : Continuous fun r : ℝ ↦
      ∑ n ∈ Finset.range N, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)).tendsto 1).mono_left
        nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hmem : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
    fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  calc ∑ n ∈ Finset.range N, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)
      ≤ ∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) :=
        (summable_norm_taylorCoeffZero_sq_mul_pow hf hr0.le hr1).sum_le_tsum _
          fun n _ ↦ by positivity
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
        tsum_norm_taylorCoeffZero_sq_mul_pow hf hr0.le hr1
    _ ≤ (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), M ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ intervalIntegrable_const
            fun θ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hb _ (hmem θ)) 2)
          (inv_nonneg.mpr Real.two_pi_pos.le)
        exact ContinuousOn.intervalIntegrable
          ((hf.continuousOn.comp (by fun_prop) fun θ _ ↦ hmem θ).norm.pow 2)
    _ = M ^ 2 := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [Real.pi_pos.ne']

/-- **Bounded $H^\infty \implies \ell^2$ summability.** If `f` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and bounded in modulus by `M`, then its Taylor coefficients at `0` are
square-summable. -/
theorem summable_norm_taylorCoeffZero_sq_of_norm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {M : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sum_range_norm_taylorCoeffZero_sq_le_of_norm_le hf hb)

/-- **Bounded $H^\infty \implies \ell^2$ Parseval inequality.** If `f` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and bounded in modulus by `M`, then
`∑' n, ‖taylorCoeffZero f n‖ ^ 2 ≤ M ^ 2`. -/
theorem tsum_norm_taylorCoeffZero_sq_le_of_norm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {M : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 ≤ M ^ 2 :=
  (summable_norm_taylorCoeffZero_sq_of_norm_le hf hb).tsum_le_of_sum_range_le
    (sum_range_norm_taylorCoeffZero_sq_le_of_norm_le hf hb)

/-- Shifted Dirichlet-area series summability
`Summable (fun n ↦ (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)))` for `0 ≤ r < 1`.
-/
theorem summable_succ_mul_norm_taylorCoeffZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1))) := by
  have hderiv := (summable_norm_taylorCoeffZero_sq_mul_pow (hf.deriv isOpen_ball) hr0 hr1).mul_left
    (r ^ 2)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hderiv
  rw [taylorCoeffZero_deriv, norm_mul, norm_natCast, mul_pow,
    show r ^ (2 * (n + 1)) = r ^ 2 * r ^ (2 * n) by ring]
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    nlinarith
  have hnn : 0 ≤ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * (r ^ 2 * r ^ (2 * n)) := by positivity
  calc ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * (r ^ 2 * r ^ (2 * n))
      = ((n + 1 : ℕ) : ℝ) * (‖taylorCoeffZero f (n + 1)‖ ^ 2 * (r ^ 2 * r ^ (2 * n))) := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (‖taylorCoeffZero f (n + 1)‖ ^ 2 * (r ^ 2 * r ^ (2 * n))) :=
        mul_le_mul_of_nonneg_right hle hnn
    _ = r ^ 2 * ((((n + 1 : ℕ) : ℝ) ^ 2 * ‖taylorCoeffZero f (n + 1)‖ ^ 2) * r ^ (2 * n)) := by
        ring

/-- Unshifted Dirichlet-area series summability
`Summable (fun n ↦ n * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n))` for `0 ≤ r < 1`. -/
theorem summable_natCast_mul_norm_taylorCoeffZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) :=
  (summable_nat_add_iff 1).mp (summable_succ_mul_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr1)

/-- **Planar disc area power-series identity (`n + 1` shifted form).** For `f` complex
differentiable on `Metric.ball (0 : ℂ) 1` and `0 ≤ r < 1`, the Dirichlet area integral on
`Metric.ball (0 : ℂ) r` equals
`π * ∑' n, (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))`. -/
theorem setIntegral_ball_norm_deriv_sq_eq_tsum_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂volume) =
      Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 *
        r ^ (2 * (n + 1)) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · have hdf : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
    have hint : IntegrableOn (fun z : ℂ ↦ ‖deriv f z‖ ^ 2) (Metric.ball 0 r) volume :=
      (((hdf.continuousOn.mono (closedBall_subset_ball hr1)).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    rw [setIntegral_ball_eq_integral_circleAverage hint]
    let F : ℕ → ℝ → ℝ := fun n ρ ↦ Real.pi * ((n + 1 : ℕ) : ℝ) *
      ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ((2 * ((n + 1 : ℕ) : ℝ)) * ρ ^ (2 * n + 1))
    have hpt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
        (2 * Real.pi * ρ) • Real.circleAverage (fun z ↦ ‖deriv f z‖ ^ 2) 0 ρ =
          ∑' n : ℕ, F n ρ := fun ρ ⟨hρ0, hρr⟩ ↦ by
      rw [Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
      have hpar := tsum_norm_taylorCoeffZero_sq_mul_pow hdf hρ0.le (hρr.trans hr1)
      have hmap : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv f (circleMap 0 ρ θ)‖ ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by simp [circleMap]
      rw [hmap, ← hpar, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [taylorCoeffZero_deriv, norm_mul, norm_natCast, mul_pow]
      dsimp only [F]; rw [pow_succ]; ring
    have hF_nn : ∀ n : ℕ, ∀ ρ ∈ Set.Ioo (0 : ℝ) r, 0 ≤ F n ρ := fun n ρ hρ ↦ by
      dsimp only [F]; have : 0 ≤ ρ := hρ.1.le; positivity
    have hF_int : ∀ n : ℕ, ∫ ρ in Set.Ioo (0 : ℝ) r, F n ρ =
        Real.pi * (((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 *
          r ^ (2 * (n + 1))) := fun n ↦ by
      dsimp only [F]
      rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr_pos.le, intervalIntegral.integral_const_mul,
        integral_pow]
      have h2n : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      have hpos : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      rw [h2n, zero_pow (by omega), sub_zero]
      push_cast; field_simp [hpos]; ring
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioo (0 : ℝ) r)) :=
      fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable
    have hsum_area := (summable_succ_mul_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr1).mul_left
      Real.pi
    have hne_top : (∑' n : ℕ, ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ‖F n ρ‖ₑ ∂volume) ≠ ⊤ := by
      have hterm : ∀ n : ℕ, (∫⁻ ρ in Set.Ioo (0 : ℝ) r, ‖F n ρ‖ₑ ∂volume) =
          ENNReal.ofReal (Real.pi * (((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 *
            r ^ (2 * (n + 1)))) := fun n ↦ by
        have hintF : IntegrableOn (F n) (Set.Ioo (0 : ℝ) r) volume :=
          ((by fun_prop : Continuous (F n)).continuousOn.integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self
        rw [← hF_int n, ofReal_integral_eq_lintegral_ofReal hintF
          ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ hF_nn n ρ hρ)]
        exact setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (hF_nn n ρ hρ)]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_area]
      exact ENNReal.ofReal_ne_top
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_tsum hmeas hne_top]
    simp_rw [hF_int]; rw [tsum_mul_left]

/-- **Planar disc area power-series identity.** For `f` complex differentiable on
`Metric.ball (0 : ℂ) 1` and `0 ≤ r < 1`,
`∫ z in ball 0 r, ‖deriv f z‖ ^ 2 = π * ∑' n, n * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)`. -/
theorem setIntegral_ball_norm_deriv_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂volume) =
      Real.pi * ∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) := by
  rw [setIntegral_ball_norm_deriv_sq_eq_tsum_succ hf hr0 hr1]
  congr 1
  rw [(summable_natCast_mul_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr1).tsum_eq_zero_add]
  simp

end ParsevalAndArea

/-! ### 3. Littlewood's, Rogosinski's, and Goluzin's Subordination Theorems -/

section LittlewoodRogosinskiGoluzin

private lemma circleAverage_eq_integral_circleChar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂ → E) (r : ℝ) :
    Real.circleAverage g 0 r =
      ∫ θ : AddCircle (1 : ℝ), g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def,
    ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
    dsimp only; rw [PolydiscHardyCore.circleChar_def, AddCircle.fourier_apply, one_zsmul, add_zero])

private lemma harmonicOnNhd_comp_analytic {u : ℂ → ℝ} {φ : ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hu : HarmonicOnNhd u V) (hφ : DifferentiableOn ℂ φ U)
    (hU : IsOpen U) (hmap : Set.MapsTo φ U V) : HarmonicOnNhd (u ∘ φ) U := fun z hz ↦ by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hV (φ z) (hmap hz)
  obtain ⟨F, hF_an, hF_re⟩ := (hu.mono hbr).exists_analyticOnNhd_ball_re_eq (z := φ z) (R := r)
  have hφ_an : AnalyticAt ℂ φ z := hφ.analyticAt (hU.mem_nhds hz)
  refine (harmonicAt_congr_nhds ?_).mpr ((hF_an (φ z) (mem_ball_self hr)).comp hφ_an).harmonicAt_re
  filter_upwards [hφ_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with w hw
  exact (hF_re hw).symm

private lemma norm_rpow_le_planarPoissonIntegral_unit {G : ℂ → ℂ} {R' : ℝ} (hR' : 1 < R')
    (hG : DifferentiableOn ℂ G (Metric.ball 0 R')) {p : ℝ} (hp : 0 < p)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖G w‖ ^ p ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ ‖G ζ‖ ^ p) 0 1 w := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  obtain ⟨φ, hφ⟩ : ∃ φ : AddCircle (1 : ℝ), (‖w‖ : ℂ) * PolydiscHardyCore.circleChar φ = w := by
    by_cases hw0 : w = 0
    · exact ⟨0, by simp [hw0]⟩
    · refine ⟨((Complex.arg w / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [PolydiscHardyCore.circleChar_coe_real]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) =
          (Complex.arg w : ℂ) * Complex.I := by
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        push_cast; field_simp [h2pi]
      rw [harg, Complex.norm_mul_exp_arg_mul_I]
  have hsub := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn
    hR' hG hp (norm_nonneg w) hw1 φ
  rw [hφ] at hsub
  refine hsub.trans_eq ?_
  rw [TauCeti.planarPoissonIntegral_def,
    circleAverage_eq_integral_circleChar (poissonKernel 0 w • fun ζ ↦ ‖G ζ‖ ^ p) 1]
  refine integral_congr_ae (Eventually.of_forall fun ψ ↦ ?_)
  simp only [ofReal_one, one_mul, smul_eq_mul]
  congr 1
  rw [PolydiscHardyCore.poissonKernel_def, poissonKernel_def, sub_zero, sub_zero,
    PolydiscHardyCore.norm_circleChar, one_pow]
  congr 2
  have hmul : ((1 : ℂ) - (‖w‖ : ℂ) * PolydiscHardyCore.circleChar (φ - ψ)) *
      PolydiscHardyCore.circleChar ψ = PolydiscHardyCore.circleChar ψ - w := by
    rw [sub_eq_add_neg φ ψ, PolydiscHardyCore.circleChar_add, sub_mul, one_mul,
      ← mul_assoc (‖w‖ : ℂ), hφ, mul_assoc, ← PolydiscHardyCore.circleChar_add, neg_add_cancel,
      PolydiscHardyCore.circleChar_zero, mul_one]
  have hn := congrArg norm hmul
  rwa [norm_mul, PolydiscHardyCore.norm_circleChar, mul_one] at hn

/-- **Littlewood's Subordination Theorem.** If `f` is subordinate to a holomorphic function `g` on
`Metric.ball (0 : ℂ) 1`, then for every `0 ≤ p` and every radius `0 ≤ r < 1`,
`∫ θ in 0..2π, ‖f (r e^{iθ})‖ ^ p ≤ ∫ θ in 0..2π, ‖g (r e^{iθ})‖ ^ p`. -/
theorem IsSubordinate.intervalIntegral_norm_rpow_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {p : ℝ} (hp : 0 ≤ p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [h.map_zero_eq]
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp h
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (hg.comp hω.differentiableOn hω.mapsTo).congr heq
  have h_for_R : ∀ R ∈ Set.Ioo r 1,
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
        Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 R := fun R ⟨hrR, hR1⟩ ↦ by
    have hR0 : 0 < R := hr_pos.trans hrR
    let s : ℝ := (r + R) / 2
    have hrs : r < s := by dsimp [s]; linarith
    have hsR : s < R := by dsimp [s]; linarith
    have hs1 : s < 1 := hsR.trans hR1
    let G : ℂ → ℂ := fun w ↦ g ((R : ℂ) * w)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R⁻¹) :=
      hg.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, norm_real, Real.norm_of_nonneg hR0.le]
        exact (mul_lt_mul_of_pos_left hw hR0).trans_eq (mul_inv_cancel₀ hR0.ne')
    let φ : ℂ → ℂ := fun z ↦ (R : ℂ)⁻¹ * ω z
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 s) :=
      (hω.differentiableOn.mono (ball_subset_ball hs1.le)).const_mul _
    have hφ_maps : Set.MapsTo φ (Metric.ball 0 s) (Metric.ball 0 1) := fun z hz ↦ by
      have hωz : ‖ω z‖ ≤ ‖z‖ := hω.norm_le_norm (ball_subset_ball hs1.le hz)
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hR0.le, inv_mul_lt_iff₀ hR0, mul_one]
      exact hωz.trans_lt (hz.trans hsR)
    let u : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun ζ ↦ ‖G ζ‖ ^ p) 0 1
    have hG_ci : CircleIntegrable (fun ζ ↦ ‖G ζ‖ ^ p) 0 1 :=
      ContinuousOn.circleIntegrable' ((hG_diff.continuousOn.mono (by
        rw [abs_one]; exact sphere_subset_closedBall.trans
          (closedBall_subset_ball ((one_lt_inv₀ hR0).mpr hR1)))).norm.rpow_const
        fun _ _ ↦ Or.inr hp_pos.le)
    have hu_harm : HarmonicOnNhd u (Metric.ball 0 1) :=
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hG_ci).mono
        (Set.disjoint_right.mp (by simpa using sphere_disjoint_ball))
    have huφ_harm : HarmonicOnNhd (u ∘ φ) (Metric.closedBall 0 |r|) :=
      (harmonicOnNhd_comp_analytic isOpen_ball hu_harm hφ_diff isOpen_ball hφ_maps).mono
        (closedBall_subset_ball (by rw [abs_of_pos hr_pos]; exact hrs))
    have hsub_sph : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) s := by
      rw [abs_of_pos hr_pos]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hrs)
    have havg_le : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
        Real.circleAverage (u ∘ φ) 0 r := by
      refine Real.circleAverage_mono
        (((hf.continuousOn.mono (hsub_sph.trans (ball_subset_ball hs1.le))).norm.rpow_const
          fun _ _ ↦ Or.inr hp_pos.le).circleIntegrable')
        (huφ_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable' fun z hz ↦ ?_
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := hsub_sph.trans (ball_subset_ball hs1.le) hz
      have hfz : f z = G (φ z) := by
        rw [heq hz1]; dsimp only [Function.comp_apply, G, φ]
        rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hR0.ne'), one_mul]
      rw [hfz]
      exact norm_rpow_le_planarPoissonIntegral_unit ((one_lt_inv₀ hR0).mpr hR1) hG_diff hp_pos
        (hφ_maps (hsub_sph hz))
    have huφ0 : Real.circleAverage (u ∘ φ) 0 r = u 0 := by
      have hm := InnerProductSpace.HarmonicOnNhd.circleAverage_eq huφ_harm
      have hφ0 : φ 0 = 0 := by simp [φ, hω.map_zero]
      simpa [Function.comp_apply, hφ0] using hm
    have hu0 : u 0 = Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 R := by
      dsimp only [u]
      rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, Real.circleAverage_def]
      congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hpk : poissonKernel 0 0 (circleMap 0 1 θ) = 1 := by
        rw [poissonKernel_def, sub_zero, sub_zero, norm_zero]
        have hn1 : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
        rw [hn1]; norm_num
      change poissonKernel 0 0 (circleMap 0 1 θ) * ‖G (circleMap 0 1 θ)‖ ^ p =
        ‖g (circleMap 0 R θ)‖ ^ p
      rw [hpk, one_mul]; simp [G, circleMap]
    exact (havg_le.trans_eq huφ0).trans_eq hu0
  have htend : Tendsto (fun R : ℝ ↦ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 R)
      (𝓝[>] r) (𝓝 (Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r)) := by
    let R₁ : ℝ := (r + 1) / 2
    have hrR₁ : r < R₁ := by dsimp [R₁]; linarith
    have hR₁1 : R₁ < 1 := by dsimp [R₁]; linarith
    have hg_cont : ContinuousOn (fun z ↦ ‖g z‖ ^ p) (Metric.closedBall 0 R₁) :=
      (hg.continuousOn.mono (closedBall_subset_ball hR₁1)).norm.rpow_const
        fun _ _ ↦ Or.inr hp_pos.le
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn hg_cont
    simp_rw [Real.circleAverage_def, smul_eq_mul]
    refine Filter.Tendsto.const_mul (2 * Real.pi)⁻¹ ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT hrR₁] with R ⟨hrR, hRR₁⟩
      have hR0 : 0 ≤ R := (hr_pos.trans hrR).le
      exact (hg_cont.comp_continuous (continuous_circleMap 0 R) fun θ ↦ by
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hR0]
        exact hRR₁.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hrR₁] with R ⟨hrR, hRR₁⟩
      have hR0 : 0 ≤ R := (hr_pos.trans hrR).le
      refine Eventually.of_forall fun θ _ ↦ hB (circleMap 0 R θ) ?_
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hR0]; exact hRR₁.le
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hc : Continuous (fun R : ℝ ↦ circleMap 0 R θ) := by unfold circleMap; fun_prop
      have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) R₁ := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr_pos]; exact hrR₁
      exact ((hg_cont.continuousAt (closedBall_mem_nhds_of_mem hmem)).tendsto.comp
        (hc.tendsto r)).mono_left nhdsWithin_le_nhds
  have havg : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤
      Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r :=
    ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hr1] with R hR using h_for_R R hR)
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
    mul_le_mul_iff_right₀ (inv_pos.mpr Real.two_pi_pos)] at havg
  simpa [circleMap] using havg

/-- **Boundary $S^1$ corollary of Littlewood's Subordination Theorem.** If `IsSubordinate f g` and
both `f` and `g` belong to `DiffContOnCl ℂ _ (Metric.ball 0 1)`, then for every `0 ≤ p`,
`∫ θ in 0..2π, ‖f (e^{iθ})‖ ^ p ≤ ∫ θ in 0..2π, ‖g (e^{iθ})‖ ^ p`. -/
theorem IsSubordinate.intervalIntegral_norm_rpow_unitCircle_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hf : DiffContOnCl ℂ f (Metric.ball 0 1))
    (hg : DiffContOnCl ℂ g (Metric.ball 0 1)) {p : ℝ} (hp : 0 ≤ p) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp
  have hrad_tend : ∀ {h₀ : ℂ → ℂ}, DiffContOnCl ℂ h₀ (Metric.ball 0 1) →
      Tendsto (fun r : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖h₀ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)
        (𝓝[<] (1 : ℝ))
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h₀ (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p)) := by
    intro h₀ hh₀
    have hcont_cl : ContinuousOn (fun z : ℂ ↦ ‖h₀ z‖ ^ p) (Metric.closedBall 0 1) := by
      have hc : ContinuousOn h₀ (Metric.closedBall 0 1) := by
        simpa [closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)] using hh₀.continuousOn
      exact hc.norm.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont_cl
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      exact (hcont_cl.comp_continuous (by fun_prop) fun θ ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
      refine Eventually.of_forall fun θ _ ↦ hB _ ?_
      rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1.le
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
      have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (𝓝[<] (1 : ℝ)) (𝓝[Metric.closedBall 0 1] (Complex.exp ((θ : ℂ) * Complex.I))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
        rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1.le
      exact (hcont_cl (Complex.exp ((θ : ℂ) * Complex.I))
        (by simp [Complex.norm_exp_ofReal_mul_I])).tendsto.comp ht
  exact le_of_tendsto_of_tendsto (hrad_tend hf) (hrad_tend hg) (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact h.intervalIntegral_norm_rpow_le hg.differentiableOn hp_pos.le hr0.le hr1)

/-- **$L^2$ Parseval subordination on `[0, 1)` (in `ℝ`).** For `IsSubordinate f g`,
`DifferentiableOn ℂ g (Metric.ball 0 1)`, and `0 ≤ r < 1`,
`∑' n, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) ≤ ∑' n, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n)`. -/
theorem IsSubordinate.tsum_norm_taylorCoeffZero_sq_mul_pow_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) ≤
      ∑' n : ℕ, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) := by
  have hf := h.differentiableOn hg
  rw [tsum_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr1,
    tsum_norm_taylorCoeffZero_sq_mul_pow hg hr0 hr1]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  simpa only [Real.rpow_two] using h.intervalIntegral_norm_rpow_le hg zero_le_two hr0 hr1

/-- **$L^2$ Parseval subordination on `[0, 1]` (in `ℝ≥0∞`).** For `IsSubordinate f g`,
`DifferentiableOn ℂ g (Metric.ball 0 1)`, and `0 ≤ r ≤ 1`,
`∑' n, ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n))` is at most
`∑' n, ENNReal.ofReal (‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n))`. -/
theorem IsSubordinate.tsum_ofReal_norm_taylorCoeffZero_sq_mul_pow_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑' n : ℕ, ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n))) ≤
      ∑' n : ℕ, ENNReal.ofReal (‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n)) := by
  have hf := h.differentiableOn hg
  rcases lt_or_eq_of_le hr1 with hr_lt | rfl
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr_lt),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_norm_taylorCoeffZero_sq_mul_pow hg hr0 hr_lt)]
    exact ENNReal.ofReal_le_ofReal (h.tsum_norm_taylorCoeffZero_sq_mul_pow_le hg hr0 hr_lt)
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have hc : Continuous (fun ρ : ℝ ↦ ∑ n ∈ Finset.range N,
        ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n))) :=
      continuous_finsetSum _ fun n _ ↦ ENNReal.continuous_ofReal.comp (by fun_prop)
    have htend : Tendsto (fun ρ : ℝ ↦ ∑ n ∈ Finset.range N,
        ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n))) (𝓝[<] (1 : ℝ))
        (𝓝 (∑ n ∈ Finset.range N, ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * 1 ^ (2 * n)))) :=
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ ⟨hρ0, hρ1⟩
    calc ∑ n ∈ Finset.range N, ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n))
        ≤ ∑' n : ℕ, ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * ρ ^ (2 * n)) := sum_le_tsum _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (‖taylorCoeffZero g n‖ ^ 2 * ρ ^ (2 * n)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_norm_taylorCoeffZero_sq_mul_pow hf hρ0.le hρ1),
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_norm_taylorCoeffZero_sq_mul_pow hg hρ0.le hρ1)]
          exact ENNReal.ofReal_le_ofReal (h.tsum_norm_taylorCoeffZero_sq_mul_pow_le hg hρ0.le hρ1)
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (‖taylorCoeffZero g n‖ ^ 2 * 1 ^ (2 * n)) :=
          tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal <| by
            rw [one_pow]; exact mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1.le) (sq_nonneg _)

/-- **Rogosinski's Partial-Sum Theorem (`Finset.range` form).** If `IsSubordinate f g` and `g` is
complex differentiable on `Metric.ball (0 : ℂ) 1`, then for every `N : ℕ`,
`∑ k ∈ Finset.range N, ‖taylorCoeffZero f k‖ ^ 2 ≤ ∑ k ∈ Finset.range N, ‖taylorCoeffZero g k‖ ^ 2`.
-/
theorem IsSubordinate.sum_range_norm_taylorCoeffZero_sq_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖taylorCoeffZero f k‖ ^ 2 ≤
      ∑ k ∈ Finset.range N, ‖taylorCoeffZero g k‖ ^ 2 := by
  rcases N with _ | M
  · simp
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp h
  let P : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (M + 1), taylorCoeffZero g k * w ^ k
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) := by fun_prop
  have hP_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if k < M + 1 then taylorCoeffZero g k else 0) * w ^ k) (P w) :=
    fun w _ ↦ by
      have hs : HasSum (fun k : ℕ ↦ (if k < M + 1 then taylorCoeffZero g k else 0) * w ^ k)
          (∑ k ∈ Finset.range (M + 1),
            (if k < M + 1 then taylorCoeffZero g k else 0) * w ^ k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          have hnot : ¬ k < M + 1 := Finset.mem_range.not.mp hk; simp [hnot]
      have hsum_eq : ∑ k ∈ Finset.range (M + 1),
          (if k < M + 1 then taylorCoeffZero g k else 0) * w ^ k = P w :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hlt : k < M + 1 := Finset.mem_range.mp hk; simp [hlt]
      rwa [hsum_eq] at hs
  have hP_coeff : ∀ k : ℕ, taylorCoeffZero P k = if k < M + 1 then taylorCoeffZero g k else 0 :=
    taylorCoeffZero_eq_of_hasSum_on_ball hP_sum
  obtain ⟨H, hH_diff, _, hH_mul⟩ := exists_differentiableOn_taylor_remainder hg (M + 1)
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hω_eq : ∀ z : ℂ, ω z = z * ψ z := fun z ↦ by
    have hs := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at hs; exact hs.symm
  let Q : ℂ → ℂ := fun z ↦ ψ z ^ (M + 1) * H (ω z)
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) :=
    (hψ_diff.pow (M + 1)).mul (hH_diff.comp hω.differentiableOn hω.mapsTo)
  have hf_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = P (ω z) + z ^ (M + 1) * Q z := fun z hz ↦ by
    have h1 : g (ω z) - P (ω z) = (ω z) ^ (M + 1) * H (ω z) := (hH_mul (ω z) (hω.mapsTo hz)).symm
    have hpow : (ω z) ^ (M + 1) = z ^ (M + 1) * ψ z ^ (M + 1) := by rw [hω_eq z, mul_pow]
    rw [hpow] at h1; rw [heq hz, Function.comp_apply]; dsimp only [Q]; linear_combination h1
  have hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (taylorCoeffZero (P ∘ ω) k +
        (if k < M + 1 then 0 else taylorCoeffZero Q (k - (M + 1)))) * z ^ k) (f z) :=
    fun z hz ↦ by
      have hs1 := hasSum_taylorCoeffZero_mul_pow (hP_diff.comp hω.differentiableOn hω.mapsTo) hz
      have hs2 : HasSum (fun k : ℕ ↦
          (if k < M + 1 then 0 else taylorCoeffZero Q (k - (M + 1))) * z ^ k)
          (z ^ (M + 1) * Q z) := by
        rw [← hasSum_nat_add_iff' (M + 1),
          Finset.sum_eq_zero fun i hi ↦ by
            have hlt : i < M + 1 := Finset.mem_range.mp hi
            simp [hlt], sub_zero]
        exact ((hasSum_taylorCoeffZero_mul_pow hQ_diff hz).mul_left (z ^ (M + 1))).congr_fun
          fun m ↦ by
            have hlt : ¬ (m + (M + 1) < M + 1) := by omega
            simp only [hlt, ite_false, Nat.add_sub_cancel, pow_add]; ring
      rw [hf_eq z hz]; exact (hs1.add hs2).congr_fun fun k ↦ by ring
  have hcoeff_eq : ∀ k ∈ Finset.range (M + 1),
      taylorCoeffZero f k = taylorCoeffZero (P ∘ ω) k := fun k hk ↦ by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hf_sum k]; simp [Finset.mem_range.mp hk]
  have hsub_P : IsSubordinate (P ∘ ω) P := isSubordinate_iff.mpr ⟨ω, hω, fun _ _ ↦ rfl⟩
  have htsum := hsub_P.tsum_ofReal_norm_taylorCoeffZero_sq_mul_pow_le hP_diff zero_le_one le_rfl
  simp only [one_pow, mul_one] at htsum
  have hL : ENNReal.ofReal (∑ k ∈ Finset.range (M + 1), ‖taylorCoeffZero f k‖ ^ 2) ≤
      ∑' k : ℕ, ENNReal.ofReal (‖taylorCoeffZero (P ∘ ω) k‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff_eq k hk]]
    exact sum_le_tsum _
  have hR : (∑' k : ℕ, ENNReal.ofReal (‖taylorCoeffZero P k‖ ^ 2)) =
      ENNReal.ofReal (∑ k ∈ Finset.range (M + 1), ‖taylorCoeffZero g k‖ ^ 2) := by
    rw [tsum_eq_sum (s := Finset.range (M + 1)) fun k hk ↦ by
        have hnot : ¬ k < M + 1 := Finset.mem_range.not.mp hk
        simp [hP_coeff k, hnot],
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hlt : k < M + 1 := Finset.mem_range.mp hk
      simp [hP_coeff k, hlt]
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
    ((hL.trans htsum).trans_eq hR)

/-- **Rogosinski's Partial-Sum Theorem.** If `IsSubordinate f g` and `g` is complex differentiable
on `Metric.ball (0 : ℂ) 1`, then for every `N : ℕ`,
`∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffZero f k‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffZero g k‖ ^ 2`.
-/
private theorem IsSubordinate.sum_Icc_norm_taylorCoeffZero_sq_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffZero f k‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffZero g k‖ ^ 2 := by
  have hrange := h.sum_range_norm_taylorCoeffZero_sq_le hg (N + 1)
  have hsplit : ∀ ψ : ℂ → ℂ,
      ∑ k ∈ Finset.range (N + 1), ‖taylorCoeffZero ψ k‖ ^ 2 =
        ‖ψ 0‖ ^ 2 + ∑ k ∈ Finset.Icc 1 N, ‖taylorCoeffZero ψ k‖ ^ 2 := fun ψ ↦ by
    have hunion : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_insert (by simp), taylorCoeffZero_zero]
  rw [hsplit f, hsplit g, h.map_zero_eq] at hrange
  linarith

private lemma abel_sum_range_succ (v A : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), v j * A j =
      (∑ k ∈ Finset.range M, (v k - v (k + 1)) * ∑ i ∈ Finset.range (k + 1), A i) +
        v M * ∑ i ∈ Finset.range (M + 1), A i := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun j ↦ v j * A j) (m + 1), ih,
      Finset.sum_range_succ (f := fun k ↦ (v k - v (k + 1)) * ∑ i ∈ Finset.range (k + 1), A i) m,
      Finset.sum_range_succ A (m + 1)]
    ring

private lemma sum_range_succ_eq_sum_Icc (c : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), c (i + 1) = ∑ m ∈ Finset.Icc 1 (k + 1), c m :=
  Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ by
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-- **Finite weighted Goluzin subordination inequality.** If `IsSubordinate f g`, `g` is complex
differentiable on `Metric.ball (0 : ℂ) 1`, and `w : ℕ → ℝ` is nonnegative and antitone on
`Set.Ici 1`, then for every `N : ℕ`, `∑ k ∈ Finset.Icc 1 N, w k * ‖taylorCoeffZero f k‖ ^ 2` is at
most `∑ k ∈ Finset.Icc 1 N, w k * ‖taylorCoeffZero g k‖ ^ 2`. -/
theorem IsSubordinate.sum_Icc_mul_norm_taylorCoeffZero_sq_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {w : ℕ → ℝ} (hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n) (hw_anti : AntitoneOn w (Set.Ici 1)) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, w k * ‖taylorCoeffZero f k‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 N, w k * ‖taylorCoeffZero g k‖ ^ 2 := by
  rcases N with _ | M
  · simp
  rw [← sum_range_succ_eq_sum_Icc (fun m ↦ w m * ‖taylorCoeffZero f m‖ ^ 2) M,
    ← sum_range_succ_eq_sum_Icc (fun m ↦ w m * ‖taylorCoeffZero g m‖ ^ 2) M,
    abel_sum_range_succ (fun j ↦ w (j + 1)) (fun j ↦ ‖taylorCoeffZero f (j + 1)‖ ^ 2) M,
    abel_sum_range_succ (fun j ↦ w (j + 1)) (fun j ↦ ‖taylorCoeffZero g (j + 1)‖ ^ 2) M]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
  · have hdiff : 0 ≤ w (k + 1) - w (k + 1 + 1) :=
      sub_nonneg.mpr (hw_anti (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega))
    refine mul_le_mul_of_nonneg_left ?_ hdiff
    rw [sum_range_succ_eq_sum_Icc (fun m ↦ ‖taylorCoeffZero f m‖ ^ 2) k,
      sum_range_succ_eq_sum_Icc (fun m ↦ ‖taylorCoeffZero g m‖ ^ 2) k]
    exact h.sum_Icc_norm_taylorCoeffZero_sq_le hg (k + 1)
  · refine mul_le_mul_of_nonneg_left ?_ (hw_nn (M + 1) (by omega))
    rw [sum_range_succ_eq_sum_Icc (fun m ↦ ‖taylorCoeffZero f m‖ ^ 2) M,
      sum_range_succ_eq_sum_Icc (fun m ↦ ‖taylorCoeffZero g m‖ ^ 2) M]
    exact h.sum_Icc_norm_taylorCoeffZero_sq_le hg (M + 1)

/-- **Goluzin's Weighted Subordination Theorem (`ℝ≥0∞` form).** For `IsSubordinate f g`,
`DifferentiableOn ℂ g (Metric.ball 0 1)`, and any weight `w : ℕ → ℝ` that is nonnegative and
antitone on `Set.Ici 1`, `∑' n, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2)` is at
most `∑' n, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)`. -/
theorem IsSubordinate.tsum_ofReal_mul_norm_taylorCoeffZero_sq_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {w : ℕ → ℝ} (hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n) (hw_anti : AntitoneOn w (Set.Ici 1)) :
    (∑' n : ℕ, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2)) ≤
      ∑' n : ℕ, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rcases N with _ | M
  · simp
  calc ∑ n ∈ Finset.range (M + 1), ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2)
      = ENNReal.ofReal (∑ n ∈ Finset.range (M + 1),
          w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ ↦
          mul_nonneg (hw_nn (n + 1) (by omega)) (sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (∑ n ∈ Finset.range (M + 1),
          w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [sum_range_succ_eq_sum_Icc (fun m ↦ w m * ‖taylorCoeffZero f m‖ ^ 2) M,
          sum_range_succ_eq_sum_Icc (fun m ↦ w m * ‖taylorCoeffZero g m‖ ^ 2) M]
        exact h.sum_Icc_mul_norm_taylorCoeffZero_sq_le hg hw_nn hw_anti (M + 1)
    _ = ∑ n ∈ Finset.range (M + 1), ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2) :=
        ENNReal.ofReal_sum_of_nonneg fun n _ ↦
          mul_nonneg (hw_nn (n + 1) (by omega)) (sq_nonneg _)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2) := sum_le_tsum _

private lemma sum_range_goluzin_le_tsum {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {w : ℕ → ℝ} (hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n) (hw_anti : AntitoneOn w (Set.Ici 1))
    (hsum : Summable (fun n : ℕ ↦ w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)) (N : ℕ) :
    ∑ n ∈ Finset.range N, w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 := by
  rcases N with _ | M
  · exact tsum_nonneg fun n ↦ mul_nonneg (hw_nn (n + 1) (by omega)) (sq_nonneg _)
  calc ∑ n ∈ Finset.range (M + 1), w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2
      ≤ ∑ n ∈ Finset.range (M + 1), w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 := by
        rw [sum_range_succ_eq_sum_Icc (fun m ↦ w m * ‖taylorCoeffZero f m‖ ^ 2) M,
          sum_range_succ_eq_sum_Icc (fun m ↦ w m * ‖taylorCoeffZero g m‖ ^ 2) M]
        exact h.sum_Icc_mul_norm_taylorCoeffZero_sq_le hg hw_nn hw_anti (M + 1)
    _ ≤ ∑' n : ℕ, w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 :=
        hsum.sum_le_tsum _ fun n _ ↦ mul_nonneg (hw_nn (n + 1) (by omega)) (sq_nonneg _)

/-- **Goluzin summability transfer.** Under the hypotheses of Goluzin's theorem, summability of
`n ↦ w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2` implies summability of
`n ↦ w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2`. -/
theorem IsSubordinate.summable_mul_norm_taylorCoeffZero_sq {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {w : ℕ → ℝ} (hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n) (hw_anti : AntitoneOn w (Set.Ici 1))
    (hsum : Summable (fun n : ℕ ↦ w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)) :
    Summable (fun n : ℕ ↦ w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2) :=
  summable_of_sum_range_le (fun n ↦ mul_nonneg (hw_nn (n + 1) (by omega)) (sq_nonneg _))
    (sum_range_goluzin_le_tsum h hg hw_nn hw_anti hsum)

/-- **Goluzin's Weighted Subordination Theorem (`ℝ` form).** For `IsSubordinate f g`,
`DifferentiableOn ℂ g (Metric.ball 0 1)`, and `w : ℕ → ℝ` nonnegative and antitone on `Set.Ici 1`,
if `Summable (fun n ↦ w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)`, then
`∑' n, w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2` is at most
`∑' n, w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2`. -/
theorem IsSubordinate.tsum_mul_norm_taylorCoeffZero_sq_le {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {w : ℕ → ℝ} (hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n) (hw_anti : AntitoneOn w (Set.Ici 1))
    (hsum : Summable (fun n : ℕ ↦ w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)) :
    (∑' n : ℕ, w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2) ≤
      ∑' n : ℕ, w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 :=
  (h.summable_mul_norm_taylorCoeffZero_sq hg hw_nn hw_anti hsum).tsum_le_of_sum_range_le
    (sum_range_goluzin_le_tsum h hg hw_nn hw_anti hsum)

end LittlewoodRogosinskiGoluzin

/-! ### 4. Classical Bohr Inequality and Sharpness of `1 / 3` -/

section BohrInequality

/-- Closed-form Bohr majorant series of `Complex.discMoebius a` for `‖a‖ < 1` and `r ∈ [0, 1)`. -/
theorem tsum_norm_taylorCoeffZero_discMoebius_mul_pow {a : ℂ} (ha : ‖a‖ < 1) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∑' n : ℕ, ‖taylorCoeffZero (discMoebius a) n‖ * r ^ n =
      ‖a‖ + (1 - ‖a‖ ^ 2) * r / (1 - ‖a‖ * r) := by
  have hs := summable_norm_taylorCoeffZero_mul_pow_of_nonneg (differentiableOn_discMoebius ha)
    hr.1 hr.2
  rw [hs.tsum_eq_zero_add]
  simp only [taylorCoeffZero_discMoebius_zero, norm_neg, pow_zero, mul_one]
  congr 1
  have har_lt : ‖a‖ * r < 1 := (mul_le_of_le_one_right (norm_nonneg a) hr.2.le).trans_lt ha
  have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg (norm_nonneg a) hr.1) har_lt).mul_left
    ((1 - ‖a‖ ^ 2) * r)
  refine (hgeom.congr_fun fun n ↦ ?_).tsum_eq.trans (div_eq_mul_inv _ _).symm
  rw [norm_taylorCoeffZero_discMoebius_of_one_le ha (by omega : 1 ≤ n + 1)]
  simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
  ring

/-- **Classical Bohr Inequality (1914).** Every holomorphic function `f` on `Metric.ball (0 : ℂ) 1`
satisfying `‖f z‖ ≤ 1` throughout `Metric.ball (0 : ℂ) 1` obeys
`∑' n, ‖taylorCoeffZero f n‖ * r ^ n ≤ 1` for all `r ∈ [0, 1 / 3]`. -/
theorem tsum_norm_taylorCoeffZero_mul_pow_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n ≤ 1 := by
  have hr1 : r < 1 := by linarith [hr.2]
  have hs := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hr.1 hr1
  set a : ℝ := ‖f 0‖
  have ha0 : 0 ≤ a := norm_nonneg (f 0)
  have ha1 : a ≤ 1 := hb 0 (mem_ball_self one_pos)
  have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
  rw [hs.tsum_eq_zero_add, show ‖taylorCoeffZero f 0‖ * r ^ 0 = a by simp [a]]
  have hgeom_sum : HasSum (fun n : ℕ ↦ ((1 - a ^ 2) * r) * r ^ n)
      ((1 - a ^ 2) * r / (1 - r)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr.1 hr1).mul_left ((1 - a ^ 2) * r)
  have htail_le : ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1) ≤
      (1 - a ^ 2) * r / (1 - r) := by
    rw [← hgeom_sum.tsum_eq]
    refine ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum (fun n ↦ ?_) hgeom_sum.summable
    have hmaps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
      fun z hz ↦ mem_closedBall_zero_iff.mpr (hb z hz)
    have hc := norm_taylorCoeffZero_le_one_sub_norm_sq hf hmaps (by omega : 1 ≤ n + 1)
    calc ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)
        ≤ (1 - a ^ 2) * r ^ (n + 1) := mul_le_mul_of_nonneg_right hc (pow_nonneg hr.1 _)
      _ = ((1 - a ^ 2) * r) * r ^ n := by rw [pow_succ]; ring
  have hr_div : r / (1 - r) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hr.2]
  have hmul_div : (1 - a ^ 2) * r / (1 - r) ≤ (1 - a ^ 2) * (1 / 2) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hr_div h1a
  nlinarith [sq_nonneg (1 - a)]

/-- **Homogeneous Bohr Inequality.** For any bounded holomorphic function `f` on
`Metric.ball (0 : ℂ) 1` and any `r ∈ [0, 1 / 3]`,
`∑' n, ‖taylorCoeffZero f n‖ * r ^ n ≤ sSup (norm '' (f '' Metric.ball 0 1))`. -/
theorem tsum_norm_taylorCoeffZero_mul_pow_le_sSup {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball 0 1)))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n ≤ sSup (norm '' (f '' Metric.ball 0 1)) := by
  set M : ℝ := sSup (norm '' (f '' Metric.ball 0 1))
  have hle_M : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M := fun z hz ↦
    le_csSup hbdd ⟨f z, ⟨z, hz, rfl⟩, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hle_M 0 (mem_ball_self one_pos))
  rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
  · have hzero : Set.EqOn f (fun _ ↦ 0) (Metric.ball 0 1) := fun z hz ↦
      norm_eq_zero.mp (le_antisymm ((hle_M z hz).trans hM_zero.symm.le) (norm_nonneg _))
    have hc0 : ∀ n : ℕ, taylorCoeffZero f n = 0 := fun n ↦ by
      rw [taylorCoeffZero_def,
        (hzero.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]
      rcases n with _ | k
      · simp
      · rw [iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 from
          funext fun _ ↦ deriv_const _ 0]; simp
    simp [hc0, ← hM_zero]
  · let g : ℂ → ℂ := fun z ↦ (M : ℂ)⁻¹ * f z
    have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hM_pos.le, inv_mul_le_iff₀ hM_pos,
        mul_one]; exact hle_M z hz
    have hbohr := tsum_norm_taylorCoeffZero_mul_pow_le_one (hf.const_mul _) hg_le hr
    have hrew : (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) =
        fun n : ℕ ↦ M * (‖taylorCoeffZero g n‖ * r ^ n) := funext fun n ↦ by
      dsimp only [g]; rw [taylorCoeffZero_const_mul, norm_mul, norm_inv, norm_real,
        Real.norm_of_nonneg hM_pos.le, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne',
        one_mul]
    rw [hrew, tsum_mul_left]; exact mul_le_of_le_one_right hM_pos.le hbohr

/-- **Sharpness of the Bohr radius `1 / 3`.** For every `r ∈ (1 / 3, 1)`, there exists a
holomorphic function `f` on `Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1` throughout
`Metric.ball (0 : ℂ) 1` such that `1 < ∑' n, ‖taylorCoeffZero f n‖ * r ^ n`. -/
theorem exists_gt_one_tsum_norm_taylorCoeffZero_mul_pow_of_lt {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      1 < ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n := by
  have hr_pos : 0 < r := by linarith [hr.1]
  set a : ℝ := (1 + r) / (4 * r)
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; linarith [hr.1]
  have hac : ‖(a : ℂ)‖ < 1 := by simp [Real.norm_of_nonneg ha_pos.le, ha_lt]
  refine ⟨discMoebius (a : ℂ), differentiableOn_discMoebius hac,
    fun z hz ↦ (mem_ball_zero_iff.mp (mapsTo_discMoebius_ball hac hz)).le, ?_⟩
  rw [tsum_norm_taylorCoeffZero_discMoebius_mul_pow hac ⟨hr_pos.le, hr.2⟩]
  simp only [norm_real, Real.norm_of_nonneg ha_pos.le]
  have har_pos : 0 < 1 - a * r := by nlinarith [hr.2]
  have hdiff : (a + (1 - a ^ 2) * r / (1 - a * r)) - 1 =
      (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by field_simp [har_pos.ne']; ring
  have h2a : (1 + 2 * a) * r - 1 = (3 * r - 1) / 2 := by dsimp [a]; field_simp [hr_pos.ne']; ring
  have hpos : 0 < (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by
    rw [h2a]
    have h1a : 0 < 1 - a := sub_pos.mpr ha_lt
    have h3r : 0 < (3 * r - 1) / 2 := by linarith [hr.1]
    positivity
  linarith

/-- **Khasyanov's Derivative Bohr Radius Conjecture** (R. S. Khasyanov, *J. Math. Anal. Appl.*
2025). For every `a ∈ (0, 1)` above the unique threshold `a₁ ≈ 0.321037` characterized by
`1 - √((1 + a) / (1 + 2a)) < a ^ 2`, every holomorphic function `f` on `Metric.ball (0 : ℂ) 1`
vanishing at `0` with `‖f z‖ ≤ 1` on `Metric.ball 0 1` and `‖deriv f 0‖ = a` satisfies the sharp
derivative Bohr inequality `∑' n, ‖taylorCoeffZero (deriv f) n‖ * r ^ n ≤ 1` for all
`r ∈ [0, (1 - √((1 + a) / (1 + 2a))) / a]`. -/
def KhasyanovDerivBohrConjecture : Prop :=
  ∀ a ∈ Set.Ioo (0 : ℝ) 1, 1 - Real.sqrt ((1 + a) / (1 + 2 * a)) < a ^ 2 →
    ∀ r ∈ Set.Icc (0 : ℝ) ((1 - Real.sqrt ((1 + a) / (1 + 2 * a))) / a),
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → f 0 = 0 → ‖deriv f 0‖ = a →
          ∑' n : ℕ, ‖taylorCoeffZero (deriv f) n‖ * r ^ n ≤ 1

/-- Definitional expansion of `Complex.KhasyanovDerivBohrConjecture`. -/
theorem khasyanovDerivBohrConjecture_def :
    KhasyanovDerivBohrConjecture =
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, 1 - Real.sqrt ((1 + a) / (1 + 2 * a)) < a ^ 2 →
        ∀ r ∈ Set.Icc (0 : ℝ) ((1 - Real.sqrt ((1 + a) / (1 + 2 * a))) / a),
          ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → f 0 = 0 → ‖deriv f 0‖ = a →
              ∑' n : ℕ, ‖taylorCoeffZero (deriv f) n‖ * r ^ n ≤ 1) := by
  rw [KhasyanovDerivBohrConjecture]

/-- Equivalence expansion of `Complex.KhasyanovDerivBohrConjecture`. -/
@[simp] theorem khasyanovDerivBohrConjecture_iff :
    KhasyanovDerivBohrConjecture ↔
      (∀ a ∈ Set.Ioo (0 : ℝ) 1, 1 - Real.sqrt ((1 + a) / (1 + 2 * a)) < a ^ 2 →
        ∀ r ∈ Set.Icc (0 : ℝ) ((1 - Real.sqrt ((1 + a) / (1 + 2 * a))) / a),
          ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → f 0 = 0 → ‖deriv f 0‖ = a →
              ∑' n : ℕ, ‖taylorCoeffZero (deriv f) n‖ * r ^ n ≤ 1) := by
  rw [KhasyanovDerivBohrConjecture]

end BohrInequality

end Complex
