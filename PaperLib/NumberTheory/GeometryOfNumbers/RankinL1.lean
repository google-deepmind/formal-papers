module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# $\ell_p$-Ball Volumes and Minkowski's $\ell_1$ Lattice Bound

Exact Lebesgue volume of the open $\ell_p$-ball `MeasureTheory.lpBall n p M` in `Fin n → ℝ` via
Fubini's theorem and Euler's Beta integral, coordinate $\ell_1$-norm and Hölder bridge
`ZLattice.l1Norm`, the first $\ell_1$ successive minimum `ZLattice.l1MinNorm`, the $\ell_1$ Hermite
constant `ZLattice.l1HermiteConst`, and Minkowski's factorial $\ell_1$ lattice bound.

## Main declarations

- **$\ell_p$-balls and exact volumes**: `MeasureTheory.lpBall`, `MeasureTheory.lpBall_def`,
  `MeasureTheory.mem_lpBall_iff`, `MeasureTheory.isOpen_lpBall`,
  `MeasureTheory.measurableSet_lpBall`, `MeasureTheory.lpBall_radius_zero`,
  `MeasureTheory.volume_real_lpBall`, `MeasureTheory.volume_real_lpBall_of_nonneg`,
  `MeasureTheory.volume_real_l1Ball`, `MeasureTheory.volume_real_l1Ball_of_nonneg`.
- **Coordinate $\ell_1$-norm and Hölder bridge**: `ZLattice.l1Norm`, `ZLattice.l1Norm_def`,
  `ZLattice.l1Norm_zero`, `ZLattice.l1Norm_neg`, `ZLattice.l1Norm_smul`,
  `ZLattice.l1Norm_nonneg`, `ZLattice.l1Norm_eq_zero_iff`, `ZLattice.l1Norm_pos_iff`,
  `ZLattice.l1Norm_add_le`, `ZLattice.l1Norm_sub_le`, `ZLattice.l1Norm_le_rpow_mul_lpNorm`.
- **$\ell_1$ successive minimum, Hermite constant, and Minkowski's bound**: `ZLattice.l1MinNorm`,
  `ZLattice.l1HermiteConst`, `ZLattice.exists_ne_zero_mem_l1Norm_le_factorial`,
  `ZLattice.l1HermiteConst_le_factorial_rpow`, `ZLattice.one_le_l1HermiteConst`.

## References

* Curtis Bright, *A New Lower Bound in the $abc$ Conjecture*, arXiv:2301.11056 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise

/-! ### 1. Open $\ell_p$-Balls and Exact Lebesgue Volume -/

namespace MeasureTheory

section LpBall

/-- The open $\ell_p$-ball `{y : Fin n → ℝ | ∑ i, |y i| ^ p < M ^ p}` in `Fin n → ℝ`. -/
def lpBall (n : ℕ) (p M : ℝ) : Set (Fin n → ℝ) :=
  {y | ∑ i, |y i| ^ p < M ^ p}

/-- Definitional unfolding of `MeasureTheory.lpBall`. -/
theorem lpBall_def (n : ℕ) (p M : ℝ) :
    lpBall n p M = {y | ∑ i, |y i| ^ p < M ^ p} :=
  rfl

/-- Membership in `MeasureTheory.lpBall n p M`. -/
@[simp, grind =]
theorem mem_lpBall_iff {n : ℕ} {p M : ℝ} {y : Fin n → ℝ} :
    y ∈ lpBall n p M ↔ ∑ i, |y i| ^ p < M ^ p :=
  Iff.rfl

/-- Every open $\ell_p$-ball `lpBall n p M` with `0 ≤ p` is open in `Fin n → ℝ`. -/
theorem isOpen_lpBall (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (M : ℝ) :
    IsOpen (lpBall n p M) := by
  have hcont : Continuous fun y : Fin n → ℝ ↦ ∑ i, |y i| ^ p := by fun_prop
  exact isOpen_lt hcont continuous_const

/-- Every open $\ell_p$-ball `lpBall n p M` with `0 ≤ p` is Borel measurable. -/
theorem measurableSet_lpBall (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (M : ℝ) :
    MeasurableSet (lpBall n p M) :=
  (isOpen_lpBall n hp M).measurableSet

/-- For `0 < p`, the zero-radius open $\ell_p$-ball `lpBall n p 0` is empty. -/
theorem lpBall_radius_zero (n : ℕ) {p : ℝ} (hp : 0 < p) :
    lpBall n p 0 = ∅ := by
  ext y
  simp only [mem_lpBall_iff, Real.zero_rpow hp.ne', mem_empty_iff_false, iff_false, not_lt]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- Every open $\ell_p$-ball `lpBall n p M` with `0 < p` and `0 ≤ M` is bounded and has
finite Lebesgue measure. -/
private theorem volume_lpBall_ne_top (n : ℕ) {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M) :
    volume (lpBall n p M) ≠ ∞ := by
  refine measure_ne_top_of_subset (fun y hy ↦ Set.mem_Icc.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩)
    (isCompact_Icc (a := fun _ : Fin n ↦ -M) (b := fun _ : Fin n ↦ M)).measure_lt_top.ne
  · simp only [mem_lpBall_iff] at hy
    have hi : |y i| ^ p < M ^ p :=
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Finset.mem_univ i)).trans_lt hy
    have hiM : |y i| ≤ M := by
      by_contra! hgt
      exact (Real.rpow_lt_rpow hM hgt hp).not_gt hi
    exact (abs_le.mp hiM).1
  · simp only [mem_lpBall_iff] at hy
    have hi : |y i| ^ p < M ^ p :=
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Finset.mem_univ i)).trans_lt hy
    have hiM : |y i| ≤ M := by
      by_contra! hgt
      exact (Real.rpow_lt_rpow hM hgt hp).not_gt hi
    exact (abs_le.mp hiM).2

/-- For `0 < p` and `0 < M`, `lpBall n p M` is the `M`-dilate of the unit ball `lpBall n p 1`. -/
private theorem lpBall_eq_smul_one (n : ℕ) {p M : ℝ} (_hp : 0 < p) (hM : 0 < M) :
    lpBall n p M = M • lpBall n p 1 := by
  have hMp : 0 < M ^ p := Real.rpow_pos_of_pos hM p
  ext y
  simp only [mem_lpBall_iff, Real.one_rpow, Set.mem_smul_set_iff_inv_smul_mem₀ hM.ne',
    Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hM,
    Real.mul_rpow (inv_nonneg.mpr hM.le) (abs_nonneg _), ← Finset.mul_sum,
    Real.inv_rpow hM.le]
  rw [inv_mul_lt_iff₀ hMp, mul_one]

/-- Scaling of `volume.real (lpBall n p M)` in the radius `M > 0`. -/
private theorem volume_real_lpBall_eq_pow_mul_one (n : ℕ) {p M : ℝ} (hp : 0 < p) (hM : 0 < M) :
    volume.real (lpBall n p M) = M ^ n * volume.real (lpBall n p 1) := by
  rw [lpBall_eq_smul_one n hp hM, Measure.real, Measure.addHaar_smul,
    Module.finrank_pi, Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_pow, abs_of_pos hM]
  rfl

/-- One-dimensional Beta integral evaluation for
`∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1)`. -/
private theorem intervalIntegral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u : ℝ in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hIoo : ∫ u : ℝ in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      ∫ u : ℝ in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hBeta : Complex.betaIntegral a b =
      ∫ u : ℝ in Ioo (0 : ℝ) 1, ((u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le)]
    push_cast
    rfl
  have hof := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (f := fun u ↦ u ^ (a - 1) * (1 - u) ^ (b - 1))
  refine Complex.ofReal_injective ?_
  rw [hIoo]
  calc
    ((∫ u : ℝ in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) =
        ∫ u : ℝ in Ioo (0 : ℝ) 1, ((u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := hof.symm
    _ = Complex.betaIntegral a b := hBeta.symm
    _ = Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b) :=
        Complex.betaIntegral_eq_Gamma_mul_div a b (by simpa using ha) (by simpa using hb)
    _ = ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
        push_cast
        rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
          Complex.ofReal_add]

/-- One-dimensional slice integral `∫ t in (-1 : ℝ)..1, (1 - |t| ^ p) ^ α` via Beta and Gamma. -/
private theorem intervalIntegral_one_sub_abs_rpow {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α) :
    ∫ t : ℝ in (-1 : ℝ)..1, (1 - |t| ^ p) ^ α =
      2 * Real.Gamma (1 + 1 / p) * Real.Gamma (α + 1) / Real.Gamma (1 + 1 / p + α) := by
  let f : ℝ → ℝ := fun t ↦ (1 - |t| ^ p) ^ α
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le)).rpow_const
      fun _ ↦ Or.inr hα
  have heven : ∫ t : ℝ in (-1 : ℝ)..1, f t =
      2 * ∫ t : ℝ in (0 : ℝ)..1, (1 - t ^ p) ^ α := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (-1 : ℝ)) (b := 0) (c := 1)
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    have hneg : ∫ t : ℝ in (-1 : ℝ)..0, f t = ∫ t : ℝ in (0 : ℝ)..1, f t := by
      have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) f
      simpa [f, abs_neg] using hc
    have hpos : ∫ t : ℝ in (0 : ℝ)..1, f t = ∫ t : ℝ in (0 : ℝ)..1, (1 - t ^ p) ^ α := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [f, abs_of_nonneg ht.1]
    linarith
  have hsub : ∫ t : ℝ in (0 : ℝ)..1, (1 - t ^ p) ^ α =
      (1 / p) * ∫ u : ℝ in (0 : ℝ)..1, u ^ (1 / p - 1) * (1 - u) ^ ((α + 1) - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul]
    let g : ℝ → ℝ := fun u ↦ u ^ (1 / p)
    have himg : g '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext t
      simp only [g, Set.mem_image, Set.mem_Ioo]
      refine ⟨fun ⟨u, ⟨hu0, hu1⟩, hut⟩ ↦ hut ▸ ⟨Real.rpow_pos_of_pos hu0 _,
        Real.rpow_lt_one hu0.le hu1 (by positivity)⟩,
        fun ⟨ht0, ht1⟩ ↦ ⟨t ^ p, ⟨Real.rpow_pos_of_pos ht0 _,
          Real.rpow_lt_one ht0.le ht1 hp⟩, ?_⟩⟩
      rw [← Real.rpow_mul ht0.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    have hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt g ((1 / p) * u ^ (1 / p - 1)) (Ioo 0 1) u := fun u hu ↦
      ((Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt).congr_deriv (by ring)
    have hg_inj : InjOn g (Ioo 0 1) := by
      intro u₁ hu₁ u₂ hu₂ h
      have h1 := congrArg (fun z : ℝ ↦ z ^ p) h
      dsimp only [g] at h1
      rw [← Real.rpow_mul hu₁.1.le, ← Real.rpow_mul hu₂.1.le,
        one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h1
      exact h1
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv hg_inj]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hderiv_pos : 0 < (1 / p) * u ^ (1 / p - 1) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hu.1 _)
    simp only [g, smul_eq_mul, abs_of_pos hderiv_pos]
    rw [← Real.rpow_mul hu.1.le, one_div_mul_cancel hp.ne', Real.rpow_one, add_sub_cancel_right]
    ring
  rw [show ∫ t : ℝ in (-1 : ℝ)..1, (1 - |t| ^ p) ^ α = ∫ t : ℝ in (-1 : ℝ)..1, f t from rfl,
    heven, hsub, intervalIntegral_rpow_mul_one_sub_rpow (by positivity) (by positivity),
    add_comm (1 : ℝ) (1 / p), Real.Gamma_add_one (one_div_ne_zero hp.ne')]
  have harg : 1 / p + (α + 1) = 1 / p + 1 + α := by ring
  rw [harg]
  ring

/-- Exact real Lebesgue volume of the unit open $\ell_p$-ball `lpBall n p 1` for `0 < p`. -/
private theorem volume_real_lpBall_one (n : ℕ) {p : ℝ} (hp : 0 < p) :
    volume.real (lpBall n p 1) =
      (2 * Real.Gamma (1 + 1 / p)) ^ n / Real.Gamma (1 + (n : ℝ) / p) := by
  induction n with
  | zero =>
    have huniv : lpBall 0 p 1 = Set.univ := by ext; simp
    rw [huniv, Measure.real,
      show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ : Fin 0 ↦ Set.univ by ext; simp,
      volume_pi_pi]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let A : Set (ℝ × (Fin n → ℝ)) :=
      {q | q.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2 ∈ lpBall n p ((1 - |q.1| ^ p) ^ (1 / p))}
    have hpre : lpBall (n + 1) p 1 = e ⁻¹' A := by
      ext z
      have he2 : (e z).2 = fun j : Fin n ↦ z j.succ :=
        funext fun j ↦ congrArg z (congrFun Fin.succAbove_zero j)
      simp only [mem_lpBall_iff, Real.one_rpow, Set.mem_preimage, A, Set.mem_ofPred_eq,
        Set.mem_Ioo, show (e z).1 = z 0 from rfl, he2, Fin.sum_univ_succ]
      refine ⟨fun hsum ↦ ?_, fun ⟨hz0, hy⟩ ↦ ?_⟩
      · have h0 : |z 0| ^ p < 1 := by
          have hs : 0 ≤ ∑ j : Fin n, |z j.succ| ^ p :=
            Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p
          linarith
        have h1 : |z 0| < 1 := by
          by_contra! hge
          have : (1 : ℝ) ^ p ≤ |z 0| ^ p := Real.rpow_le_rpow zero_le_one hge hp.le
          rw [Real.one_rpow] at this
          linarith
        have hpos : 0 < 1 - |z 0| ^ p := sub_pos.mpr h0
        refine ⟨abs_lt.mp h1, ?_⟩
        rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
        linarith
      · have h0 : |z 0| ^ p < 1 := by
          have h1 : |z 0| < 1 := abs_lt.mpr hz0
          simpa using Real.rpow_lt_rpow (abs_nonneg _) h1 hp
        have hpos : 0 < 1 - |z 0| ^ p := sub_pos.mpr h0
        rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hy
        linarith
    have hmeas : MeasurableSet A := by
      have hA_eq : A = {q : ℝ × (Fin n → ℝ) | q.1 ∈ Ioo (-1 : ℝ) 1} ∩
          {q : ℝ × (Fin n → ℝ) | ∑ j : Fin n, |q.2 j| ^ p < 1 - |q.1| ^ p} := by
        ext q
        simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, mem_lpBall_iff]
        refine ⟨fun ⟨hq1, hq2⟩ ↦ ⟨hq1, ?_⟩, fun ⟨hq1, hq2⟩ ↦ ⟨hq1, ?_⟩⟩
        · have hpos : 0 < 1 - |q.1| ^ p := by
            have h1 : |q.1| ^ p < 1 := by
              simpa using Real.rpow_lt_rpow (abs_nonneg _) (abs_lt.mpr hq1) hp
            linarith
          rwa [← Real.rpow_mul hpos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hq2
        · have hpos : 0 < 1 - |q.1| ^ p := by
            have h1 : |q.1| ^ p < 1 := by
              simpa using Real.rpow_lt_rpow (abs_nonneg _) (abs_lt.mpr hq1) hp
            linarith
          rwa [← Real.rpow_mul hpos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
      rw [hA_eq]
      refine (measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_lt ?_ ?_)
      · exact Finset.measurable_sum Finset.univ fun j _ ↦
          ((continuous_abs.comp (continuous_apply j)).comp continuous_snd).measurable.pow_const p
      · exact (continuous_const.sub ((continuous_abs.comp continuous_fst).rpow_const
          fun _ ↦ Or.inr hp.le)).measurable
    set C := (2 * Real.Gamma (1 + 1 / p)) ^ n / Real.Gamma (1 + (n : ℝ) / p)
    have hC_pos : 0 < C := by
      have h1 : 0 < Real.Gamma (1 + 1 / p) := Real.Gamma_pos_of_pos (by positivity)
      have h2 : 0 < Real.Gamma (1 + (n : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹' A) =
        (Ioo (-1 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (C * (1 - |t| ^ p) ^ ((n : ℝ) / p))) t := by
      intro t
      by_cases ht : t ∈ Ioo (-1 : ℝ) 1
      · have ht1 : |t| < 1 := abs_lt.mpr ht
        have hpos : 0 < 1 - |t| ^ p := by
          have : |t| ^ p < 1 := by simpa using Real.rpow_lt_rpow (abs_nonneg _) ht1 hp
          linarith
        have hr_pos : 0 < (1 - |t| ^ p) ^ (1 / p) := Real.rpow_pos_of_pos hpos _
        rw [indicator_of_mem ht, show Prod.mk t ⁻¹' A = lpBall n p ((1 - |t| ^ p) ^ (1 / p)) by
          ext y; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, ht, true_and]]
        have hvol := volume_real_lpBall_eq_pow_mul_one n hp hr_pos
        rw [ih, ← Real.rpow_natCast ((1 - |t| ^ p) ^ (1 / p)) n,
          ← Real.rpow_mul hpos.le, one_div_mul_eq_div, mul_comm _ C] at hvol
        rw [← hvol, Measure.real, ENNReal.ofReal_toReal (volume_lpBall_ne_top n hp hr_pos.le)]
      · rw [indicator_of_notMem ht, show Prod.mk t ⁻¹' A = ∅ by
          ext y; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, ht, false_and,
            mem_empty_iff_false], measure_empty]
    have hnn_slice : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ C * (1 - |t| ^ p) ^ ((n : ℝ) / p) := by
      intro t ht
      have h1 : |t| ^ p ≤ 1 := by
        simpa using Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ht) hp.le
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _)
    have hint_cont : Continuous fun t : ℝ ↦ C * (1 - |t| ^ p) ^ ((n : ℝ) / p) :=
      continuous_const.mul
        ((continuous_const.sub (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le)).rpow_const
          fun _ ↦ Or.inr (by positivity))
    have hvol_eq : volume (lpBall (n + 1) p 1) =
        ENNReal.ofReal (∫ t : ℝ in (-1 : ℝ)..1, C * (1 - |t| ^ p) ^ ((n : ℝ) / p)) := by
      rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_apply hmeas]
      simp_rw [hsec]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint_cont.integrableOn_Ioc
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact hnn_slice t (Ioc_subset_Icc_self ht)),
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [Measure.real, hvol_eq, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg
      (by norm_num : (-1 : ℝ) ≤ 1) hnn_slice), intervalIntegral.integral_const_mul,
      intervalIntegral_one_sub_abs_rpow hp (by positivity : 0 ≤ (n : ℝ) / p)]
    have hG_ne : Real.Gamma (1 + (n : ℝ) / p) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have harg : 1 + 1 / p + (n : ℝ) / p = 1 + ((n + 1 : ℕ) : ℝ) / p := by
      push_cast
      ring
    have harg2 : (n : ℝ) / p + 1 = 1 + (n : ℝ) / p := add_comm _ _
    dsimp only [C]
    rw [harg, harg2]
    field_simp [hG_ne]
    ring

/-- Exact real Lebesgue volume of the open $\ell_p$-ball `lpBall n p M` for `0 < p` and `0 < M`. -/
theorem volume_real_lpBall {n : ℕ} {p M : ℝ} (hp : 0 < p) (hM : 0 < M) :
    volume.real (lpBall n p M) =
      (2 * M * Real.Gamma (1 + 1 / p)) ^ n / Real.Gamma (1 + (n : ℝ) / p) := by
  rw [volume_real_lpBall_eq_pow_mul_one n hp hM, volume_real_lpBall_one n hp, ← mul_div_assoc,
    ← mul_pow]
  ring_nf

/-- Exact real Lebesgue volume of `lpBall n p M` for `0 < p`, `0 ≤ M`, and `1 ≤ n`. -/
theorem volume_real_lpBall_of_nonneg {n : ℕ} {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (hn : 1 ≤ n) :
    volume.real (lpBall n p M) =
      (2 * M * Real.Gamma (1 + 1 / p)) ^ n / Real.Gamma (1 + (n : ℝ) / p) := by
  rcases hM.eq_or_lt with rfl | hM'
  · rw [lpBall_radius_zero n hp, measureReal_empty, mul_zero, zero_mul,
      zero_pow (by omega : n ≠ 0), zero_div]
  · exact volume_real_lpBall hp hM'

/-- Exact real Lebesgue volume `(2 * M) ^ n / n!` of the open $\ell_1$-ball `lpBall n 1 M`
for `0 < M`. -/
theorem volume_real_l1Ball {n : ℕ} {M : ℝ} (hM : 0 < M) :
    volume.real (lpBall n 1 M) = (2 * M) ^ n / (n.factorial : ℝ) := by
  rw [volume_real_lpBall zero_lt_one hM]
  have hG2 : Real.Gamma (1 + 1 / (1 : ℝ)) = 1 := by
    norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [hG2, mul_one, div_one, add_comm, Real.Gamma_nat_eq_factorial]

/-- Exact real Lebesgue volume `(2 * M) ^ n / n!` of `lpBall n 1 M` for `0 ≤ M` and `1 ≤ n`. -/
theorem volume_real_l1Ball_of_nonneg {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (hn : 1 ≤ n) :
    volume.real (lpBall n 1 M) = (2 * M) ^ n / (n.factorial : ℝ) := by
  rcases hM.eq_or_lt with rfl | hM'
  · rw [lpBall_radius_zero n zero_lt_one, measureReal_empty, mul_zero,
      zero_pow (by omega : n ≠ 0), zero_div]
  · exact volume_real_l1Ball hM'

end LpBall

end MeasureTheory

/-! ### 2. Coordinate $\ell_1$-Norm, Hölder Bridge, and Minkowski's $\ell_1$ Bound -/

namespace ZLattice

section L1Norm

/-- The coordinate $\ell_1$-norm `∑ i, |v i|` on `Fin n → ℝ`. -/
def l1Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, |v i|

/-- Definitional unfolding of `ZLattice.l1Norm`. -/
theorem l1Norm_def {n : ℕ} (v : Fin n → ℝ) :
    l1Norm v = ∑ i, |v i| :=
  rfl

/-- The $\ell_1$-norm of the zero vector is zero. -/
@[simp, grind =]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℝ) = 0 := by
  simp [l1Norm]

/-- The $\ell_1$-norm is invariant under negation. -/
@[simp, grind =]
theorem l1Norm_neg {n : ℕ} (v : Fin n → ℝ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm]

/-- The $\ell_1$-norm scales by `|c|` under scalar multiplication. -/
@[simp, grind =]
theorem l1Norm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) : l1Norm (c • v) = |c| * l1Norm v := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

/-- The $\ell_1$-norm is nonnegative. -/
theorem l1Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- A vector in `Fin n → ℝ` has $\ell_1$-norm zero if and only if it is zero. -/
@[simp, grind =]
theorem l1Norm_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [funext_iff]

/-- A vector in `Fin n → ℝ` has strictly positive $\ell_1$-norm if and only if it is nonzero. -/
@[simp, grind =]
theorem l1Norm_pos_iff {n : ℕ} {v : Fin n → ℝ} : 0 < l1Norm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [l1Norm_nonneg]

/-- Triangle inequality for `ZLattice.l1Norm`. -/
theorem l1Norm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- Difference triangle inequality for `ZLattice.l1Norm`. -/
theorem l1Norm_sub_le {n : ℕ} (u v : Fin n → ℝ) :
    l1Norm (u - v) ≤ l1Norm u + l1Norm v := by
  rw [sub_eq_add_neg, ← l1Norm_neg v]
  exact l1Norm_add_le u (-v)

/-- Hölder's inequality relating the $\ell_1$-norm and $\ell_p$-norm for `1 ≤ p`:
`l1Norm v ≤ n ^ (1 - 1 / p) * (∑ i, |v i| ^ p) ^ (1 / p)`. -/
theorem l1Norm_le_rpow_mul_lpNorm {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (v : Fin n → ℝ) :
    l1Norm v ≤ (n : ℝ) ^ (1 - 1 / p) * (∑ i, |v i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h1 := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ v hp
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (l1Norm_nonneg v) p) h1 (by positivity : 0 ≤ 1 / p)
  rw [one_div, Real.rpow_rpow_inv (l1Norm_nonneg v) hp0.ne',
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (Nat.cast_nonneg n)] at h2
  have hexp : (p - 1) * p⁻¹ = 1 - p⁻¹ := by field_simp
  rw [hexp] at h2
  simpa only [one_div] using h2

end L1Norm

section L1Hermite

/-- The first $\ell_1$ successive minimum of a `ℤ`-submodule `L ≤ (Fin n → ℝ)`. -/
noncomputable def l1MinNorm {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) : ℝ :=
  sInf {l1Norm v | (v : Fin n → ℝ) (_ : v ∈ L) (_ : v ≠ 0)}

/-- The $\ell_1$ Hermite constant in dimension `n`, defined as the supremum of
`l1MinNorm L / (covolume L volume) ^ (1 / n)` over all full discrete `ℤ`-lattices in `Fin n → ℝ`. -/
noncomputable def l1HermiteConst (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    l1MinNorm L / (covolume L volume) ^ (1 / (n : ℝ)) = r}

/-- Every full `ℤ`-lattice in `Fin n → ℝ` (`1 ≤ n`) contains a nonzero vector. -/
private theorem exists_ne_zero_mem_lattice_of_pos {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 := by
  by_contra! hall
  have hsub : (L : Set (Fin n → ℝ)) ⊆ {0} := fun v hv ↦ Set.mem_singleton_iff.mpr (hall v hv)
  have hspan : Submodule.span ℝ (L : Set (Fin n → ℝ)) ≤ (⊥ : Submodule ℝ (Fin n → ℝ)) :=
    (Submodule.span_mono hsub).trans (by simp)
  rw [IsZLattice.span_top (K := ℝ) (L := L)] at hspan
  have hne : (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp at this
  exact hne ((Submodule.mem_bot ℝ).mp (hspan trivial))

/-- A discrete `ℤ`-submodule of `Fin n → ℝ` has only finitely many points in any $\ell_1$-ball. -/
private theorem finite_mem_lattice_l1Norm_le {n : ℕ} (L : Submodule ℤ (Fin n → ℝ))
    [DiscreteTopology L] (B : ℝ) :
    {v : Fin n → ℝ | v ∈ L ∧ l1Norm v ≤ B}.Finite := by
  refine (L.toAddSubgroup.finite_inter
    (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := max B 0))).subset ?_
  intro v ⟨hvL, hvB⟩
  refine ⟨?_, hvL⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right B 0)]
  intro i
  rw [Real.norm_eq_abs]
  exact ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j))
    (Finset.mem_univ i)).trans hvB).trans (le_max_left B 0)

/-- Every full discrete `ℤ`-lattice in `Fin n → ℝ` (`1 ≤ n`) attains its first $\ell_1$ minimum
`l1MinNorm L` at some nonzero vector `v ∈ L`. -/
private theorem exists_l1Norm_eq_l1MinNorm {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧ l1Norm v = l1MinNorm L := by
  obtain ⟨v₀, hv₀L, hv₀0⟩ := exists_ne_zero_mem_lattice_of_pos hn L
  let S : Set (Fin n → ℝ) := {v | v ∈ L ∧ v ≠ 0 ∧ l1Norm v ≤ l1Norm v₀}
  have hS_fin : S.Finite :=
    (finite_mem_lattice_l1Norm_le L (l1Norm v₀)).subset fun v ⟨hvL, _, hvB⟩ ↦ ⟨hvL, hvB⟩
  have hS_ne : hS_fin.toFinset.Nonempty := ⟨v₀, hS_fin.mem_toFinset.mpr ⟨hv₀L, hv₀0, le_rfl⟩⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image hS_fin.toFinset l1Norm hS_ne
  obtain ⟨hvL, hv0, _⟩ := hS_fin.mem_toFinset.mp hvS
  refine ⟨v, hvL, hv0, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨l1Norm v₀, ⟨v₀, hv₀L, hv₀0, rfl⟩⟩ ?_
    rintro _ ⟨w, hwL, hw0, rfl⟩
    by_cases hwB : l1Norm w ≤ l1Norm v₀
    · exact hvmin w (hS_fin.mem_toFinset.mpr ⟨hwL, hw0, hwB⟩)
    · push Not at hwB
      exact (hvmin v₀ (hS_fin.mem_toFinset.mpr ⟨hv₀L, hv₀0, le_rfl⟩)).trans hwB.le
  · exact csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact l1Norm_nonneg w⟩ ⟨v, hvL, hv0, rfl⟩

/-- **Minkowski's $\ell_1$ lattice theorem**: every full discrete `ℤ`-lattice `L` in `Fin n → ℝ`
(`1 ≤ n`) contains a nonzero vector `v` with
`l1Norm v ≤ (n!) ^ (1 / n) * (covolume L) ^ (1 / n)`. -/
theorem exists_ne_zero_mem_l1Norm_le_factorial {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v ∈ L, v ≠ 0 ∧
      l1Norm v ≤ (n.factorial : ℝ) ^ (1 / (n : ℝ)) * (covolume L volume) ^ (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcov : 0 < covolume L volume := covolume_pos L volume
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let R : ℝ := (n.factorial : ℝ) ^ (1 / (n : ℝ)) * (covolume L volume) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos hfac _) (Real.rpow_pos_of_pos hcov _)
  let K : Set (Fin n → ℝ) := {v | l1Norm v ≤ R}
  have hK_symm : ∀ x ∈ K, -x ∈ K := fun x hx ↦ by
    simp only [K, Set.mem_ofPred_eq, l1Norm_neg] at hx ⊢
    exact hx
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    simp only [K, Set.mem_ofPred_eq] at hx hy ⊢
    calc
      l1Norm (a • x + b • y) ≤ l1Norm (a • x) + l1Norm (b • y) := l1Norm_add_le _ _
      _ = a * l1Norm x + b * l1Norm y := by
          rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := by gcongr
      _ = R := by linear_combination R * hab
  have hK_cpt : IsCompact K := by
    have hclosed : IsClosed K := by
      dsimp only [K, l1Norm]
      exact isClosed_le (by fun_prop) continuous_const
    refine (isCompact_Icc (a := fun _ : Fin n ↦ -R) (b := fun _ : Fin n ↦ R)).of_isClosed_subset
      hclosed fun v hv ↦ Set.mem_Icc.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi : |v i| ≤ R :=
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)).trans hv
      exact (abs_le.mp hi).1
    · have hi : |v i| ≤ R :=
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)).trans hv
      exact (abs_le.mp hi).2
  let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hvol_le : volume (ZSpan.fundamentalDomain b) *
      2 ^ Module.finrank ℝ (Fin n → ℝ) ≤ volume K := by
    have hsub : lpBall n 1 R ⊆ K := fun v hv ↦ by
      simp only [lpBall, Real.rpow_one, Set.mem_ofPred_eq] at hv
      exact hv.le
    have hF_meas : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (covolume L volume) := by
      rw [covolume_eq_measure_fundamentalDomain L volume
        (isAddFundamentalDomain (Free.chooseBasis ℤ L) volume), Measure.real,
        ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
    rw [hF_meas, Module.finrank_pi, Fintype.card_fin]
    refine le_trans ?_ (measure_mono hsub)
    have hball : volume (lpBall n 1 R) = ENNReal.ofReal ((2 * R) ^ n / (n.factorial : ℝ)) := by
      rw [← volume_real_l1Ball hR_pos, Measure.real,
        ENNReal.ofReal_toReal (volume_lpBall_ne_top n zero_lt_one hR_pos.le)]
    rw [hball, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul hcov.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hRn : R ^ n = (n.factorial : ℝ) * covolume L volume := by
      dsimp only [R]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hfac.le,
        one_div_mul_cancel hn0.ne', Real.rpow_one,
        ← Real.rpow_natCast, ← Real.rpow_mul hcov.le,
        one_div_mul_cancel hn0.ne', Real.rpow_one]
    rw [mul_pow, hRn]
    field_simp [hfac.ne']
    exact le_rfl
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have : Nontrivial (Fin n → ℝ) :=
    ⟨⟨Pi.single ⟨0, hn⟩ 1, 0, fun h0 ↦ by simpa using congrFun h0 ⟨0, hn⟩⟩⟩
  obtain ⟨⟨v, hvL⟩, hv0, hvK⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L.toAddSubgroup) (isAddFundamentalDomain (Free.chooseBasis ℤ L) volume)
    hK_symm hK_conv hK_cpt hvol_le
  exact ⟨v, hvL, fun h0 ↦ hv0 (Subtype.ext h0), hvK⟩

/-- Upper bound `l1HermiteConst n ≤ (n!) ^ (1 / n)` from Minkowski's $\ell_1$ lattice theorem. -/
theorem l1HermiteConst_le_factorial_rpow {n : ℕ} (hn : 1 ≤ n) :
    l1HermiteConst n ≤ (n.factorial : ℝ) ^ (1 / (n : ℝ)) := by
  let L₀ : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
  have hne : {r : ℝ | ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      l1MinNorm L / (covolume L volume) ^ (1 / (n : ℝ)) = r}.Nonempty :=
    ⟨l1MinNorm L₀ / (covolume L₀ volume) ^ (1 / (n : ℝ)), L₀, inferInstance, inferInstance, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨L, hdisc, hlat, rfl⟩
  have hcov : 0 < covolume L volume := covolume_pos L volume
  have hdenom : 0 < (covolume L volume) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hcov _
  obtain ⟨v, hvL, hv0, hvB⟩ := exists_ne_zero_mem_l1Norm_le_factorial hn L
  have hmin : l1MinNorm L ≤ l1Norm v :=
    csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact l1Norm_nonneg w⟩ ⟨v, hvL, hv0, rfl⟩
  exact (div_le_iff₀ hdenom).mpr (hmin.trans hvB)

/-- Lower bound `1 ≤ l1HermiteConst n` witnessed by the standard integer lattice `ℤ^n`. -/
theorem one_le_l1HermiteConst {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ l1HermiteConst n := by
  let b := Pi.basisFun ℝ (Fin n)
  let L₀ : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range b)
  have hcov : covolume L₀ volume = 1 := by
    rw [covolume_eq_measure_fundamentalDomain L₀ volume (ZSpan.isAddFundamentalDomain' b volume),
      ZSpan.fundamentalDomain_pi_basisFun, Measure.real, Real.volume_pi_Ico]
    simp
  have hmin : l1MinNorm L₀ = 1 := by
    refine le_antisymm ?_ ?_
    · have hv : Pi.single ⟨0, hn⟩ (1 : ℝ) ∈ L₀ := by
        have : Pi.single ⟨0, hn⟩ (1 : ℝ) = b ⟨0, hn⟩ := by ext i; simp [b, Pi.single_apply]
        rw [this]
        exact Submodule.subset_span (Set.mem_range_self _)
      have hv0 : (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
        intro h0
        have := congrFun h0 ⟨0, hn⟩
        simp at this
      calc
        l1MinNorm L₀ ≤ l1Norm (Pi.single ⟨0, hn⟩ (1 : ℝ)) :=
          csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact l1Norm_nonneg w⟩ ⟨_, hv, hv0, rfl⟩
        _ = 1 := by
          rw [l1Norm, Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro j _ hj
            simp [Pi.single_eq_of_ne hj]
          · intro h0
            exact absurd (Finset.mem_univ _) h0
    · obtain ⟨v, hvL, hv0, hveq⟩ := exists_l1Norm_eq_l1MinNorm hn L₀
      rw [← hveq]
      choose z hz using fun i ↦ by
        simpa [b] using (b.mem_span_iff_repr_mem ℤ v).1 hvL i
      have hne_i : ∃ i : Fin n, z i ≠ 0 := by
        by_contra! hall
        apply hv0
        ext i
        rw [← hz i, hall i, Int.cast_zero, Pi.zero_apply]
      obtain ⟨i, hi⟩ := hne_i
      have h1 : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      rw [hz i] at h1
      exact h1.trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i))
  have hbdd : BddAbove {r : ℝ | ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), l1MinNorm L / (covolume L volume) ^ (1 / (n : ℝ)) = r} :=
    ⟨(n.factorial : ℝ) ^ (1 / (n : ℝ)), by
      rintro _ ⟨L, hdisc, hlat, rfl⟩
      have hcovL : 0 < covolume L volume := covolume_pos L volume
      have hdenom : 0 < (covolume L volume) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hcovL _
      obtain ⟨v, hvL, hv0, hvB⟩ := exists_ne_zero_mem_l1Norm_le_factorial hn L
      have hminL : l1MinNorm L ≤ l1Norm v :=
        csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact l1Norm_nonneg w⟩ ⟨v, hvL, hv0, rfl⟩
      exact (div_le_iff₀ hdenom).mpr (hminL.trans hvB)⟩
  have hmem : (1 : ℝ) ∈ {r : ℝ | ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), l1MinNorm L / (covolume L volume) ^ (1 / (n : ℝ)) = r} :=
    ⟨L₀, inferInstance, inferInstance, by simp [hmin, hcov]⟩
  exact le_csSup hbdd hmem

end L1Hermite

end ZLattice
