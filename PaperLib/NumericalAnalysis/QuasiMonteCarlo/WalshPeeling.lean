module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.WalshBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional `b`-adic Interval Peeling and Walsh Coefficient Decay

This module constructs the periodic zero-mean peeling antiderivatives `QMC.peelAntideriv` and
kernels `QMC.peelKernel` associated with single-digit base-`b` Walsh frequencies, proves the
exact linear integral representation `QMC.walshCoeffC_eq_peel_sum` for smooth functions via
iterated `b`-adic interval peeling, and derives Dick's higher-order 1D Walsh coefficient decay
bound `QMC.norm_walshCoeff_le`.

## Main declarations

- `QMC.peelKernel`, `QMC.peelAntideriv`, `QMC.peelMean`: `b ^ (-d)`-periodic zero-mean peeling
  hierarchy.
- `QMC.dickConst`, `QMC.dickConst_pos`: explicit positive decay constant depending only on `b, α`.
- `QMC.walshPeelCoeff`, `QMC.walshPeelKernel`: exact linear peeling coefficients and kernel.
- `QMC.norm_walshPeelCoeff_le`, `QMC.norm_walshPeelKernel_le`: `O(b ^ (-dickWeight b α k))` bounds.
- `QMC.walshCoeffC_eq_peel_sum`, `QMC.walshCoeff_eq_peel_sum`, `QMC.norm_walshCoeff_le`:
  1D peeling representation and Dick's higher-order Walsh coefficient decay bound.

## References

* Fabian Rohner, Christoph Schwab, *Higher-Order QMC $hp$-FEM UQ for Singular Perturbation:
  Reaction-Diffusion with Gevrey-Parametric Reaction Coefficient*, arXiv:2610.39738 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Set

namespace QMC

/-- Mutually recursive `b ^ (-d)`-periodic zero-mean peeling kernels for a single-digit Walsh
frequency `κ * b ^ d`. -/
noncomputable def peelKernel (b κ d : ℕ) : ℕ → ℝ → ℂ
  | 0, x => star (walsh b (κ * b ^ d) x)
  | m + 1, x =>
    (∫ t in (0 : ℝ)..x, peelKernel b κ d m t) -
      ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..u, peelKernel b κ d m t

/-- The `(m + 1)`-th periodic antiderivative `φ_{m+1}(x) = ∫_0^x ψ_m(t) dt`. -/
noncomputable def peelAntideriv (b κ d m : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, peelKernel b κ d m t

/-- The mean value `β_{m+1} = ∫_0^1 φ_{m+1}(u) du`. -/
noncomputable def peelMean (b κ d m : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..1, peelAntideriv b κ d m u

lemma peelAntideriv_def (b κ d m : ℕ) (x : ℝ) :
    peelAntideriv b κ d m x = ∫ t in (0 : ℝ)..x, peelKernel b κ d m t := rfl

lemma peelMean_def (b κ d m : ℕ) :
    peelMean b κ d m = ∫ u in (0 : ℝ)..1, peelAntideriv b κ d m u := rfl

@[simp, grind =]
lemma peelKernel_zero (b κ d : ℕ) (x : ℝ) :
    peelKernel b κ d 0 x = star (walsh b (κ * b ^ d) x) := rfl

@[simp, grind =]
lemma peelAntideriv_zero_arg (b κ d m : ℕ) : peelAntideriv b κ d m 0 = 0 := by
  simp [peelAntideriv]

private lemma peelKernel_succ (b κ d m : ℕ) (x : ℝ) :
    peelKernel b κ d (m + 1) x = peelAntideriv b κ d m x - peelMean b κ d m := rfl

private lemma split_cell_subintervals {b d c : ℕ} (hb : 1 < b) (hc : c < b ^ d) {F : ℝ → ℂ}
    (hF : ∀ a' b', a' ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 → IntervalIntegrable F volume a' b') :
    ∫ x in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d), F x =
      ∑ r ∈ Finset.range b,
        ∫ x in (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))..
          (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)), F x := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hmem1 : (c : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc.le)⟩
  have haux : ∀ n ≤ b,
      ∑ r ∈ Finset.range n,
        ∫ x in (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))..
          (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)), F x =
      ∫ x in ((c : ℝ) / (b : ℝ) ^ d)..
        (((c * b + n : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)), F x := by
    intro n hn
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_mul, pow_succ]
      rw [show (c : ℝ) * (b : ℝ) / ((b : ℝ) ^ d * (b : ℝ)) = (c : ℝ) / (b : ℝ) ^ d by field_simp,
        intervalIntegral.integral_same]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hm1 : ((c * b + n : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by
          exact_mod_cast (show c * b + n ≤ b ^ (d + 1) by rw [pow_succ]; nlinarith))⟩
      have hm2 : ((c * b + n + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by
          exact_mod_cast (show c * b + n + 1 ≤ b ^ (d + 1) by rw [pow_succ]; nlinarith))⟩
      exact intervalIntegral.integral_add_adjacent_intervals (hF _ _ hmem1 hm1) (hF _ _ hm1 hm2)
  have htot := haux b le_rfl
  have hend : ((c * b + b : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) = ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d := by
    push_cast [pow_succ]; field_simp
  rw [hend] at htot
  exact htot.symm

private lemma intervalIntegrable_star_walsh {b k : ℕ} (hb : 1 < b) :
    IntervalIntegrable (fun x ↦ star (walsh b k x)) volume 0 1 :=
  have h := intervalIntegrable_walsh (b := b) (k := k) hb
  ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1,
    Complex.conjCLE.toContinuousLinearMap.integrable_comp h.2⟩

private lemma intervalIntegrable_peelKernel_zero {b κ d : ℕ} (hb : 1 < b)
    (a' b' : ℝ) (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (peelKernel b κ d 0) volume a' b' :=
  (intervalIntegrable_star_walsh hb).mono_set
    (uIcc_subset_uIcc (by simp [ha'.1, ha'.2]) (by simp [hb'.1, hb'.2]))

private lemma peelKernel_zero_cell_integral {b κ d c : ℕ} (hb : 1 < b) (hκ0 : 0 < κ) (hκ : κ < b)
    (hc : c < b ^ d) :
    ∫ t in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
      peelKernel b κ d 0 t = 0 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [split_cell_subintervals hb hc (intervalIntegrable_peelKernel_zero hb)]
  have hsub : ∀ r ∈ Finset.range b,
      ∫ t in (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))..
          (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)),
        peelKernel b κ d 0 t =
      (((1 : ℝ) / (b : ℝ) ^ (d + 1) : ℝ) : ℂ) * star (walshRoot b ^ (κ * r)) := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    have hle : ((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) ≤
        ((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc]
    have hconst : EqOn (peelKernel b κ d 0) (fun _ ↦ star (walshRoot b ^ (κ * r)))
        (Ico (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))
          (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))) := fun x hx ↦ by
      simp only [peelKernel, walsh_single_digit_cell hb hκ hr' hx.1 hx.2]
    rw [setIntegral_congr_fun measurableSet_Ico hconst, setIntegral_const, Complex.real_smul,
      Real.volume_real_Ico_of_le hle]
    have hlen : ((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) -
        ((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) = 1 / (b : ℝ) ^ (d + 1) := by push_cast; ring
    rw [hlen]
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, ← star_sum]
  have hsum0 : ∑ r ∈ Finset.range b, walshRoot b ^ (κ * r) = 0 := by
    have : ∀ r, walshRoot b ^ (κ * r) = (walshRoot b ^ κ) ^ r := fun r ↦ by rw [pow_mul]
    simp_rw [this, sum_walshRoot_pow (by omega : 0 < b)]
    exact ite_eq_right_iff.2 fun hdvd ↦ absurd (Nat.le_of_dvd hκ0 hdvd) (by omega)
  rw [hsum0, star_zero, mul_zero]

private lemma peelAntideriv_grid_zero {b κ d m : ℕ} (hb : 1 < b)
    (hint : ∀ a' b', a' ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (peelKernel b κ d m) volume a' b')
    (hcell : ∀ c < b ^ d,
      ∫ t in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
        peelKernel b κ d m t = 0) :
    ∀ c ≤ b ^ d, peelAntideriv b κ d m ((c : ℝ) / (b : ℝ) ^ d) = 0 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  intro c hc
  induction c with
  | zero => simp [peelAntideriv]
  | succ c ih =>
    have hm1 : (c : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : c ≤ b ^ d))⟩
    have hm2 : ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc)⟩
    rw [peelAntideriv, ← intervalIntegral.integral_add_adjacent_intervals
      (hint 0 _ ⟨le_rfl, zero_le_one⟩ hm1) (hint _ _ hm1 hm2)]
    rw [show (∫ t in (0 : ℝ)..((c : ℝ) / (b : ℝ) ^ d), peelKernel b κ d m t) =
      peelAntideriv b κ d m ((c : ℝ) / (b : ℝ) ^ d) from rfl, ih (by omega),
      hcell c (by omega), add_zero]

private lemma peelAntideriv_norm_le_of_bound {b κ d m : ℕ} {C : ℝ} (hb : 1 < b) (hC : 0 ≤ C)
    (hint : ∀ a' b', a' ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (peelKernel b κ d m) volume a' b')
    (hgrid : ∀ c ≤ b ^ d, peelAntideriv b κ d m ((c : ℝ) / (b : ℝ) ^ d) = 0)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, ‖peelKernel b κ d m t‖ ≤ C) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖peelAntideriv b κ d m x‖ ≤ C * (1 / (b : ℝ) ^ d) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  intro x hx
  by_cases hx1 : x = 1
  · subst hx1
    have h1 : (1 : ℝ) = ((b ^ d : ℕ) : ℝ) / (b : ℝ) ^ d := by
      push_cast; rw [div_self (by positivity)]
    rw [h1, hgrid (b ^ d) le_rfl, norm_zero]; positivity
  · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    set c := Nat.floor (x * (b : ℝ) ^ d)
    have hxb : 0 ≤ x * (b : ℝ) ^ d := mul_nonneg hx.1 (by positivity)
    have hc_lt : c < b ^ d := (Nat.floor_lt hxb).2 (by
      calc x * (b : ℝ) ^ d < 1 * (b : ℝ) ^ d := mul_lt_mul_of_pos_right hxlt (by positivity)
        _ = ((b ^ d : ℕ) : ℝ) := by simp)
    have hlo : (c : ℝ) / (b : ℝ) ^ d ≤ x := (div_le_iff₀ (by positivity)).2 (Nat.floor_le hxb)
    have hhi : x < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d :=
      (lt_div_iff₀ (by positivity)).2 (by push_cast; exact Nat.lt_floor_add_one _)
    have hc_mem : (c : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hlo.trans hx.2⟩
    have hsplit : peelAntideriv b κ d m x =
        ∫ t in ((c : ℝ) / (b : ℝ) ^ d)..x, peelKernel b κ d m t := by
      rw [peelAntideriv, ← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 _ ⟨le_rfl, zero_le_one⟩ hc_mem) (hint _ _ hc_mem hx)]
      rw [show (∫ t in (0 : ℝ)..((c : ℝ) / (b : ℝ) ^ d), peelKernel b κ d m t) =
        peelAntideriv b κ d m ((c : ℝ) / (b : ℝ) ^ d) from rfl, hgrid c hc_lt.le, zero_add]
    rw [hsplit]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
      (f := peelKernel b κ d m) (fun t ht ↦ by
        rw [uIoc_of_le hlo] at ht
        exact hk t ⟨le_trans (by positivity) ht.1.le, ht.2.trans hx.2⟩)
    calc ‖∫ t in ((c : ℝ) / (b : ℝ) ^ d)..x, peelKernel b κ d m t‖
        ≤ C * |x - (c : ℝ) / (b : ℝ) ^ d| := hnorm
      _ = C * (x - (c : ℝ) / (b : ℝ) ^ d) := by rw [abs_of_nonneg (sub_nonneg.2 hlo)]
      _ ≤ C * (1 / (b : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          have : ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d - (c : ℝ) / (b : ℝ) ^ d =
              1 / (b : ℝ) ^ d := by push_cast; ring
          linarith

/-- Simultaneous structural properties of the peeling hierarchy: integrability, periodicity,
zero cell integral, grid vanishing, continuity, and uniform `O(b ^ (-(m + 1) * (d + 1)))` bound. -/
private lemma peel_properties {b κ d : ℕ} (hb : 1 < b) (hκ0 : 0 < κ) (hκ : κ < b) :
    ∀ m : ℕ,
      (∀ a' b', a' ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 →
        IntervalIntegrable (peelKernel b κ d m) volume a' b') ∧
      (∀ x ∈ Icc (0 : ℝ) (1 - 1 / (b : ℝ) ^ d),
        peelKernel b κ d m (x + 1 / (b : ℝ) ^ d) = peelKernel b κ d m x) ∧
      (∀ c < b ^ d,
        ∫ t in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
          peelKernel b κ d m t = 0) ∧
      (∀ c ≤ b ^ d, peelAntideriv b κ d m ((c : ℝ) / (b : ℝ) ^ d) = 0) ∧
      (ContinuousOn (peelAntideriv b κ d m) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        ‖peelAntideriv b κ d m x‖ ≤
          (2 : ℝ) ^ m * (b : ℝ) ^ (m + 1) * (b : ℝ) ^ (-(((m + 1) * (d + 1) : ℕ) : ℤ)))
  | 0 => by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hint := intervalIntegrable_peelKernel_zero (κ := κ) (d := d) hb
    have hper : ∀ x ∈ Icc (0 : ℝ) (1 - 1 / (b : ℝ) ^ d),
        peelKernel b κ d 0 (x + 1 / (b : ℝ) ^ d) = peelKernel b κ d 0 x := fun x hx ↦ by
      simp only [peelKernel, walsh_single_digit hb hκ, realDigit_def]
      have hmul : (x + 1 / (b : ℝ) ^ d) * (b : ℝ) ^ (d + 1) = x * (b : ℝ) ^ (d + 1) + (b : ℝ) := by
        rw [add_mul, pow_succ]; field_simp
      rw [hmul, Nat.floor_add_natCast (mul_nonneg hx.1 (by positivity)), Nat.add_mod_right]
    have hcell : ∀ c < b ^ d,
        ∫ t in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
          peelKernel b κ d 0 t = 0 := fun c hc ↦ peelKernel_zero_cell_integral hb hκ0 hκ hc
    have hgrid := peelAntideriv_grid_zero hb hint hcell
    have hcont : ContinuousOn (peelAntideriv b κ d 0) (Icc 0 1) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (hint 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) left_mem_uIcc
      rwa [uIcc_of_le (zero_le_one' ℝ)] at hprim
    have hbd := peelAntideriv_norm_le_of_bound hb zero_le_one hint hgrid
      (fun t _ ↦ by simp [peelKernel, norm_walsh])
    refine ⟨hint, hper, hcell, hgrid, hcont, fun x hx ↦ (hbd x hx).trans_eq ?_⟩
    simp only [one_mul, pow_zero, zero_add, zpow_neg, zpow_natCast, pow_succ]
    field_simp
  | m + 1 => by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    obtain ⟨hint_m, hper_m, hcell_m, hgrid_m, hcont_m, hbd_m⟩ := peel_properties hb hκ0 hκ m
    have hcont_k : ContinuousOn (peelKernel b κ d (m + 1)) (Icc 0 1) :=
      hcont_m.sub continuousOn_const
    have hint : ∀ a' b', a' ∈ Icc (0 : ℝ) 1 → b' ∈ Icc (0 : ℝ) 1 →
        IntervalIntegrable (peelKernel b κ d (m + 1)) volume a' b' := fun a' b' ha' hb' ↦
      (hcont_k.mono (uIcc_subset_Icc ha' hb')).intervalIntegrable
    have hper_anti : ∀ x ∈ Icc (0 : ℝ) (1 - 1 / (b : ℝ) ^ d),
        peelAntideriv b κ d m (x + 1 / (b : ℝ) ^ d) = peelAntideriv b κ d m x := fun x hx ↦ by
      have h1_mem : (1 / (b : ℝ) ^ d) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by
          exact_mod_cast Nat.one_le_pow d b (by omega))⟩
      have hxh_mem : x + 1 / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hx.1, h1_mem.1], by linarith [hx.2]⟩
      rw [peelAntideriv, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_m 0 _ ⟨le_rfl, zero_le_one⟩ h1_mem) (hint_m _ _ h1_mem hxh_mem)]
      have h0h : ∫ t in (0 : ℝ)..(1 / (b : ℝ) ^ d), peelKernel b κ d m t = 0 := by
        simpa using hcell_m 0 (by positivity)
      rw [h0h, zero_add]
      have hcomp := intervalIntegral.integral_comp_add_right
        (f := peelKernel b κ d m) (a := 0) (b := x) (d := 1 / (b : ℝ) ^ d)
      rw [zero_add] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      exact hper_m t ⟨ht.1, ht.2.trans hx.2⟩
    have hper : ∀ x ∈ Icc (0 : ℝ) (1 - 1 / (b : ℝ) ^ d),
        peelKernel b κ d (m + 1) (x + 1 / (b : ℝ) ^ d) = peelKernel b κ d (m + 1) x := fun x hx ↦ by
      simp only [peelKernel_succ, hper_anti x hx]
    have hcell_anti : ∀ c < b ^ d,
        ∫ t in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
          peelAntideriv b κ d m t =
        ∫ t in (0 : ℝ)..(1 / (b : ℝ) ^ d), peelAntideriv b κ d m t := by
      intro c hc
      induction c with
      | zero => simp
      | succ c ih =>
        have hshift := intervalIntegral.integral_comp_add_right
          (f := peelAntideriv b κ d m) (a := (c : ℝ) / (b : ℝ) ^ d)
          (b := ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d) (d := 1 / (b : ℝ) ^ d)
        have ha : (c : ℝ) / (b : ℝ) ^ d + 1 / (b : ℝ) ^ d = ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d := by
          push_cast; ring
        have hb' : ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d + 1 / (b : ℝ) ^ d =
            ((c + 1 + 1 : ℕ) : ℝ) / (b : ℝ) ^ d := by push_cast; ring
        rw [ha, hb'] at hshift
        rw [← hshift, ← ih (by omega)]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have hle : (c : ℝ) / (b : ℝ) ^ d ≤ ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
        rw [uIcc_of_le hle] at ht
        have ht2 : t ≤ 1 - 1 / (b : ℝ) ^ d := by
          have : ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d + 1 / (b : ℝ) ^ d ≤ 1 := by
            rw [hb', div_le_one (by positivity)]
            exact_mod_cast (by omega : c + 1 + 1 ≤ b ^ d)
          linarith [ht.2]
        exact hper_anti t ⟨le_trans (by positivity) ht.1, ht2⟩
    have hcell0 : ∫ t in (0 : ℝ)..(1 / (b : ℝ) ^ d), peelAntideriv b κ d m t =
        (((1 : ℝ) / (b : ℝ) ^ d : ℝ) : ℂ) * peelMean b κ d m := by
      have htot := intervalIntegral_unit_eq_sum (N := b ^ d) (by positivity)
        (f := peelAntideriv b κ d m) fun c hc ↦
          (hcont_m.mono (uIcc_subset_Icc
            ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc.le)⟩
            ⟨by positivity,
              (div_le_one (by positivity)).2 (by exact_mod_cast hc)⟩)).intervalIntegrable
      have hsum : ∑ c ∈ Finset.range (b ^ d),
          ∫ x in ((c : ℝ) / (b ^ d : ℕ))..(((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ)),
            peelAntideriv b κ d m x =
          ((b ^ d : ℕ) : ℂ) * ∫ t in (0 : ℝ)..(1 / (b : ℝ) ^ d), peelAntideriv b κ d m t := by
        rw [Finset.sum_congr rfl fun c hc ↦ by
          simpa [one_div] using hcell_anti c (Finset.mem_range.1 hc), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, one_div]
      rw [peelMean, htot, hsum]
      have hbd0 : ((b : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.2 (by omega))
      push_cast; field_simp
    have hcell : ∀ c < b ^ d,
        ∫ t in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
          peelKernel b κ d (m + 1) t = 0 := fun c hc ↦ by
      have hmem1 : (c : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc.le)⟩
      have hmem2 : ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc)⟩
      simp_rw [peelKernel_succ]
      rw [intervalIntegral.integral_sub
        (hcont_m.mono (uIcc_subset_Icc hmem1 hmem2)).intervalIntegrable
        intervalIntegrable_const, hcell_anti c hc, hcell0, intervalIntegral.integral_const]
      have hlen : ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d - (c : ℝ) / (b : ℝ) ^ d = 1 / (b : ℝ) ^ d := by
        push_cast; ring
      rw [hlen, Complex.real_smul, sub_self]
    have hgrid := peelAntideriv_grid_zero hb hint hcell
    have hcont : ContinuousOn (peelAntideriv b κ d (m + 1)) (Icc 0 1) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        (hint 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) left_mem_uIcc
      rwa [uIcc_of_le (zero_le_one' ℝ)] at hprim
    set M_m := (2 : ℝ) ^ m * (b : ℝ) ^ (m + 1) * (b : ℝ) ^ (-(((m + 1) * (d + 1) : ℕ) : ℤ))
    have hmean_bd : ‖peelMean b κ d m‖ ≤ M_m := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_m)
        (f := peelAntideriv b κ d m) (a := 0) (b := 1)
        (fun t ht ↦ hbd_m t (by simpa [uIcc_of_le zero_le_one] using Set.Ioc_subset_Icc_self ht))
      simpa [peelMean] using this
    have hk_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖peelKernel b κ d (m + 1) t‖ ≤ 2 * M_m := fun t ht ↦ by
      rw [peelKernel_succ]
      calc ‖peelAntideriv b κ d m t - peelMean b κ d m‖
          ≤ ‖peelAntideriv b κ d m t‖ + ‖peelMean b κ d m‖ := norm_sub_le _ _
        _ ≤ M_m + M_m := add_le_add (hbd_m t ht) hmean_bd
        _ = 2 * M_m := by ring
    have hbd := peelAntideriv_norm_le_of_bound hb (by positivity : 0 ≤ 2 * M_m) hint hgrid hk_bd
    refine ⟨hint, hper, hcell, hgrid, hcont, fun x hx ↦ (hbd x hx).trans_eq ?_⟩
    have h1 : (m + 1 + 1) * (d + 1) = (m + 1) * (d + 1) + d + 1 := by ring
    simp only [M_m, zpow_neg, zpow_natCast, h1, pow_add, pow_one]
    field_simp

private lemma norm_peelMean_le {b κ d m : ℕ} (hb : 1 < b) (hκ0 : 0 < κ) (hκ : κ < b) :
    ‖peelMean b κ d m‖ ≤
      (2 : ℝ) ^ m * (b : ℝ) ^ (m + 1) * (b : ℝ) ^ (-(((m + 1) * (d + 1) : ℕ) : ℤ)) := by
  have hbd := (peel_properties (d := d) hb hκ0 hκ m).2.2.2.2.2
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := peelAntideriv b κ d m)
    (a := 0) (b := 1)
    (fun t ht ↦ hbd t (by simpa [uIcc_of_le zero_le_one] using Set.Ioc_subset_Icc_self ht))
  simpa [peelMean] using this

/-- Single integration-by-parts peeling step on `[0, 1]`. -/
private lemma peel_ibp_step {b κ d k' m : ℕ} (hb : 1 < b) (hκ0 : 0 < κ) (hκ : κ < b)
    (hk' : k' < b ^ d) {g g' : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hg' : ContinuousOn g' (Icc 0 1)) (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) :
    ∫ x in (0 : ℝ)..1, g x * peelKernel b κ d m x * star (walsh b k' x) =
      - ∫ x in (0 : ℝ)..1, g' x * peelAntideriv b κ d m x * star (walsh b k' x) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  obtain ⟨hint_k, _, _, hgrid, hcont_a, _⟩ := peel_properties (d := d) hb hκ0 hκ m
  have hcell_eq : ∀ c < b ^ d,
      ∫ x in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
        g x * peelKernel b κ d m x =
      - ∫ x in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
        g' x * peelAntideriv b κ d m x := by
    intro c hc
    have hmem1 : (c : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc.le)⟩
    have hmem2 : ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc)⟩
    have hle : (c : ℝ) / (b : ℝ) ^ d ≤ ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    cases m with
    | zero =>
      have hsub_ibp : ∀ r < b,
          ∫ x in (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))..
              (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)),
            g x * peelKernel b κ d 0 x =
          (g (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)) *
            peelAntideriv b κ d 0 (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)) -
           g (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)) *
            peelAntideriv b κ d 0 (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))) -
          ∫ x in (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))..
              (((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)),
            g' x * peelAntideriv b κ d 0 x := by
        intro r hr
        set a₀ := ((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)
        set b₀ := ((c * b + r + 1 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)
        have hle₀ : a₀ ≤ b₀ :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
        have ha₀ : a₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 (by
          exact_mod_cast (show c * b + r ≤ b ^ (d + 1) by rw [pow_succ]; nlinarith))⟩
        have hb₀ : b₀ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 (by
          exact_mod_cast (show c * b + r + 1 ≤ b ^ (d + 1) by rw [pow_succ]; nlinarith))⟩
        have hderiv_a : ∀ x ∈ Ioo a₀ b₀,
            HasDerivAt (peelAntideriv b κ d 0) (peelKernel b κ d 0 x) x := fun x hx ↦ by
          have heq : peelKernel b κ d 0 =ᶠ[nhds x] fun _ ↦ star (walshRoot b ^ (κ * r)) :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ by
              simp only [peelKernel, walsh_single_digit_cell hb hκ hr ht.1.le ht.2]
          have hcont_at : ContinuousAt (peelKernel b κ d 0) x := by
            rw [continuousAt_congr heq]; exact continuousAt_const
          have hsm : StronglyMeasurableAtFilter (peelKernel b κ d 0) (nhds x) volume :=
            ⟨Ioo a₀ b₀, Ioo_mem_nhds hx.1 hx.2,
              (aestronglyMeasurable_const (b := star (walshRoot b ^ (κ * r)))).congr
                (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
                  simp only [peelKernel, walsh_single_digit_cell hb hκ hr ht.1.le ht.2])⟩
          exact intervalIntegral.integral_hasDerivAt_right
            (hint_k 0 x ⟨le_rfl, zero_le_one⟩ ⟨(lt_of_le_of_lt ha₀.1 hx.1).le,
              (lt_of_lt_of_le hx.2 hb₀.2).le⟩) hsm hcont_at
        exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          (u := g) (v := peelAntideriv b κ d 0) (u' := g') (v' := peelKernel b κ d 0)
          (hg.mono (uIcc_subset_Icc ha₀ hb₀)) (hcont_a.mono (uIcc_subset_Icc ha₀ hb₀))
          (fun x hx ↦ by
            rw [min_eq_left hle₀, max_eq_right hle₀] at hx
            exact hderiv x ⟨lt_of_le_of_lt ha₀.1 hx.1, lt_of_lt_of_le hx.2 hb₀.2⟩)
          (fun x hx ↦ by
            rw [min_eq_left hle₀, max_eq_right hle₀] at hx; exact hderiv_a x hx)
          ((hg'.mono (uIcc_subset_Icc ha₀ hb₀)).intervalIntegrable) (hint_k _ _ ha₀ hb₀)
      rw [split_cell_subintervals hb hc (F := fun x ↦ g x * peelKernel b κ d 0 x)
            (fun a' b' ha' hb' ↦ (hint_k a' b' ha' hb').continuousOn_mul
              (hg.mono (uIcc_subset_Icc ha' hb'))),
          split_cell_subintervals hb hc (F := fun x ↦ g' x * peelAntideriv b κ d 0 x)
            (fun a' b' ha' hb' ↦ ((hg'.mono (uIcc_subset_Icc ha' hb')).mul
              (hcont_a.mono (uIcc_subset_Icc ha' hb'))).intervalIntegrable),
          Finset.sum_congr rfl fun r hr ↦ hsub_ibp r (Finset.mem_range.1 hr),
          Finset.sum_sub_distrib]
      have htele := Finset.sum_range_sub (fun r : ℕ ↦
        g (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1)) *
          peelAntideriv b κ d 0 (((c * b + r : ℕ) : ℝ) / (b : ℝ) ^ (d + 1))) b
      have hstep : ∀ r, c * b + (r + 1) = c * b + r + 1 := fun r ↦ by omega
      simp_rw [hstep] at htele
      have hstart : ((c * b + 0 : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) = (c : ℝ) / (b : ℝ) ^ d := by
        rw [add_zero]; push_cast [pow_succ]; field_simp
      have hend : ((c * b + b : ℕ) : ℝ) / (b : ℝ) ^ (d + 1) = ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d := by
        push_cast [pow_succ]; field_simp
      rw [htele, hstart, hend, hgrid (c + 1) hc, hgrid c hc.le, mul_zero, mul_zero, sub_self,
        zero_sub]
    | succ m =>
      have hcont_km : ContinuousOn (peelKernel b κ d (m + 1)) (Icc 0 1) :=
        (peel_properties (d := d) hb hκ0 hκ m).2.2.2.2.1.sub continuousOn_const
      have hderiv_a : ∀ x ∈ Ioo ((c : ℝ) / (b : ℝ) ^ d) (((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d),
          HasDerivAt (peelAntideriv b κ d (m + 1)) (peelKernel b κ d (m + 1) x) x := fun x hx ↦ by
        have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hmem1.1 hx.1, lt_of_lt_of_le hx.2 hmem2.2⟩
        have hcont_at := hcont_km.continuousAt (Icc_mem_nhds hx01.1 hx01.2)
        have hsm : StronglyMeasurableAtFilter (peelKernel b κ d (m + 1)) (nhds x) volume :=
          ⟨Icc 0 1, Icc_mem_nhds hx01.1 hx01.2, hcont_km.aestronglyMeasurable measurableSet_Icc⟩
        exact intervalIntegral.integral_hasDerivAt_right
          (hint_k 0 x ⟨le_rfl, zero_le_one⟩ ⟨hx01.1.le, hx01.2.le⟩) hsm hcont_at
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := g) (v := peelAntideriv b κ d (m + 1))
        (u' := g') (v' := peelKernel b κ d (m + 1))
        (hg.mono (uIcc_subset_Icc hmem1 hmem2)) (hcont_a.mono (uIcc_subset_Icc hmem1 hmem2))
        (fun x hx ↦ by
          rw [min_eq_left hle, max_eq_right hle] at hx
          exact hderiv x ⟨lt_of_le_of_lt hmem1.1 hx.1, lt_of_lt_of_le hx.2 hmem2.2⟩)
        (fun x hx ↦ by
          rw [min_eq_left hle, max_eq_right hle] at hx; exact hderiv_a x hx)
        ((hg'.mono (uIcc_subset_Icc hmem1 hmem2)).intervalIntegrable) (hint_k _ _ hmem1 hmem2)
      rw [hgrid (c + 1) hc, hgrid c hc.le, mul_zero, mul_zero, sub_self, zero_sub] at hibp
      exact hibp
  have hcell_int : ∀ (h : ℝ → ℂ),
      (∀ c < b ^ d, IntervalIntegrable h volume ((c : ℝ) / (b ^ d : ℕ))
        (((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ))) →
      ∀ c < b ^ d, IntervalIntegrable (fun x ↦ h x * star (walsh b k' x)) volume
        ((c : ℝ) / (b ^ d : ℕ)) (((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ)) := fun h hh c hc ↦ by
    have hle : (c : ℝ) / (b ^ d : ℕ) ≤ ((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    have h1 := (intervalIntegrable_iff_integrableOn_Ico_of_le hle).1 (hh c hc)
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le hle]
    let w := star (∏ j ∈ Finset.range d, walshRoot b ^ (digit b k' j * digit b c (d - 1 - j)))
    refine IntegrableOn.congr_fun (h1.mul_const w) (fun x hx ↦ ?_) measurableSet_Ico
    change h x * w = h x * star (walsh b k' x)
    rw [walsh_eq_on_cell hb hk' (by simpa using hx.1) (by simpa using hx.2)]
  have hL_int := hcell_int (fun x ↦ g x * peelKernel b κ d m x) fun c hc ↦ by
    have hm1 : (c : ℝ) / (b ^ d : ℕ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc.le)⟩
    have hm2 : ((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc)⟩
    exact (hint_k _ _ hm1 hm2).continuousOn_mul (hg.mono (uIcc_subset_Icc hm1 hm2))
  have hR_int := hcell_int (fun x ↦ g' x * peelAntideriv b κ d m x) fun c hc ↦ by
    have hm1 : (c : ℝ) / (b ^ d : ℕ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc.le)⟩
    have hm2 : ((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hc)⟩
    exact ((hg'.mono (uIcc_subset_Icc hm1 hm2)).mul
      (hcont_a.mono (uIcc_subset_Icc hm1 hm2))).intervalIntegrable
  rw [intervalIntegral_unit_eq_sum (N := b ^ d) (by positivity) hL_int,
    intervalIntegral_unit_eq_sum (N := b ^ d) (by positivity) hR_int, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' := Finset.mem_range.1 hc
  have hle : (c : ℝ) / (b ^ d : ℕ) ≤ ((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
  let w := star (∏ j ∈ Finset.range d, walshRoot b ^ (digit b k' j * digit b c (d - 1 - j)))
  have hpull : ∀ (h : ℝ → ℂ),
      ∫ x in ((c : ℝ) / (b ^ d : ℕ))..(((c + 1 : ℕ) : ℝ) / (b ^ d : ℕ)),
        h x * star (walsh b k' x) =
      (∫ x in ((c : ℝ) / (b : ℝ) ^ d)..(((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ d), h x) * w := fun h ↦ by
    rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (g := fun x ↦ h x * w) (fun x hx ↦ by
        change h x * star (walsh b k' x) = h x * w
        rw [walsh_eq_on_cell hb hk' (by simpa using hx.1) (by simpa using hx.2)]),
      integral_mul_const, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    push_cast; rfl
  rw [hpull, hpull, hcell_eq c hc', neg_mul]

/-- Iterated `r`-step peeling identity for `k = κ * b ^ d + k'` (`1 ≤ κ < b`, `k' < b ^ d`). -/
private lemma peel_iterated_ibp {b κ d k' : ℕ} (hb : 1 < b) (hκ0 : 0 < κ) (hκ : κ < b)
    (hk' : k' < b ^ d) {g : ℝ → ℂ} :
    ∀ {r : ℕ}, 1 ≤ r →
      (∀ j ≤ r, ContinuousOn (iteratedDeriv j g) (Icc 0 1)) →
      (∀ j < r, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x) →
      ∫ x in (0 : ℝ)..1, g x * star (walsh b (κ * b ^ d + k') x) =
        (∑ m ∈ Finset.Ico 1 r, (-1 : ℂ) ^ m * peelMean b κ d (m - 1) *
          ∫ x in (0 : ℝ)..1, iteratedDeriv m g x * star (walsh b k' x)) +
        (-1 : ℂ) ^ r *
          ∫ x in (0 : ℝ)..1, iteratedDeriv r g x * peelAntideriv b κ d (r - 1) x *
            star (walsh b k' x)
  | 0, hr, _, _ => by omega
  | 1, _, hcont, hderiv => by
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, pow_one, neg_mul, one_mul,
      Nat.sub_self]
    have hmul : ∀ x, g x * star (walsh b (κ * b ^ d + k') x) =
        g x * peelKernel b κ d 0 x * star (walsh b k' x) := fun x ↦ by
      rw [walsh_mul_top_digit hb hk', star_mul', peelKernel]; ring
    simp_rw [hmul]
    exact peel_ibp_step hb hκ0 hκ hk' (by simpa using hcont 0 (by omega))
      (hcont 1 le_rfl) (fun x hx ↦ by simpa using hderiv 0 (by omega) x hx)
  | r + 2, _, hcont, hderiv => by
    have hih := peel_iterated_ibp hb hκ0 hκ hk' (r := r + 1) (by omega)
      (fun j hj ↦ hcont j (by omega)) (fun j hj ↦ hderiv j (by omega))
    rw [hih, show Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hsplit : ∀ x, iteratedDeriv (r + 1) g x * peelAntideriv b κ d r x * star (walsh b k' x) =
        peelMean b κ d r * (iteratedDeriv (r + 1) g x * star (walsh b k' x)) +
        iteratedDeriv (r + 1) g x * peelKernel b κ d (r + 1) x * star (walsh b k' x) := fun x ↦ by
      rw [peelKernel_succ]; ring
    have hcont_k : ContinuousOn (peelKernel b κ d (r + 1)) (Icc 0 1) :=
      (peel_properties (d := d) hb hκ0 hκ r).2.2.2.2.1.sub continuousOn_const
    have hcont_r1 : ContinuousOn (iteratedDeriv (r + 1) g) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]; exact hcont (r + 1) (by omega)
    have hcont_prod : ContinuousOn
        (fun x ↦ iteratedDeriv (r + 1) g x * peelKernel b κ d (r + 1) x) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]; exact (hcont (r + 1) (by omega)).mul hcont_k
    have hint1 : IntervalIntegrable (fun x ↦ peelMean b κ d r *
        (iteratedDeriv (r + 1) g x * star (walsh b k' x))) volume 0 1 :=
      ((intervalIntegrable_star_walsh hb).continuousOn_mul hcont_r1).const_mul _
    have hint2 : IntervalIntegrable (fun x ↦
        iteratedDeriv (r + 1) g x * peelKernel b κ d (r + 1) x * star (walsh b k' x)) volume 0 1 :=
      (intervalIntegrable_star_walsh hb).continuousOn_mul hcont_prod
    have hstep : ∫ x in (0 : ℝ)..1,
        iteratedDeriv (r + 1) g x * peelAntideriv b κ d r x * star (walsh b k' x) =
        (peelMean b κ d r * ∫ x in (0 : ℝ)..1, iteratedDeriv (r + 1) g x * star (walsh b k' x)) -
        ∫ x in (0 : ℝ)..1,
          iteratedDeriv (r + 2) g x * peelAntideriv b κ d (r + 1) x * star (walsh b k' x) := by
      simp_rw [hsplit]
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        peel_ibp_step hb hκ0 hκ hk' (hcont (r + 1) (by omega)) (hcont (r + 2) le_rfl)
          (hderiv (r + 1) (by omega)), ← sub_eq_add_neg]
    have hsub1 : r + 1 - 1 = r := by omega
    have hsub2 : r + 2 - 1 = r + 1 := by omega
    rw [hsub1, hsub2, hstep, pow_succ (-1 : ℂ) (r + 1)]
    ring

/-! ### Explicit 1D peeling representation and Dick's decay bound -/

/-- Explicit positive constant `dickConst b α` in Dick's 1D Walsh coefficient decay bound. -/
def dickConst (b : ℕ) : ℕ → ℝ
  | 0 => 1
  | α + 1 => (2 : ℝ) ^ α * (b : ℝ) ^ (α + 1) * (1 + (α : ℝ) * dickConst b α)

lemma dickConst_def (b : ℕ) (α : ℕ) :
    dickConst b α = match α with
      | 0 => 1
      | α' + 1 => (2 : ℝ) ^ α' * (b : ℝ) ^ (α' + 1) * (1 + (α' : ℝ) * dickConst b α') := by
  cases α <;> rfl

@[simp, grind =]
lemma dickConst_zero (b : ℕ) : dickConst b 0 = 1 := rfl

lemma dickConst_pos {b : ℕ} (hb : 1 < b) : ∀ α, 0 < dickConst b α
  | 0 => by simp [dickConst]
  | α + 1 => by
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hih := dickConst_pos hb α
    rw [dickConst]
    positivity

lemma dickConst_mono {b : ℕ} (hb : 1 < b) :
    ∀ {α₁ α₂ : ℕ}, α₁ ≤ α₂ → dickConst b α₁ ≤ dickConst b α₂ := by
  intro α₁ α₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    have hpos := dickConst_pos hb m
    rw [dickConst]
    cases m with
    | zero =>
      simp only [dickConst, pow_zero, one_mul, Nat.cast_zero, add_zero, mul_one, zero_add, pow_one]
      exact hb1
    | succ m =>
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (b : ℝ) ^ (m + 2) := by
        have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        have hb1' : (1 : ℝ) ≤ (b : ℝ) ^ (m + 2) := one_le_pow₀ hb1
        nlinarith
      have h3 : dickConst b (m + 1) ≤ 1 + ((m + 1 : ℕ) : ℝ) * dickConst b (m + 1) := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        nlinarith
      nlinarith

/-- Linear peeling scalar weight `c_{b, α, k}(τ)` for `1 ≤ τ < α` in Dick's 1D Walsh coefficient
representation. -/
noncomputable def walshPeelCoeff (b : ℕ) : ℕ → ℕ → ℕ → ℂ
  | 0, _, _ => 0
  | α + 1, k, τ =>
    if k = 0 ∨ b ≤ 1 then 0
    else
      let d := Nat.log b k
      let κ := k / b ^ d
      let k' := k % b ^ d
      if k' = 0 then
        if 1 ≤ τ ∧ τ < α + 1 then (-1 : ℂ) ^ τ * peelMean b κ d (τ - 1) else 0
      else
        ∑ m ∈ (Finset.Ico 1 (α + 1)).attach,
          if m.val < τ then
            (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
              walshPeelCoeff b (α + 1 - m.val) k' (τ - m.val)
          else 0
termination_by α _ _ => α
decreasing_by
  have := (Finset.mem_Ico.1 m.property).1
  omega

/-- Linear peeling kernel `K_{b, α, k}(x)` multiplying `f^{(α)}(x)` in Dick's 1D Walsh coefficient
representation. -/
noncomputable def walshPeelKernel (b : ℕ) : ℕ → ℕ → ℝ → ℂ
  | 0, _, _ => 0
  | α + 1, k, x =>
    if k = 0 ∨ b ≤ 1 then 0
    else
      let d := Nat.log b k
      let κ := k / b ^ d
      let k' := k % b ^ d
      if k' = 0 then
        (-1 : ℂ) ^ (α + 1) * peelAntideriv b κ d α x
      else
        (-1 : ℂ) ^ (α + 1) * peelAntideriv b κ d α x * star (walsh b k' x) +
          ∑ m ∈ (Finset.Ico 1 (α + 1)).attach,
            (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) * walshPeelKernel b (α + 1 - m.val) k' x
termination_by α _ _ => α
decreasing_by
  have := (Finset.mem_Ico.1 m.property).1
  omega

@[simp, grind =]
lemma walshPeelCoeff_zero_left (b k τ : ℕ) : walshPeelCoeff b 0 k τ = 0 := by
  simp [walshPeelCoeff]

@[simp, grind =]
lemma walshPeelCoeff_zero_mid (b α τ : ℕ) : walshPeelCoeff b α 0 τ = 0 := by
  cases α <;> simp [walshPeelCoeff]

@[simp, grind =]
lemma walshPeelCoeff_self_eq_zero (b α k : ℕ) : walshPeelCoeff b α k α = 0 := by
  induction α using Nat.strongRecOn generalizing k with
  | ind α ih =>
    cases α with
    | zero => simp
    | succ β =>
      rw [walshPeelCoeff]
      by_cases hnot : k = 0 ∨ b ≤ 1
      · simp [hnot]
      · simp only [hnot, ↓reduceIte]
        by_cases hk' : k % b ^ Nat.log b k = 0
        · simp [hk']
        · simp only [hk', ↓reduceIte]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          split_ifs with hlt
          · have hm1 : 1 ≤ m.val := (Finset.mem_Ico.1 m.property).1
            rw [ih (β + 1 - m.val) (by omega) _, mul_zero]
          · rfl

@[simp, grind =]
lemma walshPeelKernel_zero_left (b k : ℕ) (x : ℝ) : walshPeelKernel b 0 k x = 0 := by
  simp [walshPeelKernel]

@[simp, grind =]
lemma walshPeelKernel_zero_mid (b α : ℕ) (x : ℝ) : walshPeelKernel b α 0 x = 0 := by
  cases α <;> simp [walshPeelKernel]

private lemma iteratedDeriv_add_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (j m : ℕ) : iteratedDeriv j (iteratedDeriv m g) = iteratedDeriv (j + m) g := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

/-- Uniform `O(b ^ (-dickWeight b α k))` bound on `walshPeelCoeff` and `walshPeelKernel`, plus
interval integrability of `walshPeelKernel` on `[0, 1]`. -/
theorem walshPeel_bounds {b : ℕ} (hb : 1 < b) :
    ∀ (α : ℕ), 1 ≤ α → ∀ {k : ℕ}, k ≠ 0 →
      (∀ τ, ‖walshPeelCoeff b α k τ‖ ≤
        dickConst b α * (b : ℝ) ^ (-(dickWeight b α k : ℤ))) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ‖walshPeelKernel b α k x‖ ≤
        dickConst b α * (b : ℝ) ^ (-(dickWeight b α k : ℤ))) ∧
      IntervalIntegrable (walshPeelKernel b α k) volume 0 1 := by
  intro α
  induction α using Nat.strongRecOn with
  | ind α ih =>
    intro hα k hk
    obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := ⟨α - 1, by omega⟩
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
    set d := Nat.log b k
    set κ := k / b ^ d
    set k' := k % b ^ d
    have hκ0 : 0 < κ := Nat.div_pos (Nat.pow_log_le_self b hk) (by positivity)
    have hκ : κ < b := (Nat.div_lt_iff_lt_mul (by positivity)).2
      (by simpa [pow_succ'] using Nat.lt_pow_succ_log_self hb k)
    have hnot : ¬ (k = 0 ∨ b ≤ 1) := by omega
    have hdw_le : dickWeight b (β + 1) k ≤ (β + 1) * (d + 1) := dickWeight_le_mul_log_succ hb _ _
    have hpow_le : ∀ n : ℕ, dickWeight b (β + 1) k ≤ n →
        (b : ℝ) ^ (-(n : ℤ)) ≤ (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := fun n hn ↦
      zpow_le_zpow_right₀ hb1 (by omega)
    have hanti_bd : ∀ x ∈ Icc (0 : ℝ) 1, ‖peelAntideriv b κ d β x‖ ≤
        (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := fun x hx ↦
      ((peel_properties (d := d) hb hκ0 hκ β).2.2.2.2.2 x hx).trans
        (mul_le_mul_of_nonneg_left (hpow_le _ hdw_le) (by positivity))
    have hanti_cont : ContinuousOn (peelAntideriv b κ d β) (Icc 0 1) :=
      (peel_properties (d := d) hb hκ0 hκ β).2.2.2.2.1
    by_cases hk'0 : k' = 0
    · refine ⟨fun τ ↦ ?_, fun x hx ↦ ?_, ?_⟩
      · simp only [walshPeelCoeff, hnot, ↓reduceIte, d, k', hk'0]
        split_ifs with hτ
        · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hτ1 : 1 ≤ τ := hτ.1
          have hdw_eq : dickWeight b (β + 1) k = d + 1 := by
            rw [dickWeight_succ_of_pos hb hk, show k % b ^ d = 0 from hk'0,
              dickWeight_zero_right, add_zero]
          have h2le : (2 : ℝ) ^ (τ - 1) * (b : ℝ) ^ τ ≤ (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
              (pow_le_pow_right₀ hb1 (by omega)) (by positivity) (by positivity)
          have h1le : (1 : ℝ) ≤ 1 + (β : ℝ) * dickConst b β :=
            le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (dickConst_pos hb β).le)
          calc ‖peelMean b κ d (τ - 1)‖
              ≤ (2 : ℝ) ^ (τ - 1) * (b : ℝ) ^ (τ - 1 + 1) *
                  (b : ℝ) ^ (-(((τ - 1 + 1) * (d + 1) : ℕ) : ℤ)) := norm_peelMean_le hb hκ0 hκ
            _ = (2 : ℝ) ^ (τ - 1) * (b : ℝ) ^ τ * (b : ℝ) ^ (-((τ * (d + 1) : ℕ) : ℤ)) := by
                rw [Nat.sub_add_cancel hτ1]
            _ ≤ (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) :=
                mul_le_mul h2le (hpow_le _ (by rw [hdw_eq]; nlinarith)) (by positivity)
                  (by positivity)
            _ ≤ dickConst b (β + 1) * (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
                rw [dickConst]
                exact mul_le_mul_of_nonneg_right
                  (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) by positivity])
                  (by positivity)
        · rw [norm_zero]; have := dickConst_pos hb (β + 1); positivity
      · simp only [walshPeelKernel, hnot, ↓reduceIte, d, k', hk'0,
          norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have h1le : (1 : ℝ) ≤ 1 + (β : ℝ) * dickConst b β :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (dickConst_pos hb β).le)
        exact (hanti_bd x hx).trans (mul_le_mul_of_nonneg_right (by
          rw [dickConst]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) by positivity])
          (by positivity))
      · have hfun : walshPeelKernel b (β + 1) k =
            fun x ↦ (-1 : ℂ) ^ (β + 1) * peelAntideriv b κ d β x := by
          ext x; simp only [walshPeelKernel, hnot, ↓reduceIte, d, κ, k', hk'0]
        rw [hfun]
        have hcont_u : ContinuousOn (peelAntideriv b κ d β) (uIcc 0 1) := by
          rwa [uIcc_of_le (zero_le_one' ℝ)]
        exact hcont_u.intervalIntegrable.const_mul _
    · have hm_term : ∀ m ∈ (Finset.Ico 1 (β + 1)).attach,
          ‖(-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1)‖ *
            (dickConst b (β + 1 - m.val) * (b : ℝ) ^ (-(dickWeight b (β + 1 - m.val) k' : ℤ))) ≤
          (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * dickConst b β *
            (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
        intro m _
        have hm1 : 1 ≤ m.val := (Finset.mem_Ico.1 m.property).1
        have hm2 : m.val < β + 1 := (Finset.mem_Ico.1 m.property).2
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have hmean := norm_peelMean_le (b := b) (κ := κ) (d := d) (m := m.val - 1) hb hκ0 hκ
        rw [Nat.sub_add_cancel hm1] at hmean
        have h2le : (2 : ℝ) ^ (m.val - 1) * (b : ℝ) ^ m.val ≤ (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_right₀ hb1 (by omega)) (by positivity) (by positivity)
        have hdcle : dickConst b (β + 1 - m.val) ≤ dickConst b β := dickConst_mono hb (by omega)
        have hpeel : dickWeight b (β + 1) k ≤ m.val * (d + 1) + dickWeight b (β + 1 - m.val) k' :=
          dickWeight_peel_le hb hm1 (by omega) hk
        have hzpow : (b : ℝ) ^ (-((m.val * (d + 1) : ℕ) : ℤ)) *
            (b : ℝ) ^ (-(dickWeight b (β + 1 - m.val) k' : ℤ)) ≤
            (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
          rw [← zpow_add₀ hbpos.ne']; exact zpow_le_zpow_right₀ hb1 (by omega)
        calc ‖peelMean b κ d (m.val - 1)‖ *
              (dickConst b (β + 1 - m.val) * (b : ℝ) ^ (-(dickWeight b (β + 1 - m.val) k' : ℤ)))
            ≤ ((2 : ℝ) ^ (m.val - 1) * (b : ℝ) ^ m.val * (b : ℝ) ^ (-((m.val * (d + 1) : ℕ) : ℤ))) *
                (dickConst b (β + 1 - m.val) * (b : ℝ) ^ (-(dickWeight b (β +
                    1 - m.val) k' : ℤ))) :=
              mul_le_mul_of_nonneg_right hmean (mul_nonneg (dickConst_pos hb _).le (by positivity))
          _ = ((2 : ℝ) ^ (m.val - 1) * (b : ℝ) ^ m.val * dickConst b (β + 1 - m.val)) *
                ((b : ℝ) ^ (-((m.val * (d + 1) : ℕ) : ℤ)) *
                  (b : ℝ) ^ (-(dickWeight b (β + 1 - m.val) k' : ℤ))) := by ring
          _ ≤ ((2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * dickConst b β) *
                (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) :=
              mul_le_mul (mul_le_mul h2le hdcle (dickConst_pos hb _).le (by positivity))
                hzpow (by positivity) (mul_nonneg (by positivity) (dickConst_pos hb _).le)
      have hcard_Ico : ((Finset.Ico 1 (β + 1)).attach.card : ℝ) = (β : ℝ) := by simp [Nat.card_Ico]
      refine ⟨fun τ ↦ ?_, fun x hx ↦ ?_, ?_⟩
      · simp only [walshPeelCoeff, hnot, ↓reduceIte, d, k', hk'0]
        calc ‖∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
                if m.val < τ then (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
                  walshPeelCoeff b (β + 1 - m.val) k' (τ - m.val) else 0‖
            ≤ ∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
                ‖if m.val < τ then (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
                  walshPeelCoeff b (β + 1 - m.val) k' (τ - m.val) else 0‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
                (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * dickConst b β *
                  (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              split_ifs
              · rw [norm_mul]
                have hih := (ih (β + 1 - m.val) (by have := (Finset.mem_Ico.1 m.property).1; omega)
                  (by have := (Finset.mem_Ico.1 m.property).2; omega) hk'0).1 (τ - m.val)
                exact (mul_le_mul_of_nonneg_left hih (norm_nonneg _)).trans
                  (hm_term m (Finset.mem_attach _ _))
              · rw [norm_zero]; have := dickConst_pos hb β; positivity
          _ = (β : ℝ) * ((2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * dickConst b β *
                (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]
          _ ≤ dickConst b (β + 1) * (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
              rw [dickConst]
              nlinarith [show 0 ≤ (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) *
                (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) by positivity]
      · simp only [walshPeelKernel, hnot, ↓reduceIte, d, k', hk'0]
        have hlead : ‖(-1 : ℂ) ^ (β + 1) * peelAntideriv b κ d β x * star (walsh b k' x)‖ ≤
            (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
          rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            norm_star, norm_walsh, mul_one]
          exact hanti_bd x hx
        have htail : ‖∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
            (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) * walshPeelKernel b (β +
                1 - m.val) k' x‖ ≤
            (β : ℝ) * ((2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * dickConst b β *
              (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ))) := by
          calc _ ≤ ∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
                ‖(-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
                  walshPeelKernel b (β + 1 - m.val) k' x‖ := norm_sum_le _ _
            _ ≤ ∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
                  (2 : ℝ) ^ β * (b : ℝ) ^ (β + 1) * dickConst b β *
                    (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                rw [norm_mul]
                have hih := (ih (β + 1 - m.val) (by have := (Finset.mem_Ico.1 m.property).1; omega)
                  (by have := (Finset.mem_Ico.1 m.property).2; omega) hk'0).2.1 x hx
                exact (mul_le_mul_of_nonneg_left hih (norm_nonneg _)).trans
                  (hm_term m (Finset.mem_attach _ _))
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico]
        calc _ ≤ ‖(-1 : ℂ) ^ (β + 1) * peelAntideriv b κ d β x * star (walsh b k' x)‖ +
              ‖∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
                (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
                  walshPeelKernel b (β + 1 - m.val) k' x‖ := norm_add_le _ _
          _ ≤ _ := add_le_add hlead htail
          _ = dickConst b (β + 1) * (b : ℝ) ^ (-(dickWeight b (β + 1) k : ℤ)) := by
              rw [dickConst]; ring
      · have hfun : walshPeelKernel b (β + 1) k = fun x ↦
            ((-1 : ℂ) ^ (β + 1) * peelAntideriv b κ d β x) * star (walsh b k' x) +
              ∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
                ((-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1)) *
                  walshPeelKernel b (β + 1 - m.val) k' x := by
          ext x; simp only [walshPeelKernel, hnot, ↓reduceIte, d, κ, k', hk'0]
        rw [hfun]
        have hcont_lead : ContinuousOn (fun x ↦ (-1 : ℂ) ^ (β + 1) * peelAntideriv b κ d β x)
            (uIcc 0 1) := by
          rw [uIcc_of_le (zero_le_one' ℝ)]; exact continuousOn_const.mul hanti_cont
        refine IntervalIntegrable.add
          ((intervalIntegrable_star_walsh hb).continuousOn_mul hcont_lead) ?_
        have hsum_int := IntervalIntegrable.sum (Finset.Ico 1 (β + 1)).attach
          (f := fun m x ↦ ((-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1)) *
            walshPeelKernel b (β + 1 - m.val) k' x)
          (μ := volume) (a := 0) (b := 1) fun m _ ↦
            (ih (β + 1 - m.val) (by have := (Finset.mem_Ico.1 m.property).1; omega)
              (by have := (Finset.mem_Ico.1 m.property).2; omega) hk'0).2.2.const_mul _
        exact ⟨hsum_int.1.congr (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x _ _),
          hsum_int.2.congr (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x _ _)⟩

/-- Jet-family version of `peel_iterated_ibp`, avoiding `iteratedDeriv` boundary evaluation at
`{0, 1}`. -/
private lemma peel_iterated_ibp_jet {b κ d k' : ℕ} (hb : 1 < b) (hκ0 : 0 < κ) (hκ : κ < b)
    (hk' : k' < b ^ d) {g : ℕ → ℝ → ℂ} :
    ∀ {r : ℕ}, 1 ≤ r →
      (∀ j ≤ r, ContinuousOn (g j) (Icc 0 1)) →
      (∀ j < r, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (g j) (g (j + 1) x) x) →
      ∫ x in (0 : ℝ)..1, g 0 x * star (walsh b (κ * b ^ d + k') x) =
        (∑ m ∈ Finset.Ico 1 r, (-1 : ℂ) ^ m * peelMean b κ d (m - 1) *
          ∫ x in (0 : ℝ)..1, g m x * star (walsh b k' x)) +
        (-1 : ℂ) ^ r *
          ∫ x in (0 : ℝ)..1, g r x * peelAntideriv b κ d (r - 1) x * star (walsh b k' x)
  | 0, hr, _, _ => by omega
  | 1, _, hcont, hderiv => by
    simp only [Finset.Ico_self, Finset.sum_empty, zero_add, pow_one, neg_mul, one_mul,
      Nat.sub_self]
    have hmul : ∀ x, g 0 x * star (walsh b (κ * b ^ d + k') x) =
        g 0 x * peelKernel b κ d 0 x * star (walsh b k' x) := fun x ↦ by
      rw [walsh_mul_top_digit hb hk', star_mul', peelKernel]; ring
    simp_rw [hmul]
    exact peel_ibp_step hb hκ0 hκ hk' (hcont 0 (by omega)) (hcont 1 le_rfl)
      (hderiv 0 (by omega))
  | r + 2, _, hcont, hderiv => by
    have hih := peel_iterated_ibp_jet hb hκ0 hκ hk' (g := g) (r := r + 1) (by omega)
      (fun j hj ↦ hcont j (by omega)) (fun j hj ↦ hderiv j (by omega))
    rw [hih, show Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hsplit : ∀ x, g (r + 1) x * peelAntideriv b κ d r x * star (walsh b k' x) =
        peelMean b κ d r * (g (r + 1) x * star (walsh b k' x)) +
        g (r + 1) x * peelKernel b κ d (r + 1) x * star (walsh b k' x) := fun x ↦ by
      rw [peelKernel_succ]; ring
    have hcont_k : ContinuousOn (peelKernel b κ d (r + 1)) (Icc 0 1) :=
      (peel_properties (d := d) hb hκ0 hκ r).2.2.2.2.1.sub continuousOn_const
    have hcont_r1 : ContinuousOn (g (r + 1)) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]; exact hcont (r + 1) (by omega)
    have hcont_prod : ContinuousOn
        (fun x ↦ g (r + 1) x * peelKernel b κ d (r + 1) x) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]; exact (hcont (r + 1) (by omega)).mul hcont_k
    have hint1 : IntervalIntegrable (fun x ↦ peelMean b κ d r *
        (g (r + 1) x * star (walsh b k' x))) volume 0 1 :=
      ((intervalIntegrable_star_walsh hb).continuousOn_mul hcont_r1).const_mul _
    have hint2 : IntervalIntegrable (fun x ↦
        g (r + 1) x * peelKernel b κ d (r + 1) x * star (walsh b k' x)) volume 0 1 :=
      (intervalIntegrable_star_walsh hb).continuousOn_mul hcont_prod
    have hstep : ∫ x in (0 : ℝ)..1,
        g (r + 1) x * peelAntideriv b κ d r x * star (walsh b k' x) =
        (peelMean b κ d r * ∫ x in (0 : ℝ)..1, g (r + 1) x * star (walsh b k' x)) -
        ∫ x in (0 : ℝ)..1, g (r + 2) x * peelAntideriv b κ d (r + 1) x * star (walsh b k' x) := by
      simp_rw [hsplit]
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        peel_ibp_step hb hκ0 hκ hk' (hcont (r + 1) (by omega)) (hcont (r + 2) le_rfl)
          (hderiv (r + 1) (by omega)), ← sub_eq_add_neg]
    have hsub1 : r + 1 - 1 = r := by omega
    have hsub2 : r + 2 - 1 = r + 1 := by omega
    rw [hsub1, hsub2, hstep, pow_succ (-1 : ℂ) (r + 1)]
    ring

/-- Exact 1D peeling representation of the `k`-th Walsh coefficient for any `C^α` derivative jet
`g : ℕ → ℝ → ℂ` on `[0, 1]` (continuous on `[0, 1]` with `HasDerivAt (g j) (g (j + 1) x) x` on
`(0, 1)`). -/
theorem walshCoeffC_eq_peel_sum_jet {b : ℕ} (hb : 1 < b) :
    ∀ (α : ℕ), 1 ≤ α → ∀ {k : ℕ}, k ≠ 0 → ∀ {g : ℕ → ℝ → ℂ},
      (∀ j ≤ α, ContinuousOn (g j) (Icc 0 1)) →
      (∀ j < α, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (g j) (g (j + 1) x) x) →
      ∫ x in (0 : ℝ)..1, g 0 x * star (walsh b k x) =
        (∑ τ ∈ Finset.Ico 1 α, walshPeelCoeff b α k τ * ∫ x in (0 : ℝ)..1, g τ x) +
        ∫ x in (0 : ℝ)..1, g α x * walshPeelKernel b α k x := by
  intro α
  induction α using Nat.strongRecOn with
  | ind α ih =>
    intro hα k hk g hcont hderiv
    obtain ⟨β, rfl⟩ : ∃ β, α = β + 1 := ⟨α - 1, by omega⟩
    set d := Nat.log b k
    set κ := k / b ^ d
    set k' := k % b ^ d
    have hκ0 : 0 < κ := Nat.div_pos (Nat.pow_log_le_self b hk) (by positivity)
    have hκ : κ < b := (Nat.div_lt_iff_lt_mul (by positivity)).2
      (by simpa [pow_succ'] using Nat.lt_pow_succ_log_self hb k)
    have hk'_lt : k' < b ^ d := Nat.mod_lt _ (by positivity)
    have hnot : ¬ (k = 0 ∨ b ≤ 1) := by omega
    have hk_eq : κ * b ^ d + k' = k := by rw [mul_comm]; exact Nat.div_add_mod k (b ^ d)
    have hpeel := peel_iterated_ibp_jet hb hκ0 hκ hk'_lt (g := g) (r := β + 1) (by omega)
      hcont hderiv
    rw [hk_eq, Nat.add_sub_cancel] at hpeel
    rw [hpeel]
    by_cases hk'0 : k' = 0
    · congr 1
      · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hτ' := Finset.mem_Ico.1 hτ
        simp only [walshPeelCoeff, hnot, ↓reduceIte, d, κ, k', hk'0, hτ', and_self, walsh_zero,
          star_one, mul_one]
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp only [walshPeelKernel, hnot, ↓reduceIte, d, κ, k', hk'0, walsh_zero, star_one, mul_one]
        ring
    · have hsub : ∀ m ∈ Finset.Ico 1 (β + 1),
          ∫ x in (0 : ℝ)..1, g m x * star (walsh b k' x) =
            (∑ j ∈ Finset.Ico 1 (β + 1 - m),
              walshPeelCoeff b (β + 1 - m) k' j * ∫ x in (0 : ℝ)..1, g (j + m) x) +
            ∫ x in (0 : ℝ)..1, g (β + 1) x * walshPeelKernel b (β + 1 - m) k' x := by
        intro m hm
        have hm1 := (Finset.mem_Ico.1 hm).1; have hm2 := (Finset.mem_Ico.1 hm).2
        have hrec := ih (β + 1 - m) (by omega) (by omega) hk'0 (g := fun j ↦ g (j + m))
          (fun j hj ↦ hcont (j + m) (by omega))
          (fun j hj x hx ↦ by
            rw [Nat.add_right_comm j 1 m]; exact hderiv (j + m) (by omega) x hx)
        simpa [Nat.sub_add_cancel (by omega : m ≤ β + 1)] using hrec
      rw [Finset.sum_congr rfl fun m hm ↦ by rw [hsub m hm, mul_add], Finset.sum_add_distrib]
      have hterm1 :
          ∑ m ∈ Finset.Ico 1 (β + 1), (-1 : ℂ) ^ m * peelMean b κ d (m - 1) *
            ∑ j ∈ Finset.Ico 1 (β + 1 - m),
              walshPeelCoeff b (β + 1 - m) k' j * ∫ x in (0 : ℝ)..1, g (j + m) x =
          ∑ τ ∈ Finset.Ico 1 (β + 1),
            walshPeelCoeff b (β + 1) k τ * ∫ x in (0 : ℝ)..1, g τ x := by
        have hlhs :
            ∑ m ∈ Finset.Ico 1 (β + 1), (-1 : ℂ) ^ m * peelMean b κ d (m - 1) *
              ∑ j ∈ Finset.Ico 1 (β + 1 - m),
                walshPeelCoeff b (β + 1 - m) k' j * ∫ x in (0 : ℝ)..1, g (j + m) x =
            ∑ m ∈ Finset.Ico 1 (β + 1), ∑ τ ∈ Finset.Ico 1 (β + 1),
              if m < τ then (-1 : ℂ) ^ m * peelMean b κ d (m - 1) *
                walshPeelCoeff b (β + 1 - m) k' (τ - m) *
                  ∫ x in (0 : ℝ)..1, g τ x else 0 := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_nbij' (fun j ↦ j + m) (fun τ ↦ τ - m) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_filter] at hm hj ⊢; omega
          · intro τ hτ; simp only [Finset.mem_Ico, Finset.mem_filter] at hm hτ ⊢; omega
          · intro j _; omega
          · intro τ hτ; simp only [Finset.mem_Ico, Finset.mem_filter] at hτ; omega
          · intro j _; rw [Nat.add_sub_cancel]; ring
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [walshPeelCoeff, hnot, ↓reduceIte, d, κ, k', hk'0, Finset.sum_mul]
        conv_lhs => rw [← Finset.sum_attach (Finset.Ico 1 (β + 1))]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp
      have hterm2 :
          (∑ m ∈ Finset.Ico 1 (β + 1), (-1 : ℂ) ^ m * peelMean b κ d (m - 1) *
            ∫ x in (0 : ℝ)..1, g (β + 1) x * walshPeelKernel b (β + 1 - m) k' x) +
          (-1 : ℂ) ^ (β + 1) *
            ∫ x in (0 : ℝ)..1, g (β + 1) x * peelAntideriv b κ d β x *
              star (walsh b k' x) =
          ∫ x in (0 : ℝ)..1, g (β + 1) x * walshPeelKernel b (β + 1) k x := by
        have hkern : ∀ x, g (β + 1) x * walshPeelKernel b (β + 1) k x =
            (-1 : ℂ) ^ (β + 1) *
              (g (β + 1) x * peelAntideriv b κ d β x * star (walsh b k' x)) +
            ∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
              (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
                (g (β + 1) x * walshPeelKernel b (β + 1 - m.val) k' x) := fun x ↦ by
          simp only [walshPeelKernel, hnot, ↓reduceIte, d, κ, k', hk'0, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun m _ ↦ by ring
        simp_rw [hkern]
        have hanti_cont := (peel_properties (d := d) hb hκ0 hκ β).2.2.2.2.1
        have hcont_g : ContinuousOn (g (β + 1)) (uIcc 0 1) := by
          rw [uIcc_of_le (zero_le_one' ℝ)]; exact hcont (β + 1) le_rfl
        have hcont_ga : ContinuousOn
            (fun x ↦ g (β + 1) x * peelAntideriv b κ d β x) (uIcc 0 1) := by
          rw [uIcc_of_le (zero_le_one' ℝ)]; exact (hcont (β + 1) le_rfl).mul hanti_cont
        have hint_lead : IntervalIntegrable (fun x ↦ (-1 : ℂ) ^ (β + 1) *
            (g (β + 1) x * peelAntideriv b κ d β x * star (walsh b k' x))) volume 0 1 :=
          ((intervalIntegrable_star_walsh hb).continuousOn_mul hcont_ga).const_mul _
        have hint_each : ∀ m ∈ (Finset.Ico 1 (β + 1)).attach,
            IntervalIntegrable (fun x ↦ (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
              (g (β + 1) x * walshPeelKernel b (β + 1 - m.val) k' x)) volume 0 1 := by
          intro m _
          exact ((walshPeel_bounds hb (β + 1 - m.val)
            (by have := (Finset.mem_Ico.1 m.property).2; omega) hk'0).2.2.continuousOn_mul
              hcont_g).const_mul _
        have hsum_raw := IntervalIntegrable.sum (Finset.Ico 1 (β + 1)).attach hint_each
        have hint_sum : IntervalIntegrable (fun x ↦ ∑ m ∈ (Finset.Ico 1 (β + 1)).attach,
            (-1 : ℂ) ^ m.val * peelMean b κ d (m.val - 1) *
              (g (β + 1) x * walshPeelKernel b (β + 1 - m.val) k' x)) volume 0 1 :=
          ⟨hsum_raw.1.congr (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x _ _),
            hsum_raw.2.congr (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x _ _)⟩
        rw [intervalIntegral.integral_add hint_lead hint_sum,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum hint_each, add_comm]
        congr 1
        conv_lhs => rw [← Finset.sum_attach (Finset.Ico 1 (β + 1))]
        exact Finset.sum_congr rfl fun m _ ↦ (intervalIntegral.integral_const_mul _ _).symm
      rw [add_assoc, hterm1, hterm2]

/-- Exact 1D peeling representation of the `k`-th Walsh coefficient for a `C^α` complex function
`g : ℝ → ℂ` on `[0, 1]`. -/
theorem walshCoeffC_eq_peel_sum {b : ℕ} (hb : 1 < b) (α : ℕ) (hα : 1 ≤ α) {k : ℕ} (hk : k ≠ 0)
    {g : ℝ → ℂ} (hcont : ∀ j ≤ α, ContinuousOn (iteratedDeriv j g) (Icc 0 1))
    (hderiv : ∀ j < α, ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x) :
    ∫ x in (0 : ℝ)..1, g x * star (walsh b k x) =
      (∑ τ ∈ Finset.Ico 1 α, walshPeelCoeff b α k τ * ∫ x in (0 : ℝ)..1, iteratedDeriv τ g x) +
      ∫ x in (0 : ℝ)..1, iteratedDeriv α g x * walshPeelKernel b α k x := by
  simpa using walshCoeffC_eq_peel_sum_jet hb α hα hk (g := fun j ↦ iteratedDeriv j g) hcont hderiv

/-- Dick's higher-order 1D Walsh coefficient decay bound for `C^α` real functions on `[0, 1]`. -/
theorem norm_walshCoeff_le {b α k : ℕ} (hb : 1 < b) (hα : 1 ≤ α) (hk : k ≠ 0) {f : ℝ → ℝ}
    (hcont : ∀ j ≤ α, ContinuousOn (iteratedDeriv j f) (Icc 0 1))
    (hderiv : ∀ j < α, ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x) :
    ‖walshCoeff b k f‖ ≤
      dickConst b α * (b : ℝ) ^ (-(dickWeight b α k : ℤ)) *
        ((∑ τ ∈ Finset.Ico 1 α, |∫ x in (0 : ℝ)..1, iteratedDeriv τ f x|) +
          ∫ x in (0 : ℝ)..1, |iteratedDeriv α f x|) := by
  let g : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hderiv_ofReal : ∀ h : ℝ → ℝ, ∀ x : ℝ,
      deriv (fun y : ℝ ↦ (h y : ℂ)) x = ((deriv h x : ℝ) : ℂ) := by
    intro h x
    by_cases hd : DifferentiableAt ℝ h x
    · exact hd.hasDerivAt.ofReal_comp.deriv
    · have hd' : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (h y : ℂ)) x := fun hc ↦ hd <| by
        have := (Complex.reCLM.hasFDerivAt.comp x hc.hasFDerivAt).differentiableAt
        exact this
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd',
        Complex.ofReal_zero]
  have hiter : ∀ j x, iteratedDeriv j g x = ((iteratedDeriv j f x : ℝ) : ℂ) := by
    intro j
    induction j with
    | zero => intro x; simp [g]
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv j g =
        fun y ↦ ((iteratedDeriv j f y : ℝ) : ℂ) from funext ih, hderiv_ofReal]
  have hg_cont : ∀ j ≤ α, ContinuousOn (iteratedDeriv j g) (Icc 0 1) := fun j hj ↦ by
    rw [show iteratedDeriv j g = fun x ↦ ((iteratedDeriv j f x : ℝ) : ℂ) from funext (hiter j)]
    exact Complex.continuous_ofReal.comp_continuousOn (hcont j hj)
  have hg_deriv : ∀ j < α, ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := fun j hj x hx ↦ by
    rw [show iteratedDeriv j g = fun y ↦ ((iteratedDeriv j f y : ℝ) : ℂ) from funext (hiter j),
      hiter (j + 1) x]
    exact (hderiv j hj x hx).ofReal_comp
  have hrep := walshCoeffC_eq_peel_sum hb α hα hk hg_cont hg_deriv
  obtain ⟨hc_bd, hk_bd, hk_int⟩ := walshPeel_bounds hb α hα hk
  rw [walshCoeff_def, show (∫ x in (0 : ℝ)..1, (f x : ℂ) * star (walsh b k x)) =
      ∫ x in (0 : ℝ)..1, g x * star (walsh b k x) from rfl, hrep]
  set C := dickConst b α * (b : ℝ) ^ (-(dickWeight b α k : ℤ))
  have h1 : ‖∑ τ ∈ Finset.Ico 1 α, walshPeelCoeff b α k τ *
      ∫ x in (0 : ℝ)..1, iteratedDeriv τ g x‖ ≤
      C * ∑ τ ∈ Finset.Ico 1 α, |∫ x in (0 : ℝ)..1, iteratedDeriv τ f x| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
    rw [norm_mul, show (∫ x in (0 : ℝ)..1, iteratedDeriv τ g x) =
      ((∫ x in (0 : ℝ)..1, iteratedDeriv τ f x : ℝ) : ℂ) by
        simp_rw [hiter τ]; exact intervalIntegral.integral_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hc_bd τ) (abs_nonneg _)
  have h2 : ‖∫ x in (0 : ℝ)..1, iteratedDeriv α g x * walshPeelKernel b α k x‖ ≤
      C * ∫ x in (0 : ℝ)..1, |iteratedDeriv α f x| := by
    have hdom : ∀ x ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv α g x * walshPeelKernel b α k x‖ ≤ C * |iteratedDeriv α f x| := fun x hx ↦ by
      rw [norm_mul, hiter α x, Complex.norm_real, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hk_bd x hx) (abs_nonneg _)
    have hcont_gα : ContinuousOn (iteratedDeriv α g) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]; exact hg_cont α le_rfl
    have hcont_abs : ContinuousOn (fun x ↦ |iteratedDeriv α f x|) (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one' ℝ)]; exact continuous_abs.comp_continuousOn (hcont α le_rfl)
    calc ‖∫ x in (0 : ℝ)..1, iteratedDeriv α g x * walshPeelKernel b α k x‖
        ≤ ∫ x in (0 : ℝ)..1, ‖iteratedDeriv α g x * walshPeelKernel b α k x‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ x in (0 : ℝ)..1, C * |iteratedDeriv α f x| :=
          intervalIntegral.integral_mono_on zero_le_one
            (hk_int.continuousOn_mul hcont_gα).norm
            (hcont_abs.intervalIntegrable.const_mul C) hdom
      _ = C * ∫ x in (0 : ℝ)..1, |iteratedDeriv α f x| := intervalIntegral.integral_const_mul _ _
  calc _ ≤ ‖∑ τ ∈ Finset.Ico 1 α, walshPeelCoeff b α k τ *
            ∫ x in (0 : ℝ)..1, iteratedDeriv τ g x‖ +
          ‖∫ x in (0 : ℝ)..1, iteratedDeriv α g x * walshPeelKernel b α k x‖ := norm_add_le _ _
    _ ≤ C * (∑ τ ∈ Finset.Ico 1 α, |∫ x in (0 : ℝ)..1, iteratedDeriv τ f x|) +
          C * ∫ x in (0 : ℝ)..1, |iteratedDeriv α f x| := add_le_add h1 h2
    _ = C * ((∑ τ ∈ Finset.Ico 1 α, |∫ x in (0 : ℝ)..1, iteratedDeriv τ f x|) +
          ∫ x in (0 : ℝ)..1, |iteratedDeriv α f x|) := by ring

end QMC
