module

public import PaperLib.NumberTheory.GeometryOfNumbers.RankinL1

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Rankin's $\ell_1$ Lattice Bound and Asymptotic Constant

Blichfeldt–Rankin upper bound on the $\ell_1$ Hermite constant `ZLattice.l1HermiteConst`,
its asymptotic constant `ZLattice.rankinDelta`, the logarithmic error bound
`ZLattice.exists_l1MinNorm_le_rankin_const`, and the numerical lower bound
`ZLattice.rankinDelta_opt_gt`.

## Main declarations

- `ZLattice.l1HermiteConst_le_rankin`: Blichfeldt–Rankin upper bound on `ZLattice.l1HermiteConst n`
  for `1 ≤ n` and `x ∈ Set.Icc (1 / 2) 1`.
- `ZLattice.rankinDelta`: Rankin's asymptotic constant
  `((1 - x) / (2 - x)) ^ (x - 1) * (Real.exp 1 / x) ^ x * Real.Gamma (x + 1)`.
- `ZLattice.rankinDelta_pos`: positivity of `ZLattice.rankinDelta x` for `x ∈ Set.Icc (1 / 2) 1`.
- `ZLattice.exists_l1MinNorm_le_rankin_const`: asymptotic upper bound
  `l1HermiteConst n ≤ n / rankinDelta x + C * Real.log n` for `2 ≤ n`.
- `ZLattice.rankinDelta_opt_gt`: rigorous numerical lower bound
  `365931 / 100000 < rankinDelta (645467 / 1000000)`.

## References

* Curtis Bright, *A New Lower Bound in the $abc$ Conjecture*, arXiv:2301.11056 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Module Set Submodule
open scoped ENNReal Pointwise Topology

namespace ZLattice

section JensenMoment

/-- For `1 ≤ q`, the function `t ↦ |t| ^ q` is convex on `ℝ`. -/
private theorem convexOn_abs_rpow {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ q) := by
  have hq0 : 0 ≤ q := by linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hmono : |a * x + b * y| ^ q ≤ (a * |x| + b * |y|) ^ q :=
    Real.rpow_le_rpow (abs_nonneg _) htri hq0
  have hconv := (convexOn_rpow hq).2 (Set.mem_Ici.mpr (abs_nonneg x))
    (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hmono.trans hconv

/-- Midpoint Jensen inequality on an interval of length `2`:
`2 * g (a + 1) ≤ ∫ t in a..(a + 2), g t`. -/
private theorem two_mul_midpoint_le_intervalIntegral_of_convexOn {g : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hcont : Continuous g) (a : ℝ) :
    2 * g (a + 1) ≤ ∫ t in a..(a + 2), g t := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 2,
      g (a + 1) ≤ (1 / 2 : ℝ) * (g (a + u) + g (a + 2 - u)) := by
    intro u _
    have hmid : a + 1 = (1 / 2 : ℝ) * (a + u) + (1 / 2 : ℝ) * (a + 2 - u) := by ring
    rw [hmid]
    have hc := hg.2 (Set.mem_univ (a + u)) (Set.mem_univ (a + 2 - u))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul, mul_add] using hc
  have hint1 : ∫ u in (0 : ℝ)..2, g (a + u) = ∫ t in a..(a + 2), g t := by
    have hc := intervalIntegral.integral_comp_add_right (f := g) (a := (0 : ℝ)) (b := 2) a
    rw [zero_add, add_comm 2 a] at hc
    simpa only [add_comm a] using hc
  have hint2 : ∫ u in (0 : ℝ)..2, g (a + 2 - u) = ∫ t in a..(a + 2), g t := by
    have hc := intervalIntegral.integral_comp_sub_left (f := g) (a := (0 : ℝ)) (b := 2) (a + 2)
    simpa only [sub_zero, add_sub_cancel_right] using hc
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 2)
    intervalIntegrable_const
    (((hcont.comp (continuous_const.add continuous_id)).add
      (hcont.comp (continuous_const.sub continuous_id))).const_mul (1 / 2)
        |>.intervalIntegrable _ _)
    hpt
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, id_eq] at hmono
  have hadd_int : ∫ x in (0 : ℝ)..2, (g (a + x) + g (a + 2 - x)) =
      (∫ x in (0 : ℝ)..2, g (a + x)) + ∫ x in (0 : ℝ)..2, g (a + 2 - x) :=
    intervalIntegral.integral_add
      ((hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, hadd_int, hint1, hint2] at hmono
  linarith

/-- Jensen's moment inequality for centered odd integers:
`∑ j : Fin k, |2 * (j : ℝ) + 1 - k| ^ q ≤ (k : ℝ) ^ (q + 1) / (q + 1)` for `1 ≤ q`. -/
private theorem sum_abs_two_mul_add_one_sub_rpow_le (k : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∑ j : Fin k, |2 * (j : ℝ) + 1 - (k : ℝ)| ^ q ≤ (k : ℝ) ^ (q + 1) / (q + 1) := by
  have hq0 : 0 ≤ q := by linarith
  have hcont : Continuous fun t : ℝ ↦ |t| ^ q :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hq0
  have hconv := convexOn_abs_rpow hq
  have hstep : ∀ j ∈ Finset.range k,
      2 * |2 * (j : ℝ) + 1 - (k : ℝ)| ^ q ≤
        ∫ t in (2 * (j : ℝ) - (k : ℝ))..(2 * ((j + 1 : ℕ) : ℝ) - (k : ℝ)), |t| ^ q := by
    intro j _
    have hmid : 2 * (j : ℝ) + 1 - (k : ℝ) = (2 * (j : ℝ) - (k : ℝ)) + 1 := by ring
    have hend : 2 * ((j + 1 : ℕ) : ℝ) - (k : ℝ) = (2 * (j : ℝ) - (k : ℝ)) + 2 := by
      push_cast; ring
    rw [hmid, hend]
    exact two_mul_midpoint_le_intervalIntegral_of_convexOn hconv hcont _
  have hsum : 2 * ∑ j ∈ Finset.range k, |2 * (j : ℝ) + 1 - (k : ℝ)| ^ q ≤
      ∫ t in (-(k : ℝ))..(k : ℝ), |t| ^ q := by
    calc
      2 * ∑ j ∈ Finset.range k, |2 * (j : ℝ) + 1 - (k : ℝ)| ^ q =
          ∑ j ∈ Finset.range k, 2 * |2 * (j : ℝ) + 1 - (k : ℝ)| ^ q := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range k,
            ∫ t in (2 * (j : ℝ) - (k : ℝ))..(2 * ((j + 1 : ℕ) : ℝ) - (k : ℝ)), |t| ^ q :=
          Finset.sum_le_sum hstep
      _ = ∫ t in (2 * ((0 : ℕ) : ℝ) - (k : ℝ))..(2 * (k : ℝ) - (k : ℝ)), |t| ^ q :=
          intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦ hcont.intervalIntegrable _ _
      _ = ∫ t in (-(k : ℝ))..(k : ℝ), |t| ^ q := by
          congr 2 <;> [ring; ring]
  have heven : ∫ t in (-(k : ℝ))..(k : ℝ), |t| ^ q = 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := -(k : ℝ)) (b := 0) (c := (k : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hneg : ∫ t in (-(k : ℝ))..(0 : ℝ), |t| ^ q = ∫ t in (0 : ℝ)..(k : ℝ), |t| ^ q := by
      have hc := intervalIntegral.integral_comp_neg (a := -(k : ℝ)) (b := (0 : ℝ))
        (fun t : ℝ ↦ |t| ^ q)
      simpa only [abs_neg, neg_zero, neg_neg] using hc
    have hpos : ∫ t in (0 : ℝ)..(k : ℝ), |t| ^ q = ∫ t in (0 : ℝ)..(k : ℝ), t ^ q := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (Nat.cast_nonneg k)] at ht
      simp only [abs_of_nonneg ht.1]
    rw [← hsplit, hneg, hpos, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ |2 * (j : ℝ) + 1 - (k : ℝ)| ^ q)]
  linarith

end JensenMoment

section Multiplicity

/-- Pairwise absolute difference identity for a monotone tuple `z : Fin k → ℝ`:
`∑ j, ∑ j', |z j - z j'| = 2 * ∑ j, (2 * (j : ℝ) + 1 - k) * z j`. -/
private theorem sum_abs_sub_eq_of_monotone {k : ℕ} {z : Fin k → ℝ} (hz : Monotone z) :
    ∑ j : Fin k, ∑ j' : Fin k, |z j - z j'| =
      2 * ∑ j : Fin k, (2 * (j : ℝ) + 1 - (k : ℝ)) * z j := by
  have hsplit : ∀ j : Fin k,
      ∑ j' : Fin k, |z j - z j'| =
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j), (z j - z j') +
        ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ ¬ j' ≤ j), (z j' - z j) := by
    intro j
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j' : Fin k ↦ j' ≤ j)]
    congr 1
    · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      rw [Finset.mem_filter] at hj'
      exact abs_of_nonneg (sub_nonneg.mpr (hz hj'.2))
    · refine Finset.sum_congr rfl fun j' hj' ↦ ?_
      rw [Finset.mem_filter, not_le] at hj'
      exact (abs_of_nonpos (sub_nonpos.mpr (hz hj'.2.le))).trans (neg_sub _ _)
  have hswap : ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ ¬ j' ≤ j), (z j' - z j) =
      ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j), (z j - z j') := by
    calc
      ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ ¬ j' ≤ j), (z j' - z j)
        = ∑ j : Fin k, ∑ j' : Fin k, if ¬ j' ≤ j then z j' - z j else 0 := by
            simp only [Finset.sum_filter]
      _ = ∑ j' : Fin k, ∑ j : Fin k, if ¬ j' ≤ j then z j' - z j else 0 :=
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      _ = ∑ j : Fin k, ∑ j' : Fin k, if j' ≤ j then z j - z j' else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
            rcases lt_trichotomy j' j with hlt | rfl | hgt
            · simp [hlt.le, not_le.mpr hlt]
            · simp
            · simp [not_le.mpr hgt, hgt.le]
      _ = ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j), (z j - z j') := by
            simp only [Finset.sum_filter]
  have hdouble : ∑ j : Fin k, ∑ j' : Fin k, |z j - z j'| =
      2 * ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j), (z j - z j') := by
    simp_rw [hsplit, Finset.sum_add_distrib, hswap]
    ring
  have hcard_le : ∀ j : Fin k,
      ((Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j)).card : ℝ) = (j : ℝ) + 1 := by
    intro j
    have hset : Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j) = Finset.Iic j := by
      ext j'; simp
    rw [hset, Fin.card_Iic]
    push_cast
    ring
  have hcard_ge : ∀ j' : Fin k,
      ((Finset.univ.filter (fun j : Fin k ↦ j' ≤ j)).card : ℝ) = (k : ℝ) - (j' : ℝ) := by
    intro j'
    have hset : Finset.univ.filter (fun j : Fin k ↦ j' ≤ j) = Finset.Ici j' := by
      ext j; simp
    rw [hset, Fin.card_Ici, Nat.cast_sub j'.isLt.le]
  have hinner : ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j), (z j - z j') =
      ∑ j : Fin k, (2 * (j : ℝ) + 1 - (k : ℝ)) * z j := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_le]
    have hsum2 : ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j), z j' =
        ∑ j' : Fin k, ((k : ℝ) - (j' : ℝ)) * z j' := by
      calc
        ∑ j : Fin k, ∑ j' ∈ Finset.univ.filter (fun j' : Fin k ↦ j' ≤ j), z j'
          = ∑ j : Fin k, ∑ j' : Fin k, if j' ≤ j then z j' else 0 := by
              simp only [Finset.sum_filter]
        _ = ∑ j' : Fin k, ∑ j : Fin k, if j' ≤ j then z j' else 0 :=
              Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        _ = ∑ j' : Fin k, ∑ _j ∈ Finset.univ.filter (fun j : Fin k ↦ j' ≤ j), z j' := by
              simp only [Finset.sum_filter]
        _ = ∑ j' : Fin k, ((k : ℝ) - (j' : ℝ)) * z j' := by
              simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_ge]
    rw [hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdouble, hinner]

/-- Pairwise absolute difference bound for an arbitrary tuple `w : Fin k → ℝ` and conjugate
exponents `p.HolderConjugate q`:
`∑ j, ∑ j', |w j - w j'| ≤`
`2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) * (∑ j, |w j| ^ p) ^ (1 / p)`. -/
private theorem sum_abs_sub_le_holder {k : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (w : Fin k → ℝ) :
    ∑ j : Fin k, ∑ j' : Fin k, |w j - w j'| ≤
      2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) * (∑ j : Fin k, |w j| ^ p) ^ (1 / p) := by
  let σ : Equiv.Perm (Fin k) := Tuple.sort w
  let z : Fin k → ℝ := w ∘ σ
  have hperm : ∑ j : Fin k, ∑ j' : Fin k, |w j - w j'| =
      ∑ j : Fin k, ∑ j' : Fin k, |z j - z j'| := by
    rw [← Equiv.sum_comp σ (fun j ↦ ∑ j' : Fin k, |w j - w j'|)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Equiv.sum_comp σ (fun j' ↦ |w (σ j) - w j'|)]
    rfl
  have hz_norm : ∑ j : Fin k, |z j| ^ p = ∑ j : Fin k, |w j| ^ p :=
    Equiv.sum_comp σ (fun j ↦ |w j| ^ p)
  have hq1 : 1 ≤ q := (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun j : Fin k ↦ |2 * (j : ℝ) + 1 - (k : ℝ)|)
    (g := fun j : Fin k ↦ |z j|) hpq.symm
    (fun j _ ↦ abs_nonneg _) (fun j _ ↦ abs_nonneg _)
  have hjensen := Real.rpow_le_rpow
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    (sum_abs_two_mul_add_one_sub_rpow_le k hq1)
    (one_div_nonneg.mpr hpq.symm.nonneg)
  have habs_le : ∑ j : Fin k, (2 * (j : ℝ) + 1 - (k : ℝ)) * z j ≤
      ∑ j : Fin k, |2 * (j : ℝ) + 1 - (k : ℝ)| * |z j| := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← abs_mul]
    exact le_abs_self _
  calc
    ∑ j : Fin k, ∑ j' : Fin k, |w j - w j'|
      = 2 * ∑ j : Fin k, (2 * (j : ℝ) + 1 - (k : ℝ)) * z j := by
          rw [hperm, sum_abs_sub_eq_of_monotone (Tuple.monotone_sort w)]
    _ ≤ 2 * ∑ j : Fin k, |2 * (j : ℝ) + 1 - (k : ℝ)| * |z j| :=
          mul_le_mul_of_nonneg_left habs_le zero_le_two
    _ ≤ 2 * ((∑ j : Fin k, |2 * (j : ℝ) + 1 - (k : ℝ)| ^ q) ^ (1 / q) *
          (∑ j : Fin k, |z j| ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hholder zero_le_two
    _ ≤ 2 * (((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) *
          (∑ j : Fin k, |w j| ^ p) ^ (1 / p)) := by
          rw [hz_norm]
          gcongr
    _ = 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) *
          (∑ j : Fin k, |w j| ^ p) ^ (1 / p) := by ring

/-- Double Hölder bound for pairwise $\ell_1$-distances among `k` vectors in `Fin n → ℝ`:
`∑ j, ∑ j', l1Norm (u j - u j') ≤`
`2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) * n ^ (1 / q) *`
`(∑ j, ∑ i, |u j i| ^ p) ^ (1 / p)`. -/
private theorem sum_l1Norm_sub_le_holder {k n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (u : Fin k → Fin n → ℝ) :
    ∑ j : Fin k, ∑ j' : Fin k, l1Norm (u j - u j') ≤
      2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) * (n : ℝ) ^ (1 / q) *
        (∑ j : Fin k, ∑ i : Fin n, |u j i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have houter := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun _ : Fin n ↦ (1 : ℝ))
    (g := fun i : Fin n ↦ (∑ j : Fin k, |u j i| ^ p) ^ (1 / p)) hpq.symm
    (fun _ _ ↦ zero_le_one)
    (fun i _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at houter
  have hrpow : ∑ i : Fin n, ((∑ j : Fin k, |u j i| ^ p) ^ (1 / p)) ^ p =
      ∑ j : Fin k, ∑ i : Fin n, |u j i| ^ p := by
    have hsimp : ∀ i : Fin n, ((∑ j : Fin k, |u j i| ^ p) ^ (1 / p)) ^ p =
        ∑ j : Fin k, |u j i| ^ p := fun i ↦ by
      rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    simp_rw [hsimp]
    exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
  rw [hrpow] at houter
  have hconst_nn : 0 ≤ 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (by linarith)) _)
  have hswap_all : ∑ j : Fin k, ∑ j' : Fin k, l1Norm (u j - u j') =
      ∑ i : Fin n, ∑ j : Fin k, ∑ j' : Fin k, |u j i - u j' i| := by
    simp only [l1Norm_def, Pi.sub_apply]
    calc
      ∑ j : Fin k, ∑ j' : Fin k, ∑ i : Fin n, |u j i - u j' i|
        = ∑ j : Fin k, ∑ i : Fin n, ∑ j' : Fin k, |u j i - u j' i| :=
            Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      _ = ∑ i : Fin n, ∑ j : Fin k, ∑ j' : Fin k, |u j i - u j' i| :=
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
  calc
    ∑ j : Fin k, ∑ j' : Fin k, l1Norm (u j - u j')
      = ∑ i : Fin n, ∑ j : Fin k, ∑ j' : Fin k, |u j i - u j' i| := hswap_all
    _ ≤ ∑ i : Fin n, 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) *
          (∑ j : Fin k, |u j i| ^ p) ^ (1 / p) :=
          Finset.sum_le_sum fun i _ ↦ sum_abs_sub_le_holder hpq (fun j ↦ u j i)
    _ = 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) *
          ∑ i : Fin n, (∑ j : Fin k, |u j i| ^ p) ^ (1 / p) := by
          rw [← Finset.mul_sum]
    _ ≤ 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) *
          ((n : ℝ) ^ (1 / q) * (∑ j : Fin k, ∑ i : Fin n, |u j i| ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left houter hconst_nn
    _ = 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) * (n : ℝ) ^ (1 / q) *
          (∑ j : Fin k, ∑ i : Fin n, |u j i| ^ p) ^ (1 / p) := by ring

/-- Blichfeldt's continuous compactly supported $\ell_p$-kernel on `Fin n → ℝ`. -/
private noncomputable def rankinKernel (n : ℕ) (p R : ℝ) (y : Fin n → ℝ) : ℝ :=
  max 0 (1 - (∑ i : Fin n, |y i| ^ p) / R ^ p)

private theorem rankinKernel_nonneg (n : ℕ) (p R : ℝ) (y : Fin n → ℝ) :
    0 ≤ rankinKernel n p R y :=
  le_max_left _ _

private theorem rankinKernel_le_one {n : ℕ} {p R : ℝ} (hR : 0 < R) (y : Fin n → ℝ) :
    rankinKernel n p R y ≤ 1 := by
  refine max_le zero_le_one ?_
  have hnum : 0 ≤ ∑ i : Fin n, |y i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hden : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  linarith [div_nonneg hnum hden.le]

private theorem rankinKernel_eq_zero_of_notMem_lpBall {n : ℕ} {p R : ℝ} (hR : 0 < R)
    {y : Fin n → ℝ} (hy : y ∉ lpBall n p R) :
    rankinKernel n p R y = 0 := by
  rw [mem_lpBall_iff, not_lt] at hy
  have hden : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  have hge : 1 ≤ (∑ i : Fin n, |y i| ^ p) / R ^ p := (one_le_div hden).mpr hy
  exact max_eq_left (by linarith)

/-- Pointwise Blichfeldt–Rankin multiplicity bound: if `S` is a finite collection of vectors
whose pairwise $\ell_1$-distances exceed `2 * M`, then
`∑ v ∈ S, rankinKernel n (1 / x) R (y - v) < 1 / x`. -/
private theorem sum_rankinKernel_lt_inv {n : ℕ} (hn : 1 ≤ n) {x R : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hR : 0 < R) (y : Fin n → ℝ)
    (S : Finset (Fin n → ℝ))
    (hpos : ∀ v ∈ S, 0 < rankinKernel n (1 / x) R (y - v))
    (hsep : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' →
      2 * (R * ((2 - x) / (1 - x)) ^ (x - 1) * (n : ℝ) ^ (1 - x)) < l1Norm (v - v')) :
    ∑ v ∈ S, rankinKernel n (1 / x) R (y - v) < 1 / x := by
  have h1x : 1 < 1 / x := (one_lt_div hx0).mpr hx1
  set k := S.card
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    simp only [Finset.sum_empty]
    positivity
  · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hk1
    simp only [Finset.sum_singleton]
    exact (rankinKernel_le_one hR _).trans_lt h1x
  · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let p : ℝ := 1 / x
    let q : ℝ := 1 / (1 - x)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨h1x, ?_⟩
      dsimp only [p, q]
      field_simp
      ring
    set M := R * ((2 - x) / (1 - x)) ^ (x - 1) * (n : ℝ) ^ (1 - x)
    have hM_pos : 0 < M := by
      have : 0 < (2 - x) / (1 - x) := by
        have : 0 < 2 - x := by linarith
        have : 0 < 1 - x := by linarith
        positivity
      exact mul_pos (mul_pos hR (Real.rpow_pos_of_pos this _)) (Real.rpow_pos_of_pos hn_pos _)
    let e : Fin k ≃ S := S.equivFin.symm
    let u : Fin k → Fin n → ℝ := fun j ↦ y - (e j).val
    have hu_eq : ∀ j : Fin k,
        rankinKernel n p R (u j) = 1 - (∑ i : Fin n, |u j i| ^ p) / R ^ p := by
      intro j
      have hj := hpos (e j).val (e j).property
      dsimp only [rankinKernel, u] at hj ⊢
      exact max_eq_right (lt_max_iff.mp hj |>.resolve_left (lt_irrefl 0)).le
    have hlow : (k : ℝ) * ((k : ℝ) - 1) * (2 * M) <
        ∑ j : Fin k, ∑ j' : Fin k, l1Norm (u j - u j') := by
      let off : Finset (Fin k × Fin k) := Finset.univ.filter fun a ↦ a.1 ≠ a.2
      have hoff_card : (off.card : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin k × Fin k))) (fun a ↦ a.1 ≠ a.2)
        simp only [not_not, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
        have hdiag : (Finset.univ.filter (fun a : Fin k × Fin k ↦ a.1 = a.2)).card = k := by
          have heq : Finset.univ.filter (fun a : Fin k × Fin k ↦ a.1 = a.2) =
              Finset.univ.image (fun j : Fin k ↦ (j, j)) := by
            ext ⟨j, j'⟩
            simp [eq_comm]
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
            Finset.card_univ, Fintype.card_fin]
        rw [hdiag] at hsplit
        have hsplit' : (off.card : ℝ) + (k : ℝ) = (k : ℝ) * (k : ℝ) := by
          exact_mod_cast hsplit
        linarith
      have hoff_ne : off.Nonempty := by
        refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
        simp [off, Fin.ext_iff]
      have hterm : ∀ a ∈ off, 2 * M < l1Norm (u a.1 - u a.2) := by
        rintro ⟨j, j'⟩ ha
        rw [Finset.mem_filter] at ha
        have hne : (e j').val ≠ (e j).val := fun h ↦ ha.2 (e.injective (Subtype.ext h.symm))
        have hdiff : u j - u j' = (e j').val - (e j).val := by
          ext i; simp [u]
        rw [hdiff]
        exact hsep (e j').val (e j').property (e j).val (e j).property hne
      calc
        (k : ℝ) * ((k : ℝ) - 1) * (2 * M) = ∑ _a ∈ off, 2 * M := by
              rw [Finset.sum_const, nsmul_eq_mul, hoff_card]
        _ < ∑ a ∈ off, l1Norm (u a.1 - u a.2) := Finset.sum_lt_sum_of_nonempty hoff_ne hterm
        _ ≤ ∑ a : Fin k × Fin k, l1Norm (u a.1 - u a.2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ l1Norm_nonneg _
        _ = ∑ j : Fin k, ∑ j' : Fin k, l1Norm (u j - u j') := Fintype.sum_prod_type _
    have hhigh := sum_l1Norm_sub_le_holder hpq u
    have h1p : 1 / p = x := one_div_one_div x
    have h1q : 1 / q = 1 - x := one_div_one_div (1 - x)
    have hq_plus_one : q + 1 = (2 - x) / (1 - x) := by
      dsimp only [q]
      have : 1 - x ≠ 0 := by linarith
      field_simp
      ring
    have hconst_id : 2 * ((k : ℝ) ^ (q + 1) / (q + 1)) ^ (1 / q) * (n : ℝ) ^ (1 / q) =
        2 * (k : ℝ) ^ (2 - x) * (M / R) := by
      have h2x_pos : 0 < (2 - x) / (1 - x) := by
        have : 0 < 2 - x := by linarith
        have : 0 < 1 - x := by linarith
        positivity
      rw [hq_plus_one, h1q, Real.div_rpow (Real.rpow_nonneg hk_pos.le _) h2x_pos.le,
        ← Real.rpow_mul hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg h2x_pos.le]
      have hexp1 : (2 - x) / (1 - x) * (1 - x) = 2 - x := div_mul_cancel₀ _ (by linarith)
      have hexp3 : -(1 - x) = x - 1 := by ring
      rw [hexp1, hexp3]
      have hMR : M / R = ((2 - x) / (1 - x)) ^ (x - 1) * (n : ℝ) ^ (1 - x) := by
        dsimp only [M]
        field_simp [hR.ne']
      rw [hMR]
      ring
    have hchain : (k : ℝ) * ((k : ℝ) - 1) * (2 * M) <
        2 * (k : ℝ) ^ (2 - x) * (M / R) * (∑ j : Fin k, ∑ i : Fin n, |u j i| ^ p) ^ x := by
      have h1 := hlow.trans_le hhigh
      rw [hconst_id, h1p] at h1
      exact h1
    set U := ∑ j : Fin k, ∑ i : Fin n, |u j i| ^ p
    have hU_nn : 0 ≤ U :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hRp_pos : 0 < R ^ p := Real.rpow_pos_of_pos hR p
    have hstep1 : ((k : ℝ) - 1) / (k : ℝ) ^ (1 - x) < (U / R ^ p) ^ x := by
      have hden_pos : 0 < 2 * M * (k : ℝ) ^ (2 - x) :=
        mul_pos (mul_pos zero_lt_two hM_pos) (Real.rpow_pos_of_pos hk_pos _)
      have hmul : ((k : ℝ) - 1) / (k : ℝ) ^ (1 - x) * (2 * M * (k : ℝ) ^ (2 - x)) =
          (k : ℝ) * ((k : ℝ) - 1) * (2 * M) := by
        have hk_split : (k : ℝ) ^ (2 - x) = (k : ℝ) * (k : ℝ) ^ (1 - x) := by
          have : (2 - x : ℝ) = 1 + (1 - x) := by ring
          rw [this, Real.rpow_add hk_pos, Real.rpow_one]
        rw [hk_split]
        have : (k : ℝ) ^ (1 - x) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
        field_simp
      have hR_pow : (U / R ^ p) ^ x = U ^ x / R := by
        rw [Real.div_rpow hU_nn hRp_pos.le, ← Real.rpow_mul hR.le]
        have : p * x = 1 := by dsimp only [p]; field_simp
        rw [this, Real.rpow_one]
      refine lt_of_mul_lt_mul_right ?_ hden_pos.le
      rw [hmul, hR_pow]
      convert hchain using 1
      ring
    have hstep2 : (k : ℝ) * (1 - 1 / (k : ℝ)) ^ p < U / R ^ p := by
      have hp_pos : 0 < p := by positivity
      have hpow := Real.rpow_lt_rpow (by positivity) hstep1 hp_pos
      rw [← Real.rpow_mul (div_nonneg hU_nn hRp_pos.le),
        show x * p = 1 by dsimp only [p]; field_simp, Real.rpow_one,
        Real.div_rpow hk1_pos.le (Real.rpow_nonneg hk_pos.le _),
        ← Real.rpow_mul hk_pos.le] at hpow
      have hlhs : ((k : ℝ) - 1) ^ p / (k : ℝ) ^ ((1 - x) * p) =
          (k : ℝ) * (1 - 1 / (k : ℝ)) ^ p := by
        have h1sub : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp
        rw [h1sub, Real.div_rpow hk1_pos.le hk_pos.le]
        have hexp : (1 - x) * p = p - 1 := by dsimp only [p]; field_simp
        rw [hexp, Real.rpow_sub hk_pos, Real.rpow_one]
        field_simp [hk_pos.ne']
      rwa [hlhs] at hpow
    have hbern : 1 - 1 / ((k : ℝ) * x) ≤ (1 - 1 / (k : ℝ)) ^ p := by
      have hs : (-1 : ℝ) ≤ -1 / (k : ℝ) := by
        rw [neg_div, neg_le_neg_iff]
        exact (div_le_one hk_pos).mpr (by linarith)
      have hb := one_add_mul_self_le_rpow_one_add hs h1x.le
      have hl : 1 + p * (-1 / (k : ℝ)) = 1 - 1 / ((k : ℝ) * x) := by
        dsimp only [p]; field_simp; ring
      have hr : 1 + -1 / (k : ℝ) = 1 - 1 / (k : ℝ) := by ring
      rwa [hl, hr] at hb
    calc
      ∑ v ∈ S, rankinKernel n p R (y - v)
        = ∑ v : S, rankinKernel n p R (y - v.val) := (Finset.sum_coe_sort S _).symm
      _ = ∑ j : Fin k, rankinKernel n p R (u j) :=
            (Equiv.sum_comp e (fun v : S ↦ rankinKernel n p R (y - v.val))).symm
      _ = ∑ j : Fin k, (1 - (∑ i : Fin n, |u j i| ^ p) / R ^ p) :=
            Finset.sum_congr rfl fun j _ ↦ hu_eq j
      _ = (k : ℝ) - U / R ^ p := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, ← Finset.sum_div]
      _ < (k : ℝ) - (k : ℝ) * (1 - 1 / (k : ℝ)) ^ p := by linarith
      _ ≤ (k : ℝ) - (k : ℝ) * (1 - 1 / ((k : ℝ) * x)) := by gcongr
      _ = 1 / x := by field_simp [hk_pos.ne']; ring

end Multiplicity

section KernelIntegral

private theorem continuous_rankinKernel {n : ℕ} {p R : ℝ} (hp : 0 < p) :
    Continuous (rankinKernel n p R) := by
  unfold rankinKernel
  refine continuous_const.max (continuous_const.sub (Continuous.div_const ?_ _))
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((continuous_abs.comp (continuous_apply a)).rpow_const fun _ ↦ Or.inr hp.le).add ih

/-- Exact Lebesgue integral of Blichfeldt's kernel `rankinKernel n (1 / x) R` on `Fin n → ℝ`. -/
private theorem integral_rankinKernel {n : ℕ} {x R : ℝ} (hx0 : 0 < x) (hR : 0 < R) :
    ∫ y : Fin n → ℝ, rankinKernel n (1 / x) R y =
      (2 * R * Real.Gamma (x + 1)) ^ n / ((1 + x * (n : ℝ)) * Real.Gamma (x * (n : ℝ) + 1)) := by
  let p : ℝ := 1 / x
  have hp : 0 < p := by positivity
  let f : (Fin n → ℝ) → ℝ := rankinKernel n p R
  have hf_cont : Continuous f := continuous_rankinKernel hp
  have hf_supp : Function.support f ⊆ Metric.closedBall (0 : Fin n → ℝ) R := by
    intro y hy
    rw [Function.mem_support] at hy
    have hmem : y ∈ lpBall n p R := by
      by_contra hnot
      exact hy (rankinKernel_eq_zero_of_notMem_lpBall hR hnot)
    rw [mem_lpBall_iff] at hmem
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    rw [Real.norm_eq_abs]
    have hi : |y i| ^ p < R ^ p :=
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (Finset.mem_univ i)).trans_lt hmem
    by_contra! hgt
    exact (Real.rpow_lt_rpow hR.le hgt hp).not_gt hi
  have hf_int : Integrable f volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin n → ℝ) R) hf_supp)
  have hf_nn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun y ↦ rankinKernel_nonneg n p R y
  have hf_bdd : f ≤ᵐ[volume] fun _ ↦ (1 : ℝ) :=
    Eventually.of_forall fun y ↦ rankinKernel_le_one hR y
  have hlayer := hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd
  have hae_lt : (fun t : ℝ ↦ volume.real {y | t ≤ f y}) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun t : ℝ ↦ volume.real {y | t < f y} := by
    filter_upwards [meas_le_ae_eq_meas_lt volume (volume.restrict (Ioc (0 : ℝ) 1)) f] with t ht
    exact congrArg ENNReal.toReal ht
  have hlevel : ∀ t ∈ Ioo (0 : ℝ) 1,
      {y : Fin n → ℝ | t < f y} = lpBall n p (R * (1 - t) ^ (1 / p)) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR p
    ext y
    simp only [mem_lpBall_iff, f, rankinKernel, lt_max_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ?_⟩
    · have hgt : t < 1 - (∑ i : Fin n, |y i| ^ p) / R ^ p := h.resolve_left (not_lt.mpr ht.1.le)
      have hdiv : (∑ i : Fin n, |y i| ^ p) / R ^ p < 1 - t := by linarith
      rw [div_lt_iff₀ hRp] at hdiv
      rwa [Real.mul_rpow hR.le (Real.rpow_nonneg h1t.le _),
        ← Real.rpow_mul h1t.le, one_div_mul_cancel hp.ne', Real.rpow_one, mul_comm]
    · rw [Real.mul_rpow hR.le (Real.rpow_nonneg h1t.le _),
        ← Real.rpow_mul h1t.le, one_div_mul_cancel hp.ne', Real.rpow_one, mul_comm] at h
      have hdiv : (∑ i : Fin n, |y i| ^ p) / R ^ p < 1 - t := (div_lt_iff₀ hRp).mpr h
      linarith
  set C : ℝ := (2 * R * Real.Gamma (1 + 1 / p)) ^ n / Real.Gamma (1 + (n : ℝ) / p)
  have hvol_eq : (fun t : ℝ ↦ volume.real {y | t < f y}) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun t : ℝ ↦ C * (1 - t) ^ ((n : ℝ) / p) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hr : 0 < R * (1 - t) ^ (1 / p) := mul_pos hR (Real.rpow_pos_of_pos h1t _)
    rw [hlevel t ht, volume_real_lpBall hp hr,
      show 2 * (R * (1 - t) ^ (1 / p)) * Real.Gamma (1 + 1 / p) =
        (2 * R * Real.Gamma (1 + 1 / p)) * (1 - t) ^ (1 / p) by ring,
      mul_pow, ← Real.rpow_natCast ((1 - t) ^ (1 / p)) n, ← Real.rpow_mul h1t.le,
      one_div_mul_eq_div, mul_div_right_comm]
  have hint_eval : ∫ t in (0 : ℝ)..1, C * (1 - t) ^ ((n : ℝ) / p) =
      C / (1 + (n : ℝ) / p) := by
    rw [intervalIntegral.integral_const_mul]
    have hsub : ∫ t in (0 : ℝ)..1, (1 - t) ^ ((n : ℝ) / p) =
        ∫ u in (0 : ℝ)..1, u ^ ((n : ℝ) / p) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ ↦ u ^ ((n : ℝ) / p)) (a := (0 : ℝ)) (b := 1) 1
      simpa only [sub_zero, sub_self] using hc
    have hexp_pos : (0 : ℝ) < (n : ℝ) / p + 1 := by positivity
    rw [hsub, integral_rpow (Or.inl (by linarith [show (0 : ℝ) ≤ (n : ℝ) / p by positivity])),
      Real.zero_rpow hexp_pos.ne', sub_zero, Real.one_rpow]
    ring
  calc
    ∫ y : Fin n → ℝ, rankinKernel n (1 / x) R y
      = ∫ t in Ioc (0 : ℝ) 1, volume.real {y | t ≤ f y} := hlayer
    _ = ∫ t in Ioc (0 : ℝ) 1, volume.real {y | t < f y} := integral_congr_ae hae_lt
    _ = ∫ t in Ioc (0 : ℝ) 1, C * (1 - t) ^ ((n : ℝ) / p) := integral_congr_ae hvol_eq
    _ = ∫ t in (0 : ℝ)..1, C * (1 - t) ^ ((n : ℝ) / p) :=
          (intervalIntegral.integral_of_le zero_le_one).symm
    _ = C / (1 + (n : ℝ) / p) := hint_eval
    _ = (2 * R * Real.Gamma (x + 1)) ^ n /
          ((1 + x * (n : ℝ)) * Real.Gamma (x * (n : ℝ) + 1)) := by
          have h1p : 1 + 1 / p = x + 1 := by dsimp only [p]; rw [one_div_one_div]; ring
          have hnp : 1 + (n : ℝ) / p = x * (n : ℝ) + 1 := by
            dsimp only [p]; rw [one_div, div_inv_eq_mul, mul_comm]; ring
          dsimp only [C]
          rw [h1p, hnp, div_div, mul_comm (Real.Gamma (x * (n : ℝ) + 1)), add_comm 1 (x * (n : ℝ))]

end KernelIntegral

section RankinBound

/-- A discrete `ℤ`-submodule of `Fin n → ℝ` has only finitely many points in any $\ell_1$-ball. -/
private theorem finite_mem_lattice_l1Norm_le {n : ℕ} (L : Submodule ℤ (Fin n → ℝ))
    [hdisc : DiscreteTopology L] (B : ℝ) :
    {v : Fin n → ℝ | v ∈ L ∧ l1Norm v ≤ B}.Finite := by
  have : DiscreteTopology L.toAddSubgroup := hdisc
  refine (L.toAddSubgroup.finite_inter
    (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := max B 0))).subset ?_
  intro v ⟨hvL, hvB⟩
  refine ⟨?_, hvL⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right B 0)]
  intro i
  rw [Real.norm_eq_abs]
  exact ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j))
    (Finset.mem_univ i)).trans hvB).trans (le_max_left B 0)

/-- **Blichfeldt–Rankin $\ell_1$ lattice bound**: for `1 ≤ n` and `x ∈ [1/2, 1]`,
`l1HermiteConst n ≤ ((2 - x) / (1 - x)) ^ (x - 1) *`
`((1 + x * n) / x * Real.Gamma (x * n + 1)) ^ (1 / n) * n ^ (1 - x) / Real.Gamma (x + 1)`. -/
theorem l1HermiteConst_le_rankin {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    l1HermiteConst n ≤
      ((2 - x) / (1 - x)) ^ (x - 1) *
        ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1)) ^ (1 / (n : ℝ)) *
        (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      norm_num [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have hGn : Real.Gamma (1 * (n : ℝ) + 1) = (n.factorial : ℝ) := by
      rw [one_mul, Real.Gamma_nat_eq_factorial]
    have hfac_le : (n.factorial : ℝ) ^ (1 / (n : ℝ)) ≤
        (((1 + 1 * (n : ℝ)) / 1) * (n.factorial : ℝ)) ^ (1 / (n : ℝ)) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
      have h1 : (1 : ℝ) ≤ (1 + 1 * (n : ℝ)) / 1 := by linarith
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) h1
    rw [sub_self, Real.rpow_zero, Real.rpow_zero, one_mul, mul_one, hG2, div_one, hGn]
    exact (l1HermiteConst_le_factorial_rpow hn).trans hfac_le
  · have hx0 : 0 < x := by linarith [hx.1]
    have h1x : 1 < 1 / x := (one_lt_div hx0).mpr hx1
    have h2x_pos : 0 < (2 - x) / (1 - x) := by
      have : 0 < 2 - x := by linarith
      have : 0 < 1 - x := by linarith
      positivity
    have hGx_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hGxn_pos : 0 < Real.Gamma (x * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    let L₀ : Submodule ℤ (Fin n → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))
    have hne : {r : ℝ | ∃ (L : Submodule ℤ (Fin n → ℝ)) (_ : DiscreteTopology L)
        (_ : IsZLattice ℝ L), l1MinNorm L / (covolume L volume) ^ (1 / (n : ℝ)) = r}.Nonempty :=
      ⟨l1MinNorm L₀ / (covolume L₀ volume) ^ (1 / (n : ℝ)), L₀, inferInstance, inferInstance, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨L, hdisc, hlat, rfl⟩
    have hcov : 0 < covolume L volume := covolume_pos L volume
    have hcov_rpow : 0 < (covolume L volume) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hcov _
    rw [div_le_iff₀ hcov_rpow]
    set B : ℝ := ((2 - x) / (1 - x)) ^ (x - 1) *
      ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1)) ^ (1 / (n : ℝ)) *
      (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1)
    by_contra! hgt
    set R : ℝ := ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1) * covolume L volume) ^
      (1 / (n : ℝ)) / (2 * Real.Gamma (x + 1))
    have hR_pos : 0 < R := by
      have : 0 < (1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1) * covolume L volume := by
        positivity
      exact div_pos (Real.rpow_pos_of_pos this _) (by positivity)
    set M : ℝ := R * ((2 - x) / (1 - x)) ^ (x - 1) * (n : ℝ) ^ (1 - x)
    have h2M_eq : 2 * M = B * (covolume L volume) ^ (1 / (n : ℝ)) := by
      dsimp only [M, R, B]
      rw [Real.mul_rpow (by positivity) hcov.le]
      field_simp [hGx_pos.ne']
    have hsep_all : ∀ v ∈ L, v ≠ 0 → 2 * M < l1Norm v := by
      intro v hvL hv0
      rw [h2M_eq]
      refine hgt.trans_le ?_
      exact csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact l1Norm_nonneg w⟩ ⟨v, hvL, hv0, rfl⟩
    let b := (Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
    let F := ZSpan.fundamentalDomain b
    have hFD := isAddFundamentalDomain (Free.chooseBasis ℤ L) volume
    obtain ⟨B_F, hBF⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall (0 : Fin n → ℝ)
    have hF_l1 : ∀ y ∈ F, l1Norm y ≤ (n : ℝ) * max B_F 0 := by
      intro y hy
      have hyB : ‖y‖ ≤ max B_F 0 := by
        have h0 := hBF hy
        rw [Metric.mem_closedBall, dist_zero_right] at h0
        exact h0.trans (le_max_left B_F 0)
      rw [pi_norm_le_iff_of_nonneg (le_max_right B_F 0)] at hyB
      calc
        l1Norm y = ∑ i : Fin n, |y i| := rfl
        _ ≤ ∑ _i : Fin n, max B_F 0 := Finset.sum_le_sum fun i _ ↦ by
              simpa [Real.norm_eq_abs] using hyB i
        _ = (n : ℝ) * max B_F 0 := by simp
    let B₀ : ℝ := (n : ℝ) * max B_F 0 + (n : ℝ) * R
    have hS0_fin : {v : Fin n → ℝ | v ∈ L ∧ l1Norm v ≤ B₀}.Finite :=
      finite_mem_lattice_l1Norm_le L B₀
    let S₀ : Finset L := (hS0_fin.toFinset).subtype (· ∈ L)
    have hvanish : ∀ y ∈ F, ∀ v : L, v ∉ S₀ →
        rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) = 0 := by
      intro y hy v hv
      have hv_not : ¬ (l1Norm (v : Fin n → ℝ) ≤ B₀) := by
        intro hle
        apply hv
        rw [Finset.mem_subtype, Set.Finite.mem_toFinset]
        exact ⟨v.property, hle⟩
      push Not at hv_not
      have hy_le := hF_l1 y hy
      have htri : l1Norm (v : Fin n → ℝ) ≤ l1Norm y + l1Norm (y - (v : Fin n → ℝ)) := by
        have hsub : (v : Fin n → ℝ) = y - (y - (v : Fin n → ℝ)) := by abel
        calc
          l1Norm (v : Fin n → ℝ) = l1Norm (y - (y - (v : Fin n → ℝ))) := by rw [← hsub]
          _ ≤ l1Norm y + l1Norm (y - (v : Fin n → ℝ)) := l1Norm_sub_le _ _
      have hdiff_gt : (n : ℝ) * R < l1Norm (y - (v : Fin n → ℝ)) := by
        have hB0 : B₀ = (n : ℝ) * max B_F 0 + (n : ℝ) * R := rfl
        linarith
      refine rankinKernel_eq_zero_of_notMem_lpBall hR_pos fun hmem ↦ ?_
      rw [mem_lpBall_iff] at hmem
      have hholder := l1Norm_le_rpow_mul_lpNorm h1x.le (y - (v : Fin n → ℝ))
      rw [one_div_one_div] at hholder
      have hsum_nn : 0 ≤ ∑ i : Fin n, |(y - (v : Fin n → ℝ)) i| ^ (1 / x) :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hrpow_lt : (∑ i : Fin n, |(y - (v : Fin n → ℝ)) i| ^ (1 / x)) ^ x < R := by
        have h1 := Real.rpow_lt_rpow hsum_nn hmem hx0
        rwa [← Real.rpow_mul hR_pos.le, one_div_mul_cancel hx0.ne', Real.rpow_one] at h1
      have hn_rpow_le : (n : ℝ) ^ (1 - x) ≤ (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1 - x ≤ 1)
      have hle_nR : l1Norm (y - (v : Fin n → ℝ)) ≤ (n : ℝ) * R :=
        hholder.trans (mul_le_mul hn_rpow_le hrpow_lt.le (Real.rpow_nonneg hsum_nn _) hn0.le)
      linarith
    have hint_f : Integrable (rankinKernel n (1 / x) R) volume := by
      have hp : 0 < 1 / x := by positivity
      have hf_cont : Continuous (rankinKernel n (1 / x) R) := continuous_rankinKernel hp
      have hf_supp : Function.support (rankinKernel n (1 / x) R) ⊆
          Metric.closedBall (0 : Fin n → ℝ) R := by
        intro y hy
        rw [Function.mem_support] at hy
        have hmem : y ∈ lpBall n (1 / x) R := by
          by_contra hnot
          exact hy (rankinKernel_eq_zero_of_notMem_lpBall hR_pos hnot)
        rw [mem_lpBall_iff] at hmem
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        intro i
        rw [Real.norm_eq_abs]
        have hi : |y i| ^ (1 / x) < R ^ (1 / x) :=
          (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.mem_univ i)).trans_lt hmem
        by_contra! hgt
        exact (Real.rpow_lt_rpow hR_pos.le hgt hp).not_gt hi
      exact hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin n → ℝ) R) hf_supp)
    have hint_sum_on : ∀ T : Finset L, IntegrableOn
        (fun y ↦ ∑ v ∈ T, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ))) F volume := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hint_f.comp_sub_right (a : Fin n → ℝ)).integrableOn.add ih
    have hint_sum_eq : ∀ T : Finset L,
        (∫ y in F, ∑ v ∈ T, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ))) =
        ∑ v ∈ T, ∫ y in F, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add (hint_f.comp_sub_right (a : Fin n → ℝ)).integrableOn (hint_sum_on s), ih]
    have htiling : ∫ y : Fin n → ℝ, rankinKernel n (1 / x) R y =
        ∫ y in F, ∑ v ∈ S₀, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) := by
      have : MeasurableVAdd L (Fin n → ℝ) :=
        (inferInstance : MeasurableVAdd L.toAddSubgroup (Fin n → ℝ))
      have : VAddInvariantMeasure L (Fin n → ℝ) volume :=
        (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Fin n → ℝ) volume)
      rw [hFD.integral_eq_tsum' (rankinKernel n (1 / x) R) hint_f]
      have htsum : ∑' v : L, ∫ y in F, rankinKernel n (1 / x) R (-v +ᵥ y) =
          ∑ v ∈ S₀, ∫ y in F, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) := by
        rw [tsum_eq_sum]
        · refine Finset.sum_congr rfl fun v _ ↦ setIntegral_congr_fun
            (ZSpan.fundamentalDomain_measurableSet b) fun y _ ↦ ?_
          have hsub : (-v +ᵥ y : Fin n → ℝ) = y - (v : Fin n → ℝ) := by
            change ((-v : L) : Fin n → ℝ) + y = y - (v : Fin n → ℝ)
            rw [Submodule.coe_neg]; abel
          rw [hsub]
        · intro v hv
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          have hsub : (-v +ᵥ y : Fin n → ℝ) = y - (v : Fin n → ℝ) := by
            change ((-v : L) : Fin n → ℝ) + y = y - (v : Fin n → ℝ)
            rw [Submodule.coe_neg]; abel
          rw [hsub]
          exact hvanish y hy v hv
      rw [htsum, ← hint_sum_eq S₀]
    have hpt_lt : ∀ y ∈ F, ∑ v ∈ S₀, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) < 1 / x := by
      intro y _
      let Sy : Finset (Fin n → ℝ) :=
        (S₀.image Subtype.val).filter fun w ↦ 0 < rankinKernel n (1 / x) R (y - w)
      have hsum_eq : ∑ v ∈ S₀, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) =
          ∑ w ∈ Sy, rankinKernel n (1 / x) R (y - w) := by
        have himg : ∑ w ∈ S₀.image Subtype.val, rankinKernel n (1 / x) R (y - w) =
            ∑ v ∈ S₀, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) :=
          Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
        rw [← himg]
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ by
          rw [Finset.mem_filter, not_and, not_lt] at hnot
          exact le_antisymm (hnot hw) (rankinKernel_nonneg n (1 / x) R _)
      rw [hsum_eq]
      refine sum_rankinKernel_lt_inv hn hx0 hx1 hR_pos y Sy ?_ ?_
      · intro w hw
        exact (Finset.mem_filter.mp hw).2
      · intro w hw w' hw' hne
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
        obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw').1
        exact hsep_all ((v : Fin n → ℝ) - (v' : Fin n → ℝ))
          (L.sub_mem v.property v'.property) (sub_ne_zero.mpr hne)
    have hF_meas : volume F = ENNReal.ofReal (covolume L volume) := by
      rw [covolume_eq_measure_fundamentalDomain L volume hFD, Measure.real,
        ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne]
    have hF_pos : 0 < volume F := by
      rw [hF_meas, ENNReal.ofReal_pos]
      exact hcov
    have hF_lt_top : volume F < ∞ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
    have hint_lt : ∫ y in F, ∑ v ∈ S₀, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) <
        ∫ _y in F, (1 / x : ℝ) := by
      let g : (Fin n → ℝ) → ℝ :=
        fun y ↦ 1 / x - ∑ v ∈ S₀, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ))
      have hg_int : IntegrableOn g F volume :=
        (integrableOn_const (hs := hF_lt_top.ne)).sub (hint_sum_on S₀)
      have hg_pos : 0 < ∫ y in F, g y := by
        rw [integral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_iff' (ZSpan.fundamentalDomain_measurableSet b)).mpr
            (Eventually.of_forall fun y hyF ↦ sub_nonneg.mpr (hpt_lt y hyF).le)) hg_int]
        have hsupp : F ⊆ Function.support g := fun y hy ↦ by
          simp only [Function.mem_support, g, ne_eq, sub_eq_zero]
          exact (hpt_lt y hy).ne'
        have hmeas_pos : 0 < (volume.restrict F) F := by
          rw [Measure.restrict_apply (ZSpan.fundamentalDomain_measurableSet b), Set.inter_self]
          exact hF_pos
        exact lt_of_lt_of_le hmeas_pos (measure_mono hsupp)
      have hsub_int : ∫ y in F, g y =
          (∫ _y in F, (1 / x : ℝ)) -
            ∫ y in F, ∑ v ∈ S₀, rankinKernel n (1 / x) R (y - (v : Fin n → ℝ)) :=
        integral_sub (integrableOn_const (hs := hF_lt_top.ne)) (hint_sum_on S₀)
      linarith
    have hint_rhs : ∫ _y in F, (1 / x : ℝ) = (1 / x) * covolume L volume := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hF_meas,
        ENNReal.toReal_ofReal hcov.le, mul_comm]
    have hint_lhs : ∫ y : Fin n → ℝ, rankinKernel n (1 / x) R y = (1 / x) * covolume L volume := by
      rw [integral_rankinKernel hx0 hR_pos]
      have h2R : 2 * R * Real.Gamma (x + 1) =
          ((1 + x * (n : ℝ)) / x * Real.Gamma (x * (n : ℝ) + 1) * covolume L volume) ^
            (1 / (n : ℝ)) := by
        dsimp only [R]
        field_simp [hGx_pos.ne']
      rw [h2R, ← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hn0.ne', Real.rpow_one]
      field_simp [hGxn_pos.ne']
    linarith

end RankinBound

section RankinAsymptotics

/-- Rankin's asymptotic constant
`Δ(x) = ((1 - x) / (2 - x)) ^ (x - 1) * (e / x) ^ x * Γ(x + 1)`. -/
noncomputable def rankinDelta (x : ℝ) : ℝ :=
  ((1 - x) / (2 - x)) ^ (x - 1) * (Real.exp 1 / x) ^ x * Real.Gamma (x + 1)

/-- `ZLattice.rankinDelta x` is strictly positive for all `x ∈ Set.Icc (1 / 2) 1`. -/
theorem rankinDelta_pos {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 < rankinDelta x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hGx : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hex : 0 < (Real.exp 1 / x) ^ x := Real.rpow_pos_of_pos (by positivity) x
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · dsimp only [rankinDelta]
    rw [sub_self, Real.rpow_zero, one_mul]
    exact mul_pos hex hGx
  · dsimp only [rankinDelta]
    have hrat : 0 < (1 - x) / (2 - x) := by
      have : 0 < 1 - x := by linarith
      have : 0 < 2 - x := by linarith
      positivity
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hrat _) hex) hGx

/-- Asymptotic Rankin bound: for every `x ∈ Set.Icc (1 / 2) 1`, there exists a constant `C : ℝ`
such that `l1HermiteConst n ≤ n / rankinDelta x + C * Real.log n` for all `2 ≤ n`. -/
theorem exists_l1MinNorm_le_rankin_const {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → l1HermiteConst n ≤ (n : ℝ) / rankinDelta x + C * Real.log n := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : x ≤ 1 := hx.2
  have hdelta_pos : 0 < rankinDelta x := rankinDelta_pos hx
  have hGx_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hinv_ratio : ((2 - x) / (1 - x)) ^ (x - 1) = (((1 - x) / (2 - x)) ^ (x - 1))⁻¹ := by
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · simp
    · have ha : 0 < 2 - x := by linarith
      have hb : 0 < 1 - x := by linarith
      rw [← inv_div, Real.inv_rpow (by positivity)]
  set K₁ : ℝ := 1 + Real.log (2 * Real.pi) / 2 + 1 + (1 / 2) * |Real.log x| + 1
  set U : ℝ := 3 / 2 + |K₁|
  have hU_nn : 0 ≤ U := by positivity
  refine ⟨(Real.exp U / rankinDelta x) * (3 / 2 + |K₁| / Real.log 2), fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let y : ℝ := x * (n : ℝ) + 1
  have hy_ge2 : 2 ≤ y := by
    dsimp only [y]; nlinarith [hx.1]
  have hy_pos : 0 < y := by linarith
  have hGyn_pos : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy_pos
  have hstirl := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (z := (y : ℂ))
    (by simpa using hy_pos.le) (Complex.ofReal_ne_zero.mpr hy_pos.ne')
  rw [TauCeti.stirlingRemainder_ofReal hy_pos, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg hy_pos.le] at hstirl
  have hlogGy_le : Real.log (Real.Gamma y) ≤
      (y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2 + 2 / y := by
    have h6 : 1 / (6 * y) ≤ 2 / y := by
      rw [div_le_div_iff₀ (by positivity) hy_pos]; linarith
    linarith [(abs_lt.mp hstirl).2]
  have hxn_pos : 0 < x * (n : ℝ) := mul_pos hx0 hn_pos
  have hlogy_le : Real.log y ≤ Real.log x + Real.log (n : ℝ) + 1 / (x * (n : ℝ)) := by
    have hy_eq : y = (x * (n : ℝ)) * (1 + 1 / (x * (n : ℝ))) := by
      dsimp only [y]; field_simp
    have hlog1 : Real.log (1 + 1 / (x * (n : ℝ))) ≤ 1 / (x * (n : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (x * (n : ℝ)))]
    rw [hy_eq, Real.log_mul hxn_pos.ne' (by positivity), Real.log_mul hx0.ne' hn_pos.ne']
    linarith
  have hlog_pref : Real.log ((1 + x * (n : ℝ)) / x) ≤ Real.log (n : ℝ) + 1 := by
    have hpre_eq : (1 + x * (n : ℝ)) / x = (n : ℝ) * (1 + 1 / (x * (n : ℝ))) := by
      field_simp; ring
    rw [hpre_eq, Real.log_mul hn_pos.ne' (by positivity)]
    gcongr
    have h1 : Real.log (1 + 1 / (x * (n : ℝ))) ≤ 1 / (x * (n : ℝ)) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (x * (n : ℝ)))]
    have h2 : 1 / (x * (n : ℝ)) ≤ 1 := (div_le_one hxn_pos).mpr (by nlinarith [hx.1])
    linarith
  let u : ℝ := ((3 / 2) * Real.log (n : ℝ) + K₁) / (n : ℝ)
  have hlog_main : (1 / (n : ℝ)) * Real.log ((1 + x * (n : ℝ)) / x * Real.Gamma y) +
      (1 - x) * Real.log (n : ℝ) ≤
      Real.log (n : ℝ) + x * (Real.log x - 1) + u := by
    rw [Real.log_mul (by positivity) hGyn_pos.ne']
    have h1 : (y - 1 / 2) * Real.log y ≤
        (x * (n : ℝ) + 1 / 2) * (Real.log x + Real.log (n : ℝ) + 1 / (x * (n : ℝ))) := by
      have hy_half : y - 1 / 2 = x * (n : ℝ) + 1 / 2 := by dsimp only [y]; ring
      rw [hy_half]
      exact mul_le_mul_of_nonneg_left hlogy_le (by positivity)
    have h2 : (x * (n : ℝ) + 1 / 2) * (1 / (x * (n : ℝ))) = 1 + 1 / (2 * x * (n : ℝ)) := by
      field_simp
    have h3 : 1 / (2 * x * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [hx.1]
    have h4 : 2 / y ≤ 1 := by
      rw [div_le_one hy_pos]
      linarith
    have h5 : (1 / 2) * Real.log x ≤ (1 / 2) * |Real.log x| := by
      gcongr; exact le_abs_self _
    have hsum_y : Real.log ((1 + x * (n : ℝ)) / x) + Real.log (Real.Gamma y) ≤
        x * (n : ℝ) * Real.log (n : ℝ) + x * (n : ℝ) * (Real.log x - 1) +
        ((3 / 2) * Real.log (n : ℝ) + K₁) := by
      dsimp only [K₁, y] at hlogGy_le h1 ⊢
      have hy_half' : x * (n : ℝ) + 1 - 1 / 2 = x * (n : ℝ) + 1 / 2 := by ring
      rw [hy_half'] at hlogGy_le
      nlinarith
    have hmul_y := mul_le_mul_of_nonneg_left hsum_y (one_div_nonneg.mpr hn_pos.le)
    have halg : (1 / (n : ℝ)) * (x * (n : ℝ) * Real.log (n : ℝ) + x * (n : ℝ) * (Real.log x - 1) +
        ((3 / 2) * Real.log (n : ℝ) + K₁)) + (1 - x) * Real.log (n : ℝ) =
        Real.log (n : ℝ) + x * (Real.log x - 1) + u := by
      dsimp only [u]
      field_simp [hn_pos.ne']
      ring
    linarith
  have hexp_main : ((1 + x * (n : ℝ)) / x * Real.Gamma y) ^ (1 / (n : ℝ)) *
      (n : ℝ) ^ (1 - x) ≤ (n : ℝ) * (x / Real.exp 1) ^ x * Real.exp u := by
    have harg1 : 0 < (1 + x * (n : ℝ)) / x * Real.Gamma y := by positivity
    rw [Real.rpow_def_of_pos harg1, Real.rpow_def_of_pos hn_pos, ← Real.exp_add,
      mul_comm (Real.log _), mul_comm (Real.log (n : ℝ))]
    have hrhs : (n : ℝ) * (x / Real.exp 1) ^ x * Real.exp u =
        Real.exp (Real.log (n : ℝ) + x * (Real.log x - 1) + u) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div hx0.ne' (Real.exp_ne_zero 1),
        Real.log_exp, mul_comm (Real.log x - 1) x, Real.exp_add, Real.exp_add, Real.exp_log hn_pos]
    rw [hrhs]
    exact Real.exp_le_exp.mpr hlog_main
  have hu_le_U : u ≤ U := by
    dsimp only [u, U]
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
      (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hdiv1 : (3 / 2) * Real.log (n : ℝ) / (n : ℝ) ≤ 3 / 2 := by
      rw [div_le_iff₀ hn_pos]; linarith
    have hdiv2 : K₁ / (n : ℝ) ≤ |K₁| := by
      rw [div_le_iff₀ hn_pos]
      exact (le_abs_self K₁).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    rw [add_div]
    linarith
  have hexp_u : Real.exp u ≤ 1 + Real.exp U * ((3 / 2) * Real.log (n : ℝ) + |K₁|) / (n : ℝ) := by
    by_cases hu0 : u ≤ 0
    · have hexp_le1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
      have hpos_term : 0 ≤ Real.exp U * ((3 / 2) * Real.log (n : ℝ) + |K₁|) / (n : ℝ) := by
        positivity
      linarith
    · push Not at hu0
      have hslope : Real.exp u - 1 ≤ Real.exp U * u := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := Real.exp) (f' := Real.exp) (a := 0) (b := u)
          (fun t _ ↦ Real.hasDerivAt_exp t) (Real.continuous_exp.intervalIntegrable _ _)
        rw [Real.exp_zero] at hftc
        have hmono := intervalIntegral.integral_mono_on (μ := volume) hu0.le
          (Real.continuous_exp.intervalIntegrable _ _) intervalIntegrable_const
          (fun t ht ↦ Real.exp_le_exp.mpr (ht.2.trans hu_le_U))
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hmono
        linarith
      have hu_bound : u ≤ ((3 / 2) * Real.log (n : ℝ) + |K₁|) / (n : ℝ) := by
        dsimp only [u]
        gcongr
        exact le_abs_self K₁
      have hmul := mul_le_mul_of_nonneg_left hu_bound (Real.exp_pos U).le
      rw [mul_div_assoc]
      linarith
  have hrankin := l1HermiteConst_le_rankin (by omega : 1 ≤ n) hx
  have hdelta_eq : ((1 - x) / (2 - x)) ^ (x - 1) * Real.Gamma (x + 1) =
      rankinDelta x * (x / Real.exp 1) ^ x := by
    dsimp only [rankinDelta]
    rw [← inv_div (Real.exp 1) x, Real.inv_rpow (by positivity)]
    have hpos_exp : ((Real.exp 1 / x) ^ x) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) x).ne'
    calc
      ((1 - x) / (2 - x)) ^ (x - 1) * Real.Gamma (x + 1)
        = (((1 - x) / (2 - x)) ^ (x - 1) * Real.Gamma (x + 1)) *
            (((Real.exp 1 / x) ^ x) * ((Real.exp 1 / x) ^ x)⁻¹) := by
            rw [mul_inv_cancel₀ hpos_exp, mul_one]
      _ = ((1 - x) / (2 - x)) ^ (x - 1) * (Real.exp 1 / x) ^ x * Real.Gamma (x + 1) *
            ((Real.exp 1 / x) ^ x)⁻¹ := by ring
  have hstep_comb : ((2 - x) / (1 - x)) ^ (x - 1) *
      ((1 + x * (n : ℝ)) / x * Real.Gamma y) ^ (1 / (n : ℝ)) *
      (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1) ≤
      ((n : ℝ) / rankinDelta x) * Real.exp u := by
    rw [hinv_ratio]
    have ha_pos : 0 < ((1 - x) / (2 - x)) ^ (x - 1) := by
      rcases eq_or_lt_of_le hx1 with rfl | hx_lt
      · simp
      · refine Real.rpow_pos_of_pos ?_ _
        have : 0 < 1 - x := by linarith
        have : 0 < 2 - x := by linarith
        positivity
    calc
      (((1 - x) / (2 - x)) ^ (x - 1))⁻¹ *
          ((1 + x * (n : ℝ)) / x * Real.Gamma y) ^ (1 / (n : ℝ)) *
          (n : ℝ) ^ (1 - x) / Real.Gamma (x + 1)
        = (((1 + x * (n : ℝ)) / x * Real.Gamma y) ^ (1 / (n : ℝ)) * (n : ℝ) ^ (1 - x)) /
            (((1 - x) / (2 - x)) ^ (x - 1) * Real.Gamma (x + 1)) := by
            field_simp [ha_pos.ne', hGx_pos.ne']
      _ ≤ ((n : ℝ) * (x / Real.exp 1) ^ x * Real.exp u) /
            (rankinDelta x * (x / Real.exp 1) ^ x) := by
            rw [hdelta_eq]
            gcongr
      _ = ((n : ℝ) / rankinDelta x) * Real.exp u := by
            have hxe_ne : ((x / Real.exp 1) ^ x) ≠ 0 :=
              (Real.rpow_pos_of_pos (by positivity) x).ne'
            field_simp [hdelta_pos.ne', hxe_ne]
  have hfinal_alg : ((n : ℝ) / rankinDelta x) *
      (1 + Real.exp U * ((3 / 2) * Real.log (n : ℝ) + |K₁|) / (n : ℝ)) ≤
      (n : ℝ) / rankinDelta x +
        ((Real.exp U / rankinDelta x) * (3 / 2 + |K₁| / Real.log 2)) * Real.log (n : ℝ) := by
    have hK_le : |K₁| ≤ (|K₁| / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2_le (abs_nonneg _)
    calc
      ((n : ℝ) / rankinDelta x) *
          (1 + Real.exp U * ((3 / 2) * Real.log (n : ℝ) + |K₁|) / (n : ℝ))
        = (n : ℝ) / rankinDelta x +
            (Real.exp U / rankinDelta x) * ((3 / 2) * Real.log (n : ℝ) + |K₁|) := by
            field_simp [hn_pos.ne', hdelta_pos.ne']
      _ ≤ (n : ℝ) / rankinDelta x +
            (Real.exp U / rankinDelta x) *
              ((3 / 2) * Real.log (n : ℝ) + (|K₁| / Real.log 2) * Real.log (n : ℝ)) := by
            gcongr
      _ = (n : ℝ) / rankinDelta x +
            ((Real.exp U / rankinDelta x) * (3 / 2 + |K₁| / Real.log 2)) * Real.log (n : ℝ) := by
            ring
  exact hrankin.trans (hstep_comb.trans ((mul_le_mul_of_nonneg_left hexp_u
    (div_nonneg hn_pos.le hdelta_pos.le)).trans hfinal_alg))

/-- Four-term alternating Taylor lower bound `u - u^2/2 + u^3/3 - u^4/4 ≤ Real.log (1 + u)`
for `0 ≤ u`. -/
private theorem poly_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ Real.log (1 + u) := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) u, 1 - t + t ^ 2 - t ^ 3 ≤ (1 + t)⁻¹ := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hprod : (1 - t + t ^ 2 - t ^ 3) * (1 + t) = 1 - t ^ 4 := by ring
    have ht4 : 0 ≤ t ^ 4 := by positivity
    rw [← one_div, le_div_iff₀ ht1, hprod]
    exact sub_le_self 1 ht4
  have hcont1 : Continuous fun t : ℝ ↦ 1 - t + t ^ 2 - t ^ 3 := by fun_prop
  have hcont2 : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Set.uIcc 0 u) := by
    rw [Set.uIcc_of_le hu]
    refine continuousOn_inv₀.comp (continuous_const.add continuous_id).continuousOn fun t ht ↦ ?_
    exact ne_of_gt (by linarith [ht.1])
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
    (f' := fun t : ℝ ↦ 1 - t + t ^ 2 - t ^ 3) (a := 0) (b := u)
    (fun t _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
          (1 - 2 * t ^ 1 / 2 + 3 * t ^ 2 / 3 - 4 * t ^ 3 / 4) t :=
        (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)
      refine hd.congr_deriv ?_
      ring)
    (hcont1.intervalIntegrable 0 u)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ Real.log (1 + t))
    (f' := fun t : ℝ ↦ (1 + t)⁻¹) (a := 0) (b := u)
    (fun t ht ↦ by
      rw [Set.uIcc_of_le hu] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
        HasDerivAt.comp t (Real.hasDerivAt_log (ne_of_gt (by linarith [ht.1])))
          ((hasDerivAt_id t).const_add 1)
      simpa only [Function.comp_def, mul_one] using hd)
    (hcont2.intervalIntegrable)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hu (hcont1.intervalIntegrable 0 u)
    (hcont2.intervalIntegrable) h1
  rw [hftc1, hftc2] at hmono
  simp only [add_zero, Real.log_one, sub_zero] at hmono
  norm_num at hmono
  linarith

/-- Second-order Stirling lower bound for `Real.log (Real.Gamma z)` when `10 ≤ z`:
`(z - 1/2) * Real.log z - z + Real.log (2 * π) / 2 + 1 / (12 * z) - 1 / (12 * z ^ 3) ≤`
`Real.log (Real.Gamma z)`. -/
private theorem stirling_second_order_le_log_Gamma {z : ℝ} (hz : 10 ≤ z) :
    (z - 1 / 2) * Real.log z - z + Real.log (2 * Real.pi) / 2 +
      1 / (12 * z) - 1 / (12 * z ^ 3) ≤ Real.log (Real.Gamma z) := by
  let E : ℝ → ℝ := fun y ↦ Real.log (Real.Gamma y) -
    ((y - 1 / 2) * Real.log y - y + Real.log (2 * Real.pi) / 2 + 1 / (12 * y) - 1 / (12 * y ^ 3))
  suffices 0 ≤ E z by dsimp only [E] at this; linarith
  have hstep : ∀ y : ℝ, 10 ≤ y → E (y + 1) ≤ E y := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hy1 : 0 < y + 1 := by linarith
    have hGy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy0
    have hrec : Real.log (Real.Gamma (y + 1)) = Real.log y + Real.log (Real.Gamma y) := by
      rw [Real.Gamma_add_one hy0.ne', Real.log_mul hy0.ne' hGy.ne']
    have hlog_step : 1 / y - 1 / (2 * y ^ 2) + 1 / (3 * y ^ 3) - 1 / (4 * y ^ 4) ≤
        Real.log (y + 1) - Real.log y := by
      have h1 : Real.log (y + 1) - Real.log y = Real.log (1 + 1 / y) := by
        rw [← Real.log_div hy1.ne' hy0.ne']
        congr 1; field_simp
      rw [h1]
      have hpoly := poly_le_log_one_add (by positivity : 0 ≤ 1 / y)
      convert hpoly using 1
      ring
    have hmul_log : -(y + 1 / 2) * (Real.log (y + 1) - Real.log y) ≤
        -(y + 1 / 2) * (1 / y - 1 / (2 * y ^ 2) + 1 / (3 * y ^ 3) - 1 / (4 * y ^ 4)) := by
      nlinarith
    have hpoly_neg : -(y + 1 / 2) * (1 / y - 1 / (2 * y ^ 2) + 1 / (3 * y ^ 3) - 1 / (4 * y ^ 4)) +
        1 - 1 / (12 * (y + 1)) + 1 / (12 * y) + 1 / (12 * (y + 1) ^ 3) - 1 / (12 * y ^ 3) ≤ 0 := by
      have hden : 0 < 12 * y ^ 4 * (y + 1) ^ 3 := by positivity
      set w : ℝ := y - 10
      have hw : 0 ≤ w := by dsimp only [w]; linarith
      have hid :
          (-(y + 1 / 2) * (1 / y - 1 / (2 * y ^ 2) + 1 / (3 * y ^ 3) - 1 / (4 * y ^ 4)) +
            1 - 1 / (12 * (y + 1)) + 1 / (12 * y) + 1 / (12 * (y + 1) ^ 3) -
            1 / (12 * y ^ 3)) *
          (12 * y ^ 4 * (y + 1) ^ 3) = -((207 + 151 * w + 23 * w ^ 2 + w ^ 3) / 2) := by
        have hyw : y = w + 10 := by dsimp only [w]; ring
        rw [hyw]
        field_simp
        ring
      have hnum_nonpos :
          (-(y + 1 / 2) * (1 / y - 1 / (2 * y ^ 2) + 1 / (3 * y ^ 3) - 1 / (4 * y ^ 4)) +
            1 - 1 / (12 * (y + 1)) + 1 / (12 * y) + 1 / (12 * (y + 1) ^ 3) -
            1 / (12 * y ^ 3)) *
          (12 * y ^ 4 * (y + 1) ^ 3) ≤ 0 := by
        rw [hid]
        have : 0 ≤ (207 + 151 * w + 23 * w ^ 2 + w ^ 3) / 2 := by positivity
        linarith
      exact nonpos_of_mul_nonpos_left hnum_nonpos hden
    dsimp only [E]
    rw [hrec]
    have hdiff : Real.log y + Real.log (Real.Gamma y) -
        ((y + 1 - 1 / 2) * Real.log (y + 1) - (y + 1) + Real.log (2 * Real.pi) / 2 +
          1 / (12 * (y + 1)) - 1 / (12 * (y + 1) ^ 3)) -
        (Real.log (Real.Gamma y) - ((y - 1 / 2) * Real.log y - y +
          Real.log (2 * Real.pi) / 2 + 1 / (12 * y) - 1 / (12 * y ^ 3))) =
        -(y + 1 / 2) * (Real.log (y + 1) - Real.log y) + 1 - 1 / (12 * (y + 1)) +
          1 / (12 * y) + 1 / (12 * (y + 1) ^ 3) - 1 / (12 * y ^ 3) := by ring
    linarith
  have hanti : Antitone (fun n : ℕ ↦ E (z + (n : ℝ))) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hcast : z + ((n + 1 : ℕ) : ℝ) = (z + (n : ℝ)) + 1 := by push_cast; ring
    rw [hcast]
    exact hstep _ (by linarith [(Nat.cast_nonneg n : 0 ≤ (n : ℝ))])
  have htend : Tendsto (fun n : ℕ ↦ E (z + (n : ℝ))) atTop (𝓝 0) := by
    have hden_tend : Tendsto (fun n : ℕ ↦ z + (n : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦
        Real.log (Real.Gamma (z + (n : ℝ))) -
          ((z + (n : ℝ) - 1 / 2) * Real.log (z + (n : ℝ)) - (z + (n : ℝ)) +
            Real.log (2 * Real.pi) / 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ 2 / (z + (n : ℝ)))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_const_nhds.div_atTop hden_tend)
      have hyn : 0 < z + (n : ℝ) := by linarith [(Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
      have hst := TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (z := ((z + (n : ℝ) : ℝ) : ℂ))
        (by simpa using hyn.le) (Complex.ofReal_ne_zero.mpr hyn.ne')
      rw [TauCeti.stirlingRemainder_ofReal hyn, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_of_nonneg hyn.le] at hst
      have h6 : 1 / (6 * (z + (n : ℝ))) ≤ 2 / (z + (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) hyn]; linarith
      simpa [Real.norm_eq_abs] using hst.le.trans h6
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (12 * (z + (n : ℝ)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (hden_tend.const_mul_atTop' (by norm_num : (0 : ℝ) < 12))
    have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (12 * (z + (n : ℝ)) ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hden_tend).const_mul_atTop'
          (by norm_num : (0 : ℝ) < 12))
    have hcomb := (h1.sub h2).add h3
    simp only [sub_zero, add_zero] at hcomb
    refine hcomb.congr fun n ↦ ?_
    dsimp only [E]
    ring
  have hle : ∀ n : ℕ, E (z + (n : ℝ)) ≤ E z := fun n ↦ by
    have h0 := hanti (Nat.zero_le n)
    simpa only [Nat.cast_zero, add_zero] using h0
  exact le_of_tendsto' htend hle

/-- Rational logarithm approximation via binary scaling `q = 2 ^ k * (1 - t)` with `|t| ≤ 1 / 3`
and the 18-term Taylor polynomial of `Real.log (1 - t)`. -/
private theorem abs_log_sub_approx (q : ℝ) (k : ℤ) (S : ℝ)
    (ht : |1 - q / (2 : ℝ) ^ k| ≤ 1 / 3)
    (hS : |∑ i ∈ Finset.range 18, (1 - q / (2 : ℝ) ^ k) ^ (i + 1) / ((i : ℝ) + 1) - S| ≤
      1 / 10 ^ 10) :
    |Real.log q - ((k : ℝ) * Real.log 2 - S)| ≤ 1 / 500000000 := by
  set t : ℝ := 1 - q / (2 : ℝ) ^ k
  have ht1 : |t| < 1 := lt_of_le_of_lt ht (by norm_num)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr (abs_lt.mp ht1).2
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := (zpow_pos (by norm_num) k).ne'
  have hq_eq : q = (2 : ℝ) ^ k * (1 - t) := by
    dsimp only [t]; field_simp; ring
  have hlogq : Real.log q = (k : ℝ) * Real.log 2 + Real.log (1 - t) := by
    rw [hq_eq, Real.log_mul h2k_ne h1t_pos.ne', Real.log_zpow]
  have hseries := Real.abs_log_sub_add_sum_range_le ht1 18
  rw [add_comm] at hseries
  have hrem : |t| ^ 19 / (1 - |t|) ≤ (1 / 3 : ℝ) ^ 19 / (2 / 3 : ℝ) := by
    have hnum : |t| ^ 19 ≤ (1 / 3 : ℝ) ^ 19 := pow_le_pow_left₀ (abs_nonneg _) ht 19
    have hden : (2 / 3 : ℝ) ≤ 1 - |t| := by linarith
    exact div_le_div₀ (by positivity) hnum (by norm_num) hden
  have htri : |Real.log q - ((k : ℝ) * Real.log 2 - S)| ≤
      |Real.log (1 - t) + ∑ i ∈ Finset.range 18, t ^ (i + 1) / ((i : ℝ) + 1)| +
      |∑ i ∈ Finset.range 18, t ^ (i + 1) / ((i : ℝ) + 1) - S| := by
    rw [hlogq]
    have hrew : (k : ℝ) * Real.log 2 + Real.log (1 - t) - ((k : ℝ) * Real.log 2 - S) =
        (Real.log (1 - t) + ∑ i ∈ Finset.range 18, t ^ (i + 1) / ((i : ℝ) + 1)) -
        (∑ i ∈ Finset.range 18, t ^ (i + 1) / ((i : ℝ) + 1) - S) := by ring
    rw [hrew]
    exact abs_sub _ _
  have hnum_bound :
      (1 / 3 : ℝ) ^ 19 / (2 / 3 : ℝ) + 1 / 10 ^ 10 ≤ 1 / 500000000 := by norm_num
  linarith

/-- Rigorous numerical lower bound at the near-optimal parameter `x = 645467 / 1000000`:
`365931 / 100000 < rankinDelta (645467 / 1000000)`. -/
theorem rankinDelta_opt_gt :
    (365931 / 100000 : ℝ) < rankinDelta (645467 / 1000000) := by
  let x : ℝ := 645467 / 1000000
  have hx : x ∈ Set.Icc (1 / 2 : ℝ) 1 := by dsimp only [x]; constructor <;> norm_num
  have hd_pos : 0 < rankinDelta x := rankinDelta_pos hx
  rw [← Real.log_lt_log_iff (by norm_num) hd_pos]
  have hlog_delta : Real.log (rankinDelta x) =
      (1 - x) * Real.log ((2 - x) / (1 - x)) + x * (1 - Real.log x) +
        Real.log (Real.Gamma (x + 1)) := by
    dsimp only [rankinDelta]
    have hrat_pos : 0 < (1 - x) / (2 - x) := by dsimp only [x]; norm_num
    have hex_pos : 0 < Real.exp 1 / x := by dsimp only [x]; positivity
    have hGx_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by dsimp only [x]; norm_num)
    rw [Real.log_mul
          (mul_pos (Real.rpow_pos_of_pos hrat_pos _) (Real.rpow_pos_of_pos hex_pos _)).ne'
          hGx_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos hrat_pos _).ne' (Real.rpow_pos_of_pos hex_pos _).ne',
      Real.log_rpow hrat_pos, Real.log_rpow hex_pos,
      Real.log_div (Real.exp_ne_zero 1) (by dsimp only [x]; norm_num), Real.log_exp,
      ← inv_div (2 - x) (1 - x), Real.log_inv]
    ring
  let P : ℕ → ℝ := fun b ↦ ∏ k ∈ Finset.range 10, (x + 1 + ((10 * b + k : ℕ) : ℝ))
  have hP_pos : ∀ b : ℕ, 0 < P b := fun b ↦
    Finset.prod_pos fun k _ ↦ by dsimp only [x]; positivity
  have hG_shift : Real.Gamma (x + 51) =
      Real.Gamma (x + 1) * (P 0 * P 1 * P 2 * P 3 * P 4) := by
    have hstep : ∀ m : ℕ, Real.Gamma (x + 1 + (m : ℝ)) =
        Real.Gamma (x + 1) * ∏ k ∈ Finset.range m, (x + 1 + (k : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hcast : x + 1 + ((m + 1 : ℕ) : ℝ) = (x + 1 + (m : ℝ)) + 1 := by push_cast; ring
        rw [hcast, Real.Gamma_add_one (by dsimp only [x]; positivity), ih,
          Finset.prod_range_succ]
        ring
    have h51 : x + 51 = x + 1 + ((50 : ℕ) : ℝ) := by norm_num
    rw [h51, hstep 50]
    congr 1
    dsimp only [P]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  have hlogG1 : Real.log (Real.Gamma (x + 1)) =
      Real.log (Real.Gamma (x + 51)) -
        (Real.log (P 0) + Real.log (P 1) + Real.log (P 2) + Real.log (P 3) + Real.log (P 4)) := by
    have hG1_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by dsimp only [x]; norm_num)
    have h51_pos : 0 < Real.Gamma (x + 51) := Real.Gamma_pos_of_pos (by dsimp only [x]; norm_num)
    have hP4 : 0 < P 0 * P 1 * P 2 * P 3 * P 4 :=
      mul_pos (mul_pos (mul_pos (mul_pos (hP_pos 0) (hP_pos 1)) (hP_pos 2)) (hP_pos 3)) (hP_pos 4)
    have hlog := congrArg Real.log hG_shift
    rw [Real.log_mul hG1_pos.ne' hP4.ne',
      Real.log_mul (mul_pos (mul_pos (mul_pos (hP_pos 0) (hP_pos 1)) (hP_pos 2)) (hP_pos 3)).ne'
        (hP_pos 4).ne',
      Real.log_mul (mul_pos (mul_pos (hP_pos 0) (hP_pos 1)) (hP_pos 2)).ne' (hP_pos 3).ne',
      Real.log_mul (mul_pos (hP_pos 0) (hP_pos 1)).ne' (hP_pos 2).ne',
      Real.log_mul (hP_pos 0).ne' (hP_pos 1).ne'] at hlog
    linarith
  have hstirl := stirling_second_order_le_log_Gamma (z := x + 51) (by dsimp only [x]; norm_num)
  have hpi_log : Real.log (62831853 / 10000000) ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d20])
  have hl_target := abs_log_sub_approx (365931 / 100000) 2
    (8901975607 / 100000000000)
    (by norm_num) (by norm_num [Finset.sum_range_succ])
  have hl_ratio := abs_log_sub_approx ((2 - x) / (1 - x)) 2
    (4588376716 / 100000000000)
    (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num [Finset.sum_range_succ])
  have hl_x := abs_log_sub_approx x (-1)
    (-25536598736 / 100000000000)
    (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num [Finset.sum_range_succ])
  have hl_z := abs_log_sub_approx (x + 51) 6
    (21448065544 / 100000000000)
    (by dsimp only [x]; norm_num) (by dsimp only [x]; norm_num [Finset.sum_range_succ])
  have hl_2pi := abs_log_sub_approx (62831853 / 10000000) 3
    (24156447641 / 100000000000)
    (by norm_num) (by norm_num [Finset.sum_range_succ])
  have hl_P0 := abs_log_sub_approx (P 0) 24
    (-11227407642 / 100000000000)
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ])
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ, Finset.sum_range_succ])
  have hl_P1 := abs_log_sub_approx (P 1) 40
    (7238961816 / 100000000000)
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ])
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ, Finset.sum_range_succ])
  have hl_P2 := abs_log_sub_approx (P 2) 47
    (216047306 / 100000000000)
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ])
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ, Finset.sum_range_succ])
  have hl_P3 := abs_log_sub_approx (P 3) 52
    (19988954267 / 100000000000)
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ])
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ, Finset.sum_range_succ])
  have hl_P4 := abs_log_sub_approx (P 4) 55
    (-17545378383 / 100000000000)
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ])
    (by dsimp only [P, x]; norm_num [Finset.prod_range_succ, Finset.sum_range_succ])
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  rw [abs_le] at hl_target hl_ratio hl_x hl_z hl_2pi hl_P0 hl_P1 hl_P2 hl_P3 hl_P4
  rw [hlog_delta, hlogG1]
  dsimp only [x] at hstirl hl_ratio hl_x hl_z ⊢
  norm_num at hstirl hl_target hl_ratio hl_x hl_z hl_2pi hl_P0 hl_P1 hl_P2 hl_P3 hl_P4 ⊢
  ring_nf at hstirl hpi_log ⊢
  linarith

end RankinAsymptotics

end ZLattice
