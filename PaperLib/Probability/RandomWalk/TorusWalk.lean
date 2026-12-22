module

public import PaperLib.Probability.BorelCantelli.FatouSet
public import PaperLib.Probability.MarkovProcess.Lumpability
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.RandomWalk.DiscreteTorus.Basic
public import PaperLib.Probability.RandomWalk.LatticeWalk.HeatKernel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.RandomWalk.DiscreteTorus.SpectralKernel
import PaperLib.Probability.RandomWalk.LatticeWalk.TorusHeatKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Continuous-Time Simple Random Walk on the Discrete Torus and Lattice Hitting Times

This module develops the discrete torus metric and ball embeddings, the continuous-time simple
symmetric random walk generator and semigroup on `(Fin d → ZMod L)` (backed canonically by
`PaperLib.Probability.RandomWalk.DiscreteTorus.Basic`), discrete Fourier diagonalization and local
limit upper/lower bounds, exponential-time and unit-interval integral anticoncentration bounds, and
1D/2D continuous-time lattice hitting-time bounds.

## Main declarations

* `ProbabilityTheory.torusCoordDist`, `ProbabilityTheory.torusLeeDist`,
  `ProbabilityTheory.torusBall`, `ProbabilityTheory.intToTorus`: discrete torus $\ell_1$ metric,
  closed balls with `(2m + 1)^d` cardinality bound, and injective integer box/$\ell_1$-ball
  embeddings.
* `ProbabilityTheory.torus1DSrwGen`, `ProbabilityTheory.torusSrwGen`,
  `ProbabilityTheory.torus1DSrwProb`, `ProbabilityTheory.torusSrwProb`: continuous-time torus SRW
  Markov generators, stochasticity, symmetry, coordinate factorization, and canonical bridges to
  `ProbabilityTheory.torusStepRate1D`, `ProbabilityTheory.discreteTorusSrwKernel1D`,
  `ProbabilityTheory.discreteTorusSrwKernel`, and `ProbabilityTheory.heatKernelMatrix`.
* `ProbabilityTheory.torus1DSrwProb_eq_sum_cos`, `ProbabilityTheory.torus1DSrwProb_le_diag`,
  `ProbabilityTheory.torus1DSrwProb_le_localLimit`, `ProbabilityTheory.contSrw1D_self_lower`:
  Fourier cosine diagonalization, on-diagonal maximization, local limit upper bound, and
  1D continuous-time lattice diagonal lower bound.
* `ProbabilityTheory.integral_exp_mul_sum_torusBall_le_one_dim`,
  `ProbabilityTheory.integral_exp_mul_sum_torusBall_le_two_dim`,
  `ProbabilityTheory.integral_exp_mul_sum_torusBall_le_high_dim`,
  `ProbabilityTheory.integral_Ioo_zero_one_torus1DSrwProb_le`: exponential-time integral
  anticoncentration in dimensions `d = 1`, `d = 2`, and `3 ≤ d`, and `[0, 1]` return integral
  bound.

## References

* Ivan Kryven, Rik Versendaal, *Giant component in the configuration model under geometric
  constraints*, arXiv:2108.04112 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Discrete Torus Metric and Box Embeddings -/

section TorusMetric

/-- Circular Lee distance on `ZMod L`: `min (x - y).val (y - x).val`. -/
@[expose] def torusCoordDist (L : ℕ) (x y : ZMod L) : ℕ :=
  min (x - y).val (y - x).val

theorem torusCoordDist_def (L : ℕ) (x y : ZMod L) :
    torusCoordDist L x y = min (x - y).val (y - x).val := rfl

@[simp, grind =] theorem torusCoordDist_self (L : ℕ) (x : ZMod L) :
    torusCoordDist L x x = 0 := by simp [torusCoordDist_def]

theorem torusCoordDist_comm (L : ℕ) (x y : ZMod L) :
    torusCoordDist L x y = torusCoordDist L y x := by simp [torusCoordDist_def, min_comm]

theorem torusCoordDist_eq_zero_iff (L : ℕ) {x y : ZMod L} :
    torusCoordDist L x y = 0 ↔ x = y := by
  simp only [torusCoordDist_def, Nat.min_eq_zero_iff, ZMod.val_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id Eq.symm, fun h ↦ Or.inl h⟩

theorem torusCoordDist_add_right (L : ℕ) (x y z : ZMod L) :
    torusCoordDist L (x + z) (y + z) = torusCoordDist L x y := by
  simp [torusCoordDist_def, add_sub_add_right_eq_sub]

theorem torusCoordDist_add_left (L : ℕ) (x y z : ZMod L) :
    torusCoordDist L (z + x) (z + y) = torusCoordDist L x y := by
  simp [torusCoordDist_def, add_sub_add_left_eq_sub]

@[simp, grind =] theorem torusCoordDist_neg (L : ℕ) (x y : ZMod L) :
    torusCoordDist L (-x) (-y) = torusCoordDist L x y := by
  simp only [torusCoordDist_def, neg_sub_neg, min_comm]

private lemma torusCoordDist_le_natAbs_sub_val {L : ℕ} [NeZero L] (p q : ZMod L) :
    torusCoordDist L p q ≤ |(p.val : ℤ) - (q.val : ℤ)|.natAbs := by
  rw [torusCoordDist_def]
  by_cases hqp : q.val ≤ p.val
  · refine min_le_of_left_le (le_of_eq ?_)
    rw [ZMod.val_sub hqp, abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hqp))]; omega
  · push Not at hqp
    refine min_le_of_right_le (le_of_eq ?_)
    rw [ZMod.val_sub hqp.le, abs_of_neg (sub_neg.mpr (Int.ofNat_lt.mpr hqp))]; omega

/-- Triangle inequality for the circular Lee distance `torusCoordDist`. -/
theorem torusCoordDist_triangle (L : ℕ) [NeZero L] (x y z : ZMod L) :
    torusCoordDist L x z ≤ torusCoordDist L x y + torusCoordDist L y z := by
  rcases min_choice (x - y).val (y - x).val with hxy | hxy <;>
    rcases min_choice (y - z).val (z - y).val with hyz | hyz
  · simp only [torusCoordDist_def]; rw [hxy, hyz]
    refine (min_le_left _ _).trans ?_
    simpa [sub_add_sub_cancel] using ZMod.val_add_le (x - y) (y - z)
  · simp only [torusCoordDist_def]; rw [hxy, hyz]
    have h := torusCoordDist_le_natAbs_sub_val (x - y) (z - y)
    rw [torusCoordDist_def, show (x - y) - (z - y) = x - z by ring,
      show (z - y) - (x - y) = z - x by ring] at h
    refine h.trans (Int.ofNat_le.mp ?_)
    rw [Int.natCast_natAbs, abs_abs, Nat.cast_add]
    exact (abs_sub ((x - y).val : ℤ) ((z - y).val : ℤ)).trans_eq (by simp only [Int.abs_natCast])
  · simp only [torusCoordDist_def]; rw [hxy, hyz]
    have h := torusCoordDist_le_natAbs_sub_val (y - z) (y - x)
    rw [torusCoordDist_def, show (y - z) - (y - x) = x - z by ring,
      show (y - x) - (y - z) = z - x by ring] at h
    refine h.trans (Int.ofNat_le.mp ?_)
    rw [Int.natCast_natAbs, abs_abs, Nat.cast_add, add_comm]
    exact (abs_sub ((y - z).val : ℤ) ((y - x).val : ℤ)).trans_eq (by simp only [Int.abs_natCast])
  · simp only [torusCoordDist_def]; rw [hxy, hyz]
    refine (min_le_right _ _).trans ?_
    simpa [sub_add_sub_cancel, add_comm] using ZMod.val_add_le (z - y) (y - x)

/-- $\ell_1$ Lee distance on the discrete $d$-dimensional torus `Fin d → ZMod L`. -/
@[expose] def torusLeeDist {d L : ℕ} (x y : Fin d → ZMod L) : ℕ :=
  ∑ i : Fin d, torusCoordDist L (x i) (y i)

theorem torusLeeDist_def {d L : ℕ} (x y : Fin d → ZMod L) :
    torusLeeDist x y = ∑ i : Fin d, torusCoordDist L (x i) (y i) := rfl

@[simp, grind =] theorem torusDist_self {d L : ℕ} (x : Fin d → ZMod L) :
    torusLeeDist x x = 0 := by simp [torusLeeDist_def]

theorem torusDist_comm {d L : ℕ} (x y : Fin d → ZMod L) :
    torusLeeDist x y = torusLeeDist y x :=
  Finset.sum_congr rfl fun i _ ↦ torusCoordDist_comm L (x i) (y i)

theorem torusDist_eq_zero_iff {d L : ℕ} {x y : Fin d → ZMod L} :
    torusLeeDist x y = 0 ↔ x = y := by
  simp only [torusLeeDist_def, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    torusCoordDist_eq_zero_iff, funext_iff]

theorem torusDist_add_right {d L : ℕ} (x y z : Fin d → ZMod L) :
    torusLeeDist (x + z) (y + z) = torusLeeDist x y :=
  Finset.sum_congr rfl fun i _ ↦ torusCoordDist_add_right L (x i) (y i) (z i)

theorem torusDist_add_left {d L : ℕ} (x y z : Fin d → ZMod L) :
    torusLeeDist (z + x) (z + y) = torusLeeDist x y :=
  Finset.sum_congr rfl fun i _ ↦ torusCoordDist_add_left L (x i) (y i) (z i)

theorem torusDist_eq_zero_sub {d L : ℕ} (x y : Fin d → ZMod L) :
    torusLeeDist x y = torusLeeDist 0 (y - x) := by
  simpa [sub_eq_add_neg] using (torusDist_add_right x y (-x)).symm

/-- Triangle inequality for the discrete torus $\ell_1$ metric `torusLeeDist`. -/
theorem torusDist_triangle {d L : ℕ} [NeZero L] (x y z : Fin d → ZMod L) :
    torusLeeDist x z ≤ torusLeeDist x y + torusLeeDist y z := by
  simp only [torusLeeDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ torusCoordDist_triangle L (x i) (y i) (z i)

/-- Closed $\ell_1$ ball of radius `m` centered at `x` in `Fin d → ZMod L`. -/
@[expose] def torusBall {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) (m : ℕ) :
    Finset (Fin d → ZMod L) :=
  Finset.univ.filter (fun y ↦ torusLeeDist x y ≤ m)

theorem torusBall_def {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) (m : ℕ) :
    torusBall x m = Finset.univ.filter (fun y ↦ torusLeeDist x y ≤ m) := rfl

@[simp, grind =] theorem mem_torusBall {d L : ℕ} [NeZero L] {x y : Fin d → ZMod L} {m : ℕ} :
    y ∈ torusBall x m ↔ torusLeeDist x y ≤ m := by
  simp [torusBall_def]

/-- Cardinality of a radius-`m` closed $\ell_1$ ball on `(ZMod L)^d` is at most
`(2 * m + 1) ^ d`. -/
theorem torusBall_card_le {d L : ℕ} [NeZero L] (x : Fin d → ZMod L) (m : ℕ) :
    (torusBall x m).card ≤ (2 * m + 1) ^ d := by
  classical
  let S₁ : Finset (ZMod L) := (Finset.Icc (-(m : ℤ)) m).image (Int.cast : ℤ → ZMod L)
  let box : Finset (Fin d → ZMod L) :=
    (Fintype.piFinset (fun _ : Fin d ↦ S₁)).image (fun z ↦ x + z)
  have hsub : torusBall x m ⊆ box := by
    intro y hy
    rw [mem_torusBall, torusDist_eq_zero_sub] at hy
    refine Finset.mem_image.mpr ⟨y - x, Fintype.mem_piFinset.mpr fun i ↦ ?_, add_sub_cancel x y⟩
    have hcoord : torusCoordDist L 0 (y i - x i) ≤ m :=
      (Finset.single_le_sum (f := fun j ↦ torusCoordDist L 0 ((y - x) j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hy
    rw [torusCoordDist_def, zero_sub, sub_zero] at hcoord
    refine Finset.mem_image.mpr ?_
    rcases min_choice (-(y i - x i)).val (y i - x i).val with h | h
    · refine ⟨-(((-(y i - x i)).val : ℤ)), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · refine ⟨((y i - x i).val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine Nat.pow_le_pow_left (Finset.card_image_le.trans ?_) d
  rw [Int.card_Icc]; omega

/-- Canonical reduction map from the integer lattice `Fin d → ℤ` to `Fin d → ZMod L`. -/
@[expose] def intToTorus {d L : ℕ} (u : Fin d → ℤ) : Fin d → ZMod L := fun i ↦ (u i : ZMod L)

theorem intToTorus_def {d L : ℕ} (u : Fin d → ℤ) :
    intToTorus (L := L) u = fun i ↦ (u i : ZMod L) := rfl

@[simp, grind =] theorem intToTorus_apply {d L : ℕ} (u : Fin d → ℤ) (i : Fin d) :
    intToTorus (L := L) u i = (u i : ZMod L) := rfl

private lemma int_cast_zmod_eq_iff_of_abs_le {L m : ℕ} [NeZero L] {a b : ℤ}
    (ha : |a| ≤ (m : ℤ)) (hb : |b| ≤ (m : ℤ)) (hm : 2 * m + 1 ≤ L)
    (heq : (a : ZMod L) = (b : ZMod L)) : a = b := by
  have hdvd : (L : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp heq
  have hab : |b - a| < (L : ℤ) := by have := abs_sub b a; omega
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ |k| := Int.one_le_abs hne
    have hL0 : (0 : ℤ) < L := Int.natCast_pos.mpr (NeZero.pos L)
    have : (L : ℤ) ≤ |b - a| := by rw [hk, abs_mul, abs_of_pos hL0]; nlinarith
    omega
  rw [hk0, mul_zero] at hk; omega

/-- `intToTorus` is injective on the $\ell_\infty$ box `{u | ∀ i, |u i| ≤ m}` when
`2 * m + 1 ≤ L`. -/
theorem injOn_intToTorus_box {d L : ℕ} [NeZero L] (m : ℕ) (hm : 2 * m + 1 ≤ L) :
    Set.InjOn (intToTorus (d := d) (L := L)) {u | ∀ i, |u i| ≤ (m : ℤ)} := by
  intro u hu v hv huv; ext i
  exact int_cast_zmod_eq_iff_of_abs_le (hu i) (hv i) hm (congr_fun huv i)

/-- `intToTorus` is injective on the $\ell_1$ ball `{u | ∑ i, |u i| ≤ m}` when `2 * m + 1 ≤ L`.
-/
theorem injOn_intToTorus_l1Ball {d L : ℕ} [NeZero L] (m : ℕ) (hm : 2 * m + 1 ≤ L) :
    Set.InjOn (intToTorus (d := d) (L := L)) {u | ∑ i : Fin d, |u i| ≤ (m : ℤ)} := by
  intro u hu v hv huv
  have hu' : ∑ i : Fin d, |u i| ≤ (m : ℤ) := hu
  have hv' : ∑ i : Fin d, |v i| ≤ (m : ℤ) := hv
  exact injOn_intToTorus_box m hm
    (fun i ↦ (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hu')
    (fun i ↦ (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hv') huv

private lemma torusCoordDist_intCast_zero {L m : ℕ} [NeZero L] {k : ℤ}
    (hk : |k| ≤ (m : ℤ)) (hm : 2 * m + 1 ≤ L) :
    torusCoordDist L (k : ZMod L) 0 = k.natAbs := by
  rw [torusCoordDist_def, sub_zero, zero_sub]
  have hkabs : k.natAbs ≤ m := by
    have : (k.natAbs : ℤ) ≤ m := by rw [← Int.abs_eq_natAbs]; exact hk
    omega
  have hkL : k.natAbs < L := by omega
  rcases Int.natAbs_eq k with hpos | hneg
  · have hval : (k : ZMod L).val = k.natAbs := by
      conv_lhs => rw [hpos, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkL]
    rw [hval]; by_cases hk0 : k.natAbs = 0
    · simp [hk0]
    · have hnegval : (-(k : ZMod L)).val = L - k.natAbs := by
        rw [ZMod.neg_val', hval, Nat.mod_eq_of_lt (by omega)]
      rw [hnegval]; exact min_eq_left (by omega)
  · have hnegk : -k = (k.natAbs : ℤ) := by omega
    have hnegval : (-(k : ZMod L)).val = k.natAbs := by
      rw [← Int.cast_neg, hnegk, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkL]
    rw [hnegval]; by_cases hk0 : k.natAbs = 0
    · simp [hk0]
    · have hval : (k : ZMod L).val = L - k.natAbs := by
        have hkk : (k : ZMod L) = -((k.natAbs : ℕ) : ZMod L) := by
          rw [← Int.cast_natCast, ← Int.cast_neg, ← hneg]
        rw [hkk, ZMod.neg_val', ZMod.val_natCast, Nat.mod_eq_of_lt hkL, Nat.mod_eq_of_lt (by omega)]
      rw [hval]; exact min_eq_right (by omega)

/-- `intToTorus` preserves $\ell_1$ distance whenever coordinate differences are bounded by `m` and
`2 * m + 1 ≤ L`. -/
theorem torusDist_intToTorus_eq {d L : ℕ} [NeZero L] {m : ℕ} (hm : 2 * m + 1 ≤ L)
    {u v : Fin d → ℤ} (huv : ∀ i, |u i - v i| ≤ (m : ℤ)) :
    torusLeeDist (intToTorus (L := L) u) (intToTorus (L := L) v) =
      ∑ i : Fin d, (u i - v i).natAbs := by
  simp only [torusLeeDist_def, intToTorus_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiff : torusCoordDist L (u i : ZMod L) (v i : ZMod L) =
      torusCoordDist L ((u i - v i : ℤ) : ZMod L) 0 := by
    have h := (torusCoordDist_add_right L (u i : ZMod L) (v i : ZMod L) (-(v i : ZMod L))).symm
    simpa [sub_eq_add_neg, Int.cast_sub] using h
  rw [hdiff, torusCoordDist_intCast_zero (huv i) hm]

end TorusMetric

/-! ### 2. Continuous-Time SRW Generator and Semigroup on the Discrete Torus -/

section TorusGenerator

/-- Nearest-neighbor transition rate kernel on `ZMod L`, backed canonically by
`ProbabilityTheory.torusStepRate1D`. -/
@[expose] def torus1DRate (L : ℕ) (r : ℝ) (u v : ZMod L) : ℝ :=
  torusStepRate1D L r u v

/-- Bridge between `torus1DRate` and `torusStepRate1D`. -/
theorem torus1DRate_eq_torusStepRate1D (L : ℕ) (r : ℝ) (u v : ZMod L) :
    torus1DRate L r u v = torusStepRate1D L r u v := rfl

theorem torus1DRate_def (L : ℕ) (r : ℝ) (u v : ZMod L) :
    torus1DRate L r u v = (if v = u + 1 then r else 0) + (if v = u - 1 then r else 0) := rfl

theorem torus1DRate_nonneg {L : ℕ} {r : ℝ} (hr : 0 ≤ r) (u v : ZMod L) :
    0 ≤ torus1DRate L r u v := torusStepRate1D_nonneg hr u v

theorem torus1DRate_symm (L : ℕ) (r : ℝ) (u v : ZMod L) :
    torus1DRate L r u v = torus1DRate L r v u := torusStepRate1D_symm L r u v

/-- Continuous-time 1D simple symmetric random walk Markov generator on `ZMod L` with edge rate
`r`. -/
@[expose] def torus1DSrwGen (L : ℕ) [NeZero L] (r : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  stdRateMatrix (torus1DRate L r)

theorem torus1DSrwGen_def (L : ℕ) [NeZero L] (r : ℝ) :
    torus1DSrwGen L r = stdRateMatrix (torus1DRate L r) := rfl

/-- Bridge relating `torus1DSrwGen` to the negated canonical graph Laplacian matrix
`-graphLapMatrix (torusStepRate1D L r)`. -/
theorem torus1DSrwGen_eq_neg_graphLapMatrix (L : ℕ) [NeZero L] (r : ℝ) :
    torus1DSrwGen L r = -graphLapMatrix (torusStepRate1D L r) := by
  ext u v
  rw [Matrix.neg_apply, torus1DSrwGen_def]
  change stdRateMatrix (torusStepRate1D L r) u v = -graphLapMatrix (torusStepRate1D L r) u v
  by_cases huv : u = v
  · subst huv; rw [stdRateMatrix_diag, graphLapMatrix_diag]
  · rw [stdRateMatrix_of_ne _ huv, graphLapMatrix_of_ne _ huv, neg_neg]

theorem isMarkovGenerator_torus1DSrwGen (L : ℕ) [NeZero L] {r : ℝ} (hr : 0 ≤ r) :
    (torus1DSrwGen L r).IsMarkovGenerator :=
  isMarkovGenerator_stdRateMatrix (torus1DRate_nonneg hr)

theorem torus1DSrwGen_mulVec (L : ℕ) [NeZero L] (r : ℝ) (f : ZMod L → ℝ) (u : ZMod L) :
    (torus1DSrwGen L r *ᵥ f) u = r * (f (u + 1) + f (u - 1) - 2 * f u) := by
  rw [Matrix.mulVec, dotProduct, torus1DSrwGen_def]
  simp_rw [stdRateMatrix_apply, add_mul, Finset.sum_add_distrib]
  have hpos : ∑ v : ZMod L, torus1DRate L r u v * f v = r * f (u + 1) + r * f (u - 1) := by
    simp only [torus1DRate_def, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hneg : ∑ v : ZMod L, qNeg (torus1DRate L r) u v * f v = -(2 * r) * f u := by
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [qNeg_of_ne _ hvu.symm]) (by simp),
      qNeg_diag, negOutRate_def]
    have hsum : ∑ v : ZMod L, torus1DRate L r u v = 2 * r := by
      simp only [torus1DRate_def, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]; ring
    rw [hsum]
  rw [hpos, hneg]; ring

theorem torus1DSrwGen_transpose (L : ℕ) [NeZero L] (r : ℝ) :
    (torus1DSrwGen L r)ᵀ = torus1DSrwGen L r := by
  ext u v; rw [Matrix.transpose_apply, torus1DSrwGen_def]
  by_cases huv : u = v
  · subst huv; rfl
  · rw [stdRateMatrix_of_ne _ (Ne.symm huv), stdRateMatrix_of_ne _ huv, torus1DRate_symm]

/-- Continuous-time $d$-dimensional simple symmetric random walk Markov generator on
`Fin d → ZMod L` with edge rate `r`. -/
@[expose] def torusSrwGen (d L : ℕ) [NeZero L] (r : ℝ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℝ :=
  productGenerator (fun _ : Fin d ↦ torus1DSrwGen L r)

theorem torusSrwGen_def (d L : ℕ) [NeZero L] (r : ℝ) :
    torusSrwGen d L r = productGenerator (fun _ : Fin d ↦ torus1DSrwGen L r) := rfl

theorem isMarkovGenerator_torusSrwGen (d L : ℕ) [NeZero L] {r : ℝ} (hr : 0 ≤ r) :
    (torusSrwGen d L r).IsMarkovGenerator :=
  isMarkovGenerator_productGenerator fun _ ↦ isMarkovGenerator_torus1DSrwGen L hr

/-- Continuous-time 1D torus SRW transition probability from `u` to `v` at time `t` with edge
rate `r`, backed canonically by `ProbabilityTheory.discreteTorusSrwKernel1D`. -/
@[expose] noncomputable def torus1DSrwProb (L : ℕ) [NeZero L] (r t : ℝ) (u v : ZMod L) : ℝ :=
  discreteTorusSrwKernel1D L r t u v

/-- Bridge between `torus1DSrwProb` and `discreteTorusSrwKernel1D`. -/
theorem torus1DSrwProb_eq_discreteTorusSrwKernel1D (L : ℕ) [NeZero L] (r t : ℝ) (u v : ZMod L) :
    torus1DSrwProb L r t u v = discreteTorusSrwKernel1D L r t u v := rfl

theorem torus1DSrwProb_def (L : ℕ) [NeZero L] (r t : ℝ) (u v : ZMod L) :
    torus1DSrwProb L r t u v = NormedSpace.exp (t • torus1DSrwGen L r) u v := by
  rw [torus1DSrwProb_eq_discreteTorusSrwKernel1D, discreteTorusSrwKernel1D_def,
    heatKernelMatrix_def, torus1DSrwGen_eq_neg_graphLapMatrix, neg_smul, smul_neg]

/-- Continuous-time $d$-dimensional torus SRW transition probability from `u` to `v` at time `t`
with edge rate `r`, backed canonically by `ProbabilityTheory.discreteTorusSrwKernel`. -/
@[expose] noncomputable def torusSrwProb (d L : ℕ) [NeZero L] (r t : ℝ)
    (u v : Fin d → ZMod L) : ℝ :=
  discreteTorusSrwKernel d L r t u v

/-- Bridge between `torusSrwProb` and `discreteTorusSrwKernel`. -/
theorem torusSrwProb_eq_discreteTorusSrwKernel (d L : ℕ) [NeZero L] (r t : ℝ)
    (u v : Fin d → ZMod L) :
    torusSrwProb d L r t u v = discreteTorusSrwKernel d L r t u v := rfl

/-- Bridge between `torusSrwProb` and `heatKernelMatrix (torusSrwRate d L)` for `3 ≤ L`. -/
theorem torusSrwProb_eq_heatKernelMatrix_torusSrwRate {d L : ℕ} [NeZero L] (hL : 3 ≤ L) (r t : ℝ)
    (u v : Fin d → ZMod L) :
    torusSrwProb d L r t u v = heatKernelMatrix (torusSrwRate d L) (2 * r * t) u v :=
  discreteTorusSrwKernel_eq_heatKernelMatrix_torusSrwRate hL r t u v

/-- Coordinate factorization of the $d$-dimensional torus SRW transition kernel. -/
theorem torusSrwProb_eq_prod (d L : ℕ) [NeZero L] (r t : ℝ) (u v : Fin d → ZMod L) :
    torusSrwProb d L r t u v = ∏ i : Fin d, torus1DSrwProb L r t (u i) (v i) :=
  discreteTorusSrwKernel_eq_prod d L r t u v

theorem torusSrwProb_def (d L : ℕ) [NeZero L] (r t : ℝ) (u v : Fin d → ZMod L) :
    torusSrwProb d L r t u v = NormedSpace.exp (t • torusSrwGen d L r) u v := by
  rw [torusSrwProb_eq_prod]
  simp_rw [torus1DSrwProb_def]
  exact (exp_smul_productGenerator (fun _ : Fin d ↦ torus1DSrwGen L r) t u v).symm

theorem isProbDist_torus1DSrwProb (L : ℕ) [NeZero L] {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (u : ZMod L) : IsProbDist (torus1DSrwProb L r t u) :=
  isProbDist_discreteTorusSrwKernel1D hr ht u

theorem isStochasticMatrix_torus1DSrwProb (L : ℕ) [NeZero L] {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    IsStochasticMatrix (torus1DSrwProb L r t) :=
  ⟨fun u v ↦ (isProbDist_torus1DSrwProb L hr ht u).nonneg v,
    fun u ↦ (isProbDist_torus1DSrwProb L hr ht u).sum_eq_one⟩

theorem isProbDist_torusSrwProb (d L : ℕ) [NeZero L] {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (u : Fin d → ZMod L) : IsProbDist (torusSrwProb d L r t u) :=
  isProbDist_discreteTorusSrwKernel hr ht u

theorem isStochasticMatrix_torusSrwProb (d L : ℕ) [NeZero L] {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    IsStochasticMatrix (torusSrwProb d L r t) :=
  ⟨fun u v ↦ (isProbDist_torusSrwProb d L hr ht u).nonneg v,
    fun u ↦ (isProbDist_torusSrwProb d L hr ht u).sum_eq_one⟩

theorem torus1DSrwProb_nonneg (L : ℕ) [NeZero L] {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (u v : ZMod L) : 0 ≤ torus1DSrwProb L r t u v :=
  discreteTorusSrwKernel1D_nonneg hr ht u v

theorem torusSrwProb_nonneg (d L : ℕ) [NeZero L] {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (u v : Fin d → ZMod L) : 0 ≤ torusSrwProb d L r t u v :=
  discreteTorusSrwKernel_nonneg hr ht u v

theorem torus1DSrwProb_symm (L : ℕ) [NeZero L] (r t : ℝ) (u v : ZMod L) :
    torus1DSrwProb L r t u v = torus1DSrwProb L r t v u :=
  discreteTorusSrwKernel1D_symm r t u v

theorem torusSrwProb_symm (d L : ℕ) [NeZero L] (r t : ℝ) (u v : Fin d → ZMod L) :
    torusSrwProb d L r t u v = torusSrwProb d L r t v u :=
  discreteTorusSrwKernel_symm r t u v

end TorusGenerator

/-! ### 3. Discrete Fourier Diagonalization and Local Limit Bounds -/

section FourierLocalLimit

/-- Discrete Fourier cosine diagonalization of the 1D continuous-time torus SRW transition
probability for all `[NeZero L]`, `r`, and `t`. -/
theorem torus1DSrwProb_eq_sum_cos (L : ℕ) [NeZero L] (r t : ℝ) (u v : ZMod L) :
    torus1DSrwProb L r t u v = (1 / (L : ℝ)) *
      ∑ k : Fin L, Real.exp (-2 * r * t * (1 - Real.cos (2 * Real.pi * (k : ℝ) / L))) *
        Real.cos (2 * Real.pi * (k : ℝ) * ((v - u).val : ℝ) / L) :=
  discreteTorusSrwKernel1D_eq_sum_cos L r t u v

/-- The 1D torus SRW Fourier kernel is maximized on the diagonal `u = v = 0` for all `r, t : ℝ`. -/
theorem torus1DSrwProb_le_diag (L : ℕ) [NeZero L] (r t : ℝ)
    (u v : ZMod L) : torus1DSrwProb L r t u v ≤ torus1DSrwProb L r t 0 0 := by
  rw [torus1DSrwProb_eq_sum_cos, torus1DSrwProb_eq_sum_cos]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  simpa using mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)

private lemma one_sub_cos_eq_two_sin_sq (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h; linarith

private lemma one_sub_cos_ge_of_le_pi {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hsin := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have hsq : (2 / Real.pi * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [one_sub_cos_eq_two_sin_sq]; linarith [show 2 / Real.pi ^ 2 * θ ^ 2 =
    2 * (2 / Real.pi * (θ / 2)) ^ 2 by ring]

private lemma sum_fin_erase_zero_min_le (L : ℕ) [NeZero L] (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ k ∈ (Finset.univ : Finset (Fin L)).erase 0, f (min k.val (L - k.val)) ≤
      2 * ∑ m ∈ Finset.Icc 1 (L / 2), f m := by
  classical
  let g₁ : ℕ → Fin L := fun m ↦ ⟨m % L, Nat.mod_lt m (NeZero.pos L)⟩
  let g₂ : ℕ → Fin L := fun m ↦ ⟨(L - m) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  let A₁ := (Finset.Icc 1 (L / 2)).image g₁
  let A₂ := (Finset.Icc 1 (L / 2)).image g₂
  have hsub : (Finset.univ : Finset (Fin L)).erase 0 ⊆ A₁ ∪ A₂ := by
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkval : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    have hklt : k.val < L := k.isLt
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hhalf : k.val ≤ L / 2
    · left; exact ⟨k.val, Finset.mem_Icc.mpr ⟨hkval, hhalf⟩, Fin.ext (Nat.mod_eq_of_lt hklt)⟩
    · right; refine ⟨L - k.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
      simp [g₂, show L - (L - k.val) = k.val by omega, Nat.mod_eq_of_lt hklt]
  have hval₁ (m : ℕ) (hm : m ∈ Finset.Icc 1 (L / 2)) :
      min (g₁ m).val (L - (g₁ m).val) = m := by
    have := Finset.mem_Icc.mp hm; simp [g₁, Nat.mod_eq_of_lt (by omega : m < L)]; omega
  have hval₂ (m : ℕ) (hm : m ∈ Finset.Icc 1 (L / 2)) :
      min (g₂ m).val (L - (g₂ m).val) = m := by
    have := Finset.mem_Icc.mp hm; simp [g₂, Nat.mod_eq_of_lt (by omega : L - m < L)]; omega
  have hunion : ∑ k ∈ A₁ ∪ A₂, f (min k.val (L - k.val)) ≤
      (∑ k ∈ A₁, f (min k.val (L - k.val))) + (∑ k ∈ A₂, f (min k.val (L - k.val))) := by
    linarith [Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := fun k ↦ f (min k.val (L - k.val))),
      Finset.sum_nonneg (s := A₁ ∩ A₂) fun k _ ↦ hf (min k.val (L - k.val))]
  calc ∑ k ∈ (Finset.univ : Finset (Fin L)).erase 0, f (min k.val (L - k.val))
      ≤ ∑ k ∈ A₁ ∪ A₂, f (min k.val (L - k.val)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    _ ≤ (∑ k ∈ A₁, f (min k.val (L - k.val))) + (∑ k ∈ A₂, f (min k.val (L - k.val))) := hunion
    _ ≤ (∑ m ∈ Finset.Icc 1 (L / 2), f (min (g₁ m).val (L - (g₁ m).val))) +
          (∑ m ∈ Finset.Icc 1 (L / 2), f (min (g₂ m).val (L - (g₂ m).val))) :=
        add_le_add (Finset.sum_image_le_of_nonneg fun _ _ ↦ hf _)
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ hf _)
    _ = 2 * ∑ m ∈ Finset.Icc 1 (L / 2), f m := by
        rw [Finset.sum_congr rfl fun m hm ↦ congrArg f (hval₁ m hm),
          Finset.sum_congr rfl fun m hm ↦ congrArg f (hval₂ m hm), two_mul]

private lemma sum_exp_sq_le_integral_gaussian {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, Real.exp (-a * (m : ℝ) ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-a * x ^ 2) := by fun_prop
  have hint_fn (k : ℕ) :
      Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-a * x ^ 2) := by
    have hle : ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-a * x ^ 2) :=
      intervalIntegral.integral_mono_on (by push_cast; linarith)
        (intervalIntegrable_const (c := Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2)))
        (hcont.intervalIntegrable _ _) fun x hx ↦ Real.exp_le_exp.mpr (by
          have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) k, hx.1]
          have hx2 : x ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [hx0, hx.2]
          nlinarith)
    simpa [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one] using hle
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, Real.exp (-a * (m : ℝ) ^ 2) ≤
      ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm 1 _]
    calc ∑ k ∈ Finset.range N, Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-a * x ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hint_fn k
      _ = ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2) := by
          simpa using intervalIntegral.sum_integral_adjacent_intervals
            (f := fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (a := fun k : ℕ ↦ (k : ℝ))
            fun k _ ↦ hcont.intervalIntegrable _ _
  have hIoi : ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq ha).integrableOn
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.1)
  exact hsum_le.trans (hIoi.trans_eq (integral_gaussian_Ioi a))

/-- **Local limit upper bound (`lm:7`)** for the 1D continuous-time torus SRW: for `1 ≤ L`,
`0 < r`, and `0 < t`,
`torus1DSrwProb L r t u v ≤ (1 / L) * (1 + √π / (2 * √((r / L^2) * t)))`. -/
theorem torus1DSrwProb_le_localLimit {L : ℕ} [NeZero L] {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (u v : ZMod L) :
    torus1DSrwProb L r t u v ≤
      (1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt ((r / (L : ℝ) ^ 2) * t))) := by
  refine (torus1DSrwProb_le_diag L r t u v).trans ?_
  rw [torus1DSrwProb_eq_sum_cos]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin L))]
  have hterm0 : Real.exp (-2 * r * t * (1 - Real.cos (2 * Real.pi * ((0 : Fin L) : ℝ) / L))) *
      Real.cos (2 * Real.pi * ((0 : Fin L) : ℝ) * ((0 - 0 : ZMod L).val : ℝ) / L) = 1 := by simp
  rw [hterm0]; gcongr
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  set a : ℝ := (r / (L : ℝ) ^ 2) * t
  have ha : 0 < a := mul_pos (div_pos hr (sq_pos_of_pos hLpos)) ht
  have hcos_pt (k : Fin L) :
      Real.exp (-2 * r * t * (1 - Real.cos (2 * Real.pi * (k : ℝ) / L))) *
          Real.cos (2 * Real.pi * (k : ℝ) * ((0 - 0 : ZMod L).val : ℝ) / L) ≤
        Real.exp (-16 * a * ((min k.val (L - k.val) : ℕ) : ℝ) ^ 2) := by
    simp only [sub_self, ZMod.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero,
      mul_one]
    refine Real.exp_le_exp.mpr ?_
    set m : ℕ := min k.val (L - k.val)
    have hcos_symm :
        Real.cos (2 * Real.pi * (k : ℝ) / L) = Real.cos (2 * Real.pi * (m : ℝ) / L) := by
      dsimp only [m]
      rcases min_choice k.val (L - k.val) with hm | hm <;> rw [hm]
      rw [Nat.cast_sub k.isLt.le, show 2 * Real.pi * ((L : ℝ) - (k : ℝ)) / L =
        2 * Real.pi - 2 * Real.pi * (k : ℝ) / L by field_simp, Real.cos_two_pi_sub]
    rw [hcos_symm]
    have hm_le : 2 * Real.pi * (m : ℝ) / L ≤ Real.pi := by
      rw [div_le_iff₀ hLpos]
      have : 2 * (m : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * m ≤ L)
      nlinarith [Real.pi_pos]
    have h1cos := one_sub_cos_ge_of_le_pi (by positivity) hm_le
    have hbd : 8 * (m : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * (m : ℝ) / L) := by
      calc 8 * (m : ℝ) ^ 2 / (L : ℝ) ^ 2
          = 2 / Real.pi ^ 2 * (2 * Real.pi * (m : ℝ) / L) ^ 2 := by
            field_simp [Real.pi_ne_zero]; ring
        _ ≤ 1 - Real.cos (2 * Real.pi * (m : ℝ) / L) := h1cos
    calc -2 * r * t * (1 - Real.cos (2 * Real.pi * (m : ℝ) / L))
        ≤ -2 * r * t * (8 * (m : ℝ) ^ 2 / (L : ℝ) ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ 2 * r * t)]
      _ = -16 * a * (m : ℝ) ^ 2 := by simp only [a]; field_simp; ring
  calc ∑ k ∈ (Finset.univ : Finset (Fin L)).erase 0,
        Real.exp (-2 * r * t * (1 - Real.cos (2 * Real.pi * (k : ℝ) / L))) *
          Real.cos (2 * Real.pi * (k : ℝ) * ((0 - 0 : ZMod L).val : ℝ) / L)
      ≤ ∑ k ∈ (Finset.univ : Finset (Fin L)).erase 0,
          Real.exp (-16 * a * ((min k.val (L - k.val) : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hcos_pt k
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 (L / 2), Real.exp (-16 * a * (m : ℝ) ^ 2) :=
        sum_fin_erase_zero_min_le L (fun m ↦ Real.exp (-16 * a * (m : ℝ) ^ 2))
          fun _ ↦ Real.exp_nonneg _
    _ ≤ 2 * (Real.sqrt (Real.pi / (16 * a)) / 2) :=
        mul_le_mul_of_nonneg_left (by simpa [neg_mul] using
          sum_exp_sq_le_integral_gaussian (by positivity : 0 < 16 * a) (L / 2)) (by norm_num)
    _ ≤ Real.sqrt Real.pi / (2 * Real.sqrt a) := by
        have h16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
          Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
          (by linarith [Real.sqrt_pos.mpr ha])

/-- Local limit lower bound on the diagonal for `contSrw1D` via `1 - cos θ ≤ θ ^ 2 / 2`: for
every `s > 0`, `(Real.exp (-1 / 2) / Real.pi) / Real.sqrt (max 1 s) ≤ contSrw1D s 0`. -/
theorem contSrw1D_self_lower {s : ℝ} (hs : 0 < s) :
    (Real.exp (-1 / 2) / Real.pi) / Real.sqrt (max 1 s) ≤ TauCeti.Probability.contSrw1D s 0 := by
  rw [TauCeti.Probability.contSrw1D_def]
  let δ : ℝ := 1 / Real.sqrt (max 1 s)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_pi : δ ≤ Real.pi :=
    ((div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr (le_max_left 1 s))).trans
      (by linarith [Real.two_le_pi])
  have hcont : Continuous fun θ : ℝ ↦ Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ) :=
    by fun_prop
  have hmono : ∫ θ in (-δ)..δ, Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ) ≤
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hintIoc : IntegrableOn
        (fun θ : ℝ ↦ Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ))
        (Set.Ioc (-Real.pi) Real.pi) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    exact setIntegral_mono_set hintIoc (ae_of_all _ fun θ ↦ by simp [Real.exp_nonneg])
      (Eventually.of_forall fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have hlow_on : ∫ _ in (-δ)..δ, Real.exp (-1 / 2) ≤
      ∫ θ in (-δ)..δ, Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun θ hθ ↦ ?_
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    refine Real.exp_le_exp.mpr ?_
    have h1cos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      rw [one_sub_cos_eq_two_sin_sq]; linarith [Real.sin_sq_le_sq (x := θ / 2)]
    have hθ2 : θ ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hδ_pos]; exact abs_le.mpr hθ)
    have hsδ : s * δ ^ 2 ≤ 1 := by
      simp only [δ, div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ max 1 s)]
      rw [mul_div_assoc', mul_one, div_le_one (by positivity)]; exact le_max_right 1 s
    nlinarith
  have hconst_int : ∫ _ in (-δ)..δ, Real.exp (-1 / 2) = (2 * δ) * Real.exp (-1 / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc (Real.exp (-1 / 2) / Real.pi) / Real.sqrt (max 1 s)
      = (2 * Real.pi)⁻¹ * ((2 * δ) * Real.exp (-1 / 2)) := by
        simp only [δ]; field_simp [Real.pi_ne_zero]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ) :=
        mul_le_mul_of_nonneg_left (hconst_int ▸ hlow_on.trans hmono) (by positivity)

/-- For `1 ≤ s`, `contSrw1D s 0 ≥ (Real.exp (-1 / 2) / Real.pi) / Real.sqrt s`. -/
theorem contSrw1D_self_lower_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    (Real.exp (-1 / 2) / Real.pi) / Real.sqrt s ≤ TauCeti.Probability.contSrw1D s 0 := by
  have h := contSrw1D_self_lower (s := s) (by linarith)
  rwa [max_eq_right hs] at h

/-- Local limit upper bound for `contSrw1D`: `contSrw1D s k ≤ Real.sqrt (Real.pi / 8) / Real.sqrt s`
for all `0 < s` and `k : ℤ`. -/
theorem contSrw1D_le_localLimit {s : ℝ} (hs : 0 < s) (k : ℤ) :
    TauCeti.Probability.contSrw1D s k ≤ Real.sqrt (Real.pi / 8) / Real.sqrt s := by
  have hc1 : Continuous fun θ : ℝ ↦ Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((k : ℝ) * θ) :=
    by fun_prop
  have hc0 : Continuous fun θ : ℝ ↦ Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ) :=
    by fun_prop
  have hcg : Continuous fun θ : ℝ ↦ Real.exp (-(2 * s / Real.pi ^ 2) * θ ^ 2) := by fun_prop
  have hdiag : TauCeti.Probability.contSrw1D s k ≤ TauCeti.Probability.contSrw1D s 0 := by
    rw [TauCeti.Probability.contSrw1D_def, TauCeti.Probability.contSrw1D_def]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on
      (by linarith [Real.pi_pos]) (hc1.intervalIntegrable _ _) (hc0.intervalIntegrable _ _)
      fun θ _ ↦ ?_) (by positivity)
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)
  refine hdiag.trans ?_; rw [TauCeti.Probability.contSrw1D_def]
  have hle_on : ∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ) ≤
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * s / Real.pi ^ 2) * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hc0.intervalIntegrable _ _) (hcg.intervalIntegrable _ _) fun θ hθ ↦ ?_
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
    refine Real.exp_le_exp.mpr ?_
    have h1cos : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
      simpa [sq_abs, Real.cos_abs] using one_sub_cos_ge_of_le_pi (abs_nonneg θ) (abs_le.mpr hθ)
    linarith [mul_le_mul_of_nonneg_left h1cos hs.le,
      show s * (2 / Real.pi ^ 2 * θ ^ 2) = (2 * s / Real.pi ^ 2) * θ ^ 2 by ring]
  have hbound : ∫ θ in (-Real.pi)..Real.pi, Real.exp (-(2 * s / Real.pi ^ 2) * θ ^ 2) ≤
      Real.sqrt (Real.pi / (2 * s / Real.pi ^ 2)) := by
    rw [← integral_gaussian (2 * s / Real.pi ^ 2),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  calc (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (-s * (1 - Real.cos θ)) * Real.cos ((0 : ℤ) * θ)
      ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (2 * s / Real.pi ^ 2)) :=
        mul_le_mul_of_nonneg_left (hle_on.trans hbound) (by positivity)
    _ = Real.sqrt (Real.pi / 8) / Real.sqrt s := by
        rw [show Real.pi / (2 * s / Real.pi ^ 2) = Real.pi ^ 2 * (Real.pi / (2 * s)) by
            field_simp [Real.pi_ne_zero],
          Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
          Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_div Real.pi_pos.le, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [Real.pi_ne_zero]

/-- Monotonicity in spatial distance of `contSrw1D`: `contSrw1D t (k + 1) ≤ contSrw1D t k` for all
`0 ≤ t` and `k : ℕ`. -/
theorem contSrw1D_antitone_nat {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    TauCeti.Probability.contSrw1D t ((k + 1 : ℕ) : ℤ) ≤ TauCeti.Probability.contSrw1D t k :=
  PaperLib.Probability.contSrw1D_antitone_nat ht (Nat.le_succ k)

end FourierLocalLimit

/-! ### 4. Integral Anticoncentration for Exponential Times and `[0, 1]` -/

section IntegralAnticoncentration

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma integrableOn_exp_neg_mul_Ioi {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun t : ℝ ↦ θ * Real.exp (-θ * t)) (Set.Ioi 0) := by
  simpa only [IntegrableOn, ← neg_mul] using
    (integrableOn_exp_mul_Ioi (a := -θ) (by linarith) 0).const_mul θ

private lemma integral_Ioi_exp_neg_mul {θ : ℝ} (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), θ * Real.exp (-θ * t) = 1 := by
  have h := integral_exp_mul_Ioi (a := -θ) (by linarith) 0
  rw [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg] at h
  rw [integral_const_mul]
  simpa only [neg_mul] using (congrArg (θ * ·) h).trans (mul_one_div_cancel hθ.ne')

private lemma sum_torusBall_torusSrwProb_le_one {d L : ℕ} [NeZero L] {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (u : Fin d → ZMod L) (k : ℕ) :
    ∑ v ∈ torusBall u k, torusSrwProb d L r t 0 v ≤ 1 := by
  have hprob := isProbDist_torusSrwProb d L hr ht 0
  calc ∑ v ∈ torusBall u k, torusSrwProb d L r t 0 v
      ≤ ∑ v : Fin d → ZMod L, torusSrwProb d L r t 0 v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hprob.nonneg v
    _ = 1 := hprob.sum_eq_one

private lemma sum_torusBall_torusSrwProb_le_pow {d L : ℕ} [NeZero L] {t : ℝ} (ht : 0 < t)
    (u : Fin d → ZMod L) (k : ℕ) :
    ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v ≤
      ((2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t))) / L) ^ d := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hpt (v : Fin d → ZMod L) :
      torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v ≤
        ((1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t)))) ^ d := by
    rw [torusSrwProb_eq_prod]
    calc ∏ i : Fin d, torus1DSrwProb L (2 * (L : ℝ) ^ 2) t 0 (v i)
        ≤ ∏ _i : Fin d, (1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t))) := by
          refine prod_le_prod_real Finset.univ
            (fun i _ ↦ torus1DSrwProb_nonneg L (r := 2 * (L : ℝ) ^ 2) (by positivity) ht.le 0 (v i))
            fun i _ ↦ ?_
          have hb := torus1DSrwProb_le_localLimit (L := L) (r := 2 * (L : ℝ) ^ 2)
            (by positivity) ht 0 (v i)
          rwa [show 2 * (L : ℝ) ^ 2 / (L : ℝ) ^ 2 * t = 2 * t by field_simp] at hb
      _ = ((1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t)))) ^ d := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v
      ≤ ((torusBall u k).card : ℝ) *
          ((1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t)))) ^ d := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (s := torusBall u k) fun v _ ↦ hpt v
    _ ≤ ((2 * (k : ℝ) + 1) ^ d) *
          ((1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t)))) ^ d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast torusBall_card_le u k) (by positivity)
    _ = ((2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t))) / L) ^ d := by
        rw [← mul_pow]; congr 1; ring

private lemma integrableOn_exp_mul_sum_torusBall {d L : ℕ} [NeZero L] {θ : ℝ} (hθ : 0 < θ)
    (u : Fin d → ZMod L) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ θ * Real.exp (-θ * t) *
        ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v) (Set.Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ θ * Real.exp (-θ * t) *
      ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v := by
    refine (by fun_prop : Continuous fun t : ℝ ↦ θ * Real.exp (-θ * t)).mul ?_
    refine continuous_finsetSum _ fun v _ ↦ ?_
    exact continuous_discreteTorusSrwKernel (2 * (L : ℝ) ^ 2) 0 v
  refine (integrableOn_exp_neg_mul_Ioi hθ).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hsum0 : 0 ≤ ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v :=
    Finset.sum_nonneg fun v _ ↦ torusSrwProb_nonneg d L (by positivity) ht.le 0 v
  have hsum1 := sum_torusBall_torusSrwProb_le_one (r := 2 * (L : ℝ) ^ 2) (by positivity) ht.le u k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hsum0]
  exact mul_le_of_le_one_right (by positivity) hsum1

private lemma integral_Ioi_exp_mul_sum_torusBall_le_split {d L : ℕ} [NeZero L] {θ : ℝ}
    (hθ : 0 < θ) (u : Fin d → ZMod L) (k : ℕ) :
    ∫ t in Set.Ioi 0, θ * Real.exp (-θ * t) *
        ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v ≤
      θ / (L : ℝ) ^ 2 +
        θ * ((2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt 2)) / L) ^ d *
          (∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(d : ℝ) / 2)) +
        ((2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt 2)) / L) ^ d := by
  let A : ℝ := 1 + Real.sqrt Real.pi / (2 * Real.sqrt 2)
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hinv_pos : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hinv_le : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 L (NeZero.pos L)
  have hint := integrableOn_exp_mul_sum_torusBall hθ u k
  have hsplit :
      ∫ t in Set.Ioi 0, θ * Real.exp (-θ * t) *
          ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v =
        (∫ t in Set.Ioc 0 (1 / (L : ℝ) ^ 2), θ * Real.exp (-θ * t) *
            ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v) +
          (∫ t in Set.Ioc (1 / (L : ℝ) ^ 2) 1, θ * Real.exp (-θ * t) *
            ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v) +
          (∫ t in Set.Ioi 1, θ * Real.exp (-θ * t) *
            ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc _ _) (h2 : _ ∈ Set.Ioi _) ↦
        not_lt.mpr h1.2 h2) measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set fun _ (hx : _ ∈ Set.Ioi 1) ↦ lt_trans zero_lt_one hx),
      ← Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le,
      setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc _ _) (h2 : _ ∈ Set.Ioc _ _) ↦
        not_lt.mpr h1.2 h2.1) measurableSet_Ioc
        (hint.mono_set fun _ (hx : _ ∈ Set.Ioc _ _) ↦ hx.1)
        (hint.mono_set fun _ (hx : _ ∈ Set.Ioc _ _) ↦ lt_trans hinv_pos hx.1)]
  have h1 : ∫ t in Set.Ioc 0 (1 / (L : ℝ) ^ 2), θ * Real.exp (-θ * t) *
        ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v ≤ θ / (L : ℝ) ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ θ) (Set.Ioc 0 (1 / (L : ℝ) ^ 2)) :=
      continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle := setIntegral_mono_on (hint.mono_set fun _ (hx : _ ∈ Set.Ioc _ _) ↦ hx.1)
      hconst_int measurableSet_Ioc fun t ht ↦
      calc θ * Real.exp (-θ * t) * ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v
          ≤ θ * 1 := mul_le_mul
            (mul_le_of_le_one_right hθ.le (Real.exp_le_one_iff.mpr
              (neg_mul θ t ▸ neg_nonpos.mpr (mul_nonneg hθ.le ht.1.le))))
            (sum_torusBall_torusSrwProb_le_one (r := 2 * (L : ℝ) ^ 2) (by positivity) ht.1.le u k)
            (Finset.sum_nonneg fun v _ ↦ torusSrwProb_nonneg d L (by positivity) ht.1.le 0 v)
            hθ.le
        _ = θ := mul_one θ
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hinv_pos.le, sub_zero]; ring
  have h2 : ∫ t in Set.Ioc (1 / (L : ℝ) ^ 2) 1, θ * Real.exp (-θ * t) *
        ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v ≤
      θ * ((2 * (k : ℝ) + 1) * A / L) ^ d * ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(d : ℝ) / 2) := by
    have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2)) (Set.Icc (1 / (L : ℝ) ^ 2) 1) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne'
    have hle := setIntegral_mono_on
      (hint.mono_set fun _ (hx : _ ∈ Set.Ioc _ _) ↦ lt_trans hinv_pos hx.1)
      ((hrpow_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
      measurableSet_Ioc fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hinv_pos ht.1
      have h1_le_inv : 1 ≤ 1 / Real.sqrt t :=
        (le_div_iff₀ (Real.sqrt_pos.mpr ht0)).mpr (by rw [one_mul]; exact Real.sqrt_le_one.mpr ht.2)
      have htsqrt : t ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt t := by
        rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow, one_div]; norm_num
      have hA_bound : 1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t)) ≤ A * t ^ (-(1 / 2 : ℝ)) := by
        rw [htsqrt, show A * (1 / Real.sqrt t) =
            1 / Real.sqrt t + (Real.sqrt Real.pi / (2 * Real.sqrt 2)) / Real.sqrt t by ring]
        exact add_le_add h1_le_inv (le_of_eq (by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring))
      have hpow : ((2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t))) / L) ^ d ≤
          ((2 * (k : ℝ) + 1) * A / L) ^ d * t ^ (-(d : ℝ) / 2) := by
        calc _ ≤ (((2 * (k : ℝ) + 1) * A / L) * t ^ (-(1 / 2 : ℝ))) ^ d :=
              pow_le_pow_left₀ (by positivity) (by
                rw [show ((2 * (k : ℝ) + 1) * A / L) * t ^ (-(1 / 2 : ℝ)) =
                    (2 * (k : ℝ) + 1) * (A * t ^ (-(1 / 2 : ℝ))) / L by ring]; gcongr) d
          _ = ((2 * (k : ℝ) + 1) * A / L) ^ d * t ^ (-(d : ℝ) / 2) := by
              rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) d, ← Real.rpow_mul ht0.le]
              congr 2; ring
      calc θ * Real.exp (-θ * t) * ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v
          ≤ θ * (((2 * (k : ℝ) + 1) * A / L) ^ d * t ^ (-(d : ℝ) / 2)) := mul_le_mul
            (mul_le_of_le_one_right hθ.le (Real.exp_le_one_iff.mpr
              (neg_mul θ t ▸ neg_nonpos.mpr (mul_nonneg hθ.le ht0.le))))
            ((sum_torusBall_torusSrwProb_le_pow ht0 u k).trans hpow)
            (Finset.sum_nonneg fun v _ ↦ torusSrwProb_nonneg d L (by positivity) ht0.le 0 v)
            hθ.le
        _ = θ * ((2 * (k : ℝ) + 1) * A / L) ^ d * t ^ (-(d : ℝ) / 2) := by ring
    refine hle.trans_eq ?_; rw [integral_const_mul, intervalIntegral.integral_of_le hinv_le]
  have h3 : ∫ t in Set.Ioi 1, θ * Real.exp (-θ * t) *
        ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v ≤
      ((2 * (k : ℝ) + 1) * A / L) ^ d := by
    have hdom := ((integrableOn_exp_neg_mul_Ioi hθ).mono_set
      fun _ (hx : _ ∈ Set.Ioi 1) ↦ lt_trans zero_lt_one hx).const_mul
        (((2 * (k : ℝ) + 1) * A / L) ^ d)
    have hle := setIntegral_mono_on
      (hint.mono_set fun _ (hx : _ ∈ Set.Ioi 1) ↦ lt_trans zero_lt_one hx)
      hdom measurableSet_Ioi fun t ht ↦ by
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hsqrt : 1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t)) ≤ A := by
        refine add_le_add le_rfl (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.le])) (by norm_num)
      have hpow : ((2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt (2 * t))) / L) ^ d ≤
          ((2 * (k : ℝ) + 1) * A / L) ^ d := by gcongr
      calc θ * Real.exp (-θ * t) * ∑ v ∈ torusBall u k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v
          ≤ θ * Real.exp (-θ * t) * ((2 * (k : ℝ) + 1) * A / L) ^ d :=
            mul_le_mul_of_nonneg_left ((sum_torusBall_torusSrwProb_le_pow ht0 u k).trans hpow)
              (by positivity)
        _ = ((2 * (k : ℝ) + 1) * A / L) ^ d * (θ * Real.exp (-θ * t)) := by ring
    refine hle.trans ?_; rw [integral_const_mul]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact (setIntegral_mono_set (integrableOn_exp_neg_mul_Ioi hθ)
      (ae_of_all _ fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hx ↦ lt_trans zero_lt_one hx)).trans_eq
      (integral_Ioi_exp_neg_mul hθ)
  rw [hsplit]; exact add_le_add (add_le_add h1 h2) h3

/-- **Exponential-time integral anticoncentration (`lm:3`, `d = 1`)**. -/
theorem integral_exp_mul_sum_torusBall_le_one_dim {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∃ C > 0, ∀ {L : ℕ} [NeZero L] (u₁ u₂ : Fin 1 → ZMod L),
      ∫ t in Set.Ioi 0, θ * Real.exp (-θ * t) *
          ∑ v ∈ torusBall (u₁ - u₂) k, torusSrwProb 1 L (2 * (L : ℝ) ^ 2) t 0 v ≤ C / L := by
  let M : ℝ := (2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt 2))
  refine ⟨θ + M + 2 * θ * M, by positivity, fun {L} _ u₁ u₂ ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  have hLpos : (0 : ℝ) < L := by linarith
  have hrpow : ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(1 : ℝ) / 2) ≤ 2 := by
    rw [integral_rpow (Or.inl (by norm_num))]
    have h0 : (0 : ℝ) ≤ (1 / (L : ℝ) ^ 2 : ℝ) ^ (-(1 : ℝ) / 2 + 1) := by positivity
    norm_num at *; linarith
  have hsplit := integral_Ioi_exp_mul_sum_torusBall_le_split hθ (u₁ - u₂) k
  simp only [Nat.cast_one, pow_one] at hsplit
  have h1' : θ / (L : ℝ) ^ 2 ≤ θ / L := div_le_div_of_nonneg_left hθ.le hLpos (by nlinarith)
  have h2' : θ * (M / L) * ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(1 : ℝ) / 2) ≤ (2 * θ * M) / L :=
    (mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by ring)
  calc _ ≤ θ / (L : ℝ) ^ 2 + θ * (M / L) * (∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(1 : ℝ) / 2)) +
          M / L := hsplit
    _ ≤ θ / L + (2 * θ * M) / L + M / L := add_le_add (add_le_add h1' h2') le_rfl
    _ = (θ + M + 2 * θ * M) / L := by ring

/-- **Exponential-time integral anticoncentration (`lm:3`, `d = 2`)**. -/
theorem integral_exp_mul_sum_torusBall_le_two_dim {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ∃ C > 0, ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ (u₁ u₂ : Fin 2 → ZMod L),
      ∫ t in Set.Ioi 0, θ * Real.exp (-θ * t) *
          ∑ v ∈ torusBall (u₁ - u₂) k, torusSrwProb 2 L (2 * (L : ℝ) ^ 2) t 0 v ≤
        C * Real.log L / L ^ 2 := by
  let M : ℝ := (2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(θ + M ^ 2) / Real.log 2 + 2 * θ * M ^ 2, by positivity, fun {L} _ hL u₁ u₂ ↦ ?_⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hlogL : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (Nat.cast_le.mpr hL)
  have hrpow : ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(2 : ℝ) / 2) = 2 * Real.log L := by
    have heq : ∀ t ∈ Set.uIcc (1 / (L : ℝ) ^ 2) 1, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t _ ↦ by
      rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
    rw [intervalIntegral.integral_congr heq, integral_inv_of_pos (by positivity) zero_lt_one]
    simp only [one_div, inv_inv, Real.log_pow]
    norm_num
  have hsplit := integral_Ioi_exp_mul_sum_torusBall_le_split hθ (u₁ - u₂) k
  simp only [Nat.cast_ofNat] at hsplit
  have h13 : θ / (L : ℝ) ^ 2 + (M / L) ^ 2 ≤
      ((θ + M ^ 2) / Real.log 2) * Real.log L / (L : ℝ) ^ 2 := by
    have hmul : θ + M ^ 2 ≤ ((θ + M ^ 2) / Real.log 2) * Real.log L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogL (by positivity)
    rw [div_pow, ← add_div]; exact div_le_div_of_nonneg_right hmul (by positivity)
  calc _ ≤ θ / (L : ℝ) ^ 2 + θ * (M / L) ^ 2 * (2 * Real.log L) + (M / L) ^ 2 := by
        simpa only [hrpow] using hsplit
    _ ≤ ((θ + M ^ 2) / Real.log 2) * Real.log L / (L : ℝ) ^ 2 +
          (2 * θ * M ^ 2) * Real.log L / (L : ℝ) ^ 2 := by
        linarith [h13, show θ * (M / L) ^ 2 * (2 * Real.log L) =
          (2 * θ * M ^ 2) * Real.log L / (L : ℝ) ^ 2 by ring]
    _ = ((θ + M ^ 2) / Real.log 2 + 2 * θ * M ^ 2) * Real.log L / (L : ℝ) ^ 2 := by ring

/-- **Exponential-time integral anticoncentration (`lm:3`, `3 ≤ d`)**. -/
theorem integral_exp_mul_sum_torusBall_le_high_dim {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (k : ℕ) :
    ∃ C > 0, ∀ {L : ℕ} [NeZero L] (u₁ u₂ : Fin d → ZMod L),
      ∫ t in Set.Ioi 0, θ * Real.exp (-θ * t) *
          ∑ v ∈ torusBall (u₁ - u₂) k, torusSrwProb d L (2 * (L : ℝ) ^ 2) t 0 v ≤ C / L ^ 2 := by
  let M : ℝ := (2 * (k : ℝ) + 1) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt 2))
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  refine ⟨θ + M ^ d + θ * M ^ d / ((d : ℝ) / 2 - 1), by positivity, fun {L} _ u₁ u₂ ↦ ?_⟩
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hrpow : ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(d : ℝ) / 2) ≤
      (L : ℝ) ^ (d - 2) / ((d : ℝ) / 2 - 1) := by
    have hinv_le : 1 / (L : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 L (NeZero.pos L)
    rw [integral_rpow (Or.inr ⟨by linarith, fun hmem ↦ by
      rw [Set.uIcc_of_le hinv_le] at hmem
      linarith [hmem.1, show (0 : ℝ) < 1 / (L : ℝ) ^ 2 by positivity]⟩)]
    have hpowL : (1 / (L : ℝ) ^ 2) ^ (-(d : ℝ) / 2 + 1) = (L : ℝ) ^ (d - 2) := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (L : ℝ) 2,
        ← Real.rpow_mul hLpos.le, ← Real.rpow_neg hLpos.le, ← Real.rpow_natCast (L : ℝ) (d - 2),
        Nat.cast_sub (by omega), Nat.cast_ofNat]
      congr 1; ring
    rw [Real.one_rpow, hpowL, show -(d : ℝ) / 2 + 1 = -((d : ℝ) / 2 - 1) by ring]
    have heq : (1 - (L : ℝ) ^ (d - 2)) / -((d : ℝ) / 2 - 1) =
        ((L : ℝ) ^ (d - 2) - 1) / ((d : ℝ) / 2 - 1) := by
      field_simp [hd2.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hd2.le
  have hpow_split : (L : ℝ) ^ d = (L : ℝ) ^ (d - 2) * (L : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h2' : θ * (M / L) ^ d * ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(d : ℝ) / 2) ≤
      (θ * M ^ d / ((d : ℝ) / 2 - 1)) / (L : ℝ) ^ 2 := by
    calc θ * (M / L) ^ d * ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(d : ℝ) / 2)
        ≤ θ * (M / L) ^ d * ((L : ℝ) ^ (d - 2) / ((d : ℝ) / 2 - 1)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (θ * M ^ d / ((d : ℝ) / 2 - 1)) / (L : ℝ) ^ 2 := by
          rw [div_pow, hpow_split]; field_simp
  have h3' : (M / (L : ℝ)) ^ d ≤ M ^ d / (L : ℝ) ^ 2 :=
    (div_pow M L d).symm ▸ div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (NeZero.pos L) (by omega : 2 ≤ d))
  calc _ ≤ θ / (L : ℝ) ^ 2 + θ * (M / L) ^ d * (∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(d : ℝ) / 2)) +
          (M / L) ^ d := integral_Ioi_exp_mul_sum_torusBall_le_split hθ (u₁ - u₂) k
    _ ≤ θ / (L : ℝ) ^ 2 + (θ * M ^ d / ((d : ℝ) / 2 - 1)) / (L : ℝ) ^ 2 + M ^ d / (L : ℝ) ^ 2 :=
        add_le_add (add_le_add le_rfl h2') h3'
    _ = (θ + M ^ d + θ * M ^ d / ((d : ℝ) / 2 - 1)) / (L : ℝ) ^ 2 := by ring

/-- **Unit-interval diagonal return integral (`lm:6`)**:
`∫ t in Set.Ioo 0 1, torus1DSrwProb L (2 * L^2) t 0 0 ≤ C / L` uniformly for `[NeZero L]`. -/
theorem integral_Ioo_zero_one_torus1DSrwProb_le :
    ∃ C > 0, ∀ {L : ℕ} [NeZero L],
      ∫ t in Set.Ioo 0 1, torus1DSrwProb L (2 * (L : ℝ) ^ 2) t 0 0 ≤ C / L := by
  refine ⟨2 + Real.sqrt Real.pi / Real.sqrt 2, by positivity, fun {L} _ ↦ ?_⟩
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hinv_pos : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hinv_le : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 L (NeZero.pos L)
  have hcont : Continuous fun t : ℝ ↦ torus1DSrwProb L (2 * (L : ℝ) ^ 2) t 0 0 :=
    continuous_discreteTorusSrwKernel1D (2 * (L : ℝ) ^ 2) 0 0
  have hint : IntegrableOn (fun t : ℝ ↦ torus1DSrwProb L (2 * (L : ℝ) ^ 2) t 0 0) (Set.Ioc 0 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← integral_Ioc_eq_integral_Ioo, ← Set.Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le,
    setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc _ _) (h2 : _ ∈ Set.Ioc _ _) ↦
      not_lt.mpr h1.2 h2.1) measurableSet_Ioc (hint.mono_set (Set.Ioc_subset_Ioc_right hinv_le))
      (hint.mono_set (Set.Ioc_subset_Ioc_left hinv_pos.le))]
  have hleft :
      ∫ t in Set.Ioc 0 (1 / (L : ℝ) ^ 2), torus1DSrwProb L (2 * (L : ℝ) ^ 2) t 0 0 ≤ 1 / L := by
    refine (setIntegral_mono_on (hint.mono_set (Set.Ioc_subset_Ioc_right hinv_le))
      (integrableOn_const (by simp)) measurableSet_Ioc fun t ht ↦
      (isProbDist_torus1DSrwProb L (by positivity) ht.1.le 0).le_one 0).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hinv_pos.le, sub_zero]
    exact div_le_div_of_nonneg_left zero_le_one hLpos
      (by have : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L); nlinarith)
  have hright : ∫ t in Set.Ioc (1 / (L : ℝ) ^ 2) 1, torus1DSrwProb L (2 * (L : ℝ) ^ 2) t 0 0 ≤
      (1 + Real.sqrt Real.pi / Real.sqrt 2) / L := by
    let g : ℝ → ℝ := fun t ↦
      (1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / (2 * Real.sqrt 2) * t ^ (-(1 / 2 : ℝ)))
    have hg_cont : ContinuousOn g (Set.Icc (1 / (L : ℝ) ^ 2) 1) :=
      ContinuousOn.mul continuousOn_const (ContinuousOn.add continuousOn_const
        (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne')))
    have hle : ∫ t in Set.Ioc (1 / (L : ℝ) ^ 2) 1, torus1DSrwProb L (2 * (L : ℝ) ^ 2) t 0 0 ≤
        ∫ t in Set.Ioc (1 / (L : ℝ) ^ 2) 1, g t := by
      refine setIntegral_mono_on (hint.mono_set (Set.Ioc_subset_Ioc_left hinv_pos.le))
        (hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
        fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans hinv_pos ht.1
      have hb := torus1DSrwProb_le_localLimit (L := L) (r := 2 * (L : ℝ) ^ 2)
        (by positivity) ht0 0 0
      rw [show 2 * (L : ℝ) ^ 2 / (L : ℝ) ^ 2 * t = 2 * t by field_simp,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hb
      refine hb.trans_eq ?_
      have htsqrt : t ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt t := by
        rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow, one_div]; norm_num
      simp only [g, htsqrt]; ring
    refine hle.trans ?_; rw [← intervalIntegral.integral_of_le hinv_le]
    have hg_int : ∫ t in (1 / (L : ℝ) ^ 2)..1, g t = (1 / (L : ℝ)) * ((1 - 1 / (L : ℝ) ^ 2) +
        Real.sqrt Real.pi / (2 * Real.sqrt 2) *
          ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(1 / 2 : ℝ))) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (1 / (L : ℝ) ^ 2) 1 :=
        intervalIntegrable_const
      have hi2 : IntervalIntegrable
          (fun t : ℝ ↦ Real.sqrt Real.pi / (2 * Real.sqrt 2) * t ^ (-(1 / 2 : ℝ)))
          volume (1 / (L : ℝ) ^ 2) 1 :=
        ((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Set.Icc (1 / (L : ℝ) ^ 2) 1) ↦
          Or.inl (lt_of_lt_of_le hinv_pos ht.1).ne').intervalIntegrable_of_Icc
          hinv_le).const_mul _
      change (∫ t in (1 / (L : ℝ) ^ 2)..1, (1 / (L : ℝ)) *
          (1 + Real.sqrt Real.pi / (2 * Real.sqrt 2) * t ^ (-(1 / 2 : ℝ)))) = _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul]
    have hrpow : ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      rw [integral_rpow (Or.inl (by norm_num))]
      have h0 : (0 : ℝ) ≤ (1 / (L : ℝ) ^ 2 : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by positivity
      norm_num at *; linarith
    rw [hg_int]
    have hinner : (1 - 1 / (L : ℝ) ^ 2) + Real.sqrt Real.pi / (2 * Real.sqrt 2) *
        ∫ t in (1 / (L : ℝ) ^ 2)..1, t ^ (-(1 / 2 : ℝ)) ≤ 1 + Real.sqrt Real.pi / Real.sqrt 2 := by
      have h1 : 1 - 1 / (L : ℝ) ^ 2 ≤ 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left hrpow
        (by positivity : 0 ≤ Real.sqrt Real.pi / (2 * Real.sqrt 2))
      linarith [show Real.sqrt Real.pi / (2 * Real.sqrt 2) * 2 = Real.sqrt Real.pi / Real.sqrt 2 by
        ring]
    calc _ ≤ (1 / (L : ℝ)) * (1 + Real.sqrt Real.pi / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (1 + Real.sqrt Real.pi / Real.sqrt 2) / L := by ring
  calc _ ≤ 1 / (L : ℝ) + (1 + Real.sqrt Real.pi / Real.sqrt 2) / L := add_le_add hleft hright
    _ = (2 + Real.sqrt Real.pi / Real.sqrt 2) / L := by ring

end IntegralAnticoncentration

end ProbabilityTheory
