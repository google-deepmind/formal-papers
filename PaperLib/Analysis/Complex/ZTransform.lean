module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import TauCeti.Analysis.Complex.Laurent.Series
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Complex.CauchyBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Bilateral and Unilateral $\mathcal{Z}$-Transforms

This module develops the complex-analytic theory of bilateral and unilateral
$\mathcal{Z}$-transforms on `ℂ` via `TauCeti.HasLaurentSeriesOnAnnulus`, Cauchy's
circle-integral coefficient formula, and the circle residue theorem: discrete signals and causal
convolution, bilateral and unilateral transform predicates, Laurent correspondence, uniqueness and
contour/residue inversion, linearity, automatic absolute summability, left shift, causal
convolution, standard impulse and rational transform pairs, positive-power obstruction, and
concrete witnesses.

## Main declarations

* `Complex.unitImpulse`, `Complex.unitStep`, `Complex.causalExt`, `Complex.causalConv`
* `Complex.causalConv_eq_addRingConvolution`
* `Complex.HasBilateralZTransformOn`, `Complex.HasUnilateralZTransformOn`
* `Complex.hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus`,
  `Complex.hasUnilateralZTransformOn_iff_bilateral`,
  `Complex.hasUnilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus`
* `Complex.HasBilateralZTransformOn.eq_of_eqOn`,
  `Complex.HasUnilateralZTransformOn.eq_of_eqOn`,
  `Complex.HasUnilateralZTransformOn.eq_of_forall_gt`
* `Complex.HasBilateralZTransformOn.eq_circleIntegral`,
  `Complex.HasUnilateralZTransformOn.eq_circleIntegral`,
  `Complex.HasBilateralZTransformOn.eq_sum_residue`,
  `Complex.HasUnilateralZTransformOn.eq_sum_residue`,
  `Complex.HasUnilateralZTransformOn.eq_sum_residue_of_pos`
* `Complex.HasUnilateralZTransformOn.summable_norm`,
  `Complex.HasUnilateralZTransformOn.shift_one`,
  `Complex.HasUnilateralZTransformOn.shift_one_of_zero`,
  `Complex.HasUnilateralZTransformOn.addRingConvolution`,
  `Complex.HasUnilateralZTransformOn.causalConv`
* `Complex.hasBilateralZTransformOn_unitImpulse_add`,
  `Complex.hasUnilateralZTransformOn_unitImpulse_sub`,
  `Complex.hasUnilateralZTransformOn_unitImpulse`,
  `Complex.not_exists_hasUnilateralZTransformOn_zpow`,
  `Complex.hasUnilateralZTransformOn_inv_sub_pow`,
  `Complex.hasUnilateralZTransformOn_mul_inv_sub_pow`,
  `Complex.hasUnilateralZTransformOn_inv_sub`,
  `Complex.hasUnilateralZTransformOn_mul_inv_sub`

## References

* MohammadJavad Vaez, Alireza Hosseini, Kamal Jamshidi, *An Alternative Approach to Inverse
  Z-Transform of Rational Functions*, arXiv:2310.09808 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal Real DiscreteConvolution

namespace Complex

/-! ### 1. Discrete signals, causal extension, and causal convolution -/

section Signals

/-- The discrete unit impulse (Kronecker delta at `0`) on `ℤ`, equal to `1` at `0` and `0`
elsewhere. -/
def unitImpulse (k : ℤ) : ℂ :=
  if k = 0 then 1 else 0

/-- Defining formula for `Complex.unitImpulse`. -/
theorem unitImpulse_def (k : ℤ) :
    unitImpulse k = if k = 0 then 1 else 0 := by
  rfl

/-- Evaluation of `Complex.unitImpulse` at `0`. -/
@[simp]
theorem unitImpulse_zero : unitImpulse 0 = 1 := by
  rfl

/-- Evaluation of `Complex.unitImpulse` away from `0`. -/
@[simp]
theorem unitImpulse_of_ne {k : ℤ} (hk : k ≠ 0) : unitImpulse k = 0 := by
  rw [unitImpulse_def, ite_eq_right hk]

/-- The discrete unit step (Heaviside sequence) on `ℤ`, equal to `1` for `0 ≤ k` and `0` for
`k < 0`. -/
def unitStep (k : ℤ) : ℂ :=
  if 0 ≤ k then 1 else 0

/-- Defining formula for `Complex.unitStep`. -/
theorem unitStep_def (k : ℤ) :
    unitStep k = if 0 ≤ k then 1 else 0 := by
  rfl

/-- Evaluation of `Complex.unitStep` at nonnegative integers. -/
@[simp]
theorem unitStep_of_nonneg {k : ℤ} (hk : 0 ≤ k) : unitStep k = 1 := by
  rw [unitStep_def, ite_eq_left hk]

/-- Evaluation of `Complex.unitStep` at negative integers. -/
@[simp]
theorem unitStep_of_neg {k : ℤ} (hk : k < 0) : unitStep k = 0 := by
  rw [unitStep_def, ite_eq_right hk.not_ge]

/-- The causal extension of a one-sided sequence `x : ℕ → ℂ` to `ℤ`, equal to `x n.toNat` for
`0 ≤ n` and `0` for `n < 0`. -/
def causalExt (x : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then x n.toNat else 0

/-- Defining formula for `Complex.causalExt`. -/
theorem causalExt_def (x : ℕ → ℂ) (n : ℤ) :
    causalExt x n = if 0 ≤ n then x n.toNat else 0 := by
  rfl

/-- Evaluation of `Complex.causalExt` at nonnegative integers `0 ≤ n`. -/
@[simp]
theorem causalExt_of_nonneg (x : ℕ → ℂ) {n : ℤ} (hn : 0 ≤ n) :
    causalExt x n = x n.toNat := by
  rw [causalExt_def, ite_eq_left hn]

/-- Evaluation of `Complex.causalExt` at negative integers `n < 0`. -/
@[simp]
theorem causalExt_of_neg (x : ℕ → ℂ) {n : ℤ} (hn : n < 0) :
    causalExt x n = 0 := by
  rw [causalExt_def, ite_eq_right hn.not_ge]

/-- Evaluation of `Complex.causalExt` at natural number casts `(n : ℤ)`. -/
theorem causalExt_natCast (x : ℕ → ℂ) (n : ℕ) :
    causalExt x (n : ℤ) = x n := by
  rw [causalExt_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-- Evaluation of `Complex.causalExt` at negative integers `Int.negSucc k`. -/
theorem causalExt_negSucc (x : ℕ → ℂ) (k : ℕ) :
    causalExt x (Int.negSucc k) = 0 := by
  rw [causalExt_def, ite_eq_right (Int.negSucc_lt_zero k).not_ge]

/-- The causal (one-sided discrete) convolution of `x, y : ℕ → ℂ`, defined via Mathlib's
`DiscreteConvolution.addRingConvolution` (`x ⋆ᵣ₊ y`). -/
@[expose]
noncomputable def causalConv (x y : ℕ → ℂ) (n : ℕ) : ℂ :=
  (x ⋆ᵣ₊ y) n

/-- Equivalence between `Complex.causalConv` and `DiscreteConvolution.addRingConvolution`. -/
theorem causalConv_eq_addRingConvolution (x y : ℕ → ℂ) :
    causalConv x y = x ⋆ᵣ₊ y :=
  rfl

/-- Defining formula for `Complex.causalConv`. -/
theorem causalConv_def (x y : ℕ → ℂ) (n : ℕ) :
    causalConv x y n = ∑ m ∈ Finset.range (n + 1), x m * y (n - m) := by
  rw [causalConv_eq_addRingConvolution,
    DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ x i * y j)]

/-- Evaluation of `Complex.causalConv` at `0`. -/
@[simp]
theorem causalConv_zero (x y : ℕ → ℂ) :
    causalConv x y 0 = x 0 * y 0 := by
  simp [causalConv_def]

/-- Commutativity of causal convolution. -/
theorem causalConv_comm (x y : ℕ → ℂ) :
    causalConv x y = causalConv y x := by
  rw [causalConv_eq_addRingConvolution, causalConv_eq_addRingConvolution,
    DiscreteConvolution.addRingConvolution_comm]

/-- Left absorption of the zero sequence under causal convolution. -/
@[simp]
theorem causalConv_zero_left (y : ℕ → ℂ) :
    causalConv 0 y = 0 := by
  rw [causalConv_eq_addRingConvolution, DiscreteConvolution.zero_addRingConvolution]

/-- Right absorption of the zero sequence under causal convolution. -/
@[simp]
theorem causalConv_zero_right (x : ℕ → ℂ) :
    causalConv x 0 = 0 := by
  rw [causalConv_eq_addRingConvolution, DiscreteConvolution.addRingConvolution_zero]

/-- The restricted unit impulse is a left identity for causal convolution. -/
@[simp]
theorem causalConv_unitImpulse_left (y : ℕ → ℂ) :
    causalConv (fun n : ℕ ↦ unitImpulse (n : ℤ)) y = y := by
  have hpi : (fun n : ℕ ↦ unitImpulse (n : ℤ)) = Pi.single 0 (1 : ℂ) := by
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  rw [causalConv_eq_addRingConvolution, hpi, DiscreteConvolution.single_addRingConvolution]

/-- The restricted unit impulse is a right identity for causal convolution. -/
@[simp]
theorem causalConv_unitImpulse_right (x : ℕ → ℂ) :
    causalConv x (fun n : ℕ ↦ unitImpulse (n : ℤ)) = x := by
  rw [causalConv_comm, causalConv_unitImpulse_left]

end Signals

/-! ### 2. Bilateral and unilateral Z-transform predicates and Laurent correspondence -/

section Transforms

/-- `HasBilateralZTransformOn x X r R` asserts that `0 ≤ r`, `ENNReal.ofReal r < R`, and for
every `z` in the open concentric annulus `Metric.eball 0 R \ Metric.closedBall 0 r`, the
bilateral Z-transform series `∑_{n ∈ ℤ} x n * z ^ (-n)` has sum `X z`. -/
def HasBilateralZTransformOn (x : ℤ → ℂ) (X : ℂ → ℂ) (r : ℝ) (R : ℝ≥0∞) : Prop :=
  0 ≤ r ∧ ENNReal.ofReal r < R ∧
    ∀ ⦃z : ℂ⦄, z ∈ Metric.eball 0 R \ Metric.closedBall 0 r →
      HasSum (fun n : ℤ ↦ x n * z ^ (-n)) (X z)

/-- Defining equality unfolding `Complex.HasBilateralZTransformOn`. -/
theorem hasBilateralZTransformOn_def (x : ℤ → ℂ) (X : ℂ → ℂ) (r : ℝ) (R : ℝ≥0∞) :
    HasBilateralZTransformOn x X r R =
      (0 ≤ r ∧ ENNReal.ofReal r < R ∧
        ∀ ⦃z : ℂ⦄, z ∈ Metric.eball 0 R \ Metric.closedBall 0 r →
          HasSum (fun n : ℤ ↦ x n * z ^ (-n)) (X z)) := by
  rfl

/-- Unbundled characterization of `Complex.HasBilateralZTransformOn`. -/
@[simp, grind =]
theorem hasBilateralZTransformOn_iff {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞} :
    HasBilateralZTransformOn x X r R ↔
      0 ≤ r ∧ ENNReal.ofReal r < R ∧
        ∀ ⦃z : ℂ⦄, z ∈ Metric.eball 0 R \ Metric.closedBall 0 r →
          HasSum (fun n : ℤ ↦ x n * z ^ (-n)) (X z) := Iff.rfl

/-- The inner radius of a bilateral Z-transform annulus is nonnegative. -/
theorem HasBilateralZTransformOn.r_nonneg {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasBilateralZTransformOn x X r R) : 0 ≤ r :=
  h.1

/-- The open annulus of a bilateral Z-transform is nonempty (`ENNReal.ofReal r < R`). -/
theorem HasBilateralZTransformOn.r_lt {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasBilateralZTransformOn x X r R) : ENNReal.ofReal r < R :=
  h.2.1

/-- Pointwise unconditional convergence of the bilateral Z-transform series on its annulus. -/
theorem HasBilateralZTransformOn.hasSum {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasBilateralZTransformOn x X r R) {z : ℂ}
    (hz : z ∈ Metric.eball 0 R \ Metric.closedBall 0 r) :
    HasSum (fun n : ℤ ↦ x n * z ^ (-n)) (X z) :=
  h.2.2 hz

/-- `HasUnilateralZTransformOn x X r` asserts that `0 ≤ r` and for every `z : ℂ` with
`r < ‖z‖`, the unilateral Z-transform series `∑_{n ∈ ℕ} x n * z ^ (-(n : ℤ))` has sum `X z`. -/
def HasUnilateralZTransformOn (x : ℕ → ℂ) (X : ℂ → ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ ⦃z : ℂ⦄, r < ‖z‖ → HasSum (fun n : ℕ ↦ x n * z ^ (-(n : ℤ))) (X z)

/-- Defining equality unfolding `Complex.HasUnilateralZTransformOn`. -/
theorem hasUnilateralZTransformOn_def (x : ℕ → ℂ) (X : ℂ → ℂ) (r : ℝ) :
    HasUnilateralZTransformOn x X r =
      (0 ≤ r ∧ ∀ ⦃z : ℂ⦄, r < ‖z‖ → HasSum (fun n : ℕ ↦ x n * z ^ (-(n : ℤ))) (X z)) := by
  rfl

/-- Unbundled characterization of `Complex.HasUnilateralZTransformOn`. -/
@[simp, grind =]
theorem hasUnilateralZTransformOn_iff {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ} :
    HasUnilateralZTransformOn x X r ↔
      0 ≤ r ∧ ∀ ⦃z : ℂ⦄, r < ‖z‖ → HasSum (fun n : ℕ ↦ x n * z ^ (-(n : ℤ))) (X z) := Iff.rfl

/-- The convergence radius of a unilateral Z-transform is nonnegative. -/
theorem HasUnilateralZTransformOn.r_nonneg {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    (h : HasUnilateralZTransformOn x X r) : 0 ≤ r :=
  h.1

/-- Pointwise unconditional convergence of the unilateral Z-transform series on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.hasSum {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    (h : HasUnilateralZTransformOn x X r) {z : ℂ} (hz : r < ‖z‖) :
    HasSum (fun n : ℕ ↦ x n * z ^ (-(n : ℤ))) (X z) :=
  h.2 hz

/-- A two-sided sequence `x` has bilateral Z-transform `X` on the open annulus
`Metric.eball 0 R \ Metric.closedBall 0 r` if and only if `X` admits the convergent Laurent
series with coefficients `k ↦ x (-k)` centered at `0` on that annulus. -/
theorem hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus
    {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞} :
    HasBilateralZTransformOn x X r R ↔
      TauCeti.HasLaurentSeriesOnAnnulus X (fun k : ℤ ↦ x (-k)) 0 r R := by
  rw [hasBilateralZTransformOn_iff, TauCeti.hasLaurentSeriesOnAnnulus_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [← (Equiv.neg ℤ).hasSum_iff]
  simp only [Function.comp_def, Equiv.neg_apply, neg_neg, sub_zero, smul_eq_mul, mul_comm]

/-- Extract the convergent Laurent series associated with a bilateral Z-transform. -/
theorem HasBilateralZTransformOn.hasLaurentSeriesOnAnnulus
    {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasBilateralZTransformOn x X r R) :
    TauCeti.HasLaurentSeriesOnAnnulus X (fun k : ℤ ↦ x (-k)) 0 r R :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mp h

/-- Equivalence between the unilateral Z-transform of `x : ℕ → ℂ` on `r < ‖z‖` and the bilateral
Z-transform of its causal extension `causalExt x` on `Metric.eball 0 ⊤ \ Metric.closedBall 0 r`. -/
theorem hasUnilateralZTransformOn_iff_bilateral
    {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ} :
    HasUnilateralZTransformOn x X r ↔
      HasBilateralZTransformOn (causalExt x) X r ⊤ := by
  rw [hasUnilateralZTransformOn_iff, hasBilateralZTransformOn_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [iff_true_intro ENNReal.ofReal_lt_top, true_and]
  constructor
  · intro h z hz
    have hrz : r < ‖z‖ := by
      simpa only [Set.mem_sdiff, mem_eball, edist_lt_top, true_and, mem_closedBall,
        dist_zero_right, not_le] using hz
    have hnat : HasSum (fun n : ℕ ↦ causalExt x (n : ℤ) * z ^ (-(n : ℤ))) (X z) := by
      simpa only [causalExt_natCast] using h hrz
    refine (Nat.cast_injective.hasSum_iff fun n hn ↦ ?_).mp hnat
    cases n with
    | ofNat m => exact absurd ⟨m, rfl⟩ hn
    | negSucc k => rw [causalExt_negSucc, zero_mul]
  · intro h z hz
    have hzmem : z ∈ Metric.eball 0 ⊤ \ Metric.closedBall 0 r := by
      simpa only [Set.mem_sdiff, mem_eball, edist_lt_top, true_and, mem_closedBall,
        dist_zero_right, not_le] using hz
    have hbil := h hzmem
    have hnat : HasSum (fun n : ℕ ↦ causalExt x (n : ℤ) * z ^ (-(n : ℤ))) (X z) := by
      refine (Nat.cast_injective.hasSum_iff fun n hn ↦ ?_).mpr hbil
      cases n with
      | ofNat m => exact absurd ⟨m, rfl⟩ hn
      | negSucc k => rw [causalExt_negSucc, zero_mul]
    simpa only [causalExt_natCast] using hnat

/-- A one-sided sequence `x` has unilateral Z-transform `X` on `r < ‖z‖` if and only if `X`
admits the convergent Laurent series with coefficients `k ↦ causalExt x (-k)` on
`Metric.eball 0 ⊤ \ Metric.closedBall 0 r`. -/
theorem hasUnilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus
    {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ} :
    HasUnilateralZTransformOn x X r ↔
      TauCeti.HasLaurentSeriesOnAnnulus X (fun k : ℤ ↦ causalExt x (-k)) 0 r ⊤ :=
  hasUnilateralZTransformOn_iff_bilateral.trans
    hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus

/-- Extract the convergent Laurent series associated with a unilateral Z-transform. -/
theorem HasUnilateralZTransformOn.hasLaurentSeriesOnAnnulus
    {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ} (h : HasUnilateralZTransformOn x X r) :
    TauCeti.HasLaurentSeriesOnAnnulus X (fun k : ℤ ↦ causalExt x (-k)) 0 r ⊤ :=
  hasUnilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mp h

end Transforms

/-! ### 3. Uniqueness, contour integral inversion, and residue inversion -/

section Inversion

/-- Restriction of a bilateral Z-transform to a concentric subannulus. -/
theorem HasBilateralZTransformOn.mono {x : ℤ → ℂ} {X : ℂ → ℂ} {r r' : ℝ} {R R' : ℝ≥0∞}
    (h : HasBilateralZTransformOn x X r R) (hr : r ≤ r') (hR : R' ≤ R)
    (hrR' : ENNReal.ofReal r' < R') :
    HasBilateralZTransformOn x X r' R' :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mpr
    (h.hasLaurentSeriesOnAnnulus.mono hr hR hrR')

/-- Functions agreeing on the annulus share the same bilateral Z-transform expansions. -/
theorem HasBilateralZTransformOn.congr {x : ℤ → ℂ} {X Y : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasBilateralZTransformOn x X r R)
    (hXY : Set.EqOn X Y (Metric.eball 0 R \ Metric.closedBall 0 r)) :
    HasBilateralZTransformOn x Y r R :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mpr
    (h.hasLaurentSeriesOnAnnulus.congr hXY)

/-- Uniqueness of bilateral Z-transforms: if two bilateral Z-transforms agree on a nonempty
overlapping annulus `(max r₁ r₂, min R₁ R₂)`, then their underlying sequences coincide. -/
theorem HasBilateralZTransformOn.eq_of_eqOn {x₁ x₂ : ℤ → ℂ} {X₁ X₂ : ℂ → ℂ}
    {r₁ r₂ : ℝ} {R₁ R₂ : ℝ≥0∞}
    (h₁ : HasBilateralZTransformOn x₁ X₁ r₁ R₁)
    (h₂ : HasBilateralZTransformOn x₂ X₂ r₂ R₂)
    (hnonempty : ENNReal.ofReal (max r₁ r₂) < min R₁ R₂)
    (hXY : Set.EqOn X₁ X₂ (Metric.eball 0 (min R₁ R₂) \ Metric.closedBall 0 (max r₁ r₂))) :
    x₁ = x₂ := by
  have h₁' := h₁.mono (le_max_left r₁ r₂) (min_le_left R₁ R₂) hnonempty
  have h₂' := (h₂.mono (le_max_right r₁ r₂) (min_le_right R₁ R₂) hnonempty).congr hXY.symm
  have hcoeff := h₁'.hasLaurentSeriesOnAnnulus.coeff_unique h₂'.hasLaurentSeriesOnAnnulus
  funext n
  simpa only [neg_neg] using congrFun hcoeff (-n)

/-- Restriction of a unilateral Z-transform to a larger inner radius `r' ≥ r`. -/
theorem HasUnilateralZTransformOn.mono {x : ℕ → ℂ} {X : ℂ → ℂ} {r r' : ℝ}
    (h : HasUnilateralZTransformOn x X r) (hr : r ≤ r') :
    HasUnilateralZTransformOn x X r' :=
  ⟨h.r_nonneg.trans hr, fun _ hz ↦ h.hasSum (hr.trans_lt hz)⟩

/-- Functions agreeing on `r < ‖z‖` share the same unilateral Z-transform expansions. -/
theorem HasUnilateralZTransformOn.congr {x : ℕ → ℂ} {X Y : ℂ → ℂ} {r : ℝ}
    (h : HasUnilateralZTransformOn x X r) (hXY : ∀ ⦃z : ℂ⦄, r < ‖z‖ → X z = Y z) :
    HasUnilateralZTransformOn x Y r :=
  ⟨h.r_nonneg, fun _ hz ↦ hXY hz ▸ h.hasSum hz⟩

/-- Uniqueness of unilateral Z-transforms: if two unilateral Z-transforms agree for
`max r₁ r₂ < ‖z‖`, then their underlying sequences coincide. -/
theorem HasUnilateralZTransformOn.eq_of_eqOn {x₁ x₂ : ℕ → ℂ} {X₁ X₂ : ℂ → ℂ} {r₁ r₂ : ℝ}
    (h₁ : HasUnilateralZTransformOn x₁ X₁ r₁)
    (h₂ : HasUnilateralZTransformOn x₂ X₂ r₂)
    (hXY : ∀ ⦃z : ℂ⦄, max r₁ r₂ < ‖z‖ → X₁ z = X₂ z) :
    x₁ = x₂ := by
  have h₁' := h₁.mono (le_max_left r₁ r₂)
  have h₂' := (h₂.mono (le_max_right r₁ r₂)).congr fun _ hz ↦ (hXY hz).symm
  have hcoeff := h₁'.hasLaurentSeriesOnAnnulus.coeff_unique h₂'.hasLaurentSeriesOnAnnulus
  funext n
  simpa only [neg_neg, causalExt_natCast] using congrFun hcoeff (-(n : ℤ))

/-- Uniqueness of unilateral Z-transforms from agreement on `{z : ℂ | r₀ < ‖z‖}` for an
arbitrary threshold `r₀ : ℝ` (for instance, rational functions agreeing away from poles). -/
theorem HasUnilateralZTransformOn.eq_of_forall_gt {x₁ x₂ : ℕ → ℂ} {X₁ X₂ : ℂ → ℂ} {r₁ r₂ : ℝ}
    (h₁ : HasUnilateralZTransformOn x₁ X₁ r₁)
    (h₂ : HasUnilateralZTransformOn x₂ X₂ r₂)
    (r₀ : ℝ) (hXY : ∀ ⦃z : ℂ⦄, r₀ < ‖z‖ → X₁ z = X₂ z) :
    x₁ = x₂ := by
  refine (h₁.mono ((le_max_left r₁ r₂).trans (le_max_right r₀ _))).eq_of_eqOn
    (h₂.mono ((le_max_right r₁ r₂).trans (le_max_right r₀ _))) fun _ hz ↦ ?_
  rw [max_self] at hz
  exact hXY ((le_max_left r₀ (max r₁ r₂)).trans_lt hz)

/-- **Cauchy contour integral inversion for bilateral Z-transforms.** If `x` has bilateral
Z-transform `X` on `Metric.eball 0 R \ Metric.closedBall 0 r` and `r < ρ` with
`ENNReal.ofReal ρ < R`, then `x n = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, ρ), X z * z ^ (n - 1)`. -/
theorem HasBilateralZTransformOn.eq_circleIntegral {x : ℤ → ℂ} {X : ℂ → ℂ}
    {r ρ : ℝ} {R : ℝ≥0∞} (h : HasBilateralZTransformOn x X r R)
    (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) (n : ℤ) :
    x n = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, ρ), X z * z ^ (n - 1) := by
  have hρ : 0 ≤ ρ := (h.r_nonneg.trans_lt hrρ).le
  have hcoeff := h.hasLaurentSeriesOnAnnulus.circleLaurentCoeff_eq hrρ hρR (-n)
  rw [TauCeti.circleLaurentCoeff_def, neg_neg] at hcoeff
  have hcongr : (∮ z in C(0, ρ), (z - 0) ^ (n - 1) • X z) =
      ∮ z in C(0, ρ), X z * z ^ (n - 1) := by
    refine circleIntegral.integral_congr hρ fun z _ ↦ ?_
    simp only [sub_zero, smul_eq_mul, mul_comm]
  rw [smul_eq_mul, hcongr] at hcoeff
  exact hcoeff.symm

/-- **Cauchy contour integral inversion for unilateral Z-transforms.** If `x` has unilateral
Z-transform `X` on `r < ‖z‖` and `r < ρ`, then for every `n : ℕ`,
`x n = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, ρ), X z * z ^ ((n : ℤ) - 1)`. -/
theorem HasUnilateralZTransformOn.eq_circleIntegral {x : ℕ → ℂ} {X : ℂ → ℂ} {r ρ : ℝ}
    (h : HasUnilateralZTransformOn x X r) (hrρ : r < ρ) (n : ℕ) :
    x n = (2 * Real.pi * I)⁻¹ * ∮ z in C(0, ρ), X z * z ^ ((n : ℤ) - 1) := by
  have hbil := (hasUnilateralZTransformOn_iff_bilateral.mp h).eq_circleIntegral
    hrρ ENNReal.ofReal_lt_top (n : ℤ)
  simpa only [causalExt_natCast] using hbil

/-- **Residue inversion formula for bilateral Z-transforms.** If `r < ρ`, `ENNReal.ofReal ρ < R`,
`S ⊆ Metric.ball 0 ρ` is a finite set containing every pole of `z ↦ X z * z ^ (n - 1)` in
`Metric.closedBall 0 ρ`, and `z ↦ X z * z ^ (n - 1)` is meromorphic on `Metric.closedBall 0 ρ`,
then `x n` equals the sum of residues over `S`. -/
theorem HasBilateralZTransformOn.eq_sum_residue {x : ℤ → ℂ} {X : ℂ → ℂ}
    {r ρ : ℝ} {R : ℝ≥0∞} (h : HasBilateralZTransformOn x X r R)
    (hrρ : r < ρ) (hρR : ENNReal.ofReal ρ < R) (n : ℤ) (S : Finset ℂ)
    (hS : (S : Set ℂ) ⊆ Metric.ball 0 ρ)
    (hmero : MeromorphicOn (fun z ↦ X z * z ^ (n - 1)) (Metric.closedBall 0 ρ))
    (hsupp : ∀ z ∈ Metric.closedBall 0 ρ,
      meromorphicOrderAt (fun z ↦ X z * z ^ (n - 1)) z < 0 → z ∈ S) :
    x n = ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ X z * z ^ (n - 1)) s := by
  have hρ : 0 < ρ := h.r_nonneg.trans_lt hrρ
  have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hρ S hmero hS hsupp
  rw [h.eq_circleIntegral hrρ hρR n, hres, ← mul_assoc,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

/-- **Residue inversion formula for unilateral Z-transforms.** If `r < ρ`, `S ⊆ Metric.ball 0 ρ`
is a finite set containing every pole of `z ↦ X z * z ^ ((n : ℤ) - 1)` in
`Metric.closedBall 0 ρ`, and `z ↦ X z * z ^ ((n : ℤ) - 1)` is meromorphic on
`Metric.closedBall 0 ρ`, then `x n` equals the sum of residues over `S`. -/
theorem HasUnilateralZTransformOn.eq_sum_residue {x : ℕ → ℂ} {X : ℂ → ℂ} {r ρ : ℝ}
    (h : HasUnilateralZTransformOn x X r) (hrρ : r < ρ) (n : ℕ) (S : Finset ℂ)
    (hS : (S : Set ℂ) ⊆ Metric.ball 0 ρ)
    (hmero : MeromorphicOn (fun z ↦ X z * z ^ ((n : ℤ) - 1)) (Metric.closedBall 0 ρ))
    (hsupp : ∀ z ∈ Metric.closedBall 0 ρ,
      meromorphicOrderAt (fun z ↦ X z * z ^ ((n : ℤ) - 1)) z < 0 → z ∈ S) :
    x n = ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ X z * z ^ ((n : ℤ) - 1)) s := by
  simpa only [causalExt_natCast] using
    (hasUnilateralZTransformOn_iff_bilateral.mp h).eq_sum_residue hrρ ENNReal.ofReal_lt_top
      (n : ℤ) S hS hmero hsupp

/-- **Residue inversion formula for positive indices (`1 ≤ n`).** When `1 ≤ n`, `z ^ ((n : ℤ) - 1)`
is entire, so meromorphicity of `X` on `Metric.closedBall 0 ρ` with all poles of `X` contained in
`S ⊆ Metric.ball 0 ρ` suffices to recover `x n` as the residue sum over `S` (without requiring
`0 ∈ S`). -/
theorem HasUnilateralZTransformOn.eq_sum_residue_of_pos {x : ℕ → ℂ} {X : ℂ → ℂ} {r ρ : ℝ}
    (h : HasUnilateralZTransformOn x X r) (hrρ : r < ρ) {n : ℕ} (hn : 1 ≤ n) (S : Finset ℂ)
    (hS : (S : Set ℂ) ⊆ Metric.ball 0 ρ)
    (hmero : MeromorphicOn X (Metric.closedBall 0 ρ))
    (hsupp : ∀ z ∈ Metric.closedBall 0 ρ, meromorphicOrderAt X z < 0 → z ∈ S) :
    x n = ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ X z * z ^ ((n : ℤ) - 1)) s := by
  have hexp : (fun z : ℂ ↦ X z * z ^ ((n : ℤ) - 1)) = fun z : ℂ ↦ X z * z ^ (n - 1) := by
    funext z
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hpow_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ w ^ (n - 1)) z := fun _ ↦ by fun_prop
  have hmero' : MeromorphicOn (fun z ↦ X z * z ^ ((n : ℤ) - 1)) (Metric.closedBall 0 ρ) := by
    rw [hexp]
    exact fun z hz ↦ (hmero z hz).mul (hpow_an z).meromorphicAt
  refine h.eq_sum_residue hrρ n S hS hmero' fun z hz hneg ↦ hsupp z hz ?_
  rw [hexp, fun_meromorphicOrderAt_mul (hmero z hz) (hpow_an z).meromorphicAt] at hneg
  have hpow_nonneg : 0 ≤ meromorphicOrderAt (fun w : ℂ ↦ w ^ (n - 1)) z :=
    (hpow_an z).meromorphicOrderAt_nonneg
  by_contra hX_nonneg
  rw [not_lt] at hX_nonneg
  have hsum_nonneg :
      0 ≤ meromorphicOrderAt X z + meromorphicOrderAt (fun w : ℂ ↦ w ^ (n - 1)) z := by
    simpa only [add_zero] using add_le_add hX_nonneg hpow_nonneg
  exact hneg.not_ge hsum_nonneg

end Inversion

/-! ### 4. Algebraic and operational properties -/

section Operational

/-- The zero two-sided sequence has bilateral Z-transform `0` on any nonempty annulus. -/
theorem HasBilateralZTransformOn.zero {r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r)
    (hrR : ENNReal.ofReal r < R) :
    HasBilateralZTransformOn (fun _ ↦ (0 : ℂ)) (fun _ ↦ 0) r R :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mpr
    (TauCeti.HasLaurentSeriesOnAnnulus.zero 0 hr hrR)

/-- Termwise addition of bilateral Z-transforms on the same open annulus. -/
theorem HasBilateralZTransformOn.add {x y : ℤ → ℂ} {X Y : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hx : HasBilateralZTransformOn x X r R) (hy : HasBilateralZTransformOn y Y r R) :
    HasBilateralZTransformOn (fun n ↦ x n + y n) (fun z ↦ X z + Y z) r R :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mpr
    (hx.hasLaurentSeriesOnAnnulus.add hy.hasLaurentSeriesOnAnnulus)

/-- Termwise negation of a bilateral Z-transform on an open annulus. -/
theorem HasBilateralZTransformOn.neg {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hx : HasBilateralZTransformOn x X r R) :
    HasBilateralZTransformOn (fun n ↦ -x n) (fun z ↦ -X z) r R :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mpr
    hx.hasLaurentSeriesOnAnnulus.neg

/-- Termwise subtraction of bilateral Z-transforms on the same open annulus. -/
theorem HasBilateralZTransformOn.sub {x y : ℤ → ℂ} {X Y : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hx : HasBilateralZTransformOn x X r R) (hy : HasBilateralZTransformOn y Y r R) :
    HasBilateralZTransformOn (fun n ↦ x n - y n) (fun z ↦ X z - Y z) r R :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mpr
    (hx.hasLaurentSeriesOnAnnulus.sub hy.hasLaurentSeriesOnAnnulus)

/-- Scalar multiplication of a bilateral Z-transform by a complex constant. -/
theorem HasBilateralZTransformOn.const_mul {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (hx : HasBilateralZTransformOn x X r R) (c : ℂ) :
    HasBilateralZTransformOn (fun n ↦ c * x n) (fun z ↦ c * X z) r R :=
  hasBilateralZTransformOn_iff_hasLaurentSeriesOnAnnulus.mpr
    (hx.hasLaurentSeriesOnAnnulus.const_smul c)

/-- Finite sum of bilateral Z-transforms on the same nonempty open annulus. -/
theorem HasBilateralZTransformOn.sum {ι : Type*} (s : Finset ι) {x : ι → ℤ → ℂ}
    {X : ι → ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞} (hr : 0 ≤ r) (hrR : ENNReal.ofReal r < R)
    (hx : ∀ i ∈ s, HasBilateralZTransformOn (x i) (X i) r R) :
    HasBilateralZTransformOn (fun n ↦ ∑ i ∈ s, x i n) (fun z ↦ ∑ i ∈ s, X i z) r R := by
  refine ⟨hr, hrR, fun z hz ↦ ?_⟩
  simp_rw [Finset.sum_mul]
  exact hasSum_sum fun i hi ↦ (hx i hi).hasSum hz

/-- The zero one-sided sequence has unilateral Z-transform `0` on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.zero {r : ℝ} (hr : 0 ≤ r) :
    HasUnilateralZTransformOn (fun _ ↦ (0 : ℂ)) (fun _ ↦ 0) r :=
  ⟨hr, fun _ _ ↦ by simp [hasSum_zero]⟩

/-- Termwise addition of unilateral Z-transforms on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.add {x y : ℕ → ℂ} {X Y : ℂ → ℂ} {r : ℝ}
    (hx : HasUnilateralZTransformOn x X r) (hy : HasUnilateralZTransformOn y Y r) :
    HasUnilateralZTransformOn (fun n ↦ x n + y n) (fun z ↦ X z + Y z) r :=
  ⟨hx.r_nonneg, fun _ hz ↦ by simpa only [add_mul] using (hx.hasSum hz).add (hy.hasSum hz)⟩

/-- Termwise negation of a unilateral Z-transform on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.neg {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    (hx : HasUnilateralZTransformOn x X r) :
    HasUnilateralZTransformOn (fun n ↦ -x n) (fun z ↦ -X z) r :=
  ⟨hx.r_nonneg, fun _ hz ↦ by simpa only [neg_mul] using (hx.hasSum hz).neg⟩

/-- Termwise subtraction of unilateral Z-transforms on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.sub {x y : ℕ → ℂ} {X Y : ℂ → ℂ} {r : ℝ}
    (hx : HasUnilateralZTransformOn x X r) (hy : HasUnilateralZTransformOn y Y r) :
    HasUnilateralZTransformOn (fun n ↦ x n - y n) (fun z ↦ X z - Y z) r :=
  ⟨hx.r_nonneg, fun _ hz ↦ by simpa only [sub_mul] using (hx.hasSum hz).sub (hy.hasSum hz)⟩

/-- Scalar multiplication of a unilateral Z-transform by a complex constant. -/
theorem HasUnilateralZTransformOn.const_mul {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    (hx : HasUnilateralZTransformOn x X r) (c : ℂ) :
    HasUnilateralZTransformOn (fun n ↦ c * x n) (fun z ↦ c * X z) r :=
  ⟨hx.r_nonneg, fun _ hz ↦ by
    simpa only [mul_assoc] using (hx.hasSum hz).mul_left c⟩

/-- Finite sum of unilateral Z-transforms on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.sum {ι : Type*} (s : Finset ι) {x : ι → ℕ → ℂ}
    {X : ι → ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i ∈ s, HasUnilateralZTransformOn (x i) (X i) r) :
    HasUnilateralZTransformOn (fun n ↦ ∑ i ∈ s, x i n) (fun z ↦ ∑ i ∈ s, X i z) r := by
  refine ⟨hr, fun z hz ↦ ?_⟩
  simp_rw [Finset.sum_mul]
  exact hasSum_sum fun i hi ↦ (hx i hi).hasSum hz

/-- Automatic absolute summability of a bilateral Z-transform series at every point of its open
annulus. -/
theorem HasBilateralZTransformOn.summable_norm {x : ℤ → ℂ} {X : ℂ → ℂ} {r : ℝ} {R : ℝ≥0∞}
    (h : HasBilateralZTransformOn x X r R) {z : ℂ}
    (hz : z ∈ Metric.eball 0 R \ Metric.closedBall 0 r) :
    Summable (fun n : ℤ ↦ ‖x n * z ^ (-n)‖) := by
  have hrz : r < ‖z‖ := by
    simpa only [mem_closedBall, dist_zero_right, not_le] using hz.2
  have hzR : ENNReal.ofReal ‖z‖ < R := by
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    simpa only [mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hz.1
  have hsum := (h.hasLaurentSeriesOnAnnulus.summable_norm_mul_zpow hrz hzR).comp_injective
    (Equiv.neg ℤ).injective
  simpa only [Function.comp_def, Equiv.neg_apply, neg_neg, ← norm_zpow, ← norm_mul] using hsum

/-- Automatic absolute summability of a unilateral Z-transform series at every point `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.summable_norm {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    (h : HasUnilateralZTransformOn x X r) {z : ℂ} (hz : r < ‖z‖) :
    Summable (fun n : ℕ ↦ ‖x n * z ^ (-(n : ℤ))‖) := by
  have hsum := (h.hasLaurentSeriesOnAnnulus.summable_norm_mul_zpow hz ENNReal.ofReal_lt_top)
    |>.comp_injective (neg_injective.comp Nat.cast_injective)
  simpa only [Function.comp_def, neg_neg, causalExt_natCast, ← norm_zpow, ← norm_mul] using hsum

/-- **Left-shift property** for unilateral Z-transforms: `n ↦ x (n + 1)` has unilateral
Z-transform `z ↦ z * X z - z * x 0` on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.shift_one {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    (h : HasUnilateralZTransformOn x X r) :
    HasUnilateralZTransformOn (fun n ↦ x (n + 1)) (fun z ↦ z * X z - z * x 0) r := by
  refine ⟨h.r_nonneg, fun z hz ↦ ?_⟩
  have hzne : z ≠ 0 := norm_pos_iff.mp (h.r_nonneg.trans_lt hz)
  have hshift : HasSum (fun n : ℕ ↦ x (n + 1) * z ^ (-((n + 1 : ℕ) : ℤ))) (X z - x 0) := by
    have hs := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ x n * z ^ (-(n : ℤ))) 1).mpr (h.hasSum hz)
    simpa only [Finset.sum_range_one, Nat.cast_zero, neg_zero, zpow_zero, mul_one] using hs
  have hmul := hshift.mul_left z
  rw [mul_sub] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hexp : (1 : ℤ) + (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) := by omega
  calc
    x (n + 1) * z ^ (-(n : ℤ))
      = x (n + 1) * (z ^ (1 : ℤ) * z ^ (-((n + 1 : ℕ) : ℤ))) := by
          rw [← zpow_add₀ hzne, hexp]
    _ = z * (x (n + 1) * z ^ (-((n + 1 : ℕ) : ℤ))) := by rw [zpow_one]; ring

/-- **Left-shift property with zero initial condition**: if `x 0 = 0`, then `n ↦ x (n + 1)` has
unilateral Z-transform `z ↦ z * X z` on `r < ‖z‖`. -/
theorem HasUnilateralZTransformOn.shift_one_of_zero {x : ℕ → ℂ} {X : ℂ → ℂ} {r : ℝ}
    (h : HasUnilateralZTransformOn x X r) (hx0 : x 0 = 0) :
    HasUnilateralZTransformOn (fun n ↦ x (n + 1)) (fun z ↦ z * X z) r := by
  simpa only [hx0, mul_zero, sub_zero] using h.shift_one

/-- **Causal convolution theorem** in terms of `DiscreteConvolution.addRingConvolution`: if `x`
and `y` have unilateral Z-transforms `X` on `r₁ < ‖z‖` and `Y` on `r₂ < ‖z‖`, then `x ⋆ᵣ₊ y`
has unilateral Z-transform `z ↦ X z * Y z` on `max r₁ r₂ < ‖z‖`. -/
theorem HasUnilateralZTransformOn.addRingConvolution {x y : ℕ → ℂ} {X Y : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hx : HasUnilateralZTransformOn x X r₁) (hy : HasUnilateralZTransformOn y Y r₂) :
    HasUnilateralZTransformOn (x ⋆ᵣ₊ y) (fun z ↦ X z * Y z) (max r₁ r₂) := by
  refine ⟨le_max_of_le_left hx.r_nonneg, fun z hz ↦ ?_⟩
  have hz₁ : r₁ < ‖z‖ := (le_max_left r₁ r₂).trans_lt hz
  have hz₂ : r₂ < ‖z‖ := (le_max_right r₁ r₂).trans_lt hz
  have hzne : z ≠ 0 := norm_pos_iff.mp (hx.r_nonneg.trans_lt hz₁)
  have hprod := hasSum_sum_range_mul_of_summable_norm (hx.summable_norm hz₁)
    (hy.summable_norm hz₂)
  rw [(hx.hasSum hz₁).tsum_eq, (hy.hasSum hz₂).tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ x i * y j), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hexp : -(m : ℤ) + -((n - m : ℕ) : ℤ) = -(n : ℤ) := by omega
  calc
    x m * y (n - m) * z ^ (-(n : ℤ))
      = (x m * y (n - m)) * (z ^ (-(m : ℤ)) * z ^ (-((n - m : ℕ) : ℤ))) := by
          rw [← zpow_add₀ hzne, hexp]
    _ = x m * z ^ (-(m : ℤ)) * (y (n - m) * z ^ (-((n - m : ℕ) : ℤ))) := by ring

/-- **Causal convolution theorem**: if `x` and `y` have unilateral Z-transforms `X` on `r₁ < ‖z‖`
and `Y` on `r₂ < ‖z‖`, then `causalConv x y` has unilateral Z-transform `z ↦ X z * Y z` on
`max r₁ r₂ < ‖z‖`. -/
theorem HasUnilateralZTransformOn.causalConv {x y : ℕ → ℂ} {X Y : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hx : HasUnilateralZTransformOn x X r₁) (hy : HasUnilateralZTransformOn y Y r₂) :
    HasUnilateralZTransformOn (causalConv x y) (fun z ↦ X z * Y z) (max r₁ r₂) :=
  hx.addRingConvolution hy

end Operational

/-! ### 5. Standard Z-transform pairs, obstruction, and concrete witnesses -/

section Pairs

/-- Bilateral Z-transform of the shifted unit impulse: for any `k : ℤ`, `n ↦ unitImpulse (n + k)`
has bilateral Z-transform `z ↦ z ^ k` on `0 < ‖z‖`. -/
theorem hasBilateralZTransformOn_unitImpulse_add (k : ℤ) :
    HasBilateralZTransformOn (fun n : ℤ ↦ unitImpulse (n + k)) (fun z ↦ z ^ k) 0 ⊤ := by
  refine ⟨le_rfl, ENNReal.ofReal_lt_top, fun z _ ↦ ?_⟩
  refine (hasSum_ite_eq (-k) (z ^ k)).congr_fun fun n ↦ ?_
  by_cases hnk : n = -k
  · subst hnk; simp
  · have hne : n + k ≠ 0 := by omega
    simp [hnk, hne]

/-- Unilateral Z-transform of the delayed unit impulse: for any `m : ℕ`,
`n ↦ unitImpulse ((n : ℤ) - m)` has unilateral Z-transform `z ↦ z ^ (-(m : ℤ))` on `0 < ‖z‖`. -/
theorem hasUnilateralZTransformOn_unitImpulse_sub (m : ℕ) :
    HasUnilateralZTransformOn (fun n : ℕ ↦ unitImpulse ((n : ℤ) - m))
      (fun z ↦ z ^ (-(m : ℤ))) 0 := by
  refine ⟨le_rfl, fun z _ ↦ ?_⟩
  refine (hasSum_ite_eq m (z ^ (-(m : ℤ)))).congr_fun fun n ↦ ?_
  by_cases hnm : n = m
  · subst hnm; simp
  · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
    simp [hnm, hne]

/-- Unilateral Z-transform of the unit impulse at `0`: `n ↦ unitImpulse (n : ℤ)` has unilateral
Z-transform `1` on `0 < ‖z‖`. -/
theorem hasUnilateralZTransformOn_unitImpulse :
    HasUnilateralZTransformOn (fun n : ℕ ↦ unitImpulse (n : ℤ)) (fun _ ↦ 1) 0 := by
  simpa only [Nat.cast_zero, sub_zero, neg_zero, zpow_zero] using
    hasUnilateralZTransformOn_unitImpulse_sub 0

/-- Obstruction for positive powers: for `0 < k`, no one-sided sequence `x : ℕ → ℂ` admits
`z ↦ z ^ k` as its unilateral Z-transform on any exterior disk. -/
theorem not_exists_hasUnilateralZTransformOn_zpow {k : ℤ} (hk : 0 < k) :
    ¬ ∃ x r, HasUnilateralZTransformOn x (fun z ↦ z ^ k) r := by
  rintro ⟨x, r, hx⟩
  have h1 : HasBilateralZTransformOn (causalExt x) (fun z ↦ z ^ k) r ⊤ :=
    hasUnilateralZTransformOn_iff_bilateral.mp hx
  have h2 : HasBilateralZTransformOn (fun n : ℤ ↦ unitImpulse (n + k)) (fun z ↦ z ^ k) r ⊤ :=
    (hasBilateralZTransformOn_unitImpulse_add k).mono hx.r_nonneg le_rfl ENNReal.ofReal_lt_top
  have heq : causalExt x = fun n : ℤ ↦ unitImpulse (n + k) :=
    h1.eq_of_eqOn h2 (by simpa only [max_self, min_self] using ENNReal.ofReal_lt_top)
      fun _ _ ↦ rfl
  have hval := congrFun heq (-k)
  rw [causalExt_of_neg x (neg_lt_zero.mpr hk), neg_add_cancel, unitImpulse_zero] at hval
  exact zero_ne_one hval

/-- Unilateral Z-transform of the causal shifted binomial sequence for a pole of order `k ≥ 1`:
`n ↦ if k ≤ n then (Nat.choose (n - 1) (k - 1) : ℂ) * a ^ (n - k) else 0` has transform
`z ↦ (z - a)⁻¹ ^ k` on `‖a‖ < ‖z‖`. -/
theorem hasUnilateralZTransformOn_inv_sub_pow {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    HasUnilateralZTransformOn
      (fun n : ℕ ↦ if k ≤ n then (Nat.choose (n - 1) (k - 1) : ℂ) * a ^ (n - k) else 0)
      (fun z ↦ (z - a)⁻¹ ^ k) ‖a‖ := by
  refine ⟨norm_nonneg a, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := (norm_nonneg a).trans_lt hz
  have hzne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hw : ‖a * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_lt_one hz_pos).mpr hz
  have hbin := (hasSum_intChoose_add_sub_one_mul_pow hk hw).mul_left (z ^ (-(k : ℤ)))
  have hrhs : z ^ (-(k : ℤ)) * (1 / (1 - a * z⁻¹) ^ k) = (z - a)⁻¹ ^ k := by
    have hfac : z - a = z * (1 - a * z⁻¹) := by
      rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hzne, mul_one]
    rw [hfac, mul_inv, mul_pow, zpow_neg, zpow_natCast, inv_pow, one_div, inv_pow]
  rw [hrhs] at hbin
  have hzero : ∑ i ∈ Finset.range k,
      (if k ≤ i then (Nat.choose (i - 1) (k - 1) : ℂ) * a ^ (i - k) else 0) *
        z ^ (-(i : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : ¬ k ≤ i := (Finset.mem_range.mp hi).not_ge
    rw [ite_eq_right hlt, zero_mul]
  have hrhs_sum : (z - a)⁻¹ ^ k = (z - a)⁻¹ ^ k + ∑ i ∈ Finset.range k,
      (if k ≤ i then (Nat.choose (i - 1) (k - 1) : ℂ) * a ^ (i - k) else 0) *
        z ^ (-(i : ℤ)) := by
    rw [hzero, add_zero]
  dsimp only
  rw [hrhs_sum, ← hasSum_nat_add_iff k]
  refine hbin.congr_fun fun m ↦ ?_
  have hkm : k ≤ m + k := Nat.le_add_left k m
  have hcast : ((Ring.choose ((m + k - 1 : ℕ) : ℤ) (k - 1) : ℤ) : ℂ) =
      (Nat.choose (m + k - 1) (k - 1) : ℂ) := by
    rw [Ring.choose_natCast]
    norm_cast
  have hzexp : z ^ (-(k : ℤ)) * (z⁻¹) ^ m = z ^ (-((m + k : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, zpow_neg, zpow_natCast, pow_add, mul_inv]
    ring
  rw [ite_eq_left hkm, hcast, Nat.add_sub_cancel, mul_pow, ← hzexp]
  ring

/-- Unilateral Z-transform of the unshifted binomial sequence for a pole of order `q ≥ 1`:
`n ↦ (Nat.choose n (q - 1) : ℂ) * a ^ (n + 1 - q)` has transform `z ↦ z * (z - a)⁻¹ ^ q`
on `‖a‖ < ‖z‖`. -/
theorem hasUnilateralZTransformOn_mul_inv_sub_pow {q : ℕ} (hq : 1 ≤ q) (a : ℂ) :
    HasUnilateralZTransformOn
      (fun n : ℕ ↦ (Nat.choose n (q - 1) : ℂ) * a ^ (n + 1 - q))
      (fun z ↦ z * (z - a)⁻¹ ^ q) ‖a‖ := by
  let y : ℕ → ℂ := fun n ↦ if q ≤ n then (Nat.choose (n - 1) (q - 1) : ℂ) * a ^ (n - q) else 0
  have hy0 : y 0 = 0 := ite_eq_right (by omega)
  have hshift := (hasUnilateralZTransformOn_inv_sub_pow hq a).shift_one_of_zero hy0
  have heq : (fun n : ℕ ↦ y (n + 1)) =
      fun n : ℕ ↦ (Nat.choose n (q - 1) : ℂ) * a ^ (n + 1 - q) := by
    funext n
    dsimp only [y]
    by_cases hqn : q ≤ n + 1
    · rw [ite_eq_left hqn, Nat.add_sub_cancel]
    · have hlt : n < q - 1 := by omega
      rw [ite_eq_right hqn, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rwa [heq] at hshift

/-- Unilateral Z-transform of the delayed geometric sequence:
`n ↦ if 1 ≤ n then a ^ (n - 1) else 0` has transform `z ↦ (z - a)⁻¹` on `‖a‖ < ‖z‖`. -/
theorem hasUnilateralZTransformOn_inv_sub (a : ℂ) :
    HasUnilateralZTransformOn
      (fun n : ℕ ↦ if 1 ≤ n then a ^ (n - 1) else 0) (fun z ↦ (z - a)⁻¹) ‖a‖ := by
  simpa only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one] using
    hasUnilateralZTransformOn_inv_sub_pow (k := 1) le_rfl a

/-- Unilateral Z-transform of the geometric sequence `n ↦ a ^ n`:
`z ↦ z / (z - a)` on `‖a‖ < ‖z‖`. -/
theorem hasUnilateralZTransformOn_mul_inv_sub (a : ℂ) :
    HasUnilateralZTransformOn (fun n : ℕ ↦ a ^ n) (fun z ↦ z / (z - a)) ‖a‖ := by
  have h := (hasUnilateralZTransformOn_mul_inv_sub_pow (q := 1) le_rfl a).congr
    fun z _ ↦ by rw [pow_one, ← div_eq_mul_inv]
  refine ⟨h.r_nonneg, fun z hz ↦ ?_⟩
  simpa only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_sub_cancel]
    using h.hasSum hz

/-- Concrete evaluation of the self-convolution of `n ↦ (1 / 2 : ℂ) ^ n` at `n = 2`. -/
theorem causalConv_geom_half_two :
    causalConv (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) 2 = 3 / 4 := by
  simp only [causalConv_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

/-- Non-vacuity witness pairing `HasUnilateralZTransformOn.causalConv`,
`HasUnilateralZTransformOn.eq_sum_residue_of_pos`, and `hasUnilateralZTransformOn_mul_inv_sub`:
the residue inversion on `C(0, 1)` around `{1 / 2}` recovers `(x * x)(2) = 3 / 4` for
`x n = (1 / 2 : ℂ) ^ n`. -/
theorem hasUnilateralZTransformOn_geom_half_self_conv_residue :
    TauCeti.Contour.residue
      (fun z : ℂ ↦ (z / (z - 1 / 2)) * (z / (z - 1 / 2)) * z ^ ((2 : ℤ) - 1)) (1 / 2) =
      3 / 4 := by
  let x : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) ^ n
  let X : ℂ → ℂ := fun z ↦ (z / (z - 1 / 2)) * (z / (z - 1 / 2))
  have hx := hasUnilateralZTransformOn_mul_inv_sub (1 / 2 : ℂ)
  have hconv : HasUnilateralZTransformOn (causalConv x x) X (max ‖(1 / 2 : ℂ)‖ ‖(1 / 2 : ℂ)‖) :=
    hx.causalConv hx
  have hr1 : max ‖(1 / 2 : ℂ)‖ ‖(1 / 2 : ℂ)‖ < (1 : ℝ) := by norm_num
  have hS : (({(1 / 2 : ℂ)} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 1 := by
    simp only [Finset.coe_singleton, Set.singleton_subset_iff, Metric.mem_ball, dist_zero_right]
    norm_num
  have hmero : MeromorphicOn X (Metric.closedBall 0 1) := fun z _ ↦ by
    dsimp only [X]
    fun_prop
  have hsupp : ∀ z ∈ Metric.closedBall 0 1, meromorphicOrderAt X z < 0 →
      z ∈ ({(1 / 2 : ℂ)} : Finset ℂ) := by
    intro z _ hneg
    by_contra hne
    rw [Finset.mem_singleton] at hne
    have han : AnalyticAt ℂ X z := by
      have hsub : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
      have hq : AnalyticAt ℂ (fun w : ℂ ↦ w / (w - 1 / 2)) z :=
        analyticAt_id.div (analyticAt_id.sub analyticAt_const) hsub
      exact hq.mul hq
    exact hneg.not_ge han.meromorphicOrderAt_nonneg
  have hinv := hconv.eq_sum_residue_of_pos hr1 (by decide : 1 ≤ 2) {(1 / 2 : ℂ)} hS hmero hsupp
  rw [Finset.sum_singleton, causalConv_geom_half_two] at hinv
  exact hinv.symm

end Pairs

end Complex
