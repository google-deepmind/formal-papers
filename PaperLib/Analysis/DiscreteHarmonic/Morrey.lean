module

public import PaperLib.Analysis.DiscreteHarmonic.SymmCube

/-!
# Unweighted Discrete Morrey Spaces on `ℤ^d` and `ℤ`

Unweighted discrete Morrey spaces `l^p_q(ℤ^d)` and `l^p_q(ℤ)` in the Gunawan–Kikianty–Schwanke
convention over symmetric discrete cubes `S_{m,N} ⊂ ℤ^d` and symmetric discrete intervals
`S_{m,N} ⊂ ℤ`, including their extended norms, real norms, membership predicates, norm axioms,
monotonicity in both exponents, `ℓ^p` diagonal identification, non-vacuity and non-tautology
witnesses, and the Banach space structure on `DiscreteCubeMorreySpace d p q`.

## Main declarations

* `MeasureTheory.discreteCubeMorreyENorm`, `MeasureTheory.discreteCubeMorreyNorm`,
  `MeasureTheory.MemDiscreteCubeMorrey`: the `ℝ≥0∞`-valued norm, real norm, and membership
  predicate for the `d`-dimensional discrete Morrey space `l^p_q(ℤ^d)`, together with pointwise
  bounds (`MeasureTheory.abs_le_discreteCubeMorreyNorm`), zero characterization, homogeneity,
  Minkowski triangle inequality (`MeasureTheory.discreteCubeMorreyENorm_add_le`), exponent
  monotonicity (`MeasureTheory.discreteCubeMorreyENorm_le_of_le_right`,
  `MeasureTheory.discreteCubeMorreyENorm_le_of_le_left`), diagonal `ℓ^p(ℤ^d)` identification
  (`MeasureTheory.discreteCubeMorreyENorm_diag_eq_tsum`), Kronecker delta norm
  (`MeasureTheory.discreteCubeMorreyENorm_single`), and the non-tautology witness
  `MeasureTheory.not_memDiscreteCubeMorrey_const_one`.
* `MeasureTheory.DiscreteCubeMorreySpace`: the bundled Banach space `l^p_q(ℤ^d)` equipped with
  `AddCommGroup`, `Module ℝ`, `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`
  (`MeasureTheory.instCompleteSpaceDiscreteCubeMorreySpace`), and `Nontrivial` witness
  (`MeasureTheory.instNontrivialDiscreteCubeMorreySpace`).
* `MeasureTheory.discreteMorreyENorm`, `MeasureTheory.discreteMorreyNorm`,
  `MeasureTheory.MemDiscreteMorrey`: the 1D unweighted discrete Morrey space `l^p_q(ℤ)`,
  the exact 1D-cube bridge (`MeasureTheory.discreteMorreyENorm_eq_cube`), diagonal
  identification with unweighted `discreteWeightedLpENorm`
  (`MeasureTheory.discreteMorreyENorm_diag_eq_weightedLp`), and witnesses.

## References

* Xuebing Hao, Shuai Yang, Baode Li, *The Hardy-Littlewood Maximal Operator on Discrete Weighted
  Morrey Spaces*, arXiv:2309.00804 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Filter Topology
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Multi-Dimensional Discrete Morrey Spaces `l^p_q(ℤ^d)` -/

/-- The `ℝ≥0∞`-valued discrete Morrey norm on `ℤ^d`:
`‖x‖_{l^p_q(ℤ^d)} = sup_{m ∈ ℤ^d, N ∈ ℕ} |S_{m,N}|^{1/q - 1/p} (∑_{k ∈ S_{m,N}} |x(k)|^p)^{1/p}`. -/
noncomputable def discreteCubeMorreyENorm {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) : ℝ≥0∞ :=
  ⨆ (m : Fin d → ℤ) (N : ℕ),
    ENNReal.ofReal (((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
      (∑ k ∈ discreteSymmCube m N, |x k| ^ p) ^ (1 / p))

theorem discreteCubeMorreyENorm_def {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyENorm p q x =
      ⨆ (m : Fin d → ℤ) (N : ℕ),
        ENNReal.ofReal (((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
          (∑ k ∈ discreteSymmCube m N, |x k| ^ p) ^ (1 / p)) := rfl

/-- The real-valued discrete Morrey norm on `ℤ^d`, given by
`(discreteCubeMorreyENorm p q x).toReal`. -/
noncomputable def discreteCubeMorreyNorm {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) : ℝ :=
  (discreteCubeMorreyENorm p q x).toReal

theorem discreteCubeMorreyNorm_def {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyNorm p q x = (discreteCubeMorreyENorm p q x).toReal := rfl

/-- Membership predicate for the `d`-dimensional discrete Morrey space `l^p_q(ℤ^d)`: finite
extended discrete Morrey norm. -/
def MemDiscreteCubeMorrey {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) : Prop :=
  discreteCubeMorreyENorm p q x < ⊤

theorem memDiscreteCubeMorrey_def {d : ℕ} {p q : ℝ} {x : (Fin d → ℤ) → ℝ} :
    MemDiscreteCubeMorrey p q x ↔ discreteCubeMorreyENorm p q x < ⊤ := Iff.rfl

private lemma cubeCard_pos {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    (0 : ℝ) < ((discreteSymmCube m N).card : ℝ) := by
  exact_mod_cast (discreteSymmCube_nonempty m N).card_pos

private lemma one_le_cubeCard {d : ℕ} (m : Fin d → ℤ) (N : ℕ) :
    (1 : ℝ) ≤ ((discreteSymmCube m N).card : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt (discreteSymmCube_nonempty m N).card_pos

private lemma cubeLocalTerm_nonneg {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ)
    (m : Fin d → ℤ) (N : ℕ) :
    0 ≤ ((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
      (∑ k ∈ discreteSymmCube m N, |x k| ^ p) ^ (1 / p) :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

/-- Nonnegativity of `discreteCubeMorreyNorm`. -/
theorem discreteCubeMorreyNorm_nonneg {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) :
    0 ≤ discreteCubeMorreyNorm p q x := ENNReal.toReal_nonneg

/-- Each local cube quantity is bounded above by `discreteCubeMorreyENorm`. -/
theorem ofReal_cube_le_discreteCubeMorreyENorm {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ)
    (m : Fin d → ℤ) (N : ℕ) :
    ENNReal.ofReal (((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
      (∑ k ∈ discreteSymmCube m N, |x k| ^ p) ^ (1 / p)) ≤ discreteCubeMorreyENorm p q x :=
  le_iSup₂ (f := fun (m : Fin d → ℤ) (N : ℕ) ↦
    ENNReal.ofReal (((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
      (∑ k ∈ discreteSymmCube m N, |x k| ^ p) ^ (1 / p))) m N

/-- Each local cube quantity is bounded above by `discreteCubeMorreyNorm` for `x ∈ l^p_q(ℤ^d)`. -/
theorem cube_rpow_mul_sum_le_discreteCubeMorreyNorm {d : ℕ} {p q : ℝ} {x : (Fin d → ℤ) → ℝ}
    (hx : MemDiscreteCubeMorrey p q x) (m : Fin d → ℤ) (N : ℕ) :
    ((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
      (∑ k ∈ discreteSymmCube m N, |x k| ^ p) ^ (1 / p) ≤ discreteCubeMorreyNorm p q x := by
  have h := ENNReal.toReal_mono hx.ne (ofReal_cube_le_discreteCubeMorreyENorm p q x m N)
  rwa [ENNReal.toReal_ofReal (cubeLocalTerm_nonneg p q x m N)] at h

/-- The zero sequence has extended discrete Morrey norm `0` for `p > 0`. -/
theorem discreteCubeMorreyENorm_zero {d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ) :
    discreteCubeMorreyENorm (d := d) p q 0 = 0 := by
  rw [discreteCubeMorreyENorm]
  exact le_antisymm (iSup₂_le fun _ _ ↦ by
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']) bot_le

/-- The zero sequence has real discrete Morrey norm `0` for `p > 0`. -/
theorem discreteCubeMorreyNorm_zero {d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ) :
    discreteCubeMorreyNorm (d := d) p q 0 = 0 := by
  rw [discreteCubeMorreyNorm, discreteCubeMorreyENorm_zero hp, ENNReal.toReal_zero]

/-- Non-vacuity witness: the zero sequence belongs to `l^p_q(ℤ^d)` for every `p > 0`. -/
theorem memDiscreteCubeMorrey_zero {d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ) :
    MemDiscreteCubeMorrey (d := d) p q 0 := by
  rw [MemDiscreteCubeMorrey, discreteCubeMorreyENorm_zero hp]; exact ENNReal.zero_lt_top

/-- Pointwise extended lower bound: `|x(m)| ≤ ‖x‖_{l^p_q(ℤ^d)}` (in `ℝ≥0∞`) for `p > 0`. -/
theorem ofReal_abs_le_discreteCubeMorreyENorm {d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ)
    (x : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    ENNReal.ofReal |x m| ≤ discreteCubeMorreyENorm p q x := by
  have h := ofReal_cube_le_discreteCubeMorreyENorm p q x m 0
  rwa [discreteSymmCube_zero, Finset.card_singleton, Nat.cast_one, Real.one_rpow, one_mul,
    Finset.sum_singleton, ← Real.rpow_mul (abs_nonneg (x m)), mul_one_div_cancel hp.ne',
    Real.rpow_one] at h

/-- Pointwise lower bound: `|x(m)| ≤ ‖x‖_{l^p_q(ℤ^d)}` for `p > 0` and `x ∈ l^p_q(ℤ^d)`. -/
theorem abs_le_discreteCubeMorreyNorm {d : ℕ} {p : ℝ} (hp : 0 < p) {q : ℝ} {x : (Fin d → ℤ) → ℝ}
    (hx : MemDiscreteCubeMorrey p q x) (m : Fin d → ℤ) :
    |x m| ≤ discreteCubeMorreyNorm p q x := by
  have h := ENNReal.toReal_mono hx.ne (ofReal_abs_le_discreteCubeMorreyENorm hp q x m)
  rwa [ENNReal.toReal_ofReal (abs_nonneg (x m))] at h

/-- Definiteness of `discreteCubeMorreyENorm` for `p > 0`. -/
theorem discreteCubeMorreyENorm_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ)
    {x : (Fin d → ℤ) → ℝ} : discreteCubeMorreyENorm p q x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun h ↦ h ▸ discreteCubeMorreyENorm_zero hp q⟩
  have hm : ENNReal.ofReal |x m| = 0 :=
    le_antisymm (h ▸ ofReal_abs_le_discreteCubeMorreyENorm hp q x m) bot_le
  rw [ENNReal.ofReal_eq_zero] at hm
  exact abs_eq_zero.mp (le_antisymm hm (abs_nonneg (x m)))

/-- Definiteness of `discreteCubeMorreyNorm` on `l^p_q(ℤ^d)` for `p > 0`. -/
theorem discreteCubeMorreyNorm_eq_zero_iff {d : ℕ} {p : ℝ} (hp : 0 < p) {q : ℝ}
    {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x) :
    discreteCubeMorreyNorm p q x = 0 ↔ x = 0 := by
  rw [discreteCubeMorreyNorm, ENNReal.toReal_eq_zero_iff, or_iff_left hx.ne,
    discreteCubeMorreyENorm_eq_zero_iff hp q]

/-- Monotonicity of `discreteCubeMorreyENorm` under pointwise absolute-value domination for
`p > 0`. -/
theorem discreteCubeMorreyENorm_mono_abs {d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ)
    {x y : (Fin d → ℤ) → ℝ} (hxy : ∀ k, |x k| ≤ |y k|) :
    discreteCubeMorreyENorm p q x ≤ discreteCubeMorreyENorm p q y := by
  refine iSup₂_le fun m N ↦ le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_cube_le_discreteCubeMorreyENorm p q y m N)
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hxy k) hp.le)
    (one_div_nonneg.mpr hp.le)

/-- Closure of `MemDiscreteCubeMorrey` under pointwise absolute-value domination for `p > 0`. -/
theorem MemDiscreteCubeMorrey.of_abs_le {d : ℕ} {p : ℝ} (hp : 0 < p) {q : ℝ}
    {x y : (Fin d → ℤ) → ℝ} (hy : MemDiscreteCubeMorrey p q y) (hxy : ∀ k, |x k| ≤ |y k|) :
    MemDiscreteCubeMorrey p q x := (discreteCubeMorreyENorm_mono_abs hp q hxy).trans_lt hy

/-- Negation invariance of `discreteCubeMorreyENorm`. -/
theorem discreteCubeMorreyENorm_neg {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyENorm p q (-x) = discreteCubeMorreyENorm p q x := by
  simp only [discreteCubeMorreyENorm, Pi.neg_apply, abs_neg]

/-- Negation invariance of `discreteCubeMorreyNorm`. -/
theorem discreteCubeMorreyNorm_neg {d : ℕ} (p q : ℝ) (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyNorm p q (-x) = discreteCubeMorreyNorm p q x := by
  rw [discreteCubeMorreyNorm, discreteCubeMorreyENorm_neg, discreteCubeMorreyNorm]

/-- Closure of `MemDiscreteCubeMorrey` under negation. -/
theorem MemDiscreteCubeMorrey.neg {d : ℕ} {p q : ℝ} {x : (Fin d → ℤ) → ℝ}
    (hx : MemDiscreteCubeMorrey p q x) : MemDiscreteCubeMorrey p q (-x) := by
  rwa [MemDiscreteCubeMorrey, discreteCubeMorreyENorm_neg]

/-- Absolute homogeneity of `discreteCubeMorreyENorm` for `p > 0`. -/
theorem discreteCubeMorreyENorm_smul {d : ℕ} {p : ℝ} (hp : 0 < p) (q c : ℝ)
    (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyENorm p q (c • x) = ENNReal.ofReal |c| * discreteCubeMorreyENorm p q x := by
  rw [discreteCubeMorreyENorm, discreteCubeMorreyENorm, ENNReal.mul_iSup]
  refine iSup_congr fun m ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun N ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c)]
  congr 1
  have hsum :
      ∑ k ∈ discreteSymmCube m N, |(c • x) k| ^ p =
        |c| ^ p * ∑ k ∈ discreteSymmCube m N, |x k| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul,
      Real.mul_rpow (abs_nonneg c) (abs_nonneg (x k))]
  rw [hsum,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
  ring

/-- Absolute homogeneity of `discreteCubeMorreyNorm` for `p > 0`. -/
theorem discreteCubeMorreyNorm_smul {d : ℕ} {p : ℝ} (hp : 0 < p) (q c : ℝ)
    (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyNorm p q (c • x) = |c| * discreteCubeMorreyNorm p q x := by
  rw [discreteCubeMorreyNorm, discreteCubeMorreyENorm_smul hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), discreteCubeMorreyNorm]

/-- Closure of `MemDiscreteCubeMorrey` under scalar multiplication for `p > 0`. -/
theorem MemDiscreteCubeMorrey.smul {d : ℕ} {p : ℝ} (hp : 0 < p) {q : ℝ} (c : ℝ)
    {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x) :
    MemDiscreteCubeMorrey p q (c • x) := by
  rw [MemDiscreteCubeMorrey, discreteCubeMorreyENorm_smul hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

/-- Minkowski triangle inequality for `discreteCubeMorreyENorm` when `1 ≤ p`. -/
theorem discreteCubeMorreyENorm_add_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (q : ℝ)
    (x y : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyENorm p q (x + y) ≤
      discreteCubeMorreyENorm p q x + discreteCubeMorreyENorm p q y := by
  refine iSup₂_le fun m N ↦ ?_
  set S := discreteSymmCube m N
  set w := (S.card : ℝ) ^ (1 / q - 1 / p)
  have hw : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmul :
      w * (∑ k ∈ S, |(x + y) k| ^ p) ^ (1 / p) ≤
        w * (∑ k ∈ S, |x k| ^ p) ^ (1 / p) + w * (∑ k ∈ S, |y k| ^ p) ^ (1 / p) := by
    simpa only [Pi.add_apply, mul_add] using
      mul_le_mul_of_nonneg_left (Real.Lp_add_le S x y hp) hw
  calc
    ENNReal.ofReal (w * (∑ k ∈ S, |(x + y) k| ^ p) ^ (1 / p))
      ≤ ENNReal.ofReal (w * (∑ k ∈ S, |x k| ^ p) ^ (1 / p) +
          w * (∑ k ∈ S, |y k| ^ p) ^ (1 / p)) := ENNReal.ofReal_le_ofReal hmul
    _ = ENNReal.ofReal (w * (∑ k ∈ S, |x k| ^ p) ^ (1 / p)) +
          ENNReal.ofReal (w * (∑ k ∈ S, |y k| ^ p) ^ (1 / p)) :=
      ENNReal.ofReal_add (cubeLocalTerm_nonneg p q x m N) (cubeLocalTerm_nonneg p q y m N)
    _ ≤ discreteCubeMorreyENorm p q x + discreteCubeMorreyENorm p q y :=
      add_le_add (ofReal_cube_le_discreteCubeMorreyENorm p q x m N)
        (ofReal_cube_le_discreteCubeMorreyENorm p q y m N)

/-- Closure of `MemDiscreteCubeMorrey` under addition for `1 ≤ p`. -/
theorem MemDiscreteCubeMorrey.add {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {q : ℝ}
    {x y : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x)
    (hy : MemDiscreteCubeMorrey p q y) : MemDiscreteCubeMorrey p q (x + y) :=
  (discreteCubeMorreyENorm_add_le hp q x y).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)

/-- Closure of `MemDiscreteCubeMorrey` under subtraction for `1 ≤ p`. -/
theorem MemDiscreteCubeMorrey.sub {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {q : ℝ}
    {x y : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x)
    (hy : MemDiscreteCubeMorrey p q y) : MemDiscreteCubeMorrey p q (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hp hy.neg

/-- Triangle inequality for `discreteCubeMorreyNorm` on `l^p_q(ℤ^d)` when `1 ≤ p`. -/
theorem discreteCubeMorreyNorm_add_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {q : ℝ}
    {x y : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q x)
    (hy : MemDiscreteCubeMorrey p q y) :
    discreteCubeMorreyNorm p q (x + y) ≤
      discreteCubeMorreyNorm p q x + discreteCubeMorreyNorm p q y := by
  calc
    discreteCubeMorreyNorm p q (x + y)
      ≤ (discreteCubeMorreyENorm p q x + discreteCubeMorreyENorm p q y).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx.ne, hy.ne⟩)
        (discreteCubeMorreyENorm_add_le hp q x y)
    _ = discreteCubeMorreyNorm p q x + discreteCubeMorreyNorm p q y :=
      ENNReal.toReal_add hx.ne hy.ne

/-! ### 2. Exponent Monotonicity, Diagonal `ℓ^p` Identification, and Witnesses -/

/-- Antitonicity in the second exponent `q`: if `0 < q₁ ≤ q₂`, then
`‖x‖_{l^p_{q₂}(ℤ^d)} ≤ ‖x‖_{l^p_{q₁}(ℤ^d)}` (equivalently `l^p_{q₁}(ℤ^d) ⊆ l^p_{q₂}(ℤ^d)`). -/
theorem discreteCubeMorreyENorm_le_of_le_right {d : ℕ} (p : ℝ) {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyENorm p q₂ x ≤ discreteCubeMorreyENorm p q₁ x := by
  refine iSup₂_le fun m N ↦ le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_cube_le_discreteCubeMorreyENorm p q₁ x m N)
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  exact Real.rpow_le_rpow_of_exponent_le (one_le_cubeCard m N)
    (sub_le_sub_right (one_div_le_one_div_of_le hq₁ hq) (1 / p))

/-- Inclusion in the second exponent: `0 < q₁ ≤ q₂` implies `l^p_{q₁}(ℤ^d) ⊆ l^p_{q₂}(ℤ^d)`. -/
theorem MemDiscreteCubeMorrey.mono_right {d : ℕ} {p q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p q₁ x) : MemDiscreteCubeMorrey p q₂ x :=
  (discreteCubeMorreyENorm_le_of_le_right p hq₁ hq x).trans_lt hx

/-- Monotonicity in the first exponent `p`: if `0 < p₁ ≤ p₂`, then
`‖x‖_{l^{p₁}_q(ℤ^d)} ≤ ‖x‖_{l^{p₂}_q(ℤ^d)}` (equivalently `l^{p₂}_q(ℤ^d) ⊆ l^{p₁}_q(ℤ^d)`),
proved by the finite power-mean / Hölder inequality on each symmetric cube. -/
theorem discreteCubeMorreyENorm_le_of_le_left {d : ℕ} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp : p₁ ≤ p₂) (q : ℝ) (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyENorm p₁ q x ≤ discreteCubeMorreyENorm p₂ q x := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp
  have hr : 1 ≤ p₂ / p₁ := (one_le_div hp₁).mpr hp
  refine iSup₂_le fun m N ↦ le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_cube_le_discreteCubeMorreyENorm p₂ q x m N)
  set S := discreteSymmCube m N
  have hcard : (0 : ℝ) < (S.card : ℝ) := cubeCard_pos m N
  have hsum_nonneg : 0 ≤ ∑ k ∈ S, |x k| ^ p₁ :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hholder :
      (∑ k ∈ S, |x k| ^ p₁) ^ (p₂ / p₁) ≤
        (S.card : ℝ) ^ (p₂ / p₁ - 1) * ∑ k ∈ S, |x k| ^ p₂ := by
    refine (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := S) (f := fun k ↦ |x k| ^ p₁) hr
      (fun k _ ↦ Real.rpow_nonneg (abs_nonneg (x k)) p₁)).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg (x k)), mul_div_cancel₀ _ hp₁.ne']
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg _) hholder
    (one_div_nonneg.mpr hp₂.le)
  rw [← Real.rpow_mul hsum_nonneg,
    Real.mul_rpow (Real.rpow_nonneg hcard.le _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hcard.le] at hpow
  have hexp1 : p₂ / p₁ * (1 / p₂) = 1 / p₁ := by field_simp [hp₁.ne', hp₂.ne']
  have hexp2 : (p₂ / p₁ - 1) * (1 / p₂) = 1 / p₁ - 1 / p₂ := by field_simp [hp₁.ne', hp₂.ne']
  rw [hexp1, hexp2] at hpow
  refine (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hcard.le (1 / q - 1 / p₁))).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add hcard]; congr 2; ring

/-- Inclusion in the first exponent: `0 < p₁ ≤ p₂` implies `l^{p₂}_q(ℤ^d) ⊆ l^{p₁}_q(ℤ^d)`. -/
theorem MemDiscreteCubeMorrey.mono_left {d : ℕ} {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂)
    {x : (Fin d → ℤ) → ℝ} (hx : MemDiscreteCubeMorrey p₂ q x) : MemDiscreteCubeMorrey p₁ q x :=
  (discreteCubeMorreyENorm_le_of_le_left hp₁ hp q x).trans_lt hx

private lemma exists_subset_discreteSymmCube_zero {d : ℕ} (s : Finset (Fin d → ℤ)) :
    ∃ N : ℕ, s ⊆ discreteSymmCube (0 : Fin d → ℤ) N := by
  refine ⟨s.sup fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs, fun k hk ↦ ?_⟩
  rw [mem_discreteSymmCube_iff_abs]; intro i; simp only [Pi.zero_apply, sub_zero]
  have h1 : (k i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs :=
    Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup fun j : Fin d ↦ (k j).natAbs) ≤
      s.sup fun k' ↦ Finset.univ.sup fun j : Fin d ↦ (k' j).natAbs :=
    Finset.le_sup (f := fun k' ↦ Finset.univ.sup fun j : Fin d ↦ (k' j).natAbs) hk
  rw [← Int.natCast_natAbs]; exact_mod_cast h1.trans h2

/-- Diagonal identification `l^p_p(ℤ^d) = ℓ^p(ℤ^d)`: for `p > 0`,
`discreteCubeMorreyENorm p p x = (∑' k : Fin d → ℤ, ENNReal.ofReal (|x k| ^ p)) ^ (1 / p)`. -/
theorem discreteCubeMorreyENorm_diag_eq_tsum {d : ℕ} {p : ℝ} (hp : 0 < p)
    (x : (Fin d → ℤ) → ℝ) :
    discreteCubeMorreyENorm p p x =
      (∑' k : Fin d → ℤ, ENNReal.ofReal (|x k| ^ p)) ^ (1 / p) := by
  have hinv : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  have hcube : ∀ (m : Fin d → ℤ) (N : ℕ),
      ENNReal.ofReal (((discreteSymmCube m N).card : ℝ) ^ (1 / p - 1 / p) *
          (∑ k ∈ discreteSymmCube m N, |x k| ^ p) ^ (1 / p)) =
        (∑ k ∈ discreteSymmCube m N, ENNReal.ofReal (|x k| ^ p)) ^ (1 / p) := fun m N ↦ by
    rw [sub_self, Real.rpow_zero, one_mul,
      ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hinv,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  refine le_antisymm (iSup₂_le fun m N ↦ by
    rw [hcube m N]; exact ENNReal.rpow_le_rpow (sum_le_tsum (discreteSymmCube m N)) hinv) ?_
  rw [← ENNReal.rpow_le_rpow_iff hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  obtain ⟨N, hN⟩ := exists_subset_discreteSymmCube_zero s
  calc
    ∑ k ∈ s, ENNReal.ofReal (|x k| ^ p)
      ≤ ∑ k ∈ discreteSymmCube 0 N, ENNReal.ofReal (|x k| ^ p) := Finset.sum_le_sum_of_subset hN
    _ = ((∑ k ∈ discreteSymmCube 0 N, ENNReal.ofReal (|x k| ^ p)) ^ (1 / p)) ^ p := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ = (ENNReal.ofReal (((discreteSymmCube 0 N).card : ℝ) ^ (1 / p - 1 / p) *
          (∑ k ∈ discreteSymmCube 0 N, |x k| ^ p) ^ (1 / p))) ^ p := by rw [hcube 0 N]
    _ ≤ discreteCubeMorreyENorm p p x ^ p :=
      ENNReal.rpow_le_rpow (ofReal_cube_le_discreteCubeMorreyENorm p p x 0 N) hp.le

/-- Exact extended discrete Morrey norm of a Kronecker delta `Pi.single m a` when `0 < p ≤ q`. -/
theorem discreteCubeMorreyENorm_single {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (m : Fin d → ℤ) (a : ℝ) :
    discreteCubeMorreyENorm p q (Pi.single m a) = ENNReal.ofReal |a| := by
  set x : (Fin d → ℤ) → ℝ := Pi.single m a with hx_def
  refine le_antisymm (iSup₂_le fun m' N ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · set S := discreteSymmCube m' N
    have hcard : (S.card : ℝ) ^ (1 / q - 1 / p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_cubeCard m' N)
        (sub_nonpos.mpr (one_div_le_one_div_of_le hp hpq))
    have hsum : ∑ k ∈ S, |x k| ^ p ≤ |a| ^ p := by
      by_cases hm : m ∈ S
      · rw [Finset.sum_eq_single m
          (fun k _ hkm ↦ by simp [hx_def, Pi.single_eq_of_ne hkm, Real.zero_rpow hp.ne'])
          (fun h ↦ absurd hm h), hx_def, Pi.single_eq_same]
      · rw [Finset.sum_eq_zero fun k hk ↦ by
          simp [hx_def, Pi.single_eq_of_ne (fun (h : k = m) ↦ hm (h ▸ hk)), Real.zero_rpow hp.ne']]
        exact Real.rpow_nonneg (abs_nonneg a) p
    have hrpow : (∑ k ∈ S, |x k| ^ p) ^ (1 / p) ≤ |a| := by
      calc
        (∑ k ∈ S, |x k| ^ p) ^ (1 / p) ≤ (|a| ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum (one_div_nonneg.mpr hp.le)
        _ = |a| := by rw [← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hp.ne', Real.rpow_one]
    calc
      (S.card : ℝ) ^ (1 / q - 1 / p) * (∑ k ∈ S, |x k| ^ p) ^ (1 / p) ≤ 1 * |a| :=
        mul_le_mul hcard hrpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
          zero_le_one
      _ = |a| := one_mul |a|
  · have h := ofReal_abs_le_discreteCubeMorreyENorm hp q x m
    rwa [hx_def, Pi.single_eq_same] at h

/-- Exact real discrete Morrey norm of a Kronecker delta `Pi.single m a` when `0 < p ≤ q`. -/
theorem discreteCubeMorreyNorm_single {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (m : Fin d → ℤ) (a : ℝ) : discreteCubeMorreyNorm p q (Pi.single m a) = |a| := by
  rw [discreteCubeMorreyNorm, discreteCubeMorreyENorm_single hp hpq,
    ENNReal.toReal_ofReal (abs_nonneg a)]

/-- Non-trivial membership witness: every Kronecker delta `Pi.single m a` belongs to
`l^p_q(ℤ^d)` whenever `0 < p ≤ q`. -/
theorem memDiscreteCubeMorrey_single {d : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (m : Fin d → ℤ) (a : ℝ) : MemDiscreteCubeMorrey p q (Pi.single m a) := by
  rw [MemDiscreteCubeMorrey, discreteCubeMorreyENorm_single hp hpq]; exact ENNReal.ofReal_lt_top

/-- Non-tautology witness: for `d > 0` and `q > 0`, the constant-`1` sequence does not belong to
`l^p_q(ℤ^d)`. -/
theorem not_memDiscreteCubeMorrey_const_one {d : ℕ} (hd : 0 < d) (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ¬ MemDiscreteCubeMorrey (d := d) p q (fun _ ↦ (1 : ℝ)) := by
  intro hmem
  set M := discreteCubeMorreyNorm (d := d) p q (fun _ ↦ (1 : ℝ))
  have hM : 0 ≤ M := discreteCubeMorreyNorm_nonneg p q _
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ q)
  have hbound := cube_rpow_mul_sum_le_discreteCubeMorreyNorm hmem 0 N
  have hsum : ∑ _k ∈ discreteSymmCube (0 : Fin d → ℤ) N, |(1 : ℝ)| ^ p =
      ((discreteSymmCube (0 : Fin d → ℤ) N).card : ℝ) := by simp
  rw [hsum, ← Real.rpow_add (cubeCard_pos 0 N), sub_add_cancel, card_discreteSymmCube] at hbound
  have hN_le_card : (N : ℝ) < (((2 * N + 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast (show N < 2 * N + 1 by omega).trans_le (Nat.le_self_pow hd.ne' (2 * N + 1))
  have hpow : (M ^ q) ^ (1 / q) < ((((2 * N + 1) ^ d : ℕ) : ℝ)) ^ (1 / q) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg hM q) (hN.trans hN_le_card) (one_div_pos.mpr hq)
  rw [← Real.rpow_mul hM, mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
  exact hpow.not_ge hbound

/-! ### 3. Banach Space Structure on `DiscreteCubeMorreySpace d p q` -/

/-- The unweighted discrete Morrey space `l^p_q(ℤ^d)` of sequences `x : (Fin d → ℤ) → ℝ` with
finite discrete Morrey norm `discreteCubeMorreyENorm p q x < ⊤`. -/
@[ext]
structure DiscreteCubeMorreySpace (d : ℕ) (p q : ℝ) where
  /-- The underlying sequence on `ℤ^d`. -/
  toFun : (Fin d → ℤ) → ℝ
  /-- Proof that the sequence has finite discrete Morrey extended norm. -/
  mem : MemDiscreteCubeMorrey p q toFun

/-- Function coercion for elements of `DiscreteCubeMorreySpace d p q`. -/
instance instFunLikeDiscreteCubeMorreySpace (d : ℕ) (p q : ℝ) :
    FunLike (DiscreteCubeMorreySpace d p q) (Fin d → ℤ) ℝ where
  coe x := x.toFun
  coe_injective x y h := by cases x; cases y; congr

@[simp] theorem DiscreteCubeMorreySpace.coe_mk {d : ℕ} {p q : ℝ} (x : (Fin d → ℤ) → ℝ)
    (hx : MemDiscreteCubeMorrey p q x) :
    ((⟨x, hx⟩ : DiscreteCubeMorreySpace d p q) : (Fin d → ℤ) → ℝ) = x := rfl

theorem DiscreteCubeMorreySpace.mem_coe {d : ℕ} {p q : ℝ} (x : DiscreteCubeMorreySpace d p q) :
    MemDiscreteCubeMorrey p q x := x.mem

/-- Norm on `DiscreteCubeMorreySpace d p q` given by `discreteCubeMorreyNorm`. -/
noncomputable instance instNormDiscreteCubeMorreySpace (d : ℕ) (p q : ℝ) :
    Norm (DiscreteCubeMorreySpace d p q) where
  norm x := discreteCubeMorreyNorm p q x

theorem DiscreteCubeMorreySpace.norm_def {d : ℕ} {p q : ℝ} (x : DiscreteCubeMorreySpace d p q) :
    ‖x‖ = discreteCubeMorreyNorm p q x := rfl

section Banach

variable {d : ℕ} {p q : ℝ} [hp : Fact (1 ≤ p)]

/-- Additive commutative group structure on `DiscreteCubeMorreySpace d p q` for `1 ≤ p`. -/
instance instAddCommGroupDiscreteCubeMorreySpace :
    AddCommGroup (DiscreteCubeMorreySpace d p q) where
  zero := ⟨0, memDiscreteCubeMorrey_zero (zero_lt_one.trans_le hp.out) q⟩
  add x y := ⟨x + y, x.mem.add hp.out y.mem⟩
  neg x := ⟨-x, x.mem.neg⟩
  sub x y := ⟨x - y, x.mem.sub hp.out y.mem⟩
  nsmul n x := ⟨(n : ℝ) • (x : (Fin d → ℤ) → ℝ), x.mem.smul (zero_lt_one.trans_le hp.out) n⟩
  zsmul n x := ⟨(n : ℝ) • (x : (Fin d → ℤ) → ℝ), x.mem.smul (zero_lt_one.trans_le hp.out) n⟩
  add_assoc x y z := by ext k; exact add_assoc (x k) (y k) (z k)
  zero_add x := by ext k; exact zero_add (x k)
  add_zero x := by ext k; exact add_zero (x k)
  neg_add_cancel x := by ext k; exact neg_add_cancel (x k)
  add_comm x y := by ext k; exact add_comm (x k) (y k)
  sub_eq_add_neg x y := by ext k; exact sub_eq_add_neg (x k) (y k)
  nsmul_zero x := by ext k; change (((0 : ℕ) : ℝ)) * x k = 0; simp
  nsmul_succ n x := by
    ext k; change (((n + 1 : ℕ) : ℝ)) * x k = (n : ℝ) * x k + x k; push_cast; ring
  zsmul_zero' x := by ext k; change (((0 : ℤ) : ℝ)) * x k = 0; simp
  zsmul_succ' n x := by
    ext k
    change (((Int.ofNat n.succ : ℤ) : ℝ)) * x k = (((Int.ofNat n : ℤ) : ℝ)) * x k + x k
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n x := by
    ext k
    change (((Int.negSucc n : ℤ) : ℝ)) * x k = -((((n.succ : ℕ) : ℝ)) * x k)
    rw [Int.cast_negSucc]; push_cast; ring

@[simp] theorem DiscreteCubeMorreySpace.coe_zero :
    ((0 : DiscreteCubeMorreySpace d p q) : (Fin d → ℤ) → ℝ) = 0 := rfl

@[simp] theorem DiscreteCubeMorreySpace.coe_add (x y : DiscreteCubeMorreySpace d p q) :
    ((x + y : DiscreteCubeMorreySpace d p q) : (Fin d → ℤ) → ℝ) = x + y := rfl

@[simp] theorem DiscreteCubeMorreySpace.coe_neg (x : DiscreteCubeMorreySpace d p q) :
    ((-x : DiscreteCubeMorreySpace d p q) : (Fin d → ℤ) → ℝ) = -x := rfl

@[simp] theorem DiscreteCubeMorreySpace.coe_sub (x y : DiscreteCubeMorreySpace d p q) :
    ((x - y : DiscreteCubeMorreySpace d p q) : (Fin d → ℤ) → ℝ) = x - y := rfl

/-- Real vector space structure on `DiscreteCubeMorreySpace d p q` for `1 ≤ p`. -/
instance instModuleDiscreteCubeMorreySpace : Module ℝ (DiscreteCubeMorreySpace d p q) where
  smul c x := ⟨c • x, x.mem.smul (zero_lt_one.trans_le hp.out) c⟩
  one_smul x := by ext k; exact one_smul ℝ (x k)
  mul_smul a b x := by ext k; exact mul_smul a b (x k)
  smul_zero a := by ext k; exact mul_zero a
  smul_add a x y := by ext k; exact mul_add a (x k) (y k)
  add_smul a b x := by ext k; exact add_mul a b (x k)
  zero_smul x := by ext k; exact zero_mul (x k)

@[simp] theorem DiscreteCubeMorreySpace.coe_smul (c : ℝ) (x : DiscreteCubeMorreySpace d p q) :
    ((c • x : DiscreteCubeMorreySpace d p q) : (Fin d → ℤ) → ℝ) = c • (x : (Fin d → ℤ) → ℝ) := rfl

/-- Norm axioms (`NormedSpace.Core`) for `DiscreteCubeMorreySpace d p q` when `1 ≤ p`. -/
theorem DiscreteCubeMorreySpace.normedSpaceCore :
    NormedSpace.Core ℝ (DiscreteCubeMorreySpace d p q) where
  norm_nonneg x := discreteCubeMorreyNorm_nonneg p q x
  norm_smul c x := by
    change discreteCubeMorreyNorm p q (c • (x : (Fin d → ℤ) → ℝ)) =
      ‖c‖ * discreteCubeMorreyNorm p q x
    rw [discreteCubeMorreyNorm_smul (zero_lt_one.trans_le hp.out), Real.norm_eq_abs]
  norm_triangle x y := discreteCubeMorreyNorm_add_le hp.out x.mem y.mem
  norm_eq_zero_iff x := by
    change discreteCubeMorreyNorm p q x = 0 ↔ x = 0
    rw [discreteCubeMorreyNorm_eq_zero_iff (zero_lt_one.trans_le hp.out) x.mem_coe]
    exact ⟨fun h ↦ DFunLike.coe_injective h, fun h ↦ by rw [h, DiscreteCubeMorreySpace.coe_zero]⟩

/-- Normed additive commutative group structure on `DiscreteCubeMorreySpace d p q` for `1 ≤ p`. -/
noncomputable instance instNormedAddCommGroupDiscreteCubeMorreySpace :
    NormedAddCommGroup (DiscreteCubeMorreySpace d p q) :=
  NormedAddCommGroup.ofCore DiscreteCubeMorreySpace.normedSpaceCore

/-- Real normed space structure on `DiscreteCubeMorreySpace d p q` for `1 ≤ p`. -/
noncomputable instance instNormedSpaceDiscreteCubeMorreySpace :
    NormedSpace ℝ (DiscreteCubeMorreySpace d p q) :=
  NormedSpace.ofCore DiscreteCubeMorreySpace.normedSpaceCore

/-- Pointwise evaluation bound in `DiscreteCubeMorreySpace d p q`. -/
theorem DiscreteCubeMorreySpace.abs_apply_le_norm (x : DiscreteCubeMorreySpace d p q)
    (k : Fin d → ℤ) : |x k| ≤ ‖x‖ :=
  abs_le_discreteCubeMorreyNorm (zero_lt_one.trans_le hp.out) x.mem k

/-- Pointwise distance bound in `DiscreteCubeMorreySpace d p q`. -/
theorem DiscreteCubeMorreySpace.dist_apply_le_dist (x y : DiscreteCubeMorreySpace d p q)
    (k : Fin d → ℤ) : dist (x k) (y k) ≤ dist x y := by
  rw [Real.dist_eq, dist_eq_norm]; exact DiscreteCubeMorreySpace.abs_apply_le_norm (x - y) k

private lemma tendsto_cube_local_sum {u : ℕ → DiscreteCubeMorreySpace d p q}
    {x : (Fin d → ℤ) → ℝ} (hpt : ∀ k, Tendsto (fun r ↦ u r k) atTop (𝓝 (x k)))
    (n : ℕ) (m : Fin d → ℤ) (N : ℕ) :
    Tendsto
      (fun r ↦ ((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
        (∑ k ∈ discreteSymmCube m N, |u n k - u r k| ^ p) ^ (1 / p))
      atTop (𝓝 (((discreteSymmCube m N).card : ℝ) ^ (1 / q - 1 / p) *
        (∑ k ∈ discreteSymmCube m N, |u n k - x k| ^ p) ^ (1 / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  exact tendsto_const_nhds.mul ((tendsto_finsetSum (discreteSymmCube m N) fun k _ ↦
    ((tendsto_const_nhds.sub (hpt k)).abs).rpow_const (Or.inr hp0.le)).rpow_const
    (Or.inr (one_div_nonneg.mpr hp0.le)))

/-- Completeness (Banach space theorem) for `DiscreteCubeMorreySpace d p q` when `1 ≤ p`. -/
instance instCompleteSpaceDiscreteCubeMorreySpace :
    CompleteSpace (DiscreteCubeMorreySpace d p q) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ k : Fin d → ℤ, CauchySeq (fun n ↦ u n k) := fun k ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦
      (DiscreteCubeMorreySpace.dist_apply_le_dist (u m) (u n) k).trans_lt (hN m hm n hn)⟩
  choose x hx using fun k ↦ cauchySeq_tendsto_of_complete (hpt_cauchy k)
  have htail : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      discreteCubeMorreyENorm p q ((u n : (Fin d → ℤ) → ℝ) - x) ≤ ENNReal.ofReal ε := by
    intro ε hε; obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N₀, fun n hn ↦ iSup₂_le fun m N ↦ ENNReal.ofReal_le_ofReal ?_⟩
    refine le_of_tendsto (tendsto_cube_local_sum hx n m N)
      (eventually_atTop.mpr ⟨N₀, fun r hr ↦ ?_⟩)
    have h1 := cube_rpow_mul_sum_le_discreteCubeMorreyNorm (u n - u r).mem m N
    have h2 : discreteCubeMorreyNorm p q (u n - u r) < ε := by
      simpa only [dist_eq_norm, DiscreteCubeMorreySpace.norm_def] using hN₀ n hn r hr
    exact h1.trans h2.le
  obtain ⟨N₁, hN₁⟩ := htail 1 zero_lt_one
  have hdiff_mem : MemDiscreteCubeMorrey p q ((u N₁ : (Fin d → ℤ) → ℝ) - x) :=
    (hN₁ N₁ le_rfl).trans_lt ENNReal.ofReal_lt_top
  have hx_mem : MemDiscreteCubeMorrey p q x := by
    have heq : x = (u N₁ : (Fin d → ℤ) → ℝ) - ((u N₁ : (Fin d → ℤ) → ℝ) - x) := by funext k; simp
    rw [heq]; exact (u N₁).mem.sub hp.out hdiff_mem
  refine ⟨⟨x, hx_mem⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, DiscreteCubeMorreySpace.norm_def, discreteCubeMorreyNorm]
  have hle : (discreteCubeMorreyENorm p q ((u n : (Fin d → ℤ) → ℝ) - x)).toReal ≤ ε / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN₀ n hn)
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at h
  exact hle.trans_lt (half_lt_self hε)

/-- Non-triviality witness for `DiscreteCubeMorreySpace d p q` when `1 ≤ p` and `p ≤ q`,
constructed from the Kronecker delta `Pi.single 0 1`. -/
instance instNontrivialDiscreteCubeMorreySpace [hpq : Fact (p ≤ q)] :
    Nontrivial (DiscreteCubeMorreySpace d p q) := by
  refine ⟨⟨Pi.single (M := fun _ : Fin d → ℤ ↦ ℝ) 0 1,
    memDiscreteCubeMorrey_single (zero_lt_one.trans_le hp.out) hpq.out 0 1⟩, 0, fun h ↦ ?_⟩
  have h0 : (Pi.single (M := fun _ : Fin d → ℤ ↦ ℝ) 0 1 0) = 0 := by
    simpa only [DiscreteCubeMorreySpace.coe_mk, DiscreteCubeMorreySpace.coe_zero,
      Pi.zero_apply] using congrArg (fun f : DiscreteCubeMorreySpace d p q ↦ f 0) h
  simp at h0

end Banach

/-! ### 4. One-Dimensional Unweighted Discrete Morrey Spaces `l^p_q(ℤ)` -/

/-- The `ℝ≥0∞`-valued 1D unweighted discrete Morrey norm on `ℤ`:
`‖x‖_{l^p_q(ℤ)} = sup_{m ∈ ℤ, N ∈ ℕ} |S_{m,N}|^{1/q - 1/p} (∑_{k ∈ S_{m,N}} |x(k)|^p)^{1/p}`. -/
noncomputable def discreteMorreyENorm (p q : ℝ) (x : ℤ → ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℤ) (N : ℕ),
    ENNReal.ofReal (((discreteSymmInterval m N).card : ℝ) ^ (1 / q - 1 / p) *
      (∑ k ∈ discreteSymmInterval m N, |x k| ^ p) ^ (1 / p))

theorem discreteMorreyENorm_def (p q : ℝ) (x : ℤ → ℝ) :
    discreteMorreyENorm p q x =
      ⨆ (m : ℤ) (N : ℕ),
        ENNReal.ofReal (((discreteSymmInterval m N).card : ℝ) ^ (1 / q - 1 / p) *
          (∑ k ∈ discreteSymmInterval m N, |x k| ^ p) ^ (1 / p)) := rfl

/-- The real-valued 1D unweighted discrete Morrey norm `(discreteMorreyENorm p q x).toReal`. -/
noncomputable def discreteMorreyNorm (p q : ℝ) (x : ℤ → ℝ) : ℝ := (discreteMorreyENorm p q x).toReal

theorem discreteMorreyNorm_def (p q : ℝ) (x : ℤ → ℝ) :
    discreteMorreyNorm p q x = (discreteMorreyENorm p q x).toReal := rfl

/-- Membership predicate for `l^p_q(ℤ)`: finite extended discrete Morrey norm. -/
def MemDiscreteMorrey (p q : ℝ) (x : ℤ → ℝ) : Prop := discreteMorreyENorm p q x < ⊤

theorem memDiscreteMorrey_def {p q : ℝ} {x : ℤ → ℝ} :
    MemDiscreteMorrey p q x ↔ discreteMorreyENorm p q x < ⊤ := Iff.rfl

/-- Exact identification of the 1D discrete Morrey extended norm with the `d = 1` cube norm. -/
theorem discreteMorreyENorm_eq_cube (p q : ℝ) (x : ℤ → ℝ) :
    discreteMorreyENorm p q x = discreteCubeMorreyENorm (d := 1) p q (fun k ↦ x (k 0)) := by
  have hterm : ∀ (m : ℤ) (N : ℕ),
      ((discreteSymmInterval m N).card : ℝ) ^ (1 / q - 1 / p) *
          (∑ k ∈ discreteSymmInterval m N, |x k| ^ p) ^ (1 / p) =
        ((discreteSymmCube (fun _ : Fin 1 ↦ m) N).card : ℝ) ^ (1 / q - 1 / p) *
          (∑ k ∈ discreteSymmCube (fun _ : Fin 1 ↦ m) N, |x (k 0)| ^ p) ^ (1 / p) := by
    intro m N
    rw [card_discreteSymmInterval, card_discreteSymmCube, pow_one,
      ← map_discreteSymmCube_fin_one m N, Finset.sum_map]
    rfl
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun m N ↦ ?_
    rw [hterm m N]
    exact ofReal_cube_le_discreteCubeMorreyENorm p q (fun k ↦ x (k 0)) (fun _ ↦ m) N
  · refine iSup₂_le fun m N ↦ ?_
    have hm : m = fun _ : Fin 1 ↦ m 0 := funext fun i ↦ congrArg m (Subsingleton.elim i 0)
    rw [hm, ← hterm (m 0) N]
    exact le_iSup₂ (f := fun (m : ℤ) (N : ℕ) ↦
      ENNReal.ofReal (((discreteSymmInterval m N).card : ℝ) ^ (1 / q - 1 / p) *
        (∑ k ∈ discreteSymmInterval m N, |x k| ^ p) ^ (1 / p))) (m 0) N

/-- Exact identification of the 1D discrete Morrey real norm with the `d = 1` cube norm. -/
theorem discreteMorreyNorm_eq_cube (p q : ℝ) (x : ℤ → ℝ) :
    discreteMorreyNorm p q x = discreteCubeMorreyNorm (d := 1) p q (fun k ↦ x (k 0)) := by
  rw [discreteMorreyNorm, discreteMorreyENorm_eq_cube, discreteCubeMorreyNorm]

/-- Exact equivalence of 1D and `d = 1` discrete Morrey space membership. -/
theorem memDiscreteMorrey_iff_cube (p q : ℝ) (x : ℤ → ℝ) :
    MemDiscreteMorrey p q x ↔ MemDiscreteCubeMorrey (d := 1) p q (fun k ↦ x (k 0)) := by
  rw [MemDiscreteMorrey, MemDiscreteCubeMorrey, discreteMorreyENorm_eq_cube]

/-- Nonnegativity of `discreteMorreyNorm`. -/
theorem discreteMorreyNorm_nonneg (p q : ℝ) (x : ℤ → ℝ) :
    0 ≤ discreteMorreyNorm p q x := ENNReal.toReal_nonneg

/-- The zero sequence has 1D extended discrete Morrey norm `0` for `p > 0`. -/
theorem discreteMorreyENorm_zero {p : ℝ} (hp : 0 < p) (q : ℝ) :
    discreteMorreyENorm p q 0 = 0 := by
  rw [discreteMorreyENorm_eq_cube]; exact discreteCubeMorreyENorm_zero hp q

/-- The zero sequence has 1D real discrete Morrey norm `0` for `p > 0`. -/
theorem discreteMorreyNorm_zero {p : ℝ} (hp : 0 < p) (q : ℝ) :
    discreteMorreyNorm p q 0 = 0 := by
  rw [discreteMorreyNorm, discreteMorreyENorm_zero hp, ENNReal.toReal_zero]

/-- Non-vacuity witness: the zero sequence belongs to `l^p_q(ℤ)` for every `p > 0`. -/
theorem memDiscreteMorrey_zero {p : ℝ} (hp : 0 < p) (q : ℝ) :
    MemDiscreteMorrey p q 0 := by
  rw [MemDiscreteMorrey, discreteMorreyENorm_zero hp]; exact ENNReal.zero_lt_top

/-- Pointwise lower bound in 1D: `|x(m)| ≤ ‖x‖_{l^p_q(ℤ)}` for `p > 0` and `x ∈ l^p_q(ℤ)`. -/
theorem abs_le_discreteMorreyNorm {p : ℝ} (hp : 0 < p) {q : ℝ} {x : ℤ → ℝ}
    (hx : MemDiscreteMorrey p q x) (m : ℤ) : |x m| ≤ discreteMorreyNorm p q x := by
  rw [discreteMorreyNorm_eq_cube]
  exact abs_le_discreteCubeMorreyNorm hp ((memDiscreteMorrey_iff_cube p q x).mp hx) (fun _ ↦ m)

/-- Definiteness of `discreteMorreyENorm` for `p > 0`. -/
theorem discreteMorreyENorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (q : ℝ) {x : ℤ → ℝ} :
    discreteMorreyENorm p q x = 0 ↔ x = 0 := by
  rw [discreteMorreyENorm_eq_cube, discreteCubeMorreyENorm_eq_zero_iff hp q]
  exact ⟨fun h ↦ funext fun m ↦ congrFun h (fun _ ↦ m), fun h ↦ by rw [h]; rfl⟩

/-- Absolute homogeneity of `discreteMorreyENorm` for `p > 0`. -/
theorem discreteMorreyENorm_smul {p : ℝ} (hp : 0 < p) (q c : ℝ) (x : ℤ → ℝ) :
    discreteMorreyENorm p q (c • x) = ENNReal.ofReal |c| * discreteMorreyENorm p q x := by
  rw [discreteMorreyENorm_eq_cube, discreteMorreyENorm_eq_cube]
  exact discreteCubeMorreyENorm_smul hp q c (fun k ↦ x (k 0))

/-- Absolute homogeneity of `discreteMorreyNorm` for `p > 0`. -/
theorem discreteMorreyNorm_smul {p : ℝ} (hp : 0 < p) (q c : ℝ) (x : ℤ → ℝ) :
    discreteMorreyNorm p q (c • x) = |c| * discreteMorreyNorm p q x := by
  rw [discreteMorreyNorm, discreteMorreyENorm_smul hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), discreteMorreyNorm]

/-- Closure of `MemDiscreteMorrey` under scalar multiplication for `p > 0`. -/
theorem MemDiscreteMorrey.smul {p : ℝ} (hp : 0 < p) {q : ℝ} (c : ℝ) {x : ℤ → ℝ}
    (hx : MemDiscreteMorrey p q x) : MemDiscreteMorrey p q (c • x) := by
  rw [MemDiscreteMorrey, discreteMorreyENorm_smul hp]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

/-- Minkowski triangle inequality for `discreteMorreyENorm` when `1 ≤ p`. -/
theorem discreteMorreyENorm_add_le {p : ℝ} (hp : 1 ≤ p) (q : ℝ) (x y : ℤ → ℝ) :
    discreteMorreyENorm p q (x + y) ≤
      discreteMorreyENorm p q x + discreteMorreyENorm p q y := by
  rw [discreteMorreyENorm_eq_cube, discreteMorreyENorm_eq_cube, discreteMorreyENorm_eq_cube]
  exact discreteCubeMorreyENorm_add_le hp q (fun k ↦ x (k 0)) (fun k ↦ y (k 0))

/-- Closure of `MemDiscreteMorrey` under addition for `1 ≤ p`. -/
theorem MemDiscreteMorrey.add {p : ℝ} (hp : 1 ≤ p) {q : ℝ} {x y : ℤ → ℝ}
    (hx : MemDiscreteMorrey p q x) (hy : MemDiscreteMorrey p q y) :
    MemDiscreteMorrey p q (x + y) :=
  (discreteMorreyENorm_add_le hp q x y).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)

/-- Antitonicity of `discreteMorreyENorm` in `q` for `0 < q₁ ≤ q₂`. -/
theorem discreteMorreyENorm_le_of_le_right (p : ℝ) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (x : ℤ → ℝ) : discreteMorreyENorm p q₂ x ≤ discreteMorreyENorm p q₁ x := by
  rw [discreteMorreyENorm_eq_cube, discreteMorreyENorm_eq_cube]
  exact discreteCubeMorreyENorm_le_of_le_right p hq₁ hq (fun k ↦ x (k 0))

/-- Monotonicity of `discreteMorreyENorm` in `p` for `0 < p₁ ≤ p₂`. -/
theorem discreteMorreyENorm_le_of_le_left {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (q : ℝ)
    (x : ℤ → ℝ) : discreteMorreyENorm p₁ q x ≤ discreteMorreyENorm p₂ q x := by
  rw [discreteMorreyENorm_eq_cube, discreteMorreyENorm_eq_cube]
  exact discreteCubeMorreyENorm_le_of_le_left hp₁ hp q (fun k ↦ x (k 0))

/-- Diagonal 1D identification `l^p_p(ℤ) = ℓ^p_1(ℤ)`: for `p > 0`,
`discreteMorreyENorm p p x = discreteWeightedLpENorm p (fun _ ↦ 1) x`. -/
theorem discreteMorreyENorm_diag_eq_weightedLp {p : ℝ} (hp : 0 < p) (x : ℤ → ℝ) :
    discreteMorreyENorm p p x = discreteWeightedLpENorm p (fun _ ↦ 1) x := by
  rw [discreteMorreyENorm_eq_cube, discreteCubeMorreyENorm_diag_eq_tsum hp,
    discreteWeightedLpENorm_def]
  congr 1
  simpa only [mul_one, Equiv.funUnique_apply, Fin.default_eq_zero] using
    (Equiv.funUnique (Fin 1) ℤ).tsum_eq (fun k : ℤ ↦ ENNReal.ofReal (|x k| ^ p))

/-- Diagonal 1D membership equivalence `MemDiscreteMorrey p p x ↔ MemDiscreteWeightedLp p 1 x`. -/
theorem memDiscreteMorrey_diag_iff_weightedLp {p : ℝ} (hp : 0 < p) (x : ℤ → ℝ) :
    MemDiscreteMorrey p p x ↔ MemDiscreteWeightedLp p (fun _ ↦ 1) x := by
  rw [MemDiscreteMorrey, memDiscreteWeightedLp_def, discreteMorreyENorm_diag_eq_weightedLp hp]

/-- Non-tautology witness: for `q > 0`, the constant-`1` sequence does not belong to `l^p_q(ℤ)`. -/
theorem not_memDiscreteMorrey_const_one (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ¬ MemDiscreteMorrey p q (fun _ ↦ (1 : ℝ)) := by
  rw [memDiscreteMorrey_iff_cube]; exact not_memDiscreteCubeMorrey_const_one zero_lt_one p hq

end MeasureTheory
