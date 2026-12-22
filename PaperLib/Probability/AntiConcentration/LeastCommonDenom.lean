module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration

/-!
# Least Common Denominator, Lévy Concentration, Tensorization, and Volumetric Nets

Reusable anti-concentration infrastructure for linear and vector random walks in Euclidean space:
1. Distance to the nearest integer `torusDist` and Euclidean torus distance `torusNorm`, with
   subadditivity, Lipschitz continuity, and Euclidean norm comparison.
2. The Rudelson–Vershynin Least Common Denominator `leastCommonDenom` and subvector Least Common
   Denominator `subvectorLCD`, Dirichlet pigeonhole nonemptiness, rescaling, coordinate-bound lower
   bounds, parameter antitonicity, and explicit `[Nontrivial]` unit-vector witnesses in `ℝ²`.
3. Scalar and vector Lévy concentration functions `levyConc` and `levyConcVec`, convolution
   contraction under independence, and Laplace-transform tensorization bounds for sums of squares
   of independent real random variables.
4. Volumetric `ε`-net existence and cardinality bounds on closed balls, unit spheres, and arbitrary
   linear subspaces of `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `ProbabilityTheory.torusDist`, `ProbabilityTheory.torusNorm`: distance to `ℤ` and `ℤ^ι`.
* `ProbabilityTheory.leastCommonDenom`, `ProbabilityTheory.restrictVec`,
  `ProbabilityTheory.subvectorLCD`: Least Common Denominator and subvector LCD.
* `ProbabilityTheory.leastCommonDenom_set_nonempty`,
  `ProbabilityTheory.leastCommonDenom_ge_inv_two_max_abs`: Dirichlet nonemptiness and `L^∞` lower
  bound for the Least Common Denominator.
* `ProbabilityTheory.levyConc`, `ProbabilityTheory.levyConcVec`: scalar and vector Lévy
  concentration functions, with `levyConc_add_indep_le` and `levyConcVec_add_indep_le`.
* `ProbabilityTheory.iIndepFun.measureReal_sum_sq_le_of_threshold`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_sq_le_of_small_ball`: single-scale and multi-scale
  small-ball tensorization for sums of squares of independent random variables.
* `ProbabilityTheory.exists_net_closedBall_euclidean`,
  `ProbabilityTheory.exists_net_unitSphere_euclidean`,
  `ProbabilityTheory.exists_net_closedBall_submodule`: volumetric `ε`-nets in Euclidean balls,
  spheres, and linear subspaces.

## References

* Vijay Bhattiprolu, Venkatesan Guruswami, Euiwoong Lee, Xuandi Ren, *Inapproximability of
  Finding Sparse Vectors in Codes, Subspaces, and Lattices*, arXiv:2410.02636 (2024) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Torus distance and Euclidean torus norm -/

section TorusNorm

/-- Distance from a real number `x` to the nearest integer, `|x - round x|`. -/
def torusDist (x : ℝ) : ℝ := |x - round x|

/-- Definitional expansion of `ProbabilityTheory.torusDist`. -/
theorem torusDist_def (x : ℝ) : torusDist x = |x - round x| := by rfl

/-- `torusDist x` is always nonnegative. -/
theorem torusDist_nonneg (x : ℝ) : 0 ≤ torusDist x := abs_nonneg _

/-- Every real number lies within distance `1 / 2` of an integer. -/
theorem torusDist_le_half (x : ℝ) : torusDist x ≤ 1 / 2 := abs_sub_round x

@[simp, grind =] theorem torusDist_zero : torusDist 0 = 0 := by simp [torusDist]

@[simp, grind =] theorem torusDist_int (k : ℤ) : torusDist k = 0 := by simp [torusDist]

/-- `torusDist x` is at most the distance from `x` to any integer `k`. -/
theorem torusDist_le_abs_sub_int (x : ℝ) (k : ℤ) : torusDist x ≤ |x - k| := round_le x k

/-- `torusDist x` is bounded above by `|x|`. -/
theorem torusDist_le_abs (x : ℝ) : torusDist x ≤ |x| := by
  simpa using torusDist_le_abs_sub_int x 0

@[simp, grind =]
theorem torusDist_neg (x : ℝ) : torusDist (-x) = torusDist x := by
  have h (y : ℝ) : torusDist (-y) ≤ torusDist y :=
    (torusDist_le_abs_sub_int (-y) (-round y)).trans_eq
      (by push_cast; rw [show -y - -(round y : ℝ) = -(y - round y) by ring, abs_neg]; rfl)
  exact le_antisymm (h x) (by simpa using h (-x))

@[simp, grind =]
theorem torusDist_add_int (x : ℝ) (k : ℤ) : torusDist (x + k) = torusDist x := by
  simp only [torusDist, round_add_intCast, Int.cast_add]; ring_nf

@[simp, grind =]
theorem torusDist_int_add (k : ℤ) (x : ℝ) : torusDist ((k : ℝ) + x) = torusDist x := by
  rw [add_comm, torusDist_add_int]

@[simp, grind =]
theorem torusDist_sub_int (x : ℝ) (k : ℤ) : torusDist (x - k) = torusDist x := by
  simpa [sub_eq_add_neg] using torusDist_add_int x (-k)

/-- Subadditivity of `torusDist` under addition. -/
theorem torusDist_add_le (x y : ℝ) : torusDist (x + y) ≤ torusDist x + torusDist y := by
  calc torusDist (x + y)
      ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| := torusDist_le_abs_sub_int _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _

/-- Triangle inequality for `torusDist` under subtraction. -/
theorem torusDist_sub_le (x y : ℝ) : torusDist (x - y) ≤ torusDist x + torusDist y := by
  simpa [sub_eq_add_neg] using torusDist_add_le x (-y)

/-- When `|x| ≤ 1 / 2`, the distance from `x` to `ℤ` equals `|x|`. -/
theorem torusDist_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : torusDist x = |x| := by
  rcases eq_or_ne x (1 / 2) with rfl | hx_ne
  · norm_num [torusDist]
  · obtain ⟨h1, h2⟩ := abs_le.mp hx
    have h0 : round x = 0 := round_eq_zero_iff.mpr ⟨h1, lt_of_le_of_ne h2 hx_ne⟩
    simp [torusDist, h0]

/-- Characterization of `torusDist x = |x|`. -/
theorem torusDist_eq_abs_iff {x : ℝ} : torusDist x = |x| ↔ |x| ≤ 1 / 2 :=
  ⟨fun h ↦ h ▸ torusDist_le_half x, torusDist_eq_abs_of_abs_le_half⟩

/-- `torusDist` is `1`-Lipschitz on `ℝ`. -/
theorem abs_torusDist_sub_le (x y : ℝ) : |torusDist x - torusDist y| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := torusDist_add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith [torusDist_le_abs (x - y)]
  · have h := torusDist_add_le (y - x) x
    rw [sub_add_cancel] at h
    linarith [torusDist_le_abs (y - x), abs_sub_comm y x]

/-- `torusDist` is continuous on `ℝ`. -/
theorem continuous_torusDist : Continuous torusDist :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [Real.dist_eq] at hy ⊢; exact (abs_torusDist_sub_le y x).trans_lt hy⟩

/-- Euclidean distance from a vector `v : ι → ℝ` to the integer lattice `ℤ^ι`. -/
def torusNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, torusDist (v i) ^ 2)

/-- Definitional expansion of `ProbabilityTheory.torusNorm`. -/
theorem torusNorm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    torusNorm v = Real.sqrt (∑ i, torusDist (v i) ^ 2) := by rfl

/-- `torusNorm v` is nonnegative. -/
theorem torusNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ torusNorm v :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem torusNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    torusNorm v ^ 2 = ∑ i, torusDist (v i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem torusNorm_zero {ι : Type*} [Fintype ι] : torusNorm (0 : ι → ℝ) = 0 := by
  simp [torusNorm]

@[simp, grind =]
theorem torusNorm_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) : torusNorm (-v) = torusNorm v := by
  simp [torusNorm]

private lemma torusNorm_eq_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    torusNorm v = ‖WithLp.toLp 2 (fun i ↦ torusDist (v i))‖ := by
  rw [EuclideanSpace.norm_eq, torusNorm_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Each coordinate's torus distance is bounded by `torusNorm v`. -/
theorem torusDist_le_torusNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    torusDist (v i) ≤ torusNorm v := by
  rw [← Real.sqrt_sq (torusDist_nonneg (v i)), torusNorm_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (torusDist (v j))) (Finset.mem_univ i))

/-- Subadditivity of `torusNorm` under vector addition. -/
theorem torusNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    torusNorm (u + v) ≤ torusNorm u + torusNorm v := by
  let tu : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ torusDist (u i))
  let tv : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ torusDist (v i))
  have hle : torusNorm (u + v) ≤ ‖tu + tv‖ := by
    rw [torusNorm_def, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hsq := pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_add_le (u i) (v i)) 2
    simpa [tu, tv, Real.norm_eq_abs, sq_abs] using hsq
  exact hle.trans ((norm_add_le tu tv).trans_eq
    (by rw [← torusNorm_eq_norm_toLp u, ← torusNorm_eq_norm_toLp v]))

/-- Triangle inequality for `torusNorm` under subtraction. -/
theorem torusNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    torusNorm (u - v) ≤ torusNorm u + torusNorm v := by
  simpa [sub_eq_add_neg] using torusNorm_add_le u (-v)

/-- `torusNorm v` never exceeds the Euclidean `L^2` norm `‖WithLp.toLp 2 v‖`. -/
theorem torusNorm_le_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    torusNorm v ≤ ‖WithLp.toLp 2 v‖ := by
  rw [torusNorm_def, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa [Real.norm_eq_abs] using
    pow_le_pow_left₀ (torusDist_nonneg (v i)) (torusDist_le_abs (v i)) 2

/-- When every coordinate satisfies `|v i| ≤ 1 / 2`, `torusNorm v` equals `‖WithLp.toLp 2 v‖`. -/
theorem torusNorm_eq_norm_of_forall_abs_le_half {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ i, |v i| ≤ 1 / 2) : torusNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [torusNorm_def, EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [torusDist_eq_abs_of_abs_le_half (hv i), WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- Universal upper bound `torusNorm v ≤ √|ι| / 2`. -/
theorem torusNorm_le_sqrt_card_div_two {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    torusNorm v ≤ Real.sqrt (Fintype.card ι) / 2 := by
  have hsum : ∑ i, torusDist (v i) ^ 2 ≤ (Fintype.card ι : ℝ) / 4 := by
    calc ∑ i, torusDist (v i) ^ 2
        ≤ ∑ _i : ι, (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (torusDist_nonneg (v i)) (torusDist_le_half (v i)) 2
      _ = (Fintype.card ι : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_div (Nat.cast_nonneg _), h4])

/-- `torusNorm` is continuous on `ι → ℝ`. -/
theorem continuous_torusNorm {ι : Type*} [Fintype ι] : Continuous (torusNorm (ι := ι)) := by
  have : Continuous torusDist := continuous_torusDist
  unfold torusNorm
  fun_prop

end TorusNorm

/-! ### 2. Least Common Denominator and subvector LCD -/

section LeastCommonDenom

/-- Coordinate restriction `v_I` of `v : Fin n → ℝ` to `I : Finset (Fin n)`, zeroing coordinates
outside `I`. -/
def restrictVec {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ I then v i else 0

/-- Definitional expansion of `ProbabilityTheory.restrictVec`. -/
theorem restrictVec_def {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) :
    restrictVec I v = fun i ↦ if i ∈ I then v i else 0 := by rfl

@[simp, grind =]
theorem restrictVec_apply {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    restrictVec I v i = if i ∈ I then v i else 0 := by rfl

@[simp, grind =]
theorem restrictVec_zero {n : ℕ} (I : Finset (Fin n)) :
    restrictVec I (0 : Fin n → ℝ) = 0 := by ext i; simp [restrictVec]

@[simp, grind =]
theorem restrictVec_empty {n : ℕ} (v : Fin n → ℝ) :
    restrictVec (∅ : Finset (Fin n)) v = 0 := by ext i; simp [restrictVec]

@[simp, grind =]
theorem restrictVec_univ {n : ℕ} (v : Fin n → ℝ) :
    restrictVec (Finset.univ : Finset (Fin n)) v = v := by ext i; simp [restrictVec]

@[simp, grind =]
theorem restrictVec_neg {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) :
    restrictVec I (-v) = -restrictVec I v := by
  ext i; by_cases hi : i ∈ I <;> simp [restrictVec, hi]

@[simp, grind =]
theorem restrictVec_smul {n : ℕ} (I : Finset (Fin n)) (c : ℝ) (v : Fin n → ℝ) :
    restrictVec I (c • v) = c • restrictVec I v := by
  ext i; by_cases hi : i ∈ I <;> simp [restrictVec, hi]

/-- Squared Euclidean norm of `restrictVec I v` as the sum of squares over `I`. -/
theorem norm_restrictVec_sq {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (restrictVec I v)‖ ^ 2 = ∑ i ∈ I, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [restrictVec_apply, Real.norm_eq_abs, sq_abs]
  have hite (i : Fin n) : (if i ∈ I then v i else 0) ^ 2 = if i ∈ I then v i ^ 2 else 0 := by
    split_ifs <;> simp
  simp_rw [hite]
  simp [Finset.sum_ite_mem]

/-- Coordinate restriction does not increase the Euclidean `L^2` norm. -/
theorem norm_restrictVec_le {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (restrictVec I v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [restrictVec_apply, Real.norm_eq_abs, sq_abs]
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (v i)

/-- Coordinate restriction does not increase `torusNorm`. -/
theorem torusNorm_restrictVec_le {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℝ) :
    torusNorm (restrictVec I v) ≤ torusNorm v := by
  rw [torusNorm_def, torusNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [restrictVec_apply]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

/-- The Rudelson–Vershynin **Least Common Denominator** `D_{α, γ}(v)` of `v : Fin n → ℝ`. -/
def leastCommonDenom {n : ℕ} (α γ : ℝ) (v : Fin n → ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))}

/-- Definitional expansion of `ProbabilityTheory.leastCommonDenom`. -/
theorem leastCommonDenom_def {n : ℕ} (α γ : ℝ) (v : Fin n → ℝ) :
    leastCommonDenom α γ v =
      sInf {t : ℝ | 0 < t ∧
        torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))} := by
  rfl

/-- The **subvector Least Common Denominator** `D̂_{α, γ, μ}(v)`, minimizing the normalized LCD
over all subsets `I ⊆ Fin n` of size `|I| ≥ (1 - 2 * μ) * n`. -/
def subvectorLCD {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) ∧
    d = if ‖WithLp.toLp 2 (restrictVec I v)‖ = 0 then 0
      else leastCommonDenom α γ ((‖WithLp.toLp 2 (restrictVec I v)‖)⁻¹ • restrictVec I v)}

/-- Definitional expansion of `ProbabilityTheory.subvectorLCD`. -/
theorem subvectorLCD_def {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) :
    subvectorLCD α γ μ v =
      sInf {d : ℝ | ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) ∧
        d = if ‖WithLp.toLp 2 (restrictVec I v)‖ = 0 then 0
          else leastCommonDenom α γ
            ((‖WithLp.toLp 2 (restrictVec I v)‖)⁻¹ • restrictVec I v)} := by
  rfl

private lemma bddBelow_lcdSet {n : ℕ} (α γ : ℝ) (v : Fin n → ℝ) :
    BddBelow {t : ℝ | 0 < t ∧
      torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))} :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- `leastCommonDenom α γ v` is always nonnegative. -/
theorem leastCommonDenom_nonneg {n : ℕ} (α γ : ℝ) (v : Fin n → ℝ) :
    0 ≤ leastCommonDenom α γ v :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

@[simp, grind =]
theorem leastCommonDenom_zero {n : ℕ} (α γ : ℝ) :
    leastCommonDenom α γ (0 : Fin n → ℝ) = 0 := by
  have hempty : {t : ℝ | 0 < t ∧
      torusNorm (t • (0 : Fin n → ℝ)) <
        min (γ * ‖WithLp.toLp 2 (t • (0 : Fin n → ℝ))‖) (Real.sqrt (α * n))} = ∅ := by
    ext t; simp
  rw [leastCommonDenom_def, hempty, Real.sInf_empty]

@[simp, grind =]
theorem leastCommonDenom_neg {n : ℕ} (α γ : ℝ) (v : Fin n → ℝ) :
    leastCommonDenom α γ (-v) = leastCommonDenom α γ v := by
  simp only [leastCommonDenom_def, smul_neg, torusNorm_neg, WithLp.toLp_neg, norm_neg]

private lemma exists_nat_torusDist_lt_inv {n M : ℕ} (hM : 0 < M) (w : Fin n → ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ i : Fin n, torusDist ((k : ℝ) * w i) < 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let cell : Fin (M ^ n + 1) → (Fin n → Fin M) := fun m i ↦
    let q := ⌊(M : ℝ) * Int.fract ((m.val : ℝ) * w i)⌋
    have hq_lt : q < (M : ℤ) := Int.floor_lt.mpr
      ((mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos).trans_eq (by simp))
    have hq_nn : 0 ≤ q := Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    ⟨q.toNat, by omega⟩
  obtain ⟨a, b, hab, hcell⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  have hpair : ∃ u v : Fin (M ^ n + 1), u.val < v.val ∧ cell u = cell v := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a, b, hlt, hcell⟩
    · exact absurd (Fin.ext heq) hab
    · exact ⟨b, a, hgt, hcell.symm⟩
  rcases hpair with ⟨u, v, huv, huv_eq⟩
  refine ⟨v.val - u.val, by omega, fun i ↦ ?_⟩
  have hci : (cell u i).val = (cell v i).val := congrArg Fin.val (congrFun huv_eq i)
  set fu := Int.fract ((u.val : ℝ) * w i)
  set fv := Int.fract ((v.val : ℝ) * w i)
  have hqu_nn : 0 ≤ ⌊(M : ℝ) * fu⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hqv_nn : 0 ≤ ⌊(M : ℝ) * fv⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hfloor_eq : ⌊(M : ℝ) * fu⌋ = ⌊(M : ℝ) * fv⌋ := by
    have hnat : ⌊(M : ℝ) * fu⌋.toNat = ⌊(M : ℝ) * fv⌋.toNat := hci
    omega
  have hu1 := Int.floor_le ((M : ℝ) * fu)
  have hu2 := Int.lt_floor_add_one ((M : ℝ) * fu)
  have hv1 := Int.floor_le ((M : ℝ) * fv)
  have hv2 := Int.lt_floor_add_one ((M : ℝ) * fv)
  rw [hfloor_eq] at hu1 hu2
  have habs_diff : |fv - fu| < 1 / (M : ℝ) := by
    rw [lt_div_iff₀ hM_pos, mul_comm, ← abs_of_pos hM_pos, ← abs_mul, mul_sub]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdecomp : ((v.val - u.val : ℕ) : ℝ) * w i =
      (fv - fu) + ((⌊(v.val : ℝ) * w i⌋ - ⌊(u.val : ℝ) * w i⌋ : ℤ) : ℝ) := by
    rw [Nat.cast_sub huv.le]
    have hfu := Int.floor_add_fract ((u.val : ℝ) * w i)
    have hfv := Int.floor_add_fract ((v.val : ℝ) * w i)
    push_cast; linarith
  rw [hdecomp, torusDist_add_int]
  exact (torusDist_le_abs (fv - fu)).trans_lt habs_diff

/-- **Dirichlet pigeonhole nonemptiness for the Least Common Denominator.** When `0 < α`, `0 < γ`,
and `v ≠ 0`, the defining set of `leastCommonDenom α γ v` is nonempty. -/
theorem leastCommonDenom_set_nonempty {n : ℕ} {α γ : ℝ} {v : Fin n → ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hv : v ≠ 0) :
    {t : ℝ | 0 < t ∧
      torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))}.Nonempty := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ hv (by subst hn0; ext i; exact i.elim0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_lp_ne : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hv_norm_pos : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr hv_lp_ne
  let s : ℝ := Real.sqrt (α * n) / (γ * ‖WithLp.toLp 2 v‖)
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr (mul_pos hα hn_pos)) (mul_pos hγ hv_norm_pos)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / Real.sqrt α)
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos M₀
  have hinv_le : 1 / (M : ℝ) ≤ Real.sqrt α := by
    have hα_sqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hM_gt : 1 / Real.sqrt α < (M : ℝ) :=
      hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    linarith [(div_lt_iff₀ hα_sqrt_pos).mp hM_gt]
  obtain ⟨k, hk, hk_dist⟩ := exists_nat_torusDist_lt_inv hM_pos (s • v)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htn_lt : torusNorm (((k : ℝ) * s) • v) < Real.sqrt (α * n) := by
    have hsq_lt : torusNorm (((k : ℝ) * s) • v) ^ 2 < α * n := by
      rw [torusNorm_sq]
      have hsum_lt : ∑ i : Fin n, torusDist ((((k : ℝ) * s) • v) i) ^ 2 <
          ∑ _i : Fin n, Real.sqrt α ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i _ ↦ ?_
        have hi : torusDist ((((k : ℝ) * s) • v) i) < Real.sqrt α := by
          simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hk_dist i).trans_le hinv_le
        exact pow_lt_pow_left₀ hi (torusDist_nonneg _) two_ne_zero
      simpa [Finset.sum_const, nsmul_eq_mul, Real.sq_sqrt hα.le, mul_comm] using hsum_lt
    rw [← Real.sqrt_sq (torusNorm_nonneg _)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  refine ⟨(k : ℝ) * s, mul_pos hk_pos hs_pos, lt_min ?_ htn_lt⟩
  have hks_norm : γ * ‖WithLp.toLp 2 (((k : ℝ) * s) • v)‖ = (k : ℝ) * Real.sqrt (α * n) := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (mul_pos hk_pos hs_pos).le]
    dsimp only [s]; field_simp [hγ.ne', hv_norm_pos.ne']
  rw [hks_norm]
  exact htn_lt.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) hk_ge_one)

/-- Exact characterization of when the defining set of `leastCommonDenom α γ v` is nonempty. -/
theorem leastCommonDenom_set_nonempty_iff {n : ℕ} {α γ : ℝ} {v : Fin n → ℝ} :
    {t : ℝ | 0 < t ∧
      torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))}.Nonempty ↔
      0 < α ∧ 0 < γ ∧ v ≠ 0 := by
  refine ⟨fun ⟨t, _, hlt⟩ ↦ ?_, fun ⟨hα, hγ, hv⟩ ↦ leastCommonDenom_set_nonempty hα hγ hv⟩
  have hmin_pos : 0 < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n)) :=
    (torusNorm_nonneg _).trans_lt hlt
  have h1 : 0 < γ * ‖WithLp.toLp 2 (t • v)‖ := hmin_pos.trans_le (min_le_left _ _)
  have h2 : 0 < Real.sqrt (α * n) := hmin_pos.trans_le (min_le_right _ _)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at h1
  have hn : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hn0 ↦ hv_ne (by subst hn0; ext i; exact i.elim0))
  have hαn : 0 < α * n := by
    by_contra hle; push Not at hle
    exact lt_irrefl 0 ((Real.sqrt_eq_zero_of_nonpos hle) ▸ h2)
  exact ⟨pos_of_mul_pos_left hαn hn.le, pos_of_mul_pos_left h1 (norm_nonneg _), hv_ne⟩

/-- Any positive scale `t` satisfying the torus-approximation condition bounds
`leastCommonDenom α γ v` from above. -/
theorem leastCommonDenom_le_of_mem {n : ℕ} {α γ t : ℝ} {v : Fin n → ℝ} (ht : 0 < t)
    (h : torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))) :
    leastCommonDenom α γ v ≤ t :=
  csInf_le (bddBelow_lcdSet α γ v) ⟨ht, h⟩

/-- Every scale `0 < t < leastCommonDenom α γ v` satisfies the reverse torus-norm lower bound. -/
theorem le_torusNorm_of_lt_leastCommonDenom {n : ℕ} {α γ t : ℝ} {v : Fin n → ℝ}
    (ht0 : 0 < t) (ht : t < leastCommonDenom α γ v) :
    min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n)) ≤ torusNorm (t • v) := by
  by_contra h; push Not at h
  exact (leastCommonDenom_le_of_mem ht0 h).not_gt ht

/-- Lower bound criterion for `leastCommonDenom α γ v` when `0 < α`, `0 < γ`, and `v ≠ 0`. -/
theorem leastCommonDenom_ge_of_forall {n : ℕ} {α γ B : ℝ} {v : Fin n → ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hv : v ≠ 0)
    (h : ∀ t, 0 < t → t < B →
      min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n)) ≤ torusNorm (t • v)) :
    B ≤ leastCommonDenom α γ v := by
  refine le_csInf (leastCommonDenom_set_nonempty hα hγ hv) fun t ht ↦ ?_
  by_contra hlt; push Not at hlt
  exact (h t ht.1 hlt).not_gt ht.2

/-- Positive rescaling law `leastCommonDenom α γ (c • v) = c⁻¹ * leastCommonDenom α γ v`. -/
theorem leastCommonDenom_smul_pos {n : ℕ} (α γ : ℝ) {c : ℝ} (hc : 0 < c) (v : Fin n → ℝ) :
    leastCommonDenom α γ (c • v) = c⁻¹ * leastCommonDenom α γ v := by
  let S := {t : ℝ | 0 < t ∧
    torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))}
  let Sc := {t : ℝ | 0 < t ∧
    torusNorm (t • (c • v)) < min (γ * ‖WithLp.toLp 2 (t • (c • v))‖) (Real.sqrt (α * n))}
  have hmem (t : ℝ) : t ∈ Sc ↔ c * t ∈ S := by
    simp only [Sc, S, Set.mem_ofPred_eq, smul_smul, mul_comm t c]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨mul_pos hc ht, h⟩, fun ⟨hct, h⟩ ↦ ⟨pos_of_mul_pos_right hct hc.le, h⟩⟩
  rw [leastCommonDenom_def, leastCommonDenom_def]
  change sInf Sc = c⁻¹ * sInf S
  by_cases hne : S.Nonempty
  · have hSc_ne : Sc.Nonempty := by
      rcases hne with ⟨s, hs⟩
      exact ⟨c⁻¹ * s, (hmem _).mpr (by rwa [mul_inv_cancel_left₀ hc.ne'])⟩
    apply le_antisymm
    · rw [le_inv_mul_iff₀ hc]
      refine le_csInf hne fun s hs ↦ ?_
      have hcs : c⁻¹ * s ∈ Sc := (hmem _).mpr (by rwa [mul_inv_cancel_left₀ hc.ne'])
      exact (le_inv_mul_iff₀ hc).mp (csInf_le (bddBelow_lcdSet α γ (c • v)) hcs)
    · refine le_csInf hSc_ne fun t ht ↦ ?_
      rw [inv_mul_le_iff₀ hc]
      exact csInf_le (bddBelow_lcdSet α γ v) ((hmem t).mp ht)
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hSc0 : Sc = ∅ := by ext t; simp [hmem, hS0]
    simp [hS0, hSc0, Real.sInf_empty]

/-- Subvector coordinate-bound lower bound: if on `D : Finset (Fin n)` all coordinates satisfy
`|v i| ≤ M` (`0 < M`) and `γ * ‖v‖₂ ≤ ‖v_D‖₂`, then `(2 * M)⁻¹ ≤ leastCommonDenom α γ v`. -/
theorem inv_two_mul_le_leastCommonDenom_of_restrictVec {n : ℕ} {α γ M : ℝ} {v : Fin n → ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hv : v ≠ 0) (hM : 0 < M)
    {D : Finset (Fin n)} (hD_abs : ∀ i ∈ D, |v i| ≤ M)
    (hD_norm : γ * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (restrictVec D v)‖) :
    (2 * M)⁻¹ ≤ leastCommonDenom α γ v := by
  refine leastCommonDenom_ge_of_forall hα hγ hv fun t ht0 ht_lt ↦ ?_
  have hhalf : ∀ i, |restrictVec D (t • v) i| ≤ 1 / 2 := fun i ↦ by
    simp only [restrictVec_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hi
    · rw [abs_mul, abs_of_pos ht0]
      exact (mul_le_mul ht_lt.le (hD_abs i hi) (abs_nonneg _) (by positivity)).trans_eq
        (by field_simp)
    · norm_num
  have htn_eq : torusNorm (restrictVec D (t • v)) = ‖WithLp.toLp 2 (restrictVec D (t • v))‖ :=
    torusNorm_eq_norm_of_forall_abs_le_half hhalf
  calc min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))
      ≤ γ * ‖WithLp.toLp 2 (t • v)‖ := min_le_left _ _
    _ = t * (γ * ‖WithLp.toLp 2 v‖) := by
        rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht0.le]; ring
    _ ≤ t * ‖WithLp.toLp 2 (restrictVec D v)‖ := mul_le_mul_of_nonneg_left hD_norm ht0.le
    _ = ‖WithLp.toLp 2 (restrictVec D (t • v))‖ := by
        rw [restrictVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht0.le]
    _ = torusNorm (restrictVec D (t • v)) := htn_eq.symm
    _ ≤ torusNorm (t • v) := torusNorm_restrictVec_le D (t • v)

/-- If `γ ≤ 1` and `∀ i, |v i| ≤ M` with `0 < M`, then `(2 * M)⁻¹ ≤ leastCommonDenom α γ v`. -/
theorem inv_two_mul_le_leastCommonDenom_of_forall_abs_le {n : ℕ} {α γ M : ℝ} {v : Fin n → ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hv : v ≠ 0) (hM : 0 < M)
    (habs : ∀ i, |v i| ≤ M) :
    (2 * M)⁻¹ ≤ leastCommonDenom α γ v :=
  inv_two_mul_le_leastCommonDenom_of_restrictVec hα hγ hv hM (D := Finset.univ)
    (fun i _ ↦ habs i)
    (by rw [restrictVec_univ]; exact mul_le_of_le_one_left (norm_nonneg _) hγ1)

/-- Universal `L^∞` lower bound `(2 * ‖v‖)⁻¹ ≤ leastCommonDenom α γ v` for nonzero `v` when
`0 < α` and `0 < γ ≤ 1` (here `‖v‖` on `Fin n → ℝ` is `sup_i |v i|`). -/
theorem leastCommonDenom_ge_inv_two_max_abs {n : ℕ} {α γ : ℝ} {v : Fin n → ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hv : v ≠ 0) :
    (2 * ‖v‖)⁻¹ ≤ leastCommonDenom α γ v :=
  inv_two_mul_le_leastCommonDenom_of_forall_abs_le hα hγ hγ1 hv (norm_pos_iff.mpr hv)
    fun i ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i

/-- Positivity of `leastCommonDenom α γ v` for nonzero `v` when `0 < α` and `0 < γ ≤ 1`. -/
theorem leastCommonDenom_pos {n : ℕ} {α γ : ℝ} {v : Fin n → ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hv : v ≠ 0) :
    0 < leastCommonDenom α γ v := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact (inv_pos.mpr (by positivity)).trans_le (leastCommonDenom_ge_inv_two_max_abs hα hγ hγ1 hv)

/-- `leastCommonDenom α γ v` is antitone in `α` on `(0, ∞)`. -/
theorem leastCommonDenom_anti_left {n : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (γ : ℝ) (v : Fin n → ℝ) :
    leastCommonDenom α₂ γ v ≤ leastCommonDenom α₁ γ v := by
  by_cases h : 0 < γ ∧ v ≠ 0
  · refine csInf_le_csInf (bddBelow_lcdSet α₂ γ v)
      (leastCommonDenom_set_nonempty hα₁ h.1 h.2) fun t ht ↦ ⟨ht.1, ht.2.trans_le ?_⟩
    exact min_le_min_left _ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg n)))
  · have hempty : {t : ℝ | 0 < t ∧
        torusNorm (t • v) < min (γ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α₂ * n))} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      push Not at h
      by_cases hγ : 0 < γ
      · rw [h hγ]; simp
      · push Not at hγ
        exact (min_le_left _ _).trans
          ((mul_nonpos_of_nonpos_of_nonneg hγ (norm_nonneg _)).trans (torusNorm_nonneg _))
    rw [leastCommonDenom_def, hempty, Real.sInf_empty]
    exact leastCommonDenom_nonneg α₁ γ v

/-- `leastCommonDenom α γ v` is antitone in `γ` on `(0, ∞)`. -/
theorem leastCommonDenom_anti_right {n : ℕ} (α : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂)
    (v : Fin n → ℝ) :
    leastCommonDenom α γ₂ v ≤ leastCommonDenom α γ₁ v := by
  by_cases h : 0 < α ∧ v ≠ 0
  · refine csInf_le_csInf (bddBelow_lcdSet α γ₂ v)
      (leastCommonDenom_set_nonempty h.1 hγ₁ h.2) fun t ht ↦ ⟨ht.1, ht.2.trans_le ?_⟩
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right hγ (norm_nonneg _))
  · have hempty : {t : ℝ | 0 < t ∧
        torusNorm (t • v) < min (γ₂ * ‖WithLp.toLp 2 (t • v)‖) (Real.sqrt (α * n))} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      push Not at h
      by_cases hα : 0 < α
      · rw [h hα]; simp
      · push Not at hα
        have hsq : Real.sqrt (α * n) = 0 :=
          Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg n))
        exact (min_le_right _ _).trans (hsq.le.trans (torusNorm_nonneg _))
    rw [leastCommonDenom_def, hempty, Real.sInf_empty]
    exact leastCommonDenom_nonneg α γ₁ v

/-- Joint antitonicity of `leastCommonDenom` in `(α, γ)` on `(0, ∞) × (0, ∞)`. -/
theorem leastCommonDenom_anti {n : ℕ} {α₁ α₂ γ₁ γ₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (v : Fin n → ℝ) :
    leastCommonDenom α₂ γ₂ v ≤ leastCommonDenom α₁ γ₁ v :=
  (leastCommonDenom_anti_left hα₁ hα γ₂ v).trans (leastCommonDenom_anti_right α₁ hγ₁ hγ v)

/-- `subvectorLCD α γ μ v` is always nonnegative. -/
theorem subvectorLCD_nonneg {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) :
    0 ≤ subvectorLCD α γ μ v := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨I, _, rfl⟩
  split_ifs
  · exact le_rfl
  · exact leastCommonDenom_nonneg α γ _

@[simp, grind =]
theorem subvectorLCD_zero {n : ℕ} (α γ μ : ℝ) :
    subvectorLCD α γ μ (0 : Fin n → ℝ) = 0 := by
  apply le_antisymm _ (subvectorLCD_nonneg α γ μ 0)
  rw [subvectorLCD_def]
  by_cases hne : ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ)
  · rcases hne with ⟨I, hI⟩
    refine csInf_le ⟨0, ?_⟩ ⟨I, hI, by simp⟩
    rintro d ⟨J, _, rfl⟩; simp
  · have hempty : {d : ℝ | ∃ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) ∧
        d = if ‖WithLp.toLp 2 (restrictVec I (0 : Fin n → ℝ))‖ = 0 then 0
          else leastCommonDenom α γ
            ((‖WithLp.toLp 2 (restrictVec I (0 : Fin n → ℝ))‖)⁻¹ • restrictVec I 0)} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨I, hI, _⟩; exact hne ⟨I, hI⟩
    rw [hempty, Real.sInf_empty]

@[simp, grind =]
theorem subvectorLCD_neg {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ) :
    subvectorLCD α γ μ (-v) = subvectorLCD α γ μ v := by
  simp only [subvectorLCD_def, restrictVec_neg, WithLp.toLp_neg, norm_neg, smul_neg,
    leastCommonDenom_neg]

/-- `subvectorLCD` is invariant under positive scalar multiplication. -/
theorem subvectorLCD_smul_pos {n : ℕ} (α γ μ : ℝ) {c : ℝ} (hc : 0 < c) (v : Fin n → ℝ) :
    subvectorLCD α γ μ (c • v) = subvectorLCD α γ μ v := by
  rw [subvectorLCD_def, subvectorLCD_def]
  congr 1; ext d
  refine exists_congr fun I ↦ and_congr_right fun _ ↦ ?_
  have hnorm : ‖WithLp.toLp 2 (restrictVec I (c • v))‖ =
      c * ‖WithLp.toLp 2 (restrictVec I v)‖ := by
    rw [restrictVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc.le]
  by_cases hz : ‖WithLp.toLp 2 (restrictVec I v)‖ = 0
  · rw [hnorm, hz, mul_zero]; simp only [↓reduceIte]
  · have hunit : (c * ‖WithLp.toLp 2 (restrictVec I v)‖)⁻¹ • restrictVec I (c • v) =
        (‖WithLp.toLp 2 (restrictVec I v)‖)⁻¹ • restrictVec I v := by
      rw [restrictVec_smul, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    rw [hnorm, hunit]; simp only [mul_eq_zero, hc.ne', hz, or_self, ↓reduceIte]

/-- Upper bound on `subvectorLCD α γ μ v` from a single subset `I` of cardinality at least
`(1 - 2 * μ) * n`. -/
theorem subvectorLCD_le_of_card_ge {n : ℕ} (α γ μ : ℝ) (v : Fin n → ℝ)
    {I : Finset (Fin n)} (hI : (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ)) :
    subvectorLCD α γ μ v ≤
      if ‖WithLp.toLp 2 (restrictVec I v)‖ = 0 then 0
      else leastCommonDenom α γ ((‖WithLp.toLp 2 (restrictVec I v)‖)⁻¹ • restrictVec I v) := by
  refine csInf_le ⟨0, ?_⟩ ⟨I, hI, rfl⟩
  rintro d ⟨J, _, rfl⟩
  split_ifs
  · exact le_rfl
  · exact leastCommonDenom_nonneg α γ _

/-- Lower bound criterion for `subvectorLCD α γ μ v` when `0 ≤ μ`. -/
theorem le_subvectorLCD_of_forall {n : ℕ} {α γ μ B : ℝ} (hμ : 0 ≤ μ) (v : Fin n → ℝ)
    (h : ∀ I : Finset (Fin n), (1 - 2 * μ) * (n : ℝ) ≤ (I.card : ℝ) →
      B ≤ if ‖WithLp.toLp 2 (restrictVec I v)‖ = 0 then 0
        else leastCommonDenom α γ ((‖WithLp.toLp 2 (restrictVec I v)‖)⁻¹ • restrictVec I v)) :
    B ≤ subvectorLCD α γ μ v := by
  have huniv : (1 - 2 * μ) * (n : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine le_csInf ⟨_, Finset.univ, huniv, rfl⟩ ?_
  rintro d ⟨I, hI, rfl⟩
  exact h I hI

/-- `subvectorLCD α γ μ v` is antitone in `α` on `(0, ∞)` when `0 ≤ μ`. -/
theorem subvectorLCD_anti_left {n : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂)
    (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (v : Fin n → ℝ) :
    subvectorLCD α₂ γ μ v ≤ subvectorLCD α₁ γ μ v := by
  refine le_subvectorLCD_of_forall hμ v fun I hI ↦ (subvectorLCD_le_of_card_ge α₂ γ μ v hI).trans ?_
  split_ifs
  · exact le_rfl
  · exact leastCommonDenom_anti_left hα₁ hα γ _

/-- `subvectorLCD α γ μ v` is antitone in `γ` on `(0, ∞)` when `0 ≤ μ`. -/
theorem subvectorLCD_anti_right {n : ℕ} (α : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂)
    {μ : ℝ} (hμ : 0 ≤ μ) (v : Fin n → ℝ) :
    subvectorLCD α γ₂ μ v ≤ subvectorLCD α γ₁ μ v := by
  refine le_subvectorLCD_of_forall hμ v fun I hI ↦ (subvectorLCD_le_of_card_ge α γ₂ μ v hI).trans ?_
  split_ifs
  · exact le_rfl
  · exact leastCommonDenom_anti_right α hγ₁ hγ _

/-- `subvectorLCD α γ μ v` is antitone in `μ` on `[0, ∞)`. -/
theorem subvectorLCD_anti_mu {n : ℕ} (α γ : ℝ) {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂)
    (v : Fin n → ℝ) :
    subvectorLCD α γ μ₂ v ≤ subvectorLCD α γ μ₁ v := by
  refine le_subvectorLCD_of_forall hμ₁ v fun I hI ↦ subvectorLCD_le_of_card_ge α γ μ₂ v ?_
  exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hI

/-- **Structured `[Nontrivial]` witness in `ℝ²`**: the coordinate unit vector `![1, 0]` on `Fin 2`
has unit Euclidean norm and small Least Common Denominator `≤ 1`. -/
theorem leastCommonDenom_unitVec_structured_witness :
    ∃ v : Fin 2 → ℝ, ‖WithLp.toLp 2 v‖ = 1 ∧
      leastCommonDenom (1 / 200) (1 / 10) v ≤ 1 := by
  refine ⟨![1, 0], ?_, leastCommonDenom_le_of_mem zero_lt_one ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  · have htd1 : torusDist 1 = 0 := by simpa using torusDist_int 1
    have htn : torusNorm ((1 : ℝ) • (![1, 0] : Fin 2 → ℝ)) = 0 := by
      rw [one_smul, torusNorm_def, Fin.sum_univ_two]; simp [htd1]
    have hnorm : ‖WithLp.toLp 2 ((1 : ℝ) • (![1, 0] : Fin 2 → ℝ))‖ = 1 := by
      rw [one_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    rw [htn, hnorm]
    exact lt_min (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

/-- **Unstructured `[Nontrivial]` witness in `ℝ²`**: the unit vector `![3 / 5, 4 / 5]` on `Fin 2`
has `4 ≤ leastCommonDenom (1 / 200) (1 / 10) v ≤ 5`. -/
theorem leastCommonDenom_unitVec_unstructured_witness :
    ∃ v : Fin 2 → ℝ, ‖WithLp.toLp 2 v‖ = 1 ∧
      4 ≤ leastCommonDenom (1 / 200) (1 / 10) v ∧
      leastCommonDenom (1 / 200) (1 / 10) v ≤ 5 := by
  let v : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; norm_num [v] at h
  refine ⟨v, hv_norm, ?_, ?_⟩
  · refine leastCommonDenom_ge_of_forall (by norm_num) (by norm_num) hv_ne fun t ht0 ht4 ↦ ?_
    have hdiff : torusDist (t / 5) ≤ torusDist (t * (4 / 5)) + torusDist (t * (3 / 5)) := by
      rw [show t / 5 = t * (4 / 5) - t * (3 / 5) by ring]
      exact torusDist_sub_le _ _
    have hcs : torusDist (t / 5) ^ 2 ≤ 2 * torusNorm (t • v) ^ 2 := by
      rw [torusNorm_sq, Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := pow_le_pow_left₀ (torusDist_nonneg _) hdiff 2
      nlinarith [sq_nonneg (torusDist (t * (4 / 5)) - torusDist (t * (3 / 5)))]
    have hsqrt_rhs : Real.sqrt ((1 / 200 : ℝ) * (2 : ℕ)) = 1 / 10 := by
      rw [show ((1 / 200 : ℝ) * (2 : ℕ)) = (1 / 10 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht0.le, hv_norm, mul_one, hsqrt_rhs]
    rcases le_or_gt t (5 / 2) with ht_half | ht_half
    · have htd : torusDist (t / 5) = t / 5 := by
        rw [torusDist_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, by linarith⟩),
          abs_of_pos (by positivity)]
      rw [htd] at hcs
      exact (min_le_left _ _).trans (by nlinarith [torusNorm_nonneg (t • v)])
    · have hround : round (t / 5) = 1 := round_eq_iff.mpr ⟨by linarith, by linarith⟩
      have htd : 1 / 5 ≤ torusDist (t / 5) := by
        rw [torusDist_def, hround, Int.cast_one, abs_of_nonpos (by linarith)]; linarith
      have hsq : (1 / 5 : ℝ) ^ 2 ≤ torusDist (t / 5) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) htd 2
      exact (min_le_right _ _).trans (by nlinarith [torusNorm_nonneg (t • v)])
  · refine leastCommonDenom_le_of_mem (by norm_num : (0 : ℝ) < 5) ?_
    have htn : torusNorm ((5 : ℝ) • v) = 0 := by
      rw [torusNorm_def, Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (5 : ℝ) * (3 / 5) = ((3 : ℤ) : ℝ) by norm_num,
        show (5 : ℝ) * (4 / 5) = ((4 : ℤ) : ℝ) by norm_num, torusDist_int, torusDist_int]
      norm_num
    rw [htn, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hv_norm]
    exact lt_min (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

end LeastCommonDenom

/-! ### 3. Lévy concentration and small-ball tensorization -/

section LevyConc

private lemma probReal_le_one' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

/-- Scalar **Lévy concentration function** `𝓛(X, r) = sup_{x ∈ ℝ} P(|X - x| ≤ r)`. -/
def levyConc {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (r : ℝ) : ℝ :=
  ⨆ x : ℝ, P.real {ω | |X ω - x| ≤ r}

/-- Definitional expansion of `ProbabilityTheory.levyConc`. -/
theorem levyConc_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (r : ℝ) :
    levyConc X P r = ⨆ x : ℝ, P.real {ω | |X ω - x| ≤ r} := by rfl

/-- Vector **Lévy concentration function** `𝓛(X, r) = sup_{x ∈ ℝ^n} P(‖X - x‖₂ ≤ r)`. -/
def levyConcVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ) (P : Measure Ω)
    (r : ℝ) : ℝ :=
  ⨆ x : Fin n → ℝ, P.real {ω | ‖WithLp.toLp 2 (X ω - x)‖ ≤ r}

/-- Definitional expansion of `ProbabilityTheory.levyConcVec`. -/
theorem levyConcVec_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (P : Measure Ω) (r : ℝ) :
    levyConcVec X P r = ⨆ x : Fin n → ℝ, P.real {ω | ‖WithLp.toLp 2 (X ω - x)‖ ≤ r} := by rfl

/-- `levyConc X P r` is always nonnegative. -/
theorem levyConc_nonneg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) (r : ℝ) :
    0 ≤ levyConc X P r :=
  Real.iSup_nonneg fun _ ↦ measureReal_nonneg

/-- For a probability measure `P`, `levyConc X P r ≤ 1`. -/
theorem levyConc_le_one {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (r : ℝ) :
    levyConc X P r ≤ 1 :=
  ciSup_le fun _ ↦ probReal_le_one' _

/-- Every shifted small-ball probability `P(|X - x| ≤ r)` is bounded by `levyConc X P r`. -/
theorem measureReal_abs_sub_le_levyConc {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (P : Measure Ω) [IsFiniteMeasure P] (r x : ℝ) :
    P.real {ω | |X ω - x| ≤ r} ≤ levyConc X P r := by
  rw [levyConc_def]
  exact le_ciSup (f := fun y ↦ P.real {ω | |X ω - y| ≤ r})
    ⟨P.real Set.univ, Set.forall_mem_range.mpr fun _ ↦ measureReal_mono (Set.subset_univ _)⟩ x

/-- Pointwise upper bound criterion for `levyConc X P r`. -/
theorem levyConc_le_of_forall {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    {r b : ℝ} (h : ∀ x : ℝ, P.real {ω | |X ω - x| ≤ r} ≤ b) :
    levyConc X P r ≤ b :=
  ciSup_le h

/-- `levyConc X P r` is monotone in the radius `r`. -/
theorem levyConc_mono {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    levyConc X P r₁ ≤ levyConc X P r₂ :=
  levyConc_le_of_forall fun x ↦
    (measureReal_mono fun _ hω ↦ le_trans hω hr).trans (measureReal_abs_sub_le_levyConc X P r₂ x)

/-- For negative radius `r < 0`, `levyConc X P r = 0`. -/
theorem levyConc_eq_zero_of_neg {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    {r : ℝ} (hr : r < 0) :
    levyConc X P r = 0 := by
  have hempty (x : ℝ) : {ω | |X ω - x| ≤ r} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hr.trans_le (abs_nonneg _)
  simp_rw [levyConc_def, hempty]; simp

/-- Nonzero scalar multiplication rescales the radius of `levyConc` by `|c|⁻¹`. -/
theorem levyConc_const_mul {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    levyConc (fun ω ↦ c * X ω) P r = levyConc X P (r / |c|) := by
  have habs : 0 < |c| := abs_pos.mpr hc
  have hset (x : ℝ) : {ω | |c * X ω - x| ≤ r} = {ω | |X ω - c⁻¹ * x| ≤ r / |c|} := by
    ext ω
    have hmul : c * X ω - x = c * (X ω - c⁻¹ * x) := by rw [mul_sub, mul_inv_cancel_left₀ hc]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmul, abs_mul, le_div_iff₀ habs, mul_comm]
  simp_rw [levyConc_def, hset]
  exact (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)).iSup_comp
    (g := fun y ↦ P.real {ω | |X ω - y| ≤ r / |c|})

/-- `levyConcVec X P r` is always nonnegative. -/
theorem levyConcVec_nonneg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (P : Measure Ω) (r : ℝ) :
    0 ≤ levyConcVec X P r :=
  Real.iSup_nonneg fun _ ↦ measureReal_nonneg

/-- For a probability measure `P`, `levyConcVec X P r ≤ 1`. -/
theorem levyConcVec_le_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (r : ℝ) :
    levyConcVec X P r ≤ 1 :=
  ciSup_le fun _ ↦ probReal_le_one' _

/-- Every shifted ball probability `P(‖X - x‖₂ ≤ r)` is bounded by `levyConcVec X P r`. -/
theorem measureReal_norm_sub_le_levyConcVec {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (r : ℝ) (x : Fin n → ℝ) :
    P.real {ω | ‖WithLp.toLp 2 (X ω - x)‖ ≤ r} ≤ levyConcVec X P r := by
  rw [levyConcVec_def]
  exact le_ciSup (f := fun y ↦ P.real {ω | ‖WithLp.toLp 2 (X ω - y)‖ ≤ r})
    ⟨P.real Set.univ, Set.forall_mem_range.mpr fun _ ↦ measureReal_mono (Set.subset_univ _)⟩ x

/-- Pointwise upper bound criterion for `levyConcVec X P r`. -/
theorem levyConcVec_le_of_forall {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {X : Ω → Fin n → ℝ}
    {P : Measure Ω} {r b : ℝ}
    (h : ∀ x : Fin n → ℝ, P.real {ω | ‖WithLp.toLp 2 (X ω - x)‖ ≤ r} ≤ b) :
    levyConcVec X P r ≤ b :=
  ciSup_le h

/-- `levyConcVec X P r` is monotone in the radius `r`. -/
theorem levyConcVec_mono {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (P : Measure Ω) [IsFiniteMeasure P] {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    levyConcVec X P r₁ ≤ levyConcVec X P r₂ :=
  levyConcVec_le_of_forall fun x ↦
    (measureReal_mono fun _ hω ↦ le_trans hω hr).trans
      (measureReal_norm_sub_le_levyConcVec X P r₂ x)

/-- For negative radius `r < 0`, `levyConcVec X P r = 0`. -/
theorem levyConcVec_eq_zero_of_neg {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (P : Measure Ω) {r : ℝ} (hr : r < 0) :
    levyConcVec X P r = 0 := by
  have hempty (x : Fin n → ℝ) : {ω | ‖WithLp.toLp 2 (X ω - x)‖ ≤ r} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hr.trans_le (norm_nonneg _)
  simp_rw [levyConcVec_def, hempty]; simp

/-- Nonzero scalar multiplication rescales the radius of `levyConcVec` by `|c|⁻¹`. -/
theorem levyConcVec_smul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (X : Ω → Fin n → ℝ)
    (P : Measure Ω) {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    levyConcVec (fun ω ↦ c • X ω) P r = levyConcVec X P (r / |c|) := by
  have habs : 0 < |c| := abs_pos.mpr hc
  have hset (x : Fin n → ℝ) :
      {ω | ‖WithLp.toLp 2 (c • X ω - x)‖ ≤ r} =
        {ω | ‖WithLp.toLp 2 (X ω - c⁻¹ • x)‖ ≤ r / |c|} := by
    ext ω
    have hmul : c • X ω - x = c • (X ω - c⁻¹ • x) := by rw [smul_sub, smul_inv_smul₀ hc]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      le_div_iff₀ habs, mul_comm]
  simp_rw [levyConcVec_def, hset]
  let e : (Fin n → ℝ) ≃ (Fin n → ℝ) :=
    { toFun := fun x ↦ c⁻¹ • x
      invFun := fun y ↦ c • y
      left_inv := fun x ↦ smul_inv_smul₀ hc x
      right_inv := fun y ↦ inv_smul_smul₀ hc y }
  exact e.iSup_comp (g := fun y ↦ P.real {ω | ‖WithLp.toLp 2 (X ω - y)‖ ≤ r / |c|})

private lemma measureReal_add_indep_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → α}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    {S : Set (α × α)} (hS : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (hsec : ∀ y : α, P.real {ω | (X ω, y) ∈ S} ≤ b) :
    P.real {ω | (X ω, Y ω) ∈ S} ≤ b := by
  have hpre : {ω | (X ω, Y ω) ∈ S} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hmeas_eq : P {ω | (X ω, Y ω) ∈ S} = ((P.map X).prod (P.map Y)) S := by
    rw [hpre, ← Measure.map_apply (hX.prodMk hY) hS, hmap]
  have hle : ((P.map X).prod (P.map Y)) S ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply_symm hS]
    calc ∫⁻ y, (P.map X) ((fun x ↦ (x, y)) ⁻¹' S) ∂(P.map Y)
        ≤ ∫⁻ _, ENNReal.ofReal b ∂(P.map Y) := by
          refine lintegral_mono fun y ↦ ?_
          rw [Measure.map_apply hX (hS.preimage measurable_prodMk_right),
            ← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (hsec y)
      _ = ENNReal.ofReal b := by simp
  rw [measureReal_def, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb)

/-- Adding an independent random variable cannot increase `levyConc`. -/
theorem levyConc_add_indep_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P) (r : ℝ) :
    levyConc (fun ω ↦ X ω + Y ω) P r ≤ levyConc X P r := by
  refine levyConc_le_of_forall fun z ↦ ?_
  let S : Set (ℝ × ℝ) := {p | |p.1 + p.2 - z| ≤ r}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  refine measureReal_add_indep_le hX hY hind hS (levyConc_nonneg X P r) fun y ↦ ?_
  have hshift : {ω | (X ω, y) ∈ S} = {ω | |X ω - (z - y)| ≤ r} := by
    ext ω; simp only [S, Set.mem_ofPred_eq]
    rw [show X ω + y - z = X ω - (z - y) by ring]
  rw [hshift]
  exact measureReal_abs_sub_le_levyConc X P r (z - y)

/-- Adding an independent random vector cannot increase `levyConcVec`. -/
theorem levyConcVec_add_indep_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X Y : Ω → Fin n → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P) (r : ℝ) :
    levyConcVec (fun ω ↦ X ω + Y ω) P r ≤ levyConcVec X P r := by
  refine levyConcVec_le_of_forall fun z ↦ ?_
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {p | ‖WithLp.toLp 2 (p.1 + p.2 - z)‖ ≤ r}
  have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ‖WithLp.toLp 2 (p.1 + p.2 - z)‖) := by
    have hnorm_eq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ‖WithLp.toLp 2 (p.1 + p.2 - z)‖) =
        fun p ↦ Real.sqrt (∑ i : Fin n, (p.1 i + p.2 i - z i) ^ 2) := by
      ext p; rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq]; fun_prop
  have hS : MeasurableSet S := (isClosed_le hcont continuous_const).measurableSet
  refine measureReal_add_indep_le hX hY hind hS (levyConcVec_nonneg X P r) fun y ↦ ?_
  have hshift : {ω | (X ω, y) ∈ S} = {ω | ‖WithLp.toLp 2 (X ω - (z - y))‖ ≤ r} := by
    ext ω; simp only [S, Set.mem_ofPred_eq]
    rw [show X ω + y - z = X ω - (z - y) by abel]
  rw [hshift]
  exact measureReal_norm_sub_le_levyConcVec X P r (z - y)

private lemma measureReal_sum_sq_le_of_lintegral_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, Measurable (X i)) {s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q) (r : ℝ)
    (hmom : ∀ i : Fin n,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (X i ω) ^ 2)) ∂P ≤ ENNReal.ofReal q) :
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ r * (n : ℝ)} ≤ (Real.exp (s * r) * q) ^ n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let g : Fin n → Ω → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (Real.exp (-s * (X i ω) ^ 2))
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    have : Measurable (X i) := hX i; fun_prop
  have hg_ind : iIndepFun g P :=
    hindep.comp (fun _ x ↦ ENNReal.ofReal (Real.exp (-s * x ^ 2))) fun _ ↦ by fun_prop
  let E : Set Ω := {ω | ∑ i, (X i ω) ^ 2 ≤ r * (n : ℝ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (Finset.measurable_sum _ fun i _ ↦ (hX i).pow_const 2) measurable_const
  have hprod_ge : ∀ ω ∈ E, ENNReal.ofReal (Real.exp (-s * (r * (n : ℝ)))) ≤ ∏ i : Fin n, g i ω := by
    intro ω hω
    have hexp_eq : ∏ i : Fin n, g i ω =
        ENNReal.ofReal (Real.exp (-s * ∑ i : Fin n, (X i ω) ^ 2)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
        ← Finset.mul_sum]
    rw [hexp_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred.mp hω]))
  have hmarkov : ENNReal.ofReal (Real.exp (-s * (r * (n : ℝ)))) * P E ≤ (ENNReal.ofReal q) ^ n := by
    calc ENNReal.ofReal (Real.exp (-s * (r * (n : ℝ)))) * P E
        = ∫⁻ _ in E, ENNReal.ofReal (Real.exp (-s * (r * (n : ℝ)))) ∂P := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω in E, ∏ i : Fin n, g i ω ∂P := setLIntegral_mono' hE_meas hprod_ge
      _ ≤ ∫⁻ ω, ∏ i : Fin n, g i ω ∂P := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∏ i : Fin n, ∫⁻ ω, g i ω ∂P :=
          lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ g hg_ind hg_meas
      _ ≤ ∏ _i : Fin n, ENNReal.ofReal q := Finset.prod_le_prod fun i _ ↦ hmom i
      _ = (ENNReal.ofReal q) ^ n := by simp
  have hreal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hq] at hreal
  have hexp_pow : (Real.exp (s * r)) ^ n * Real.exp (-s * (r * (n : ℝ))) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add,
      show (n : ℝ) * (s * r) + -s * (r * (n : ℝ)) = 0 by ring, Real.exp_zero]
  calc P.real E
      = (Real.exp (s * r)) ^ n * (Real.exp (-s * (r * (n : ℝ))) * P.real E) := by
        rw [← mul_assoc, hexp_pow, one_mul]
    _ ≤ (Real.exp (s * r)) ^ n * q ^ n :=
        mul_le_mul_of_nonneg_left hreal (pow_nonneg (Real.exp_pos _).le n)
    _ = (Real.exp (s * r) * q) ^ n := (mul_pow _ _ _).symm

/-- **Single-threshold small-ball tensorization** for sums of squares of independent measurable
random variables via the Laplace transform `𝔼[exp(-s X_i²)]`. -/
theorem iIndepFun.measureReal_sum_sq_le_of_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, Measurable (X i)) {t p s : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hs : 0 < s)
    (r : ℝ) (hsmall : ∀ i, P.real {ω | |X i ω| ≤ t} ≤ p) :
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ r * (n : ℝ)} ≤
      (Real.exp (s * r) * (p + Real.exp (-s * t ^ 2))) ^ n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine measureReal_sum_sq_le_of_lintegral_exp hindep hX hs
    (add_nonneg hp (Real.exp_pos _).le) r fun i ↦ ?_
  let A : Set Ω := {ω | |X i ω| ≤ t}
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (hX i)) measurable_const
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-s * (X i ω) ^ 2)) ≤
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω + ENNReal.ofReal (Real.exp (-s * t ^ 2)) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact (ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (X i ω)]))).trans (by simp)
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hsq : t ^ 2 < (X i ω) ^ 2 := by
        rw [← sq_abs (X i ω)]
        exact pow_lt_pow_left₀ (not_le.mp hω) ht.le two_ne_zero
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * (X i ω) ^ 2)) ∂P
      ≤ ∫⁻ ω, (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
          ENNReal.ofReal (Real.exp (-s * t ^ 2))) ∂P := lintegral_mono hpt
    _ = P A + ENNReal.ofReal (Real.exp (-s * t ^ 2)) := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator hA_meas]; simp
    _ ≤ ENNReal.ofReal p + ENNReal.ofReal (Real.exp (-s * t ^ 2)) := by
        gcongr
        rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
        exact ENNReal.ofReal_le_ofReal (hsmall i)
    _ = ENNReal.ofReal (p + Real.exp (-s * t ^ 2)) :=
        (ENNReal.ofReal_add hp (Real.exp_pos _).le).symm

private lemma exp_neg_one_le_two_fifths : Real.exp (-1) ≤ 2 / 5 := by
  have h0 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
  have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by simp [Finset.sum_range_succ] at h0; linarith
  rw [Real.exp_neg, show (2 / 5 : ℝ) = (5 / 2)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h1

private lemma sum_shell_weights_le (M : ℕ) (hM : 2 ≤ M) :
    (1 : ℝ) + 2 * Real.exp (-1) +
      ∑ m ∈ Finset.Ico 2 M, ((m + 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) ^ 2) ≤ 59 / 30 := by
  have he1 : Real.exp (-1) ≤ 2 / 5 := exp_neg_one_le_two_fifths
  have hgeo_term : ∀ m ∈ Finset.Ico 2 M,
      ((m + 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) ^ 2) ≤ (8 / 25 : ℝ) ^ m := by
    intro m hm
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hexp_m : Real.exp (-(m : ℝ) ^ 2) ≤ (4 / 25 : ℝ) ^ m := by
      calc Real.exp (-(m : ℝ) ^ 2)
          ≤ Real.exp (-(2 * (m : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (Real.exp (-1) ^ 2) ^ m := by
            rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
        _ ≤ ((2 / 5 : ℝ) ^ 2) ^ m :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he1 2) m
        _ = (4 / 25 : ℝ) ^ m := by norm_num
    have hm_pow : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.succ_le_of_lt m.lt_two_pow_self
    exact (mul_le_mul hm_pow hexp_m (by positivity) (by positivity)).trans_eq
      (by rw [← mul_pow]; norm_num)
  have htel : ∀ k : ℕ, 2 ≤ k → (17 / 25 : ℝ) * ∑ m ∈ Finset.Ico 2 k, (8 / 25 : ℝ) ^ m =
      (8 / 25 : ℝ) ^ 2 - (8 / 25 : ℝ) ^ k := by
    refine Nat.le_induction (by simp) fun k hk ih ↦ ?_
    rw [Finset.sum_Ico_succ_top hk, mul_add, ih]; ring
  have hgeo_sum : ∑ m ∈ Finset.Ico 2 M, (8 / 25 : ℝ) ^ m ≤ 1 / 6 := by
    have ht := htel M hM
    have hpos : (0 : ℝ) ≤ (8 / 25 : ℝ) ^ M := by positivity
    nlinarith
  have hsum_le := (Finset.sum_le_sum hgeo_term).trans hgeo_sum
  linarith

private lemma lintegral_sum_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℕ) (B : ℕ → Set Ω) (hB : ∀ m, MeasurableSet (B m)) (w : ℕ → ℝ≥0∞) :
    ∫⁻ ω, ∑ m ∈ Finset.range M, (B m).indicator (fun _ ↦ w m) ω ∂P =
      ∑ m ∈ Finset.range M, w m * P (B m) := by
  induction M with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    have hm_sum : Measurable (fun ω ↦ ∑ m ∈ Finset.range k, (B m).indicator (fun _ ↦ w m) ω) :=
      Finset.measurable_sum _ fun m _ ↦ measurable_const.indicator (hB m)
    rw [lintegral_add_left hm_sum, ih, lintegral_indicator (hB k), lintegral_const,
      Measure.restrict_apply_univ]

private lemma lintegral_exp_neg_div_sq_le_of_small_ball {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {K ε₀ ε : ℝ} (hK : 1 ≤ K) (hε : ε₀ ≤ ε) (hε_pos : 0 < ε)
    (hsmall : ∀ δ ≥ ε₀, P.real {ω | |Y ω| ≤ δ} ≤ K * δ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 / ε ^ 2) * (Y ω) ^ 2)) ∂P ≤
      ENNReal.ofReal (2 * (K * ε)) := by
  have hu_pos : 0 < K * ε := mul_pos (zero_lt_one.trans_le hK) hε_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (30 / (K * ε))
  let M : ℕ := M₀ + 2
  have hM2 : 2 ≤ M := Nat.le_add_left 2 M₀
  have htail_le : Real.exp (-(M : ℝ) ^ 2) ≤ 1 / 30 * (K * ε) := by
    have he_half : Real.exp (-1) ≤ 1 / 2 := exp_neg_one_le_two_fifths.trans (by norm_num)
    have hM_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      nlinarith
    have hpow : 30 / (K * ε) < (2 : ℝ) ^ M :=
      hM₀.trans ((by exact_mod_cast (by omega : M₀ < M) : (M₀ : ℝ) < M).trans
        (by exact_mod_cast M.lt_two_pow_self))
    calc Real.exp (-(M : ℝ) ^ 2)
        ≤ Real.exp (-(M : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1)) ^ M := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) he_half M
      _ = ((2 : ℝ) ^ M)⁻¹ := by rw [one_div, inv_pow]
      _ ≤ (30 / (K * ε))⁻¹ := inv_anti₀ (by positivity) hpow.le
      _ = 1 / 30 * (K * ε) := by field_simp
  let B : ℕ → Set Ω := fun m ↦ {ω | |Y ω| ≤ ((m + 1 : ℕ) : ℝ) * ε}
  let w : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))
  have hB_meas (m : ℕ) : MeasurableSet (B m) :=
    measurableSet_le (continuous_abs.measurable.comp hY) measurable_const
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (-(1 / ε ^ 2) * (Y ω) ^ 2)) ≤
      (∑ m ∈ Finset.range M, (B m).indicator (fun _ ↦ w m) ω) + w M := by
    intro ω
    rw [show -(1 / ε ^ 2) * (Y ω) ^ 2 = -(|Y ω| / ε) ^ 2 by rw [div_pow, sq_abs]; ring]
    by_cases hltM : |Y ω| ≤ (M : ℝ) * ε
    · by_cases hle1 : |Y ω| ≤ ε
      · have hm0 : ω ∈ B 0 := by simpa [B] using hle1
        have hterm0 : w 0 ≤ ∑ m ∈ Finset.range M, (B m).indicator (fun _ ↦ w m) ω := by
          have := Finset.single_le_sum (f := fun m ↦ (B m).indicator (fun _ ↦ w m) ω)
            (fun _ _ ↦ zero_le) (Finset.mem_range.mpr (by omega : 0 < M))
          simpa [hm0] using this
        have hexp_le : ENNReal.ofReal (Real.exp (-(|Y ω| / ε) ^ 2)) ≤ w 0 :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simp [sq_nonneg]))
        exact hexp_le.trans (hterm0.trans le_self_add)
      · push Not at hle1
        let k : ℕ := Nat.ceil (|Y ω| / ε) - 1
        have hdiv_gt1 : 1 < |Y ω| / ε := (one_lt_div hε_pos).mpr hle1
        have hceil_ge2 : 2 ≤ Nat.ceil (|Y ω| / ε) := by
          have := Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < |Y ω| / ε by simpa using hdiv_gt1)
          omega
        have hceil_leM : Nat.ceil (|Y ω| / ε) ≤ M :=
          Nat.ceil_le.mpr ((div_le_iff₀ hε_pos).mpr hltM)
        have hk_lt_M : k < M := by omega
        have hk_le_div : (k : ℝ) < |Y ω| / ε := by
          by_contra hge; push Not at hge
          have hc_le : Nat.ceil (|Y ω| / ε) ≤ k := Nat.ceil_le.mpr hge
          omega
        have hω_Bk : ω ∈ B k := (div_le_iff₀ hε_pos).mp <| by
          rw [show k + 1 = Nat.ceil (|Y ω| / ε) by omega]; exact Nat.le_ceil _
        have hexp_le : ENNReal.ofReal (Real.exp (-(|Y ω| / ε) ^ 2)) ≤ w k := by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          linarith [pow_lt_pow_left₀ hk_le_div (Nat.cast_nonneg k) two_ne_zero]
        have htermk : w k ≤ ∑ m ∈ Finset.range M, (B m).indicator (fun _ ↦ w m) ω := by
          have := Finset.single_le_sum (f := fun m ↦ (B m).indicator (fun _ ↦ w m) ω)
            (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hk_lt_M)
          simpa [hω_Bk] using this
        exact hexp_le.trans (htermk.trans le_self_add)
    · push Not at hltM
      have hdiv_gtM : (M : ℝ) < |Y ω| / ε := (lt_div_iff₀ hε_pos).mpr hltM
      have hexp_le : ENNReal.ofReal (Real.exp (-(|Y ω| / ε) ^ 2)) ≤ w M := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        linarith [pow_lt_pow_left₀ hdiv_gtM (Nat.cast_nonneg M) two_ne_zero]
      exact hexp_le.trans le_add_self
  have hBm_le (m : ℕ) : P (B m) ≤ ENNReal.ofReal (K * (((m + 1 : ℕ) : ℝ) * ε)) := by
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (B m))]
    exact ENNReal.ofReal_le_ofReal (hsmall _ (hε.trans (le_mul_of_one_le_left hε_pos.le hm1)))
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 / ε ^ 2) * (Y ω) ^ 2)) ∂P
      ≤ ∫⁻ ω, ((∑ m ∈ Finset.range M, (B m).indicator (fun _ ↦ w m) ω) + w M) ∂P :=
        lintegral_mono hpt
    _ = (∑ m ∈ Finset.range M, w m * P (B m)) + w M := by
        rw [lintegral_add_right _ measurable_const, lintegral_sum_indicator P M B hB_meas w,
          lintegral_const, measure_univ, mul_one]
    _ ≤ (∑ m ∈ Finset.range M,
          w m * ENNReal.ofReal (K * (((m + 1 : ℕ) : ℝ) * ε))) + w M := by
        gcongr with m; exact hBm_le m
    _ = ENNReal.ofReal
          ((∑ m ∈ Finset.range M,
              Real.exp (-(m : ℝ) ^ 2) * (K * (((m + 1 : ℕ) : ℝ) * ε))) +
            Real.exp (-(M : ℝ) ^ 2)) := by
        have hmul (m : ℕ) : w m * ENNReal.ofReal (K * (((m + 1 : ℕ) : ℝ) * ε)) =
            ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2) * (K * (((m + 1 : ℕ) : ℝ) * ε))) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
        simp_rw [hmul]
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity,
          ← ENNReal.ofReal_add (Finset.sum_nonneg fun m _ ↦ by positivity)
            (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (2 * (K * ε)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsplit : ∑ m ∈ Finset.range M,
              Real.exp (-(m : ℝ) ^ 2) * (K * (((m + 1 : ℕ) : ℝ) * ε)) =
            (K * ε) * ((1 : ℝ) + 2 * Real.exp (-1) +
              ∑ m ∈ Finset.Ico 2 M, ((m + 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) ^ 2)) := by
          have hrange : Finset.range M = insert 0 (insert 1 (Finset.Ico 2 M)) := by
            ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          have hsum_eq : ∑ m ∈ Finset.Ico 2 M,
                Real.exp (-(m : ℝ) ^ 2) * (K * (((m + 1 : ℕ) : ℝ) * ε)) =
              K * ε * ∑ m ∈ Finset.Ico 2 M,
                ((m + 1 : ℕ) : ℝ) * Real.exp (-(m : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          rw [hsum_eq]
          push_cast; norm_num; ring
        rw [hsplit]
        nlinarith [sum_shell_weights_le M hM2, htail_le]

/-- **Multi-scale small-ball tensorization** (Rudelson–Vershynin): if independent measurable real
random variables `X i` satisfy `P(|X i| ≤ ε) ≤ K * ε` for all `ε ≥ ε₀ ≥ 0` (`K ≥ 1`), then for
every `ε ≥ ε₀`, `P(∑ i, X_i² ≤ ε² * n) ≤ (exp 2 * K * ε) ^ n`. -/
theorem iIndepFun.measureReal_sum_sq_le_of_small_ball {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, Measurable (X i)) {K ε₀ : ℝ} (hK : 1 ≤ K) (hε₀ : 0 ≤ ε₀)
    (hsmall : ∀ i, ∀ δ ≥ ε₀, P.real {ω | |X i ω| ≤ δ} ≤ K * δ)
    {ε : ℝ} (hε : ε₀ ≤ ε) :
    P.real {ω | ∑ i, (X i ω) ^ 2 ≤ ε ^ 2 * (n : ℝ)} ≤ (Real.exp 2 * K * ε) ^ n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hε_nn : 0 ≤ ε := hε₀.trans hε
  rcases eq_or_lt_of_le hε_nn with rfl | hε_pos
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hsub : {ω | ∑ i, (X i ω) ^ 2 ≤ 0 ^ 2 * (n : ℝ)} ⊆ {ω | |X i₀ ω| ≤ 0} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, zero_pow two_ne_zero, zero_mul] at hω ⊢
        have hi := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (X j ω))
          (Finset.mem_univ i₀)).trans hω
        simp [sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))]
      have h0 := (measureReal_mono hsub).trans (hsmall i₀ 0 hε)
      have hrhs : (Real.exp 2 * K * 0) ^ n = 0 := by simp [hn]
      linarith
  · by_cases hbig : 1 ≤ Real.exp 2 * K * ε
    · exact (probReal_le_one' _).trans (one_le_pow₀ hbig)
    · push Not at hbig
      have hu_pos : 0 < K * ε := mul_pos (zero_lt_one.trans_le hK) hε_pos
      have hs_pos : 0 < (1 / ε ^ 2 : ℝ) := by positivity
      have hmom_bound : ∀ i : Fin n,
          ∫⁻ ω, ENNReal.ofReal (Real.exp (-(1 / ε ^ 2) * (X i ω) ^ 2)) ∂P ≤
            ENNReal.ofReal (2 * (K * ε)) := fun i ↦
        lintegral_exp_neg_div_sq_le_of_small_ball (hX i) hK hε hε_pos (hsmall i)
      have hbase := measureReal_sum_sq_le_of_lintegral_exp hindep hX hs_pos
        (by positivity) (ε ^ 2) hmom_bound
      rw [show (1 / ε ^ 2) * ε ^ 2 = 1 by field_simp] at hbase
      refine hbase.trans (pow_le_pow_left₀ (by positivity) ?_ n)
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.exp 1 * (2 * (K * ε))
          ≤ Real.exp 1 * (Real.exp 1 * (K * ε)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right he2 hu_pos.le) (Real.exp_pos 1).le
        _ = Real.exp 2 * K * ε := by rw [← mul_assoc, ← Real.exp_add]; norm_num; ring

end LevyConc

/-! ### 4. Volumetric `ε`-nets in Euclidean balls, spheres, and subspaces -/

section VolumetricNets

private lemma card_separated_closedBall_le {n : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hball : ∀ x ∈ S, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε < ‖x - y‖) :
    (S.card : ℝ) ≤ (1 + 2 * R / ε) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · by_cases hS : S.card ≤ 1
    · rw [pow_zero]; exact_mod_cast hS
    · obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hS)
      exact absurd (Subsingleton.elim x y) hxy
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin n)))
        fun x ↦ Metric.ball x (ε / 2) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
      rw [norm_sub_rev x z] at htri
      linarith [hsep x hx y hy hxy]
    have hsub : (⋃ x ∈ S, Metric.ball x (ε / 2)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + ε / 2) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
      rcases hz with ⟨x, hx, hzx⟩
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - x) x
      linarith [hball x hx]
    have hvol_le : ∑ x ∈ S, volume (Metric.ball x (ε / 2)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + ε / 2)) := by
      rw [← measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      exact measure_mono hsub
    have hc_pos : 0 < √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) (Real.Gamma_pos_of_pos (by positivity))
    simp only [EuclideanSpace.volume_ball, Fintype.card_fin, Finset.sum_const,
      nsmul_eq_mul] at hvol_le
    have hvol_r := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      hvol_le
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (half_pos hε).le,
      ENNReal.toReal_ofReal (add_pos hR (half_pos hε)).le,
      ENNReal.toReal_ofReal hc_pos.le] at hvol_r
    rw [show R + ε / 2 = (1 + 2 * R / ε) * (ε / 2) by field_simp [hε.ne']; ring,
      mul_pow, mul_assoc] at hvol_r
    exact le_of_mul_le_mul_right hvol_r (mul_pos (pow_pos (half_pos hε) n) hc_pos)

/-- **Volumetric `ε`-net of a closed Euclidean ball.** For every `n : ℕ`, `R > 0`, and `ε > 0`,
there exists a finite subset `N` of the closed ball of radius `R` in `EuclideanSpace ℝ (Fin n)`
that `ε`-covers the closed ball and has cardinality at most `(1 + 2 * R / ε) ^ n`. -/
theorem exists_net_closedBall_euclidean (n : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ N, ‖x‖ ≤ R) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ n := by
  classical
  let B : ℕ := Nat.floor ((1 + 2 * R / ε) ^ n)
  let P : Finset (EuclideanSpace ℝ (Fin n)) → Prop := fun S ↦
    (∀ x ∈ S, ‖x‖ ≤ R) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε < ‖x - y‖)
  have hcard_B : ∀ S, P S → S.card ≤ B := fun S hS ↦
    Nat.le_floor (card_separated_closedBall_le hR hε S hS.1 hS.2)
  have hinsert : ∀ {S x}, P S → ‖x‖ ≤ R → (∀ y ∈ S, ε < ‖x - y‖) → x ∉ S ∧ P (insert x S) := by
    intro S x hS hx hfar
    have hx_not_mem : x ∉ S := fun hxS ↦ by
      have h0 := hfar x hxS; simp only [sub_self, norm_zero] at h0; linarith
    refine ⟨hx_not_mem, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | huS
      · exact hx
      · exact hS.1 u huS
    · rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact absurd rfl huv
      · exact hfar v hvS
      · rw [norm_sub_rev]; exact hfar u huS
      · exact hS.2 u huS v hvS huv
  suffices h : ∀ k : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin n)), P S → B - S.card ≤ k →
      ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ N, ‖x‖ ≤ R) ∧
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
        (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ n by
    exact h B ∅ ⟨fun _ h0 ↦ by simp at h0, fun _ h0 ↦ by simp at h0⟩ (by simp)
  intro k
  induction k with
  | zero =>
    intro S hS hrem
    refine ⟨S, hS.1, fun x hx ↦ ?_, card_separated_closedBall_le hR hε S hS.1 hS.2⟩
    by_contra hfar; push Not at hfar
    obtain ⟨hx_not_mem, hS'⟩ := hinsert hS hx hfar
    have hcard' := hcard_B (insert x S) hS'
    rw [Finset.card_insert_of_notMem hx_not_mem] at hcard'; omega
  | succ m ih =>
    intro S hS hrem
    by_cases hcov : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ∃ y ∈ S, ‖x - y‖ ≤ ε
    · exact ⟨S, hS.1, hcov, card_separated_closedBall_le hR hε S hS.1 hS.2⟩
    · push Not at hcov
      rcases hcov with ⟨x, hx, hfar⟩
      obtain ⟨hx_not_mem, hS'⟩ := hinsert hS hx hfar
      have hcard' := hcard_B (insert x S) hS'
      rw [Finset.card_insert_of_notMem hx_not_mem] at hcard'
      exact ih (insert x S) hS' (by rw [Finset.card_insert_of_notMem hx_not_mem]; omega)

/-- **Volumetric `ε`-net of the unit sphere.** For every `n : ℕ` and `ε > 0`, there exists a
finite subset `N` of the Euclidean unit sphere `{x | ‖x‖ = 1}` in `EuclideanSpace ℝ (Fin n)` that
`ε`-covers the unit sphere with `(N.card : ℝ) ≤ (1 + 4 / ε) ^ n`. -/
theorem exists_net_unitSphere_euclidean (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ N, ‖x‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 4 / ε) ^ n := by
  classical
  obtain ⟨N₀, _, hcov, hcard⟩ := exists_net_closedBall_euclidean n zero_lt_one (half_pos hε)
  let Near : EuclideanSpace ℝ (Fin n) → Prop :=
    fun z ↦ ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ = 1 ∧ ‖y - z‖ ≤ ε / 2
  let pick : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ if h : Near z then h.choose else 0
  let N₁ := N₀.filter Near
  refine ⟨N₁.image pick, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hz_near : Near z := (Finset.mem_filter.mp hz).2
    simpa [pick, hz_near] using hz_near.choose_spec.1
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := hcov x hx.le
    have hz_near : Near z := ⟨x, hx, hxz⟩
    have hpick : ‖pick z - z‖ ≤ ε / 2 := by simpa [pick, hz_near] using hz_near.choose_spec.2
    refine ⟨pick z, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hz, hz_near⟩), ?_⟩
    have htri : ‖x - pick z‖ ≤ ‖x - z‖ + ‖z - pick z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - pick z)
    rw [norm_sub_rev z (pick z)] at htri
    linarith
  · have hcast : ((N₁.image pick).card : ℝ) ≤ (N₀.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have hrad : (1 + 2 * 1 / (ε / 2) : ℝ) = 1 + 4 / ε := by field_simp [hε.ne']; ring
    rw [hrad] at hcard
    exact hcast.trans hcard

/-- **Volumetric `ε`-net of a closed ball inside a linear subspace.** For any submodule
`W : Submodule ℝ (EuclideanSpace ℝ (Fin n))`, `R > 0`, and `ε > 0`, there exists a finite subset
`N` contained in `W ∩ closedBall 0 R` that `ε`-covers `W ∩ closedBall 0 R` and satisfies
`(N.card : ℝ) ≤ (1 + 2 * R / ε) ^ (Module.finrank ℝ W)`. -/
theorem exists_net_closedBall_submodule {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ N, x ∈ W ∧ ‖x‖ ≤ R) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), x ∈ W → ‖x‖ ≤ R → ∃ y ∈ N, ‖x - y‖ ≤ ε) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ W := by
  classical
  let e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    (stdOrthonormalBasis ℝ W).repr
  obtain ⟨N₀, hball₀, hcov₀, hcard₀⟩ :=
    exists_net_closedBall_euclidean (Module.finrank ℝ W) hR hε
  let emb : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ (e.symm u : EuclideanSpace ℝ (Fin n))
  refine ⟨N₀.image emb, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    refine ⟨(e.symm u).property, ?_⟩
    change ‖(e.symm u : W)‖ ≤ R
    rw [e.symm.norm_map]; exact hball₀ u hu
  · intro x hxW hxR
    let xW : W := ⟨x, hxW⟩
    obtain ⟨v, hv, hdist⟩ := hcov₀ (e xW) (by rw [e.norm_map]; exact hxR)
    refine ⟨emb v, Finset.mem_image_of_mem emb hv, ?_⟩
    have hdiff : ‖x - emb v‖ = ‖e xW - v‖ := by
      change ‖(xW - e.symm v : W)‖ = ‖e xW - v‖
      rw [← e.norm_map, map_sub, e.apply_symm_apply]
    rw [hdiff]; exact hdist
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hcard₀

end VolumetricNets

end ProbabilityTheory
