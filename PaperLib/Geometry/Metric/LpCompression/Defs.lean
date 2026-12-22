module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries

/-!
# $\ell^p$ Compression Exponents, Concave Compression Functions, and Product Permanence

This module defines quasi-isometric embeddings into the sequence spaces
$\ell^p(\mathbb{N}, \mathbb{R})$ (`Metric.AdmitsLpEmbedding`), polynomial $\ell^p$ compression
(`Metric.HasLpCompressionWith`), the $\ell^p$ compression exponent (`Metric.lpCompressionExponent`),
discrete concave compression functions (`Metric.IsConcaveNat`), the summability criterion $(C_p)$
(`Metric.SatisfiesCpCondition`), and concave $\ell^p$ compression
(`Metric.HasConcaveLpCompression`).

We prove the complete unfolding/characterization API, monotonicity in the exponent, invariance under
quasi-isometric embeddings and quasi-isometries, finite product permanence via explicit coordinate
interleaving $(j, n) \mapsto m \cdot n + j$, Cauchy condensation for concave $(C_p)$ functions, and
explicit positive and negative witnesses on $\mathbb{R}$ and concave/non-concave sequences.

## Main declarations

- `Metric.AdmitsLpEmbedding`, `Metric.HasLpCompressionWith`, `Metric.lpCompressionExponent`,
  `Metric.IsConcaveNat`, `Metric.SatisfiesCpCondition`, `Metric.HasConcaveLpCompression`
- `Metric.HasLpCompressionWith.anti`, `Metric.AdmitsLpEmbedding.hasLpCompressionWith_one`,
  `Metric.AdmitsLpEmbedding.lpCompressionExponent_eq_one`,
  `Metric.HasLpCompressionWith.le_lpCompressionExponent`,
  `Metric.lpCompressionExponent_eq_one_of_forall_lt`
- `Metric.IsConcaveNat.monotone`, `Metric.IsConcaveNat.le_two_mul`, `Metric.IsConcaveNat.mul_le`,
  `Metric.IsConcaveNat.add_le`, `Metric.IsConcaveNat.summable_dyadic_of_satisfiesCpCondition`
- `Metric.IsQuasiIsometricEmbedding.admitsLpEmbedding`,
  `Metric.IsQuasiIsometric.admitsLpEmbedding_iff`,
  `Metric.IsQuasiIsometricEmbedding.hasLpCompressionWith`,
  `Metric.IsQuasiIsometricEmbedding.lpCompressionExponent_ge`,
  `Metric.IsQuasiIsometric.lpCompressionExponent_eq`,
  `Metric.IsQuasiIsometricEmbedding.hasConcaveLpCompression`
- `Metric.AdmitsLpEmbedding.prod`, `Metric.AdmitsLpEmbedding.pi`,
  `Metric.HasLpCompressionWith.prod`, `Metric.HasLpCompressionWith.pi`,
  `Metric.HasConcaveLpCompression.pi`, `Metric.lpCompressionExponent_pi_eq_one`
- `Metric.admitsLpEmbedding_real`, `Metric.lpCompressionExponent_real`,
  `Metric.isConcaveNat_id`, `Metric.not_isConcaveNat_sq`,
  `Metric.not_satisfiesCpCondition_one_id`
-/

@[expose] public section

open scoped ENNReal

namespace Metric

/-! ### Definitions and Basic Unfolding API -/

section Definitions

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A pseudometric space $X$ admits an $\ell^p$ quasi-isometric embedding if there exist
$L, C \in \mathbb{R}$ and an $(L, C)$-quasi-isometric embedding
$f : X \to \ell^p(\mathbb{N}, \mathbb{R})$. -/
def AdmitsLpEmbedding (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (L C : ℝ) (f : X → lp (fun _ : ℕ ↦ ℝ) p), IsQuasiIsometricEmbedding L C f

/-- A pseudometric space $X$ has $\ell^p$ compression at least $\alpha$ if $\alpha \ge 0$ and there
exist $f : X \to \ell^p(\mathbb{N}, \mathbb{R})$ and constants $L > 0$, $C \ge 0$ such that
$L^{-1} \mathrm{dist}(x, y)^\alpha - C \le \mathrm{dist}(f(x), f(y)) \le
L \mathrm{dist}(x, y) + C$ for all $x, y \in X$. -/
def HasLpCompressionWith (α : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  0 ≤ α ∧ ∃ (f : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
    ∀ x y : X, L⁻¹ * (dist x y) ^ α - C ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ L * dist x y + C

/-- The $\ell^p$ compression exponent of a pseudometric space $X$, normalized to $[0, 1]$ by taking
the supremum over exponents $\alpha \le 1$ witnessed by `Metric.HasLpCompressionWith`. -/
noncomputable def lpCompressionExponent (X : Type*) [PseudoMetricSpace X] : ℝ :=
  sSup {α : ℝ | α ≤ 1 ∧ HasLpCompressionWith p α X}

/-- A discrete function $f : \mathbb{N} \to \mathbb{N}$ is concave if
$f(n + 1) + f(n - 1) \le 2 f(n)$ for all $n \ge 1$. -/
def IsConcaveNat (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → f (n + 1) + f (n - 1) ≤ 2 * f n

/-- Hume's summability condition $(C_p)$ for a discrete function $f : \mathbb{N} \to \mathbb{N}$:
$\sum_{n \ge 1} \frac{1}{n} \left(\frac{f(n)}{n}\right)^p < \infty$, indexed from $n = 0$ via
$n + 1$ to avoid division by zero. -/
def SatisfiesCpCondition (q : ℝ) (f : ℕ → ℕ) : Prop :=
  Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q)

/-- A pseudometric space $X$ admits $\ell^p$ compression with profile
$f : \mathbb{N} \to \mathbb{N}$ if there exist $\varphi : X \to \ell^p(\mathbb{N}, \mathbb{R})$
and constants $L > 0$, $C \ge 0$ such that
$L^{-1} f(\lfloor \mathrm{dist}(x, y) \rfloor) - C \le \mathrm{dist}(\varphi(x), \varphi(y)) \le
L \mathrm{dist}(x, y) + C$ for all $x, y \in X$. -/
def HasConcaveLpCompression (f : ℕ → ℕ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ (φ : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
    ∀ x y : X, L⁻¹ * (f ⌊dist x y⌋₊ : ℝ) - C ≤ dist (φ x) (φ y) ∧
      dist (φ x) (φ y) ≤ L * dist x y + C

/-- Definitional unfolding of `Metric.AdmitsLpEmbedding`. -/
theorem admitsLpEmbedding_def (X : Type*) [PseudoMetricSpace X] :
    AdmitsLpEmbedding p X =
      ∃ (L C : ℝ) (f : X → lp (fun _ : ℕ ↦ ℝ) p), IsQuasiIsometricEmbedding L C f := rfl

/-- Logical characterization of `Metric.AdmitsLpEmbedding`. -/
@[simp, grind =]
theorem admitsLpEmbedding_iff (X : Type*) [PseudoMetricSpace X] :
    AdmitsLpEmbedding p X ↔
      ∃ (L C : ℝ) (f : X → lp (fun _ : ℕ ↦ ℝ) p), IsQuasiIsometricEmbedding L C f := Iff.rfl

/-- Definitional unfolding of `Metric.HasLpCompressionWith`. -/
theorem hasLpCompressionWith_def (α : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasLpCompressionWith p α X =
      (0 ≤ α ∧ ∃ (f : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
        ∀ x y : X, L⁻¹ * (dist x y) ^ α - C ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ L * dist x y + C) := rfl

/-- Logical characterization of `Metric.HasLpCompressionWith`. -/
@[simp, grind =]
theorem hasLpCompressionWith_iff (α : ℝ) (X : Type*) [PseudoMetricSpace X] :
    HasLpCompressionWith p α X ↔
      0 ≤ α ∧ ∃ (f : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
        ∀ x y : X, L⁻¹ * (dist x y) ^ α - C ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ L * dist x y + C := Iff.rfl

/-- Definitional unfolding of `Metric.lpCompressionExponent`. -/
theorem lpCompressionExponent_def (X : Type*) [PseudoMetricSpace X] :
    lpCompressionExponent p X = sSup {α : ℝ | α ≤ 1 ∧ HasLpCompressionWith p α X} := rfl

/-- Definitional unfolding of `Metric.IsConcaveNat`. -/
theorem isConcaveNat_def (f : ℕ → ℕ) :
    IsConcaveNat f = (∀ n : ℕ, 1 ≤ n → f (n + 1) + f (n - 1) ≤ 2 * f n) := rfl

/-- Logical characterization of `Metric.IsConcaveNat`. -/
@[simp, grind =]
theorem isConcaveNat_iff (f : ℕ → ℕ) :
    IsConcaveNat f ↔ ∀ n : ℕ, 1 ≤ n → f (n + 1) + f (n - 1) ≤ 2 * f n := Iff.rfl

/-- Definitional unfolding of `Metric.SatisfiesCpCondition`. -/
theorem satisfiesCpCondition_def (q : ℝ) (f : ℕ → ℕ) :
    SatisfiesCpCondition q f =
      Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q) := rfl

/-- Logical characterization of `Metric.SatisfiesCpCondition`. -/
@[simp, grind =]
theorem satisfiesCpCondition_iff (q : ℝ) (f : ℕ → ℕ) :
    SatisfiesCpCondition q f ↔
      Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q) := Iff.rfl

/-- Definitional unfolding of `Metric.HasConcaveLpCompression`. -/
theorem hasConcaveLpCompression_def (f : ℕ → ℕ) (X : Type*) [PseudoMetricSpace X] :
    HasConcaveLpCompression p f X =
      ∃ (φ : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
        ∀ x y : X, L⁻¹ * (f ⌊dist x y⌋₊ : ℝ) - C ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ L * dist x y + C := rfl

/-- Logical characterization of `Metric.HasConcaveLpCompression`. -/
@[simp, grind =]
theorem hasConcaveLpCompression_iff (f : ℕ → ℕ) (X : Type*) [PseudoMetricSpace X] :
    HasConcaveLpCompression p f X ↔
      ∃ (φ : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
        ∀ x y : X, L⁻¹ * (f ⌊dist x y⌋₊ : ℝ) - C ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ L * dist x y + C := Iff.rfl

end Definitions

/-! ### Concave Discrete Functions and Cauchy Condensation -/

section ConcaveNat

/-- Forward differences of a concave function $f : \mathbb{N} \to \mathbb{N}$ are antitone:
$f(m + 1) + f(n) \le f(m) + f(n + 1)$ for all $n \le m$. -/
theorem IsConcaveNat.diff_anti {f : ℕ → ℕ} (hf : IsConcaveNat f) {n m : ℕ} (hnm : n ≤ m) :
    f (m + 1) + f n ≤ f m + f (n + 1) := by
  induction m with
  | zero => have hn : n = 0 := Nat.le_zero.mp hnm; subst hn; omega
  | succ k ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · omega
    · have hih := ih (Nat.le_of_lt_succ hlt)
      have hstep := hf (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      simp only [Nat.add_sub_cancel] at hstep; omega

/-- Every concave function $f : \mathbb{N} \to \mathbb{N}$ is monotone. -/
theorem IsConcaveNat.monotone {f : ℕ → ℕ} (hf : IsConcaveNat f) : Monotone f := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_contra hlt
  have hdrop : ∀ k : ℕ, f (n + k) + k ≤ f n := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdiff := hf.diff_anti (Nat.le_add_right n k)
      have heq : n + (k + 1) = n + k + 1 := (Nat.add_assoc n k 1).symm
      rw [heq]; omega
  have hbot := hdrop (f n + 1); omega

/-- Subadditivity of discrete concave functions: $f(a + b) \le f(a) + f(b)$ for all
$a, b \in \mathbb{N}$. -/
theorem IsConcaveNat.add_le {f : ℕ → ℕ} (hf : IsConcaveNat f) (a b : ℕ) :
    f (a + b) ≤ f a + f b := by
  induction b with
  | zero => simp
  | succ k ih =>
    have hstep := hf.diff_anti (Nat.le_add_left k a)
    have h1 : f (a + (k + 1)) = f (a + k + 1) := by rw [Nat.add_assoc]
    omega

/-- Doubling bound for discrete concave functions: $f(2 m) \le 2 f(m)$. -/
theorem IsConcaveNat.le_two_mul {f : ℕ → ℕ} (hf : IsConcaveNat f) (m : ℕ) :
    f (2 * m) ≤ 2 * f m := by simpa only [two_mul] using hf.add_le m m

/-- Scaling bound for discrete concave functions: $f(k \cdot m) \le k \cdot f(m)$ for all
$k \ge 1$ and $m \in \mathbb{N}$. -/
theorem IsConcaveNat.mul_le {f : ℕ → ℕ} (hf : IsConcaveNat f) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    f (k * m) ≤ k * f m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hih := ih (Nat.pos_of_ne_zero hk0)
      have hadd := hf.add_le (k * m) m
      rw [Nat.add_mul, one_mul, Nat.add_mul, one_mul]; omega

/-- Cauchy condensation for concave $(C_q)$ functions: if $f : \mathbb{N} \to \mathbb{N}$ is
concave, $q \ge 1$, and $f$ satisfies condition $(C_q)$, then the dyadic series
$\sum_{k \ge 0} (f(2^k) / 2^k)^q$ converges. -/
theorem IsConcaveNat.summable_dyadic_of_satisfiesCpCondition {q : ℝ} (hq : 1 ≤ q)
    {f : ℕ → ℕ} (hf : IsConcaveNat f) (hCp : SatisfiesCpCondition q f) :
    Summable (fun k : ℕ ↦ ((f (2 ^ k) : ℝ) / (2 ^ k : ℝ)) ^ q) := by
  let a : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) * ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q
  have hq_nonneg : 0 ≤ q := zero_le_one.trans hq
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by dsimp only [a]; positivity
  have hblock : ∀ k : ℕ,
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q)) * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q ≤
        ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), a n := by
    intro k
    have hpow_pos : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
      rw [Nat.card_Ico]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    have hterm : ∀ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
        (1 / (2 ^ (k + 1) : ℝ)) * ((1 / 2 : ℝ) ^ q) *
            ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q ≤ a n := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn1_lo : 2 ^ k ≤ n + 1 := by omega
      have hn1_hi : n + 1 ≤ 2 ^ (k + 1) := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn1_hiR : (n : ℝ) + 1 ≤ (2 ^ (k + 1) : ℝ) := by exact_mod_cast hn1_hi
      have hf_le : (f (2 ^ (k + 1)) : ℝ) ≤ 2 * (f (n + 1) : ℝ) := by
        have h1 : f (2 ^ (k + 1)) ≤ 2 * f (2 ^ k) := by
          rw [pow_succ']; exact hf.le_two_mul (2 ^ k)
        have h2 : f (2 ^ k) ≤ f (n + 1) := hf.monotone hn1_lo
        exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
      have hfrac : (1 / 2 : ℝ) * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ≤
          (f (n + 1) : ℝ) / ((n : ℝ) + 1) := by
        have hdiv1 : (1 / 2 : ℝ) * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ≤
            (f (n + 1) : ℝ) / (2 ^ (k + 1) : ℝ) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have : (1 / 2 : ℝ) * (f (2 ^ (k + 1)) : ℝ) ≤ (f (n + 1) : ℝ) := by linarith
          exact (mul_assoc _ _ _).symm.le.trans
            (mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hpow_pos.le))
        exact hdiv1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn1_pos hn1_hiR)
      have hrpow : ((1 / 2 : ℝ) ^ q) * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q ≤
          ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hfrac hq_nonneg
      have hinv : (1 / (2 ^ (k + 1) : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le hn1_pos hn1_hiR
      calc (1 / (2 ^ (k + 1) : ℝ)) * ((1 / 2 : ℝ) ^ q) *
              ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q
          = (1 / (2 ^ (k + 1) : ℝ)) *
              (((1 / 2 : ℝ) ^ q) * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q) := by ring
        _ ≤ (1 / ((n : ℝ) + 1)) * ((f (n + 1) : ℝ) / ((n : ℝ) + 1)) ^ q :=
            mul_le_mul hinv hrpow (by positivity) (by positivity)
    have hsum_const := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_const
    have hcoef : ((2 ^ k : ℕ) : ℝ) * ((1 / (2 ^ (k + 1) : ℝ)) * ((1 / 2 : ℝ) ^ q) *
        ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q) =
        ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q)) * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q := by
      push_cast
      rw [pow_succ']
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rwa [hcoef] at hsum_const
  let c : ℝ := (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ q)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hshift_summable :
      Summable (fun k : ℕ ↦ c * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q) := by
    refine summable_of_sum_le (fun k ↦ by positivity) (c := ∑' n, a n) fun s ↦ ?_
    have hdisj : Set.PairwiseDisjoint (s : Set ℕ)
        (fun k ↦ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hni hnj
      rw [Finset.mem_Ico] at hni hnj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hlt
        omega
      · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
        omega
    calc ∑ k ∈ s, c * ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q
        ≤ ∑ k ∈ s, ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), a n :=
          Finset.sum_le_sum fun k _ ↦ hblock k
      _ = ∑ n ∈ s.biUnion (fun k ↦ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)), a n :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑' n, a n := hCp.sum_le_tsum _ (fun n _ ↦ ha_nn n)
  have hshift' : Summable (fun k : ℕ ↦ ((f (2 ^ (k + 1)) : ℝ) / (2 ^ (k + 1) : ℝ)) ^ q) := by
    simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using hshift_summable.mul_left c⁻¹
  exact (summable_nat_add_iff 1).mp hshift'

end ConcaveNat

/-! ### Exponent Monotonicity, Bridges, and `lpCompressionExponent` API -/

section CompressionAPI

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [PseudoMetricSpace X]

variable (p X) in
/-- Every pseudometric space has $\ell^p$ compression at exponent $0$ (via the constant zero
map). -/
theorem hasLpCompressionWith_zero : HasLpCompressionWith p 0 X := by
  refine ⟨le_rfl, fun _ ↦ 0, 1, 1, zero_lt_one, zero_le_one, fun x y ↦ ?_⟩
  rw [dist_self, inv_one, one_mul, Real.rpow_zero]
  exact ⟨by linarith, by linarith [dist_nonneg (x := x) (y := y)]⟩

/-- Antitonicity of `Metric.HasLpCompressionWith` in the exponent: if $0 \le \beta \le \alpha$ and
$X$ has $\ell^p$ compression $\alpha$, then $X$ has $\ell^p$ compression $\beta$. -/
theorem HasLpCompressionWith.anti {α β : ℝ} (hα : HasLpCompressionWith p α X)
    (hβ0 : 0 ≤ β) (hβα : β ≤ α) : HasLpCompressionWith p β X := by
  obtain ⟨-, f, L, C, hL, hC, hdist⟩ := hα
  refine ⟨hβ0, f, L, C + L⁻¹, hL, by positivity, fun x y ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hdist x y
  refine ⟨?_, by linarith [inv_nonneg.mpr hL.le]⟩
  by_cases hd : dist x y ≤ 1
  · have hpow : (dist x y) ^ β ≤ 1 := Real.rpow_le_one dist_nonneg hd hβ0
    have hmul : L⁻¹ * (dist x y) ^ β ≤ L⁻¹ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hL.le)
    linarith [dist_nonneg (x := f x) (y := f y)]
  · have hd1 : 1 ≤ dist x y := le_of_not_ge hd
    have hpow : (dist x y) ^ β ≤ (dist x y) ^ α := Real.rpow_le_rpow_of_exponent_le hd1 hβα
    have hmul : L⁻¹ * (dist x y) ^ β ≤ L⁻¹ * (dist x y) ^ α :=
      mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hL.le)
    linarith [inv_nonneg.mpr hL.le]

/-- Every $\ell^p$ quasi-isometric embedding witnesses $\ell^p$ compression at exponent $1$. -/
theorem AdmitsLpEmbedding.hasLpCompressionWith_one (h : AdmitsLpEmbedding p X) :
    HasLpCompressionWith p 1 X := by
  obtain ⟨L, C, f, hf⟩ := h
  refine ⟨zero_le_one, f, L, C, hf.pos, hf.nonneg, fun x y ↦ ?_⟩
  rw [Real.rpow_one]
  exact ⟨hf.le_dist x y, hf.dist_le x y⟩

variable (p X) in
/-- The set of exponents defining `lpCompressionExponent p X` is nonempty (it contains $0$) and
bounded above by $1$. -/
theorem lpCompressionExponent_mem_Icc : lpCompressionExponent p X ∈ Set.Icc (0 : ℝ) 1 := by
  have hne : {α : ℝ | α ≤ 1 ∧ HasLpCompressionWith p α X}.Nonempty :=
    ⟨0, zero_le_one, hasLpCompressionWith_zero p X⟩
  have hbdd : BddAbove {α : ℝ | α ≤ 1 ∧ HasLpCompressionWith p α X} := ⟨1, fun _ h ↦ h.1⟩
  exact ⟨le_csSup hbdd ⟨zero_le_one, hasLpCompressionWith_zero p X⟩, csSup_le hne fun _ h ↦ h.1⟩

/-- If $X$ has $\ell^p$ compression at exponent $\alpha \le 1$, then
$\alpha \le \mathrm{lpCompressionExponent}_p(X)$. -/
theorem HasLpCompressionWith.le_lpCompressionExponent {α : ℝ}
    (hα : HasLpCompressionWith p α X) (hα1 : α ≤ 1) :
    α ≤ lpCompressionExponent p X :=
  le_csSup ⟨1, fun _ h ↦ h.1⟩ ⟨hα1, hα⟩

/-- Any space admitting an $\ell^p$ quasi-isometric embedding has $\ell^p$ compression
exponent $1$. -/
theorem AdmitsLpEmbedding.lpCompressionExponent_eq_one (h : AdmitsLpEmbedding p X) :
    lpCompressionExponent p X = 1 :=
  le_antisymm (lpCompressionExponent_mem_Icc p X).2
    (h.hasLpCompressionWith_one.le_lpCompressionExponent le_rfl)

/-- If $X$ has $\ell^p$ compression at every exponent $\alpha < 1$ (equivalently for all
$\alpha \in (0, 1)$), then its $\ell^p$ compression exponent is $1$. -/
theorem lpCompressionExponent_eq_one_of_forall_lt
    (h : ∀ α : ℝ, 0 < α → α < 1 → HasLpCompressionWith p α X) :
    lpCompressionExponent p X = 1 := by
  refine le_antisymm (lpCompressionExponent_mem_Icc p X).2 ?_
  by_contra hlt
  push Not at hlt
  let α : ℝ := max (1 / 2) ((lpCompressionExponent p X + 1) / 2)
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα_lt : α < 1 := max_lt (by norm_num) (by linarith)
  have hα_gt : lpCompressionExponent p X < α :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hle : α ≤ lpCompressionExponent p X :=
    (h α hα_pos hα_lt).le_lpCompressionExponent hα_lt.le
  linarith

end CompressionAPI

/-! ### Quasi-Isometric Invariance -/

section QuasiIsometricInvariance

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pullback of `Metric.AdmitsLpEmbedding` along any quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.admitsLpEmbedding {L₀ C₀ : ℝ} {g : X → Y}
    (hg : IsQuasiIsometricEmbedding L₀ C₀ g) (hY : AdmitsLpEmbedding p Y) :
    AdmitsLpEmbedding p X := by
  obtain ⟨L, C, f, hf⟩ := hY
  exact ⟨L₀ * L, L * C₀ + C, f ∘ g, hf.comp hg⟩

/-- `Metric.AdmitsLpEmbedding` is a quasi-isometry invariant. -/
theorem IsQuasiIsometric.admitsLpEmbedding_iff (h : IsQuasiIsometric X Y) :
    AdmitsLpEmbedding p X ↔ AdmitsLpEmbedding p Y := by
  refine ⟨fun hX ↦ ?_, fun hY ↦ ?_⟩
  · obtain ⟨L, C, g, hg⟩ := h.symm
    exact hg.isQuasiIsometricEmbedding.admitsLpEmbedding hX
  · obtain ⟨L, C, f, hf⟩ := h
    exact hf.isQuasiIsometricEmbedding.admitsLpEmbedding hY

/-- Pullback of `Metric.HasLpCompressionWith` along any quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.hasLpCompressionWith {L₀ C₀ α : ℝ} {g : X → Y}
    (hg : IsQuasiIsometricEmbedding L₀ C₀ g) (hY : HasLpCompressionWith p α Y) :
    HasLpCompressionWith p α X := by
  obtain ⟨hα, f, L, C, hL, hC, hdist⟩ := hY
  have hL₀ : 1 ≤ L₀ := hg.one_le; have hL₀pos : 0 < L₀ := hg.pos; have hC₀ : 0 ≤ C₀ := hg.nonneg
  let L' : ℝ := max (L * L₀) (L * (2 * L₀) ^ α)
  let C' : ℝ := max (L * C₀ + C) (C + L'⁻¹ * (2 * L₀ * C₀) ^ α)
  have hL'pos : 0 < L' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC'nn : 0 ≤ C' := le_trans (by positivity) (le_max_left _ _)
  refine ⟨hα, f ∘ g, L', C', hL'pos, hC'nn, fun x y ↦ ?_⟩
  simp only [Function.comp_apply]
  obtain ⟨hloY, hhiY⟩ := hdist (g x) (g y)
  have hg_lo := hg.le_dist x y; have hg_hi := hg.dist_le x y
  refine ⟨?_, ?_⟩
  · by_cases hsmall : dist x y ≤ 2 * L₀ * C₀
    · have hpow : (dist x y) ^ α ≤ (2 * L₀ * C₀) ^ α := Real.rpow_le_rpow dist_nonneg hsmall hα
      have hmul := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hL'pos.le)
      have hC'ge : C + L'⁻¹ * (2 * L₀ * C₀) ^ α ≤ C' := le_max_right _ _
      linarith [dist_nonneg (x := f (g x)) (y := f (g y))]
    · have hbig : 2 * L₀ * C₀ < dist x y := lt_of_not_ge hsmall
      have hC₀_le : C₀ ≤ (2 * L₀)⁻¹ * dist x y := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L₀)]; linarith
      have hsub : (2 * L₀)⁻¹ * dist x y ≤ dist (g x) (g y) := by
        have heq : L₀⁻¹ * dist x y - (2 * L₀)⁻¹ * dist x y = (2 * L₀)⁻¹ * dist x y := by
          have : L₀ ≠ 0 := hL₀pos.ne'; field_simp; ring
        linarith
      have hpow : ((2 * L₀)⁻¹) ^ α * (dist x y) ^ α ≤ (dist (g x) (g y)) ^ α := by
        rw [← Real.mul_rpow (by positivity) dist_nonneg]
        exact Real.rpow_le_rpow (by positivity) hsub hα
      have hinv_le : L'⁻¹ ≤ L⁻¹ * ((2 * L₀)⁻¹) ^ α := by
        have h1 : (L * (2 * L₀) ^ α)⁻¹ = L⁻¹ * ((2 * L₀)⁻¹) ^ α := by
          rw [mul_inv, Real.inv_rpow (by positivity)]
        rw [← h1]; exact inv_anti₀ (by positivity) (le_max_right _ _)
      have hmul1 : L'⁻¹ * (dist x y) ^ α ≤ L⁻¹ * (((2 * L₀)⁻¹) ^ α * (dist x y) ^ α) := by
        calc L'⁻¹ * (dist x y) ^ α
            ≤ (L⁻¹ * ((2 * L₀)⁻¹) ^ α) * (dist x y) ^ α :=
              mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg dist_nonneg α)
          _ = L⁻¹ * (((2 * L₀)⁻¹) ^ α * (dist x y) ^ α) := mul_assoc _ _ _
      have hmul2 := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hL.le)
      have hC_le : C ≤ C' :=
        (le_add_of_nonneg_left (mul_nonneg hL.le hC₀)).trans (le_max_left _ _)
      linarith
  · have hmul := mul_le_mul_of_nonneg_left hg_hi hL.le
    have hL'ge : L * L₀ ≤ L' := le_max_left _ _; have hC'ge : L * C₀ + C ≤ C' := le_max_left _ _
    have hmul2 := mul_le_mul_of_nonneg_right hL'ge (dist_nonneg (x := x) (y := y))
    linarith

/-- A quasi-isometric embedding $g : X \to Y$ yields
$\mathrm{lpCompressionExponent}_p(Y) \le \mathrm{lpCompressionExponent}_p(X)$. -/
theorem IsQuasiIsometricEmbedding.lpCompressionExponent_ge {L₀ C₀ : ℝ} {g : X → Y}
    (hg : IsQuasiIsometricEmbedding L₀ C₀ g) :
    lpCompressionExponent p Y ≤ lpCompressionExponent p X := by
  refine csSup_le ⟨0, zero_le_one, hasLpCompressionWith_zero p Y⟩ ?_
  rintro α ⟨hα1, hαY⟩
  exact (hg.hasLpCompressionWith hαY).le_lpCompressionExponent hα1

/-- The $\ell^p$ compression exponent is a quasi-isometry invariant. -/
theorem IsQuasiIsometric.lpCompressionExponent_eq (h : IsQuasiIsometric X Y) :
    lpCompressionExponent p X = lpCompressionExponent p Y := by
  have hsymm : IsQuasiIsometric Y X := h.symm
  obtain ⟨_, _, f, hf⟩ := h
  obtain ⟨_, _, g, hg⟩ := hsymm
  exact le_antisymm hg.isQuasiIsometricEmbedding.lpCompressionExponent_ge
    hf.isQuasiIsometricEmbedding.lpCompressionExponent_ge

/-- Pullback of `Metric.HasConcaveLpCompression` along any quasi-isometric embedding for a
discrete concave profile $f : \mathbb{N} \to \mathbb{N}$. -/
theorem IsQuasiIsometricEmbedding.hasConcaveLpCompression {L₀ C₀ : ℝ} {g : X → Y}
    (hg : IsQuasiIsometricEmbedding L₀ C₀ g) {f : ℕ → ℕ} (hf : IsConcaveNat f)
    (hY : HasConcaveLpCompression p f Y) : HasConcaveLpCompression p f X := by
  obtain ⟨φ, L, C, hL, hC, hdist⟩ := hY
  have hL₀ : 1 ≤ L₀ := hg.one_le
  have hL₀pos : 0 < L₀ := hg.pos
  have hC₀ : 0 ≤ C₀ := hg.nonneg
  let k : ℕ := ⌈2 * L₀⌉₊
  have hk_ge : 2 * L₀ ≤ (k : ℝ) := Nat.le_ceil (2 * L₀)
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let B : ℕ := ⌈2 * L₀ * C₀ + 2 * L₀⌉₊
  let L' : ℝ := max (L * L₀) (L * (k : ℝ))
  let C' : ℝ := max (L * C₀ + C) (C + L'⁻¹ * (f B : ℝ))
  have hL'pos : 0 < L' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC'nn : 0 ≤ C' := le_trans (by positivity) (le_max_left _ _)
  refine ⟨φ ∘ g, L', C', hL'pos, hC'nn, fun x y ↦ ?_⟩
  simp only [Function.comp_apply]
  obtain ⟨hloY, hhiY⟩ := hdist (g x) (g y)
  have hg_lo := hg.le_dist x y
  have hg_hi := hg.dist_le x y
  refine ⟨?_, ?_⟩
  · by_cases hsmall : dist x y ≤ 2 * L₀ * C₀ + 2 * L₀
    · have hfl : ⌊dist x y⌋₊ ≤ B := Nat.floor_le_of_le (hsmall.trans (Nat.le_ceil _))
      have hf_le : (f ⌊dist x y⌋₊ : ℝ) ≤ (f B : ℝ) := by exact_mod_cast hf.monotone hfl
      have hmul : L'⁻¹ * (f ⌊dist x y⌋₊ : ℝ) ≤ L'⁻¹ * (f B : ℝ) :=
        mul_le_mul_of_nonneg_left hf_le (inv_nonneg.mpr hL'pos.le)
      have hC'ge : C + L'⁻¹ * (f B : ℝ) ≤ C' := le_max_right _ _
      linarith [dist_nonneg (x := φ (g x)) (y := φ (g y))]
    · have hbig : 2 * L₀ * C₀ + 2 * L₀ < dist x y := lt_of_not_ge hsmall
      have hstrict : (2 * L₀)⁻¹ * dist x y + 1 < dist (g x) (g y) := by
        have hpos2 : 0 < 2 * L₀ := by positivity
        have h1 : C₀ + 1 < (2 * L₀)⁻¹ * dist x y := by
          rw [inv_mul_eq_div, lt_div_iff₀ hpos2]; linarith
        have heq : L₀⁻¹ * dist x y - (2 * L₀)⁻¹ * dist x y = (2 * L₀)⁻¹ * dist x y := by
          have : L₀ ≠ 0 := hL₀pos.ne'; field_simp; ring
        linarith
      have hfl_ge : (2 * L₀)⁻¹ * dist x y < (⌊dist (g x) (g y)⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (dist (g x) (g y))]
      have hnat_le : ⌊dist x y⌋₊ ≤ k * ⌊dist (g x) (g y)⌋₊ := by
        have hreal : (⌊dist x y⌋₊ : ℝ) ≤ (k : ℝ) * (⌊dist (g x) (g y)⌋₊ : ℝ) := by
          have hfl_le : (⌊dist x y⌋₊ : ℝ) ≤ dist x y := Nat.floor_le dist_nonneg
          have hmul : dist x y ≤ (2 * L₀) * (⌊dist (g x) (g y)⌋₊ : ℝ) := by
            have hpos2 : 0 < 2 * L₀ := by positivity
            have := mul_le_mul_of_nonneg_left hfl_ge.le hpos2.le
            rwa [mul_inv_cancel_left₀ hpos2.ne'] at this
          exact hfl_le.trans (hmul.trans (mul_le_mul_of_nonneg_right hk_ge (Nat.cast_nonneg _)))
        exact_mod_cast hreal
      have hf_mul : (f ⌊dist x y⌋₊ : ℝ) ≤ (k : ℝ) * (f ⌊dist (g x) (g y)⌋₊ : ℝ) := by
        exact_mod_cast (hf.monotone hnat_le).trans (hf.mul_le hk1 _)
      have hL'ge : L * (k : ℝ) ≤ L' := le_max_right _ _
      have hinv_le : L'⁻¹ ≤ L⁻¹ * (k : ℝ)⁻¹ := by
        rw [← mul_inv]; exact inv_anti₀ (by positivity) hL'ge
      have hmul : L'⁻¹ * (f ⌊dist x y⌋₊ : ℝ) ≤ L⁻¹ * (f ⌊dist (g x) (g y)⌋₊ : ℝ) := by
        calc L'⁻¹ * (f ⌊dist x y⌋₊ : ℝ)
            ≤ (L⁻¹ * (k : ℝ)⁻¹) * ((k : ℝ) * (f ⌊dist (g x) (g y)⌋₊ : ℝ)) :=
              mul_le_mul hinv_le hf_mul (Nat.cast_nonneg _) (by positivity)
          _ = L⁻¹ * (f ⌊dist (g x) (g y)⌋₊ : ℝ) := by
              rw [mul_assoc, inv_mul_cancel_left₀ hk_pos.ne']
      have hC_le : C ≤ C' :=
        (le_add_of_nonneg_left (mul_nonneg hL.le hC₀)).trans (le_max_left _ _)
      linarith
  · have hmul : L * dist (g x) (g y) ≤ L * (L₀ * dist x y + C₀) :=
      mul_le_mul_of_nonneg_left hg_hi hL.le
    have hL'ge : L * L₀ ≤ L' := le_max_left _ _
    have hC'ge : L * C₀ + C ≤ C' := le_max_left _ _
    have hmul2 : L * L₀ * dist x y ≤ L' * dist x y :=
      mul_le_mul_of_nonneg_right hL'ge dist_nonneg
    linarith

end QuasiIsometricInvariance

/-! ### Finite Product Permanence via Coordinate Interleaving -/

section ProductPermanence

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical bijection `Fin m × ℕ ≃ ℕ` for `m > 0`, given by `(j, n) ↦ m * n + j`. -/
private def finProdNatEquiv (m : ℕ) (hm : 0 < m) : Fin m × ℕ ≃ ℕ where
  toFun q := m * q.2 + q.1.val
  invFun k := (⟨k % m, Nat.mod_lt k hm⟩, k / m)
  left_inv q := Prod.ext (Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.1.isLt]))
    (by dsimp; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt q.1.isLt, Nat.add_zero])
  right_inv k := Nat.div_add_mod k m

/-- Interleaves `m` sequences in `lp (fun _ : ℕ ↦ ℝ) p` into a single sequence in
`lp (fun _ : ℕ ↦ ℝ) p` using `finProdNatEquiv`. -/
private noncomputable def interleaveLp {m : ℕ} (hm : 0 < m)
    (v : Fin m → lp (fun _ : ℕ ↦ ℝ) p) : lp (fun _ : ℕ ↦ ℝ) p :=
  let e := finProdNatEquiv m hm
  ⟨fun k ↦ v (e.symm k).1 (e.symm k).2, by
    change Memℓp (fun k ↦ v (e.symm k).1 (e.symm k).2) p
    have hp1 : 1 ≤ p := Fact.out
    rcases eq_or_ne p ∞ with rfl | hp_top
    · refine memℓp_infty ⟨∑ j : Fin m, ‖v j‖, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (lp.norm_apply_le_norm (by simp) (v (e.symm k).1) (e.symm k).2).trans
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ _))
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top
      rw [memℓp_gen_iff hp_pos]
      have hprod : Summable (fun q : Fin m × ℕ ↦ ‖v q.1 q.2‖ ^ p.toReal) := by
        rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
        exact ⟨fun j ↦ (lp.memℓp (v j)).summable hp_pos, Summable.of_finite⟩
      exact hprod.comp_injective e.symm.injective⟩

private lemma interleaveLp_sub {m : ℕ} (hm : 0 < m)
    (u v : Fin m → lp (fun _ : ℕ ↦ ℝ) p) :
    interleaveLp hm u - interleaveLp hm v = interleaveLp hm (fun j ↦ u j - v j) := by
  ext k; rfl

private lemma norm_le_norm_interleaveLp {m : ℕ} (hm : 0 < m)
    (v : Fin m → lp (fun _ : ℕ ↦ ℝ) p) (j : Fin m) :
    ‖v j‖ ≤ ‖interleaveLp hm v‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let e := finProdNatEquiv m hm
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ ?_
    simpa [interleaveLp, e] using lp.norm_apply_le_norm hp0 (interleaveLp hm v) (e (j, n))
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg _) fun s ↦ ?_
    let s' : Finset ℕ := s.image (fun n ↦ e (j, n))
    have hsum : ∑ n ∈ s, ‖v j n‖ ^ p.toReal =
        ∑ k ∈ s', ‖interleaveLp hm v k‖ ^ p.toReal := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ congrArg Prod.snd (e.injective hab))]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [interleaveLp, e]
    rw [hsum]
    exact lp.sum_rpow_le_norm_rpow hp_pos (interleaveLp hm v) s'

private lemma norm_interleaveLp_le_sum {m : ℕ} (hm : 0 < m)
    (v : Fin m → lp (fun _ : ℕ ↦ ℝ) p) :
    ‖interleaveLp hm v‖ ≤ ∑ j : Fin m, ‖v j‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let e := finProdNatEquiv m hm
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (Finset.sum_nonneg fun j _ ↦ norm_nonneg (v j)) fun k ↦ ?_
    exact (lp.norm_apply_le_norm hp0 (v (e.symm k).1) (e.symm k).2).trans
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ _))
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hp_ge1 : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp1
    have hsum_nn : 0 ≤ ∑ j : Fin m, ‖v j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg (v j)
    refine lp.norm_le_of_tsum_le hp_pos hsum_nn ?_
    have hprod : Summable (fun q : Fin m × ℕ ↦ ‖v q.1 q.2‖ ^ p.toReal) := by
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      exact ⟨fun j ↦ (lp.memℓp (v j)).summable hp_pos, Summable.of_finite⟩
    have htsum_eq : ∑' k : ℕ, ‖interleaveLp hm v k‖ ^ p.toReal =
        ∑ j : Fin m, ‖v j‖ ^ p.toReal := by
      change ∑' k : ℕ, ‖v (e.symm k).1 (e.symm k).2‖ ^ p.toReal = ∑ j : Fin m, ‖v j‖ ^ p.toReal
      rw [e.symm.tsum_eq (fun q : Fin m × ℕ ↦ ‖v q.1 q.2‖ ^ p.toReal),
        hprod.tsum_prod, tsum_fintype]
      exact Finset.sum_congr rfl fun j _ ↦ (lp.norm_rpow_eq_tsum hp_pos (v j)).symm
    rw [htsum_eq]
    have hpow_le : ∀ (s : Finset (Fin m)),
        ∑ j ∈ s, ‖v j‖ ^ p.toReal ≤ (∑ j ∈ s, ‖v j‖) ^ p.toReal := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Real.zero_rpow hp_pos.ne']
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hs_nn : 0 ≤ ∑ j ∈ s, ‖v j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg (v j)
        exact (add_le_add_right ih _).trans
          (Real.add_rpow_le_rpow_add (norm_nonneg (v a)) hs_nn hp_ge1)
    exact hpow_le Finset.univ

private lemma dist_pi_le_dist_interleaveLp {m : ℕ} (hm : 0 < m)
    (u v : Fin m → lp (fun _ : ℕ ↦ ℝ) p) :
    dist u v ≤ dist (interleaveLp hm u) (interleaveLp hm v) := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, interleaveLp_sub]
  exact norm_le_norm_interleaveLp hm (fun i ↦ u i - v i) j

private lemma dist_interleaveLp_le_mul_dist_pi {m : ℕ} (hm : 0 < m)
    (u v : Fin m → lp (fun _ : ℕ ↦ ℝ) p) :
    dist (interleaveLp hm u) (interleaveLp hm v) ≤ (m : ℝ) * dist u v := by
  rw [dist_eq_norm, interleaveLp_sub]
  calc ‖interleaveLp hm (fun j ↦ u j - v j)‖
      ≤ ∑ j : Fin m, ‖u j - v j‖ := norm_interleaveLp_le_sum hm _
    _ = ∑ j : Fin m, dist (u j) (v j) := Finset.sum_congr rfl fun j _ ↦ (dist_eq_norm _ _).symm
    _ ≤ ∑ _j : Fin m, dist u v := Finset.sum_le_sum fun j _ ↦ dist_le_pi_dist u v j
    _ = (m : ℝ) * dist u v := by simp

/-- Finite-indexed $\ell^\infty$ product permanence for any nonnegative profile
$\rho : \mathbb{R} \to \mathbb{R}$ via coordinate interleaving. -/
theorem exists_pi_profile_embedding {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {ρ : ℝ → ℝ} (hρ : ∀ t : ℝ, 0 ≤ t → 0 ≤ ρ t)
    (hX : ∀ i, ∃ (f : X i → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
      ∀ x y : X i, L⁻¹ * ρ (dist x y) - C ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ L * dist x y + C) :
    ∃ (F : (∀ i, X i) → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 1 ≤ L ∧ 0 ≤ C ∧
      ∀ x y : ∀ i, X i, L⁻¹ * ρ (dist x y) - C ≤ dist (F x) (F y) ∧
        dist (F x) (F y) ≤ L * dist x y + C := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  have hmR : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hm
  choose f L C hL hC hdist using hX
  let L₀ : ℝ := (insert 1 (Finset.univ.image L)).max' (Finset.insert_nonempty _ _)
  let C₀ : ℝ := (insert 0 (Finset.univ.image C)).max' (Finset.insert_nonempty _ _)
  have hL₀ : 1 ≤ L₀ := Finset.le_max' _ 1 (Finset.mem_insert_self _ _)
  have hL₀pos : 0 < L₀ := zero_lt_one.trans_le hL₀
  have hC₀ : 0 ≤ C₀ := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hL_le : ∀ i, L i ≤ L₀ := fun i ↦ Finset.le_max' _ (L i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L (Finset.mem_univ i)))
  have hC_le : ∀ i, C i ≤ C₀ := fun i ↦ Finset.le_max' _ (C i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C (Finset.mem_univ i)))
  let F : (∀ i, X i) → lp (fun _ : ℕ ↦ ℝ) p :=
    fun x ↦ interleaveLp hm (fun j ↦ f (e j) (x (e j)))
  refine ⟨F, (Fintype.card ι : ℝ) * L₀, (Fintype.card ι : ℝ) * C₀,
    one_le_mul_of_one_le_of_one_le hmR hL₀, by positivity, fun x y ↦ ?_⟩
  have hpi_hi : dist (fun j : Fin (Fintype.card ι) ↦ f (e j) (x (e j)))
      (fun j : Fin (Fintype.card ι) ↦ f (e j) (y (e j))) ≤ L₀ * dist x y + C₀ := by
    refine (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
    have h1 := (hdist (e j) (x (e j)) (y (e j))).2
    have h2 : L (e j) * dist (x (e j)) (y (e j)) ≤ L₀ * dist x y :=
      mul_le_mul (hL_le (e j)) (dist_le_pi_dist x y (e j)) dist_nonneg hL₀pos.le
    linarith [hC_le (e j)]
  constructor
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι))
      (fun i ↦ dist (x i) (y i))
    have hd_eq : dist x y = dist (x i₀) (y i₀) :=
      le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun i ↦
        hi₀ ▸ Finset.le_sup' (fun i ↦ dist (x i) (y i)) (Finset.mem_univ i))
        (dist_le_pi_dist x y i₀)
    have hlo_i₀ := (hdist i₀ (x i₀) (y i₀)).1
    have hcomp : dist (f i₀ (x i₀)) (f i₀ (y i₀)) ≤ dist (F x) (F y) := by
      have h1 : dist (f i₀ (x i₀)) (f i₀ (y i₀)) ≤
          dist (fun j ↦ f (e j) (x (e j))) (fun j ↦ f (e j) (y (e j))) := by
        have hstep := dist_le_pi_dist (fun j ↦ f (e j) (x (e j)))
          (fun j ↦ f (e j) (y (e j))) (e.symm i₀)
        have heq : e (e.symm i₀) = i₀ := e.apply_symm_apply i₀
        have hd : dist (f (e (e.symm i₀)) (x (e (e.symm i₀))))
            (f (e (e.symm i₀)) (y (e (e.symm i₀)))) = dist (f i₀ (x i₀)) (f i₀ (y i₀)) := by
          generalize hvar : e (e.symm i₀) = i₁
          have : i₁ = i₀ := hvar.symm.trans heq; subst this; rfl
        exact hd ▸ hstep
      exact h1.trans (dist_pi_le_dist_interleaveLp hm _ _)
    have hinv : ((Fintype.card ι : ℝ) * L₀)⁻¹ ≤ (L i₀)⁻¹ :=
      inv_anti₀ (hL i₀) (by nlinarith [hL_le i₀])
    have hmul : ((Fintype.card ι : ℝ) * L₀)⁻¹ * ρ (dist x y) ≤
        (L i₀)⁻¹ * ρ (dist (x i₀) (y i₀)) := by
      rw [hd_eq]; exact mul_le_mul_of_nonneg_right hinv (hρ _ dist_nonneg)
    have hC_ge : C i₀ ≤ (Fintype.card ι : ℝ) * C₀ := by nlinarith [hC_le i₀]
    linarith
  · have h2 := dist_interleaveLp_le_mul_dist_pi hm
      (fun j ↦ f (e j) (x (e j))) (fun j ↦ f (e j) (y (e j)))
    have hmul := mul_le_mul_of_nonneg_left hpi_hi (zero_le_one.trans hmR)
    linarith

private lemma exists_prod_profile_embedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ρ : ℝ → ℝ} (hρ : ∀ t : ℝ, 0 ≤ t → 0 ≤ ρ t)
    (hX : ∃ (f : X → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
      ∀ x y : X, L⁻¹ * ρ (dist x y) - C ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ L * dist x y + C)
    (hY : ∃ (g : Y → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
      ∀ x y : Y, L⁻¹ * ρ (dist x y) - C ≤ dist (g x) (g y) ∧
        dist (g x) (g y) ≤ L * dist x y + C) :
    ∃ (F : X × Y → lp (fun _ : ℕ ↦ ℝ) p) (L C : ℝ), 1 ≤ L ∧ 0 ≤ C ∧
      ∀ x y : X × Y, L⁻¹ * ρ (dist x y) - C ≤ dist (F x) (F y) ∧
        dist (F x) (F y) ≤ L * dist x y + C := by
  obtain ⟨f, L₁, C₁, hL₁, hC₁, hf⟩ := hX
  obtain ⟨g, L₂, C₂, hL₂, hC₂, hg⟩ := hY
  let L₀ : ℝ := max 1 (max L₁ L₂); let C₀ : ℝ := max C₁ C₂
  have hL₀ : 1 ≤ L₀ := le_max_left _ _; have hL₀pos : 0 < L₀ := zero_lt_one.trans_le hL₀
  have hL₁_le : L₁ ≤ L₀ := (le_max_left L₁ L₂).trans (le_max_right _ _)
  have hL₂_le : L₂ ≤ L₀ := (le_max_right L₁ L₂).trans (le_max_right _ _)
  have hC₁_le : C₁ ≤ C₀ := le_max_left _ _; have hC₂_le : C₂ ≤ C₀ := le_max_right _ _
  have hC₀ : 0 ≤ C₀ := hC₁.trans hC₁_le
  let F : X × Y → lp (fun _ : ℕ ↦ ℝ) p :=
    fun q ↦ interleaveLp (m := 2) (by omega) (fun j ↦ if j.val = 0 then f q.1 else g q.2)
  refine ⟨F, 2 * L₀, 2 * C₀, by linarith, by positivity, fun x y ↦ ?_⟩
  let u : Fin 2 → lp (fun _ : ℕ ↦ ℝ) p := fun j ↦ if j.val = 0 then f x.1 else g x.2
  let v : Fin 2 → lp (fun _ : ℕ ↦ ℝ) p := fun j ↦ if j.val = 0 then f y.1 else g y.2
  have hpi_hi : dist u v ≤ L₀ * dist x y + C₀ := by
    refine (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
    rw [Prod.dist_eq]
    fin_cases j
    · simp only [u, v, Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte]
      have h1 := (hf x.1 y.1).2
      have h2 := mul_le_mul hL₁_le (le_max_left (dist x.1 y.1) (dist x.2 y.2))
        dist_nonneg hL₀pos.le
      linarith
    · simp only [u, v, Fin.mk_one, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
      have h1 := (hg x.2 y.2).2
      have h2 := mul_le_mul hL₂_le (le_max_right (dist x.1 y.1) (dist x.2 y.2))
        dist_nonneg hL₀pos.le
      linarith
  constructor
  · have hinv₁ : (2 * L₀)⁻¹ ≤ L₁⁻¹ := inv_anti₀ hL₁ (by linarith)
    have hinv₂ : (2 * L₀)⁻¹ ≤ L₂⁻¹ := inv_anti₀ hL₂ (by linarith)
    have h1 : dist (f x.1) (f y.1) ≤ dist (F x) (F y) := by
      have hstep : dist (u (0 : Fin 2)) (v (0 : Fin 2)) ≤ dist u v :=
        dist_le_pi_dist u v (0 : Fin 2)
      have htr := hstep.trans (dist_pi_le_dist_interleaveLp (m := 2) (by omega) u v)
      simpa only [u, v, Fin.val_zero, ↓reduceIte] using htr
    have h2 : dist (g x.2) (g y.2) ≤ dist (F x) (F y) := by
      have hstep : dist (u (1 : Fin 2)) (v (1 : Fin 2)) ≤ dist u v :=
        dist_le_pi_dist u v (1 : Fin 2)
      have htr := hstep.trans (dist_pi_le_dist_interleaveLp (m := 2) (by omega) u v)
      simpa only [u, v, Fin.val_one, one_ne_zero, ↓reduceIte] using htr
    rw [Prod.dist_eq]
    rcases le_total (dist x.1 y.1) (dist x.2 y.2) with hle | hle
    · rw [max_eq_right hle]
      have hmul := mul_le_mul_of_nonneg_right hinv₂
        (hρ (dist x.2 y.2) (dist_nonneg (x := x.2) (y := y.2)))
      linarith [(hg x.2 y.2).1]
    · rw [max_eq_left hle]
      have hmul := mul_le_mul_of_nonneg_right hinv₁
        (hρ (dist x.1 y.1) (dist_nonneg (x := x.1) (y := y.1)))
      linarith [(hf x.1 y.1).1]
  · have h2 : dist (F x) (F y) ≤ (2 : ℝ) * dist u v := by
      simpa only [Nat.cast_ofNat] using dist_interleaveLp_le_mul_dist_pi (by omega) u v
    linarith

/-- Finite-indexed $\ell^\infty$ product permanence for `Metric.AdmitsLpEmbedding`. -/
theorem AdmitsLpEmbedding.pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (hX : ∀ i, AdmitsLpEmbedding p (X i)) :
    AdmitsLpEmbedding p (∀ i, X i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨1, 0, fun _ ↦ 0, le_rfl, le_rfl, fun x y ↦ ?_⟩
    have hxy : x = y := funext fun i ↦ isEmptyElim i; subst hxy; simp
  · obtain ⟨F, L, C, hL, hC, hdist⟩ := exists_pi_profile_embedding (p := p) (ρ := id)
      (fun _ ht ↦ ht) fun i ↦
        let ⟨L, C, f, hf⟩ := hX i
        ⟨f, L, C, hf.pos, hf.nonneg, fun x y ↦ ⟨hf.le_dist x y, hf.dist_le x y⟩⟩
    exact ⟨L, C, F, hL, hC, hdist⟩

/-- Binary product permanence for `Metric.AdmitsLpEmbedding`. -/
theorem AdmitsLpEmbedding.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : AdmitsLpEmbedding p X) (hY : AdmitsLpEmbedding p Y) :
    AdmitsLpEmbedding p (X × Y) := by
  obtain ⟨L₁, C₁, f, hf⟩ := hX
  obtain ⟨L₂, C₂, g, hg⟩ := hY
  obtain ⟨F, L, C, hL, hC, hdist⟩ := exists_prod_profile_embedding (p := p) (ρ := id)
    (fun _ ht ↦ ht)
    ⟨f, L₁, C₁, hf.pos, hf.nonneg, fun x y ↦ ⟨hf.le_dist x y, hf.dist_le x y⟩⟩
    ⟨g, L₂, C₂, hg.pos, hg.nonneg, fun x y ↦ ⟨hg.le_dist x y, hg.dist_le x y⟩⟩
  exact ⟨L, C, F, hL, hC, hdist⟩

/-- Finite-indexed $\ell^\infty$ product permanence for `Metric.HasLpCompressionWith`. -/
theorem HasLpCompressionWith.pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {α : ℝ} (hα : 0 ≤ α)
    (hX : ∀ i, HasLpCompressionWith p α (X i)) :
    HasLpCompressionWith p α (∀ i, X i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨hα, fun _ ↦ 0, 1, 1, zero_lt_one, zero_le_one, fun x y ↦ ?_⟩
    have hxy : x = y := funext fun i ↦ isEmptyElim i; subst hxy
    rw [dist_self, dist_self, inv_one, one_mul, mul_zero]
    have h0 : (0 : ℝ) ^ α ≤ 1 := by
      rcases eq_or_lt_of_le hα with rfl | hpos
      · simp
      · rw [Real.zero_rpow hpos.ne']; exact zero_le_one
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨F, L, C, hL, hC, hdist⟩ := exists_pi_profile_embedding (p := p) (ρ := fun t ↦ t ^ α)
      (fun _ ht ↦ Real.rpow_nonneg ht α) (fun i ↦ (hX i).2)
    exact ⟨hα, F, L, C, zero_lt_one.trans_le hL, hC, hdist⟩

/-- Binary product permanence for `Metric.HasLpCompressionWith`. -/
theorem HasLpCompressionWith.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {α : ℝ} (hX : HasLpCompressionWith p α X) (hY : HasLpCompressionWith p α Y) :
    HasLpCompressionWith p α (X × Y) := by
  obtain ⟨F, L, C, hL, hC, hdist⟩ := exists_prod_profile_embedding (p := p) (ρ := fun t ↦ t ^ α)
    (fun _ ht ↦ Real.rpow_nonneg ht α) hX.2 hY.2
  exact ⟨hX.1, F, L, C, zero_lt_one.trans_le hL, hC, hdist⟩

/-- Finite-indexed $\ell^\infty$ product permanence for `Metric.HasConcaveLpCompression`. -/
theorem HasConcaveLpCompression.pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {f : ℕ → ℕ} (hX : ∀ i, HasConcaveLpCompression p f (X i)) :
    HasConcaveLpCompression p f (∀ i, X i) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨fun _ ↦ 0, 1, (f 0 : ℝ), zero_lt_one, Nat.cast_nonneg _, fun x y ↦ ?_⟩
    have hxy : x = y := funext fun i ↦ isEmptyElim i; subst hxy; simp [Nat.floor_zero]
  · obtain ⟨F, L, C, hL, hC, hdist⟩ := exists_pi_profile_embedding (p := p)
      (ρ := fun t ↦ (f ⌊t⌋₊ : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hX
    exact ⟨F, L, C, zero_lt_one.trans_le hL, hC, hdist⟩

/-- If every factor in a finite product has $\ell^p$ compression exponent $1$, then the
$\ell^\infty$ product also has $\ell^p$ compression exponent $1$. -/
theorem lpCompressionExponent_pi_eq_one {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (hX : ∀ i, lpCompressionExponent p (X i) = 1) :
    lpCompressionExponent p (∀ i, X i) = 1 := by
  refine lpCompressionExponent_eq_one_of_forall_lt fun α hα0 hα1 ↦ ?_
  refine HasLpCompressionWith.pi hα0.le fun i ↦ ?_
  have hsup : α < sSup {β : ℝ | β ≤ 1 ∧ HasLpCompressionWith p β (X i)} := by
    rw [← lpCompressionExponent_def, hX i]; exact hα1
  have hne : {β : ℝ | β ≤ 1 ∧ HasLpCompressionWith p β (X i)}.Nonempty :=
    ⟨0, zero_le_one, hasLpCompressionWith_zero p (X i)⟩
  obtain ⟨β, ⟨_, hβ⟩, hαβ⟩ := exists_lt_of_lt_csSup hne hsup
  exact hβ.anti hα0.le hαβ.le

end ProductPermanence

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the real line $\mathbb{R}$ embeds isometrically (hence quasi-isometrically)
into $\ell^p(\mathbb{N}, \mathbb{R})$ for every $p \ge 1$ via coordinate $0$. -/
theorem admitsLpEmbedding_real (p : ℝ≥0∞) [Fact (1 ≤ p)] : AdmitsLpEmbedding p ℝ := by
  have hp_pos : (0 : ℝ≥0∞) < p := zero_lt_one.trans_le Fact.out
  refine ⟨1, 0, lp.single (E := fun _ : ℕ ↦ ℝ) p 0, le_rfl, le_rfl, fun x y ↦ ?_⟩
  have hdist : dist (lp.single (E := fun _ : ℕ ↦ ℝ) p 0 x)
      (lp.single (E := fun _ : ℕ ↦ ℝ) p 0 y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← lp.single_sub, lp.norm_single hp_pos]
  rw [hdist, inv_one, one_mul, sub_zero, add_zero]
  exact ⟨le_rfl, le_rfl⟩

/-- Positive witness: the $\ell^p$ compression exponent of $\mathbb{R}$ is $1$ for every
$p \ge 1$. -/
theorem lpCompressionExponent_real (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpCompressionExponent p ℝ = 1 :=
  (admitsLpEmbedding_real p).lpCompressionExponent_eq_one

/-- Positive witness: the identity function on $\mathbb{N}$ is discrete concave. -/
theorem isConcaveNat_id : IsConcaveNat id := fun n _ ↦ by dsimp only [id]; omega

/-- Negative witness: the squaring function $n \mapsto n^2$ on $\mathbb{N}$ is not discrete
concave (failing at $n = 1$: $2^2 + 0^2 = 4 > 2 \cdot 1^2$). -/
theorem not_isConcaveNat_sq : ¬ IsConcaveNat (fun n : ℕ ↦ n ^ 2) := fun h ↦ by
  have h1 := h 1 le_rfl; norm_num at h1

/-- Negative witness: the identity function does not satisfy condition $(C_1)$, since the harmonic
series $\sum_{n \ge 1} 1/n$ diverges. -/
theorem not_satisfiesCpCondition_one_id : ¬ SatisfiesCpCondition 1 id := by
  intro h
  rw [satisfiesCpCondition_iff] at h
  have heq : (fun n : ℕ ↦
      (1 / ((n : ℝ) + 1)) * (((id (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1)) ^ (1 : ℝ)) =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
    ext n
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [id, Nat.cast_add, Nat.cast_one, Real.rpow_one, div_self hpos, mul_one, one_div]
  rw [heq] at h
  exact Real.not_summable_natCast_inv <|
    (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using h)

end Witnesses

end Metric
