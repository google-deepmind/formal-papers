module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Span Seminorms, Dobrushin Ergodicity Coefficients, and Discounted Stochastic Resolvents

Finite-dimensional matrix theory for span seminorms, Dobrushin's ergodicity coefficient, kernel
stabilization with a fixed vector, discounted stochastic resolvents, and affine Krylov indices.

## Main declarations

* `Matrix.spanSeminorm`, `Matrix.spanSeminorm_tsum_le`, `Matrix.spanSeminorm_intervalIntegral_le`,
  `Matrix.intervalIntegrable_norm_pi`, `Matrix.norm_intervalIntegral_pi_le`
* `Matrix.dobrushinCoeff`, `Matrix.spanSeminorm_mulVec_le_dobrushinCoeff_mul`
* `Matrix.pow_mulVec_eq_zero_iff_forall_ge_min`, `Matrix.pow_mulVec_eq_smul_one_iff_forall_ge_min`
* `Matrix.stochResolvent`, `Matrix.stochResolvent_pow_nonneg`,
  `Matrix.sup'_sum_abs_eq_one_of_mem_rowStochastic`, `Matrix.sup'_sum_abs_stochResolvent_pow_eq`,
  `Matrix.spanSeminorm_stochResolvent_pow_mulVec_le`, `Matrix.hasSum_stochResolvent_taylor`
* `Matrix.affineKrylovVec`, `Matrix.affineKrylovDim`, `Matrix.affineKrylovDim_eq_zero`,
  `Matrix.forall_stochResolvent_pow_mulVec_eq_iff`, `Matrix.forall_inv_one_sub_smul_mulVec_eq_iff`

## References

* Zhen Li, Yang Tang, Yongqing Fan, Tingwen Huang, *Formation Control with Unknown Directions
  and General Coupling Coefficients*, arXiv:2306.02132 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Span seminorm on finite-dimensional real spaces -/

section PiIntervalIntegral
variable {X : Type*} [Fintype X]

private lemma intervalIntegrable_pi_of_eval {u : ℝ → X → ℝ} {a b : ℝ}
    (hu : ∀ x : X, IntervalIntegrable (fun t ↦ u t x) volume a b) :
    IntervalIntegrable u volume a b :=
  ⟨(integrable_pi_iff (f := u)).mpr fun x ↦ (hu x).1,
   (integrable_pi_iff (f := u)).mpr fun x ↦ (hu x).2⟩

/-- Coordinatewise interval integrability implies interval integrability of `t ↦ ‖u t‖`. -/
theorem intervalIntegrable_norm_pi {u : ℝ → X → ℝ} {a b : ℝ}
    (hu : ∀ x : X, IntervalIntegrable (fun t ↦ u t x) volume a b) :
    IntervalIntegrable (fun t ↦ ‖u t‖) volume a b := (intervalIntegrable_pi_of_eval hu).norm

/-- Supremum-norm triangle inequality for coordinatewise interval integrals on `a ≤ b`. -/
theorem norm_intervalIntegral_pi_le {u : ℝ → X → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ x : X, IntervalIntegrable (fun t ↦ u t x) volume a b) :
    ‖fun x : X ↦ ∫ t in a..b, u t x‖ ≤ ∫ t in a..b, ‖u t‖ := by
  have hev : (fun x : X ↦ ∫ t in a..b, u t x) = ∫ t in a..b, u t := funext fun x ↦ by
    simp [intervalIntegral, eval_integral (μ := volume.restrict (Set.Ioc a b)) (fun y ↦ (hu y).1) x,
      eval_integral (μ := volume.restrict (Set.Ioc b a)) (fun y ↦ (hu y).2) x]
  exact hev ▸ intervalIntegral.norm_integral_le_integral_norm hab
end PiIntervalIntegral

section SpanSeminorm
variable {X : Type*} [Fintype X] [Nonempty X]

/-- The span seminorm of `u : X → ℝ` on a nonempty finite type `X`: `max_x u x - min_x u x`. -/
def spanSeminorm (u : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.inf' Finset.univ_nonempty u

theorem spanSeminorm_def (u : X → ℝ) : spanSeminorm u =
    Finset.univ.sup' Finset.univ_nonempty u - Finset.univ.inf' Finset.univ_nonempty u := rfl

theorem sub_le_spanSeminorm (u : X → ℝ) (x y : X) : u x - u y ≤ spanSeminorm u :=
  sub_le_sub (Finset.le_sup' u (Finset.mem_univ x)) (Finset.inf'_le u (Finset.mem_univ y))

theorem abs_sub_le_spanSeminorm (u : X → ℝ) (x y : X) : |u x - u y| ≤ spanSeminorm u :=
  abs_sub_le_iff.mpr ⟨sub_le_spanSeminorm u x y, sub_le_spanSeminorm u y x⟩

theorem spanSeminorm_le_iff {u : X → ℝ} {c : ℝ} :
    spanSeminorm u ≤ c ↔ ∀ x y : X, u x - u y ≤ c := by
  refine ⟨fun h x y ↦ (sub_le_spanSeminorm u x y).trans h, fun h ↦ ?_⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
  rw [spanSeminorm_def, hx, hy]; exact h x y

theorem spanSeminorm_nonneg (u : X → ℝ) : 0 ≤ spanSeminorm u := by
  obtain ⟨x⟩ := ‹Nonempty X›; simpa using sub_le_spanSeminorm u x x

@[simp, grind =] theorem spanSeminorm_const (c : ℝ) : spanSeminorm (Function.const X c) = 0 :=
  le_antisymm (spanSeminorm_le_iff.mpr fun _ _ ↦ by simp) (spanSeminorm_nonneg _)

@[simp, grind =] theorem spanSeminorm_zero : spanSeminorm (0 : X → ℝ) = 0 :=
  spanSeminorm_const (X := X) 0

@[simp, grind =] theorem spanSeminorm_neg (u : X → ℝ) : spanSeminorm (-u) = spanSeminorm u :=
  le_antisymm (spanSeminorm_le_iff.mpr fun x y ↦ by
      simpa [sub_eq_add_neg, add_comm] using sub_le_spanSeminorm u y x)
    (spanSeminorm_le_iff.mpr fun x y ↦ by
      simpa [sub_eq_add_neg, add_comm] using sub_le_spanSeminorm (-u) y x)

private lemma spanSeminorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (u : X → ℝ) :
    spanSeminorm (c • u) = c * spanSeminorm u := by
  refine le_antisymm (spanSeminorm_le_iff.mpr fun x y ↦ ?_) ?_
  · rw [show (c • u) x - (c • u) y = c * (u x - u y) by simp [mul_sub]]
    exact mul_le_mul_of_nonneg_left (sub_le_spanSeminorm u x y) hc
  · obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    rw [spanSeminorm_def, hx, hy, mul_sub]; exact sub_le_spanSeminorm (c • u) x y

@[simp, grind =] theorem spanSeminorm_smul (c : ℝ) (u : X → ℝ) :
    spanSeminorm (c • u) = |c| * spanSeminorm u := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; exact spanSeminorm_smul_of_nonneg hc u
  · rw [show c • u = (-c) • (-u) by ext; simp, spanSeminorm_smul_of_nonneg (neg_nonneg.mpr hc),
      spanSeminorm_neg, abs_of_nonpos hc]

theorem spanSeminorm_add_le (u v : X → ℝ) :
    spanSeminorm (u + v) ≤ spanSeminorm u + spanSeminorm v :=
  spanSeminorm_le_iff.mpr fun x y ↦ by
    rw [show (u + v) x - (u + v) y = (u x - u y) + (v x - v y) by simp; ring]
    exact add_le_add (sub_le_spanSeminorm u x y) (sub_le_spanSeminorm v x y)

theorem spanSeminorm_sub_le (u v : X → ℝ) :
    spanSeminorm (u - v) ≤ spanSeminorm u + spanSeminorm v := by
  simpa [sub_eq_add_neg] using spanSeminorm_add_le u (-v)

theorem spanSeminorm_sub_comm (u v : X → ℝ) : spanSeminorm (u - v) = spanSeminorm (v - u) := by
  rw [← spanSeminorm_neg, neg_sub]

@[simp, grind =] theorem spanSeminorm_add_const (u : X → ℝ) (c : ℝ) :
    spanSeminorm (u + Function.const X c) = spanSeminorm u := by
  refine le_antisymm (by simpa using spanSeminorm_add_le u (Function.const X c)) ?_
  have h := spanSeminorm_add_le (u + Function.const X c) (Function.const X (-c))
  simpa [show (u + Function.const X c) + Function.const X (-c) = u by ext; simp] using h

/-- The kernel of `spanSeminorm` consists precisely of constant functions. -/
theorem spanSeminorm_eq_zero_iff {u : X → ℝ} :
    spanSeminorm u = 0 ↔ ∃ c : ℝ, u = Function.const X c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ spanSeminorm_const c⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨u x₀, funext fun x ↦ by
    change u x = u x₀; linarith [sub_le_spanSeminorm u x x₀, sub_le_spanSeminorm u x₀ x]⟩

theorem spanSeminorm_le_two_mul_norm (u : X → ℝ) : spanSeminorm u ≤ 2 * ‖u‖ :=
  spanSeminorm_le_iff.mpr fun x y ↦ by
    have hx : |u x| ≤ ‖u‖ := norm_le_pi_norm u x; have hy : |u y| ≤ ‖u‖ := norm_le_pi_norm u y
    linarith [le_abs_self (u x), neg_le_abs (u y)]

theorem abs_spanSeminorm_sub_le (u v : X → ℝ) :
    |spanSeminorm u - spanSeminorm v| ≤ spanSeminorm (u - v) :=
  abs_sub_le_iff.mpr ⟨by linarith [sub_add_cancel u v ▸ spanSeminorm_add_le (u - v) v],
    by linarith [sub_add_cancel v u ▸ spanSeminorm_sub_comm u v ▸ spanSeminorm_add_le (v - u) u]⟩

/-- The span seminorm is continuous (`2`-Lipschitz) on `X → ℝ`. -/
theorem continuous_spanSeminorm : Continuous (spanSeminorm : (X → ℝ) → ℝ) :=
  LipschitzWith.continuous (K := 2) fun u v ↦ by
    rw [edist_dist, edist_dist]
    have hle : dist (spanSeminorm u) (spanSeminorm v) ≤ 2 * dist u v := by
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_spanSeminorm_sub_le u v).trans (spanSeminorm_le_two_mul_norm (u - v))
    simpa [ENNReal.coe_ofNat] using ENNReal.ofReal_le_ofReal hle

theorem spanSeminorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → X → ℝ) :
    spanSeminorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, spanSeminorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (spanSeminorm_add_le _ _).trans (add_le_add_right ih _)

/-- Countable-sum subadditivity of `spanSeminorm` for summable series in `X → ℝ`. -/
theorem spanSeminorm_tsum_le {f : ℕ → X → ℝ} (hf : Summable f)
    (hs : Summable fun k ↦ spanSeminorm (f k)) :
    spanSeminorm (∑' k, f k) ≤ ∑' k, spanSeminorm (f k) :=
  le_of_tendsto_of_tendsto
    (continuous_spanSeminorm.continuousAt.tendsto.comp hf.hasSum.tendsto_sum_nat)
    hs.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ spanSeminorm_sum_le (Finset.range N) f)

/-- Interval integrability and triangle inequality for `spanSeminorm` on `a ≤ b`. -/
theorem spanSeminorm_intervalIntegral_le {u : ℝ → X → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ x : X, IntervalIntegrable (fun t ↦ u t x) volume a b) :
    IntervalIntegrable (fun t ↦ spanSeminorm (u t)) volume a b ∧
      spanSeminorm (fun x : X ↦ ∫ t in a..b, u t x) ≤ ∫ t in a..b, spanSeminorm (u t) := by
  have hpi := intervalIntegrable_pi_of_eval hu
  have hdir : ∀ {μ : Measure ℝ}, Integrable u μ → Integrable (fun t ↦ spanSeminorm (u t)) μ :=
    fun hμ ↦ (hμ.norm.const_mul (2 : ℝ)).mono'
      (continuous_spanSeminorm.comp_aestronglyMeasurable hμ.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ (Real.norm_of_nonneg (spanSeminorm_nonneg _)).trans_le
        (spanSeminorm_le_two_mul_norm (u t)))
  have hint : IntervalIntegrable (fun t ↦ spanSeminorm (u t)) volume a b :=
    ⟨hdir hpi.1, hdir hpi.2⟩
  refine ⟨hint, spanSeminorm_le_iff.mpr fun x y ↦ ?_⟩
  rw [← intervalIntegral.integral_sub (hu x) (hu y)]
  exact intervalIntegral.integral_mono_on hab ((hu x).sub (hu y)) hint fun t _ ↦
    sub_le_spanSeminorm (u t) x y
end SpanSeminorm

/-! ### 2. Dobrushin ergodicity coefficient and Puterman's span contraction -/

section DobrushinCoeff
variable {X : Type*} [Fintype X] [Nonempty X]

/-- Dobrushin's ergodicity coefficient `1 - min_{x, y} ∑ z, min (P x z) (P y z)`. -/
def dobrushinCoeff (P : Matrix X X ℝ) : ℝ :=
  1 - Finset.univ.inf' Finset.univ_nonempty (fun xy : X × X ↦ ∑ z : X, min (P xy.1 z) (P xy.2 z))

theorem dobrushinCoeff_def (P : Matrix X X ℝ) : dobrushinCoeff P =
    1 - Finset.univ.inf' Finset.univ_nonempty
      (fun xy : X × X ↦ ∑ z : X, min (P xy.1 z) (P xy.2 z)) := rfl

theorem dobrushinCoeff_eq_sup' (P : Matrix X X ℝ) :
    dobrushinCoeff P = Finset.univ.sup' Finset.univ_nonempty
      (fun xy : X × X ↦ 1 - ∑ z : X, min (P xy.1 z) (P xy.2 z)) := by
  rw [dobrushinCoeff_def]
  obtain ⟨xy₀, _, hxy₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := X × X))
    (fun xy : X × X ↦ ∑ z : X, min (P xy.1 z) (P xy.2 z))
  exact le_antisymm (hxy₀ ▸ Finset.le_sup'
      (f := fun xy : X × X ↦ 1 - ∑ z : X, min (P xy.1 z) (P xy.2 z)) (Finset.mem_univ xy₀))
    (Finset.sup'_le _ _ fun xy _ ↦ sub_le_sub_left (Finset.inf'_le
      (f := fun xy : X × X ↦ ∑ z : X, min (P xy.1 z) (P xy.2 z)) (Finset.mem_univ xy)) 1)

theorem dobrushinCoeff_nonneg [DecidableEq X] {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) : 0 ≤ dobrushinCoeff P := by
  rw [dobrushinCoeff_def, sub_nonneg]; obtain ⟨x₀⟩ := ‹Nonempty X›
  exact (Finset.inf'_le (f := fun xy : X × X ↦ ∑ z : X, min (P xy.1 z) (P xy.2 z))
    (Finset.mem_univ (x₀, x₀))).trans_eq (by simp [sum_row_of_mem_rowStochastic hP x₀])

theorem dobrushinCoeff_le_one [DecidableEq X] {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) : dobrushinCoeff P ≤ 1 :=
  sub_le_self _ (Finset.le_inf' _ _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    le_min (nonneg_of_mem_rowStochastic hP) (nonneg_of_mem_rowStochastic hP))

theorem dobrushinCoeff_mem_Icc [DecidableEq X] {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) : dobrushinCoeff P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨dobrushinCoeff_nonneg hP, dobrushinCoeff_le_one hP⟩

theorem dobrushinCoeff_eq_zero_of_subsingleton [DecidableEq X] [Subsingleton X]
    {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) : dobrushinCoeff P = 0 :=
  le_antisymm (dobrushinCoeff_eq_sup' P ▸ Finset.sup'_le _ _ fun xy _ ↦ by
    rw [Subsingleton.elim xy.2 xy.1]; simp [sum_row_of_mem_rowStochastic hP xy.1])
    (dobrushinCoeff_nonneg hP)

/-- **Puterman's span contraction inequality**: `spanSeminorm (P *ᵥ u) ≤ δ * spanSeminorm u`. -/
theorem spanSeminorm_mulVec_le_dobrushinCoeff_mul [DecidableEq X] {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) (u : X → ℝ) :
    spanSeminorm (P *ᵥ u) ≤ dobrushinCoeff P * spanSeminorm u := by
  rw [spanSeminorm_le_iff]; intro x y
  set M := Finset.univ.sup' Finset.univ_nonempty u
  set m := Finset.univ.inf' Finset.univ_nonempty u
  let w : X → ℝ := fun z ↦ min (P x z) (P y z)
  calc (P *ᵥ u) x - (P *ᵥ u) y = ∑ z : X, ((P x z - w z) * u z - (P y z - w z) * u z) := by
        simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ z : X, ((P x z - w z) * M - (P y z - w z) * m) := Finset.sum_le_sum fun z _ ↦ sub_le_sub
        (mul_le_mul_of_nonneg_left (Finset.le_sup' u (Finset.mem_univ z))
          (sub_nonneg.mpr (min_le_left _ _)))
        (mul_le_mul_of_nonneg_left (Finset.inf'_le u (Finset.mem_univ z))
          (sub_nonneg.mpr (min_le_right _ _)))
    _ = (1 - ∑ z : X, w z) * spanSeminorm u := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hP x,
          sum_row_of_mem_rowStochastic hP y, spanSeminorm_def]; ring
    _ ≤ dobrushinCoeff P * spanSeminorm u := by
        rw [dobrushinCoeff_eq_sup']
        exact mul_le_mul_of_nonneg_right (Finset.le_sup'
          (f := fun xy : X × X ↦ 1 - ∑ z : X, min (P xy.1 z) (P xy.2 z))
          (Finset.mem_univ (x, y))) (spanSeminorm_nonneg u)

/-- Iterated span contraction along powers of a row-stochastic matrix. -/
theorem spanSeminorm_pow_mulVec_le [DecidableEq X] {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) (n : ℕ) (u : X → ℝ) :
    spanSeminorm (P ^ n *ᵥ u) ≤ dobrushinCoeff P ^ n * spanSeminorm u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    exact (spanSeminorm_mulVec_le_dobrushinCoeff_mul hP _).trans
      (mul_le_mul_of_nonneg_left ih (dobrushinCoeff_nonneg hP))
end DobrushinCoeff

/-! ### 3. Kernel stabilization for matrices with a nonzero fixed vector -/

section KernelStabilization
variable {K X : Type*} [Field K] [Fintype X] [DecidableEq X]

private lemma ker_pow_mono (P : Matrix X X K) {m n : ℕ} (hmn : m ≤ n) :
    LinearMap.ker (P ^ m).mulVecLin ≤ LinearMap.ker (P ^ n).mulVecLin := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro v hv; simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  rw [add_comm, pow_add, ← mulVec_mulVec, hv, mulVec_zero]

private lemma ker_pow_eq_ker_card_sub_one (P : Matrix X X K)
    (hfix : ∃ w : X → K, w ≠ 0 ∧ P *ᵥ w = w) {t : ℕ} (ht : Fintype.card X - 1 ≤ t) :
    LinearMap.ker (P ^ t).mulVecLin = LinearMap.ker (P ^ (Fintype.card X - 1)).mulVecLin := by
  obtain ⟨w, hw0, hPw⟩ := hfix
  have hPw_pow : ∀ n : ℕ, P ^ n *ᵥ w = w := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, hPw]
  have hex : ∃ m ≤ Fintype.card X - 1,
      LinearMap.ker (P ^ m).mulVecLin = LinearMap.ker (P ^ (m + 1)).mulVecLin := by
    by_contra hno; push Not at hno
    have hstrict : ∀ m ≤ Fintype.card X,
        m ≤ Module.finrank K (LinearMap.ker (P ^ m).mulVecLin) := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : Module.finrank K (LinearMap.ker (P ^ m).mulVecLin) <
            Module.finrank K (LinearMap.ker (P ^ (m + 1)).mulVecLin) :=
          Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne (ker_pow_mono P (Nat.le_add_right m 1)) (hno m (by omega)))
        have := ih (by omega); omega
    have hne : LinearMap.ker (P ^ Fintype.card X).mulVecLin ≠ ⊤ := fun htop ↦ hw0
      (by simpa only [LinearMap.mem_ker, mulVecLin_apply, hPw_pow] using
        (htop ▸ Submodule.mem_top : w ∈ LinearMap.ker (P ^ Fintype.card X).mulVecLin))
    have : Module.finrank K (LinearMap.ker (P ^ Fintype.card X).mulVecLin) < Fintype.card X := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt hne
    have := hstrict (Fintype.card X) le_rfl; omega
  obtain ⟨m, hmle, hmeq⟩ := hex
  have hstab : ∀ d : ℕ,
      LinearMap.ker (P ^ (m + d)).mulVecLin = LinearMap.ker (P ^ m).mulVecLin := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_antisymm (fun v hv ↦ ?_) (ker_pow_mono P (Nat.le_add_right m (d + 1)))
      have hv' : P *ᵥ v ∈ LinearMap.ker (P ^ (m + d)).mulVecLin := by
        simp only [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
        rwa [mulVec_mulVec, ← pow_succ, show m + d + 1 = m + (d + 1) by omega]
      rw [ih] at hv'; rw [hmeq]
      simp only [LinearMap.mem_ker, mulVecLin_apply] at hv' ⊢; rwa [pow_succ, ← mulVec_mulVec]
  have h1 := hstab (Fintype.card X - 1 - m); have h2 := hstab (t - m)
  rw [Nat.add_sub_of_le hmle] at h1; rw [Nat.add_sub_of_le (hmle.trans ht)] at h2
  exact h2.trans h1.symm

/-- **Fixed-vector kernel stabilization**: if `P : Matrix X X K` admits a nonzero fixed vector,
then `P ^ k *ᵥ v = 0 ↔ ∀ t ≥ min k (Fintype.card X - 1), P ^ t *ᵥ v = 0`. -/
theorem pow_mulVec_eq_zero_iff_forall_ge_min {P : Matrix X X K}
    (hfix : ∃ w : X → K, w ≠ 0 ∧ P *ᵥ w = w) (v : X → K) (k : ℕ) :
    P ^ k *ᵥ v = 0 ↔ ∀ t ≥ min k (Fintype.card X - 1), P ^ t *ᵥ v = 0 := by
  refine ⟨fun hk t ht ↦ ?_, fun h ↦ h k (min_le_left _ _)⟩
  have hv_k : v ∈ LinearMap.ker (P ^ k).mulVecLin := by
    simpa only [LinearMap.mem_ker, mulVecLin_apply] using hk
  by_cases hkt : k ≤ t
  · exact ker_pow_mono P hkt hv_k
  · have htk : LinearMap.ker (P ^ t).mulVecLin = LinearMap.ker (P ^ k).mulVecLin :=
      (ker_pow_eq_ker_card_sub_one P hfix (by omega)).trans
        (ker_pow_eq_ker_card_sub_one P hfix (by omega)).symm
    simpa only [LinearMap.mem_ker, mulVecLin_apply] using
      (htk ▸ hv_k : v ∈ LinearMap.ker (P ^ t).mulVecLin)

/-- Constant-vector specialization of kernel stabilization when `P *ᵥ 1 = 1`. -/
theorem pow_mulVec_eq_smul_one_iff_forall_ge_min [Nonempty X] {P : Matrix X X K}
    (hP1 : P *ᵥ (1 : X → K) = 1) (v : X → K) (c : K) (k : ℕ) :
    P ^ k *ᵥ v = c • 1 ↔ ∀ t ≥ min k (Fintype.card X - 1), P ^ t *ᵥ v = c • 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hPpow1 : ∀ t : ℕ, P ^ t *ᵥ (1 : X → K) = 1 := fun t ↦ by
    induction t with | zero => simp | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, hP1]
  have hsub : ∀ t : ℕ, P ^ t *ᵥ (v - c • 1) = P ^ t *ᵥ v - c • 1 := fun t ↦ by
    rw [mulVec_sub, mulVec_smul, hPpow1 t]
  simpa only [hsub, sub_eq_zero] using pow_mulVec_eq_zero_iff_forall_ge_min
    ⟨1, fun h ↦ one_ne_zero (congrFun h x₀), hP1⟩ (v - c • 1) k
end KernelStabilization

/-! ### 4. Discounted stochastic resolvent and shift identities -/

section StochResolventDefs
variable {X : Type*} [Fintype X]

private lemma continuous_mulVec_const (w : X → ℝ) :
    Continuous fun M : Matrix X X ℝ ↦ M *ᵥ w := by
  rw [show (fun M : Matrix X X ℝ ↦ M *ᵥ w) =
      (fun N : Matrix X Unit ℝ ↦ fun i ↦ N i ()) ∘
        fun M ↦ M * Matrix.of (fun j (_ : Unit) ↦ w j) by
    ext M i; simp [Matrix.mul_apply, mulVec, dotProduct]]
  exact (continuous_pi fun i ↦ (continuous_apply ()).comp (continuous_apply i)).comp
    (continuous_id.matrix_mul continuous_const)

variable [DecidableEq X]

/-- The discounted stochastic resolvent `stochResolvent P α = (1 - α • P)⁻¹ * P`. -/
noncomputable def stochResolvent (P : Matrix X X ℝ) (α : ℝ) : Matrix X X ℝ :=
  ((1 : Matrix X X ℝ) - α • P)⁻¹ * P

theorem stochResolvent_def (P : Matrix X X ℝ) (α : ℝ) :
    stochResolvent P α = ((1 : Matrix X X ℝ) - α • P)⁻¹ * P := rfl

@[simp, grind =] theorem stochResolvent_zero (P : Matrix X X ℝ) : stochResolvent P 0 = P := by
  simp [stochResolvent_def]
end StochResolventDefs

section StochResolvent
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

private lemma hasSum_pow_smul_inv_one_sub_of_nonneg {M : Matrix X X ℝ} {c γ : ℝ} (hc : 0 ≤ c)
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j = c) (hγc : |γ| * c < 1) :
    IsUnit ((1 : Matrix X X ℝ) - γ • M) ∧
      HasSum (fun k : ℕ ↦ γ ^ k • M ^ k) ((1 : Matrix X X ℝ) - γ • M)⁻¹ := by
  let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedSpace ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedSpace
  have hMnorm : ‖M‖ = c := by
    rw [Matrix.linfty_opNorm_def]
    have hr : ∀ i : X, ∑ j : X, ‖M i j‖₊ = Real.toNNReal c := fun i ↦ NNReal.coe_injective (by
      rw [NNReal.coe_sum, Real.coe_toNNReal c hc]
      simpa [Real.norm_of_nonneg (hnn i _)] using hrow i)
    simp only [hr, Finset.sup_const Finset.univ_nonempty, Real.coe_toNNReal c hc]
  have hlt : ‖γ • M‖ < 1 := by rwa [norm_smul, Real.norm_eq_abs, hMnorm]
  have hsum : Summable (fun k : ℕ ↦ γ ^ k • M ^ k) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
      Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hlt) fun k ↦ by
        rw [← smul_pow]; exact (Matrix.norm_apply_le_linfty_opNorm _ i j).trans (norm_pow_le _ _)
  have htele : ∀ N : ℕ,
      ((1 : Matrix X X ℝ) - γ • M) * ∑ k ∈ Finset.range N, γ ^ k • M ^ k = 1 - γ ^ N • M ^ N ∧
      (∑ k ∈ Finset.range N, γ ^ k • M ^ k) * ((1 : Matrix X X ℝ) - γ • M) =
        1 - γ ^ N • M ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [← smul_pow] at ih ⊢
      rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2, sub_mul, mul_sub, Matrix.one_mul,
        Matrix.mul_one, ← pow_succ', ← pow_succ]; exact ⟨by abel, by abel⟩
  let S : Matrix X X ℝ := ∑' k : ℕ, γ ^ k • M ^ k
  have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix X X ℝ) - γ ^ N • M ^ N) atTop (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hsum.tendsto_atTop_zero
  have hl : ((1 : Matrix X X ℝ) - γ • M) * S = 1 :=
    tendsto_nhds_unique (((continuous_const.matrix_mul continuous_id).tendsto S).comp
      hsum.hasSum.tendsto_sum_nat) (by simpa [Function.comp_def, (htele _).1] using hrhs)
  have hr : S * ((1 : Matrix X X ℝ) - γ • M) = 1 :=
    tendsto_nhds_unique (((continuous_id.matrix_mul continuous_const).tendsto S).comp
      hsum.hasSum.tendsto_sum_nat) (by simpa [Function.comp_def, (htele _).2] using hrhs)
  exact ⟨⟨⟨1 - γ • M, S, hl, hr⟩, rfl⟩, Matrix.inv_eq_right_inv hl ▸ hsum.hasSum⟩

/-- For `P ∈ rowStochastic ℝ X` and `|α| < 1`, `1 - α • P` is a unit. -/
theorem isUnit_one_sub_smul_of_mem_rowStochastic {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) : IsUnit ((1 : Matrix X X ℝ) - α • P) :=
  (hasSum_pow_smul_inv_one_sub_of_nonneg zero_le_one (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)
    (sum_row_of_mem_rowStochastic hP) (by simpa using hα)).1

theorem det_one_sub_smul_ne_zero_of_mem_rowStochastic {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) : ((1 : Matrix X X ℝ) - α • P).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_of_mem_rowStochastic hP hα))

/-- Neumann series of `(1 - α • P)⁻¹` for `P ∈ rowStochastic ℝ X` and `|α| < 1`. -/
theorem hasSum_pow_smul_inv_one_sub_of_mem_rowStochastic {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) :
    HasSum (fun k : ℕ ↦ α ^ k • P ^ k) ((1 : Matrix X X ℝ) - α • P)⁻¹ :=
  (hasSum_pow_smul_inv_one_sub_of_nonneg zero_le_one (fun _ _ ↦ nonneg_of_mem_rowStochastic hP)
    (sum_row_of_mem_rowStochastic hP) (by simpa using hα)).2

/-- Entrywise nonnegativity of `(1 - α • P)⁻¹` for row-stochastic `P` and `α ∈ [0, 1)`. -/
theorem inv_one_sub_smul_nonneg_of_mem_rowStochastic {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (i j : X) :
    0 ≤ ((1 : Matrix X X ℝ) - α • P)⁻¹ i j := by
  have hentry : HasSum (fun k : ℕ ↦ α ^ k * (P ^ k) i j) (((1 : Matrix X X ℝ) - α • P)⁻¹ i j) := by
    simpa [Matrix.smul_apply, smul_eq_mul] using Pi.hasSum.mp (Pi.hasSum.mp
      (hasSum_pow_smul_inv_one_sub_of_mem_rowStochastic hP
        (abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩)) i) j
  exact hentry.tsum_eq ▸ tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hα.1 k)
    (nonneg_of_mem_rowStochastic (Submonoid.pow_mem _ hP k))

theorem inv_one_sub_smul_mulVec_one {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) :
    ((1 : Matrix X X ℝ) - α • P)⁻¹ *ᵥ 1 = (1 - α)⁻¹ • 1 := by
  have h1α : 1 - α ≠ 0 := by linarith [(abs_lt.mp hα).2]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hα)
  have h := congrArg (((1 : Matrix X X ℝ) - α • P)⁻¹ *ᵥ ·) (show ((1 : Matrix X X ℝ) - α • P) *ᵥ 1 =
    (1 - α) • 1 by simp [sub_mulVec, Matrix.smul_mulVec, one_vecMul_of_mem_rowStochastic hP,
      sub_smul])
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul] at h
  simpa [smul_smul, inv_mul_cancel₀ h1α] using congrArg ((1 - α)⁻¹ • ·) h.symm

theorem commute_inv_one_sub_smul_self {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) :
    Commute ((1 : Matrix X X ℝ) - α • P)⁻¹ P := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hα)
  change ((1 : Matrix X X ℝ) - α • P)⁻¹ * P = P * ((1 : Matrix X X ℝ) - α • P)⁻¹
  have h := congrArg (fun M ↦ ((1 : Matrix X X ℝ) - α • P)⁻¹ * M *
    ((1 : Matrix X X ℝ) - α • P)⁻¹) (show ((1 : Matrix X X ℝ) - α • P) * P =
      P * ((1 : Matrix X X ℝ) - α • P) by simp [sub_mul, mul_sub])
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
    ← Matrix.mul_assoc ((1 : Matrix X X ℝ) - α • P)⁻¹ ((1 : Matrix X X ℝ) - α • P),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] using h.symm

theorem stochResolvent_eq_mul_inv {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) :
    stochResolvent P α = P * ((1 : Matrix X X ℝ) - α • P)⁻¹ := commute_inv_one_sub_smul_self hP hα

/-- Neumann series expansion of `stochResolvent P α` for `|α| < 1`. -/
theorem hasSum_stochResolvent {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) :
    HasSum (fun k : ℕ ↦ α ^ k • P ^ (k + 1)) (stochResolvent P α) := by
  simpa only [Function.comp_def, AddMonoidHom.mk'_apply, stochResolvent_def, Matrix.smul_mul,
    pow_succ] using (hasSum_pow_smul_inv_one_sub_of_mem_rowStochastic hP hα).map
      (AddMonoidHom.mk' (fun M : Matrix X X ℝ ↦ M * P) fun A B ↦ add_mul A B P)
      (continuous_id.matrix_mul continuous_const)

theorem stochResolvent_nonneg {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (i j : X) :
    0 ≤ stochResolvent P α i j :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (inv_one_sub_smul_nonneg_of_mem_rowStochastic hP hα i k) (nonneg_of_mem_rowStochastic hP)

theorem stochResolvent_pow_mulVec_one {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) (k : ℕ) :
    (stochResolvent P α) ^ k *ᵥ 1 = (1 - α)⁻¹ ^ k • 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, stochResolvent_def, ← mulVec_mulVec,
      one_vecMul_of_mem_rowStochastic hP, inv_one_sub_smul_mulVec_one hP hα, smul_smul, ← pow_succ]

theorem rowSum_stochResolvent_pow_eq {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) (i : X) :
    ∑ j : X, ((stochResolvent P α) ^ n) i j = (1 - α)⁻¹ ^ n := by
  simpa [mulVec, dotProduct] using congrFun
    (stochResolvent_pow_mulVec_one hP (abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩) n) i

/-- Entrywise nonnegativity of powers of `stochResolvent P α` for `P ∈ rowStochastic ℝ X` and
`α ∈ [0, 1)`. -/
theorem stochResolvent_pow_nonneg {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) (i j : X) :
    0 ≤ ((stochResolvent P α) ^ n) i j := by
  induction n generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih i k) (stochResolvent_nonneg hP hα k j)

/-- Row-sum `ℓ_∞` matrix norm of a row-stochastic matrix equals `1`. -/
theorem sup'_sum_abs_eq_one_of_mem_rowStochastic {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : X ↦ ∑ j : X, |P i j|) = 1 := by
  have hr : ∀ i : X, ∑ j : X, |P i j| = 1 := fun i ↦ by
    simpa [abs_of_nonneg (nonneg_of_mem_rowStochastic hP)] using sum_row_of_mem_rowStochastic hP i
  simp [hr]

/-- Row-sum `ℓ_∞` matrix norm of `(stochResolvent P α) ^ n` equals `(1 - α)⁻¹ ^ n` on `[0, 1)`. -/
theorem sup'_sum_abs_stochResolvent_pow_eq {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : X ↦ ∑ j : X, |((stochResolvent P α) ^ n) i j|) = (1 - α)⁻¹ ^ n := by
  have hr : ∀ i : X, ∑ j : X, |((stochResolvent P α) ^ n) i j| = (1 - α)⁻¹ ^ n := fun i ↦ by
    simpa [abs_of_nonneg (stochResolvent_pow_nonneg hP hα n i _)] using
      rowSum_stochResolvent_pow_eq hP hα n i
  simp [hr]

/-- Supremum-norm bound on `(stochResolvent P α) ^ n *ᵥ u` for `α ∈ [0, 1)`. -/
theorem norm_stochResolvent_pow_mulVec_le {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) (u : X → ℝ) :
    ‖(stochResolvent P α) ^ n *ᵥ u‖ ≤ (1 - α)⁻¹ ^ n * ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith [hα.2])) n)
    (norm_nonneg u))]; intro i
  calc ‖((stochResolvent P α) ^ n *ᵥ u) i‖
        ≤ ∑ j : X, |((stochResolvent P α) ^ n) i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : X, ((stochResolvent P α) ^ n) i j * ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (stochResolvent_pow_nonneg hP hα n i j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j)
          (stochResolvent_pow_nonneg hP hα n i j)
    _ = (1 - α)⁻¹ ^ n * ‖u‖ := by rw [← Finset.sum_mul, rowSum_stochResolvent_pow_eq hP hα n i]

/-- **Discounted resolvent span contraction**: for `P ∈ rowStochastic ℝ X` and `α ∈ [0, 1)`,
`spanSeminorm ((stochResolvent P α) ^ n *ᵥ u) ≤ (δ / (1 - α * δ)) ^ n * spanSeminorm u`. -/
theorem spanSeminorm_stochResolvent_pow_mulVec_le {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) (u : X → ℝ) :
    spanSeminorm ((stochResolvent P α) ^ n *ᵥ u) ≤
      (dobrushinCoeff P / (1 - α * dobrushinCoeff P)) ^ n * spanSeminorm u := by
  set δ := dobrushinCoeff P
  have hδ0 : 0 ≤ δ := dobrushinCoeff_nonneg hP
  have hαδ_lt : α * δ < 1 := by nlinarith [hα.1, hα.2, dobrushinCoeff_le_one hP]
  have hstep : ∀ v : X → ℝ,
      spanSeminorm (stochResolvent P α *ᵥ v) ≤ (δ / (1 - α * δ)) * spanSeminorm v := fun v ↦ by
    have hsum_v : HasSum (fun k : ℕ ↦ α ^ k • (P ^ (k + 1) *ᵥ v)) (stochResolvent P α *ᵥ v) := by
      simpa only [Function.comp_def, AddMonoidHom.mk'_apply, Matrix.smul_mulVec] using
        (hasSum_stochResolvent hP (abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩)).map
          (AddMonoidHom.mk' (fun M : Matrix X X ℝ ↦ M *ᵥ v) fun A B ↦ add_mulVec A B v)
          (continuous_mulVec_const v)
    have hgeom := (hasSum_geometric_of_lt_one (mul_nonneg hα.1 hδ0) hαδ_lt).mul_right
      (δ * spanSeminorm v)
    have hbd : ∀ k : ℕ, spanSeminorm (α ^ k • (P ^ (k + 1) *ᵥ v)) ≤
        (α * δ) ^ k * (δ * spanSeminorm v) := fun k ↦ by
      rw [spanSeminorm_smul, abs_of_nonneg (pow_nonneg hα.1 k)]
      exact (mul_le_mul_of_nonneg_left (spanSeminorm_pow_mulVec_le hP (k + 1) v)
        (pow_nonneg hα.1 k)).trans_eq (by rw [pow_succ, mul_pow]; ring)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ spanSeminorm_nonneg _) hbd hgeom.summable
    exact (hsum_v.tsum_eq ▸ spanSeminorm_tsum_le hsum_v.summable hs).trans
      ((hs.tsum_le_tsum hbd hgeom.summable).trans_eq (by rw [hgeom.tsum_eq, div_eq_mul_inv]; ring))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    exact (hstep _).trans (mul_le_mul_of_nonneg_left ih (div_nonneg hδ0 (by linarith)))

theorem one_sub_smul_mul_one_sub_sub_smul_stochResolvent {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α β : ℝ} (hα : |α| < 1) :
    ((1 : Matrix X X ℝ) - α • P) * (1 - (β - α) • stochResolvent P α) = 1 - β • P := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hα)
  rw [mul_sub, Matrix.mul_one, Matrix.mul_smul, stochResolvent_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_smul]; abel

theorem isUnit_one_sub_sub_smul_stochResolvent {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α β : ℝ} (hα : |α| < 1) (hβ : |β| < 1) :
    IsUnit ((1 : Matrix X X ℝ) - (β - α) • stochResolvent P α) := by
  have hB := isUnit_one_sub_smul_of_mem_rowStochastic hP hβ
  rw [← one_sub_smul_mul_one_sub_sub_smul_stochResolvent hP (β := β) hα,
    Matrix.isUnit_iff_isUnit_det, det_mul] at hB
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hB)

theorem inv_one_sub_smul_eq_inv_mul_inv {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α β : ℝ} (hα : |α| < 1) (hβ : |β| < 1) :
    ((1 : Matrix X X ℝ) - β • P)⁻¹ =
      ((1 : Matrix X X ℝ) - (β - α) • stochResolvent P α)⁻¹ * ((1 : Matrix X X ℝ) - α • P)⁻¹ := by
  have hdetA := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hα)
  have hdetS := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_sub_smul_stochResolvent hP hα hβ)
  refine Matrix.inv_eq_left_inv ?_
  rw [← one_sub_smul_mul_one_sub_sub_smul_stochResolvent hP (β := β) hα, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((1 : Matrix X X ℝ) - α • P)⁻¹, Matrix.nonsing_inv_mul _ hdetA,
    Matrix.one_mul, Matrix.nonsing_inv_mul _ hdetS]

theorem stochResolvent_eq_inv_mul_stochResolvent {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α β : ℝ} (hα : |α| < 1) (hβ : |β| < 1) :
    stochResolvent P β =
      ((1 : Matrix X X ℝ) - (β - α) • stochResolvent P α)⁻¹ * stochResolvent P α := by
  rw [stochResolvent_def, inv_one_sub_smul_eq_inv_mul_inv hP hα hβ, Matrix.mul_assoc,
    ← stochResolvent_def]

/-- **Resolvent Taylor expansion**: for `P ∈ rowStochastic ℝ X`, `α ∈ [0, 1)`, and
`|β - α| < 1 - α`, `(1 - β • P)⁻¹ *ᵥ r` expands in powers of `(β - α) • stochResolvent P α`. -/
theorem hasSum_stochResolvent_taylor {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α β : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hβα : |β - α| < 1 - α) (r : X → ℝ) :
    HasSum (fun k : ℕ ↦ (β - α) ^ k •
        ((stochResolvent P α) ^ k *ᵥ (((1 : Matrix X X ℝ) - α • P)⁻¹ *ᵥ r)))
      (((1 : Matrix X X ℝ) - β • P)⁻¹ *ᵥ r) := by
  have hpos : 0 < 1 - α := by linarith [hα.2]
  have hseries := (hasSum_pow_smul_inv_one_sub_of_nonneg (inv_nonneg.mpr hpos.le)
    (stochResolvent_nonneg hP hα) (fun i ↦ by simpa using rowSum_stochResolvent_pow_eq hP hα 1 i)
    ((mul_lt_mul_of_pos_right hβα (inv_pos.mpr hpos)).trans_eq (mul_inv_cancel₀ hpos.ne'))).2
  let w : X → ℝ := ((1 : Matrix X X ℝ) - α • P)⁻¹ *ᵥ r
  change HasSum (fun k : ℕ ↦ (β - α) ^ k • ((stochResolvent P α) ^ k *ᵥ w))
    (((1 : Matrix X X ℝ) - β • P)⁻¹ *ᵥ r)
  rw [inv_one_sub_smul_eq_inv_mul_inv hP (abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩)
    (abs_lt.mpr ⟨by linarith [(abs_lt.mp hβα).1, hα.1], by linarith [(abs_lt.mp hβα).2]⟩),
    ← mulVec_mulVec]
  simpa only [Function.comp_def, AddMonoidHom.mk'_apply, Matrix.smul_mulVec] using
    hseries.map (AddMonoidHom.mk' (fun M : Matrix X X ℝ ↦ M *ᵥ w) fun A B ↦ add_mulVec A B w)
      (continuous_mulVec_const w)
end StochResolvent

/-! ### 5. Affine Krylov index, discount invariance, and finite-horizon equality -/

section AffineKrylovVec
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The affine Krylov sequence `0 ↦ 1`, `i + 1 ↦ Q ^ i *ᵥ v`. -/
def affineKrylovVec (Q : Matrix X X ℝ) (v : X → ℝ) : ℕ → X → ℝ
  | 0 => 1
  | i + 1 => Q ^ i *ᵥ v

theorem affineKrylovVec_def (Q : Matrix X X ℝ) (v : X → ℝ) (n : ℕ) :
    affineKrylovVec Q v n = match n with | 0 => 1 | i + 1 => Q ^ i *ᵥ v := by cases n <;> rfl

@[simp, grind =] theorem affineKrylovVec_zero (Q : Matrix X X ℝ) (v : X → ℝ) :
    affineKrylovVec Q v 0 = 1 := rfl

@[simp, grind =] theorem affineKrylovVec_succ (Q : Matrix X X ℝ) (v : X → ℝ) (i : ℕ) :
    affineKrylovVec Q v (i + 1) = Q ^ i *ᵥ v := rfl
end AffineKrylovVec

section AffineKrylov
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- The affine Krylov dimension `affineKrylovDim P α v` is the largest `k ∈ [1, card X]` such
that the first `k` vectors of `affineKrylovVec (stochResolvent P α) v` are linearly independent. -/
noncomputable def affineKrylovDim (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (Fintype.card X)).filter (fun k ↦
    LinearIndependent ℝ (fun i : Fin k ↦ affineKrylovVec (stochResolvent P α) v i.val))).max'
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩, by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      rw [Fin.sum_univ_one, Fin.val_zero, affineKrylovVec_zero] at hg
      obtain ⟨x₀⟩ := ‹Nonempty X›; simpa using congrFun hg x₀⟩⟩

theorem affineKrylovDim_def (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) :
    affineKrylovDim P α v = by
      classical
      exact ((Finset.Icc 1 (Fintype.card X)).filter (fun k ↦
        LinearIndependent ℝ (fun i : Fin k ↦ affineKrylovVec (stochResolvent P α) v i.val))).max'
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩, by
          rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
          rw [Fin.sum_univ_one, Fin.val_zero, affineKrylovVec_zero] at hg
          obtain ⟨x₀⟩ := ‹Nonempty X›; simpa using congrFun hg x₀⟩⟩ := rfl

private lemma linearIndependent_affineKrylovVec_one (Q : Matrix X X ℝ) (v : X → ℝ) :
    LinearIndependent ℝ (fun i : Fin 1 ↦ affineKrylovVec Q v i.val) := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
  rw [Fin.sum_univ_one, Fin.val_zero, affineKrylovVec_zero] at hg
  obtain ⟨x₀⟩ := ‹Nonempty X›; simpa using congrFun hg x₀

private lemma affineKrylovDim_spec (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) :
    (1 ≤ affineKrylovDim P α v ∧ affineKrylovDim P α v ≤ Fintype.card X) ∧
      LinearIndependent ℝ (fun i : Fin (affineKrylovDim P α v) ↦
        affineKrylovVec (stochResolvent P α) v i.val) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card X →
        LinearIndependent ℝ (fun i : Fin k ↦ affineKrylovVec (stochResolvent P α) v i.val) →
        k ≤ affineKrylovDim P α v := by
  classical
  unfold affineKrylovDim
  set s := (Finset.Icc 1 (Fintype.card X)).filter (fun k ↦
    LinearIndependent ℝ (fun i : Fin k ↦ affineKrylovVec (stochResolvent P α) v i.val))
  have hmem := Finset.max'_mem s ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨le_rfl, Fintype.card_pos⟩, linearIndependent_affineKrylovVec_one _ _⟩⟩
  exact ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2,
    fun k hk1 hk2 hli ↦ Finset.le_max' s k
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hli⟩)⟩

theorem affineKrylovDim_pos (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) :
    1 ≤ affineKrylovDim P α v := (affineKrylovDim_spec P α v).1.1

theorem affineKrylovDim_le_card (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) :
    affineKrylovDim P α v ≤ Fintype.card X := (affineKrylovDim_spec P α v).1.2

theorem linearIndependent_affineKrylovVec_of_le (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ)
    {k : ℕ} (hk : k ≤ affineKrylovDim P α v) :
    LinearIndependent ℝ (fun i : Fin k ↦ affineKrylovVec (stochResolvent P α) v i.val) :=
  (affineKrylovDim_spec P α v).2.1.comp (Fin.castLE hk) (Fin.castLE_injective hk)

theorem not_linearIndependent_affineKrylovVec_succ (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) :
    ¬ LinearIndependent ℝ (fun i : Fin (affineKrylovDim P α v + 1) ↦
      affineKrylovVec (stochResolvent P α) v i.val) := fun hli ↦ by
  by_cases hlt : affineKrylovDim P α v < Fintype.card X
  · have := (affineKrylovDim_spec P α v).2.2 (affineKrylovDim P α v + 1)
      (by omega) (by omega) hli; omega
  · have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hcard
    have := affineKrylovDim_le_card P α v; omega

/-- `affineKrylovDim P α v = 1` iff `v` is a scalar multiple of `1`. -/
theorem affineKrylovDim_eq_one_iff (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) :
    affineKrylovDim P α v = 1 ↔ ∃ c : ℝ, v = c • 1 := by
  constructor
  · intro h1
    have hnot := not_linearIndependent_affineKrylovVec_succ P α v
    rw [h1, Fintype.linearIndependent_iff] at hnot; push Not at hnot
    obtain ⟨g, hsum, i, hgi⟩ := hnot
    rw [Fin.sum_univ_two] at hsum
    simp only [Fin.val_zero, Fin.val_one, affineKrylovVec_zero, affineKrylovVec_succ,
      pow_zero, one_mulVec] at hsum
    by_cases hg1 : g 1 = 0
    · have hg0 : g 0 ≠ 0 := by fin_cases i <;> [exact hgi; exact absurd hg1 hgi]
      rw [hg1, zero_smul, add_zero] at hsum
      obtain ⟨x₀⟩ := ‹Nonempty X›; exact absurd (by simpa using congrFun hsum x₀) hg0
    · refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      have h' := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
      simp only [smul_smul, inv_mul_cancel₀ hg1, one_smul, ← neg_smul] at h'
      simpa [neg_mul] using h'
  · rintro ⟨c, rfl⟩
    refine le_antisymm ?_ (affineKrylovDim_pos P α _)
    by_contra hgt
    have hli := Fintype.linearIndependent_iff.mp
      (linearIndependent_affineKrylovVec_of_le P α (c • 1) (k := 2) (by omega))
    simpa using hli ![c, -1] (by rw [Fin.sum_univ_two]; simp [pow_zero, one_mulVec, neg_smul]) 1

theorem two_le_affineKrylovDim_iff (P : Matrix X X ℝ) (α : ℝ) (v : X → ℝ) :
    2 ≤ affineKrylovDim P α v ↔ ∀ c : ℝ, v ≠ c • 1 := by
  have := affineKrylovDim_pos P α v; have hiff := affineKrylovDim_eq_one_iff P α v
  refine ⟨fun h2 c hc ↦ absurd (hiff.mpr ⟨c, hc⟩) (by omega), fun hne ↦ ?_⟩
  by_contra hlt; obtain ⟨c, hc⟩ := hiff.mp (by omega); exact hne c hc

private lemma linearIndependent_affineKrylovVec_iff_zero {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) (v : X → ℝ) (k : ℕ) :
    LinearIndependent ℝ (fun i : Fin k ↦ affineKrylovVec (stochResolvent P α) v i.val) ↔
      LinearIndependent ℝ (fun i : Fin k ↦ affineKrylovVec P v i.val) := by
  rcases k with _ | _ | m
  · simp
  · exact ⟨fun _ ↦ linearIndependent_affineKrylovVec_one _ _,
      fun _ ↦ linearIndependent_affineKrylovVec_one _ _⟩
  · set A : Matrix X X ℝ := (1 : Matrix X X ℝ) - α • P
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_mem_rowStochastic hP hα)
    have h1α : 1 - α ≠ 0 := by linarith [(abs_lt.mp hα).2]
    have hA1 : A *ᵥ 1 = (1 - α) • 1 := by
      simp [A, sub_mulVec, Matrix.smul_mulVec, one_vecMul_of_mem_rowStochastic hP, sub_smul]
    have hApow1 : A ^ m *ᵥ 1 = (1 - α) ^ m • 1 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hA1, smul_smul, ← pow_succ]
    have hAQ : A * stochResolvent P α = P := by
      rw [stochResolvent_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    have hcommAQ : Commute A (stochResolvent P α) := by
      change A * stochResolvent P α = stochResolvent P α * A
      rw [hAQ, stochResolvent_eq_mul_inv hP hα, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    let φ : (X → ℝ) →ₗ[ℝ] (X → ℝ) := (A ^ m).mulVecLin
    have hφ_ker : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.mpr fun x y hxy ↦ by
      have hB : IsUnit (A ^ m).det := by rw [det_pow]; exact hdet.pow m
      simpa only [φ, mulVecLin_apply, mulVec_mulVec, Matrix.nonsing_inv_mul _ hB,
        one_mulVec] using congrArg ((A ^ m)⁻¹ *ᵥ ·) hxy
    have hApow : ∀ d : ℕ, A ^ d = ∑ s : Fin (d + 1),
        ((d.choose s.val : ℝ) * (-α) ^ s.val) • P ^ s.val := fun d ↦ by
      rw [show A = -(α • P) + 1 by simp [A]; abel, (Commute.one_right _).add_pow,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [one_pow, Matrix.mul_one, ← neg_smul, smul_pow,
        ← map_natCast (algebraMap ℝ (Matrix X X ℝ)), Algebra.algebraMap_eq_smul_one,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
    let f : Fin (m + 2) → X → ℝ := fun i ↦ affineKrylovVec (stochResolvent P α) v i.val
    let g : Fin (m + 2) → X → ℝ := fun i ↦ affineKrylovVec P v i.val
    have hφj : ∀ (j : Fin (m + 1)) (d : ℕ), m - j.val = d →
        φ (f j.succ) = A ^ d *ᵥ (P ^ j.val *ᵥ v) := fun j d hd ↦ by
      simp only [φ, f, mulVecLin_apply, Fin.val_succ, affineKrylovVec_succ]
      rw [mulVec_mulVec, show A ^ m = A ^ d * A ^ j.val by
        rw [← pow_add, ← hd, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)], Matrix.mul_assoc,
        ← hcommAQ.mul_pow, hAQ, ← mulVec_mulVec]
    have hspan_eq :
        Submodule.span ℝ (Set.range (φ ∘ f)) = Submodule.span ℝ (Set.range g) := by
      refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ?_)
        (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ?_)
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact (show (φ ∘ f) 0 = (1 - α) ^ m • g 0 from hApow1) ▸
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · change φ (f j.succ) ∈ _; rw [hφj j (m - j.val) rfl, hApow (m - j.val), sum_mulVec]
          refine Submodule.sum_mem _ fun s _ ↦ ?_
          rw [Matrix.smul_mulVec, mulVec_mulVec, ← pow_add]
          exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨s.val + j.val + 1, by omega⟩, rfl⟩)
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [show g 0 = ((1 - α) ^ m)⁻¹ • (φ ∘ f) 0 by
            rw [show (φ ∘ f) 0 = (1 - α) ^ m • g 0 from hApow1, smul_smul,
              inv_mul_cancel₀ (pow_ne_zero m h1α), one_smul]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · suffices hdown : ∀ d : ℕ, ∀ j : Fin (m + 1), m - j.val = d →
              g j.succ ∈ Submodule.span ℝ (Set.range (φ ∘ f)) from hdown (m - j.val) j rfl
          intro d; induction d using Nat.strongRecOn with
          | ind d ih =>
            intro j hd; have hej := hφj j d hd
            rw [hApow d, sum_mulVec, Fin.sum_univ_succ] at hej
            simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
              one_smul, one_mulVec] at hej
            have htail : ∑ s : Fin d, (((d.choose s.succ.val : ℝ) * (-α) ^ s.succ.val) •
                P ^ s.succ.val) *ᵥ (P ^ j.val *ᵥ v) = ∑ s : Fin d,
                  ((d.choose s.succ.val : ℝ) * (-α) ^ s.succ.val) •
                    g ⟨s.val + 1 + j.val + 1, by omega⟩ := Finset.sum_congr rfl fun s _ ↦ by
              rw [Fin.val_succ, Matrix.smul_mulVec, mulVec_mulVec, ← pow_add]; rfl
            rw [htail] at hej
            have hgj : g j.succ = (φ ∘ f) j.succ - ∑ s : Fin d,
                ((d.choose s.succ.val : ℝ) * (-α) ^ s.succ.val) •
                  g ⟨s.val + 1 + j.val + 1, by omega⟩ := eq_sub_of_add_eq hej.symm
            rw [hgj]
            exact Submodule.sub_mem _ (Submodule.subset_span ⟨j.succ, rfl⟩)
              (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
                (ih (m - (s.val + 1 + j.val)) (by omega) ⟨s.val + 1 + j.val, by omega⟩ rfl))
    change LinearIndependent ℝ f ↔ LinearIndependent ℝ g
    rw [← φ.linearIndependent_iff hφ_ker, linearIndependent_iff_card_eq_finrank_span,
      linearIndependent_iff_card_eq_finrank_span, Set.finrank, Set.finrank, hspan_eq]

/-- **Discount invariance of `affineKrylovDim`**: for `P ∈ rowStochastic ℝ X` and `|α| < 1`,
`affineKrylovDim P α v = affineKrylovDim P 0 v`. -/
theorem affineKrylovDim_eq_zero {P : Matrix X X ℝ}
    (hP : P ∈ rowStochastic ℝ X) {α : ℝ} (hα : |α| < 1) (v : X → ℝ) :
    affineKrylovDim P α v = affineKrylovDim P 0 v := by
  refine le_antisymm ?_ ?_ <;> by_contra hgt
  · have hli := (linearIndependent_affineKrylovVec_iff_zero hP hα v _).mp
      (linearIndependent_affineKrylovVec_of_le P α v (k := affineKrylovDim P 0 v + 1) (by omega))
    exact not_linearIndependent_affineKrylovVec_succ P 0 v (by simpa using hli)
  · have hli := linearIndependent_affineKrylovVec_of_le P 0 v
      (k := affineKrylovDim P α v + 1) (by omega)
    simp only [stochResolvent_zero] at hli
    exact not_linearIndependent_affineKrylovVec_succ P α v
      ((linearIndependent_affineKrylovVec_iff_zero hP hα v _).mpr hli)

private lemma stochResolvent_pow_mulVec_eq_all_of_lt {P₁ P₂ : Matrix X X ℝ}
    (hP₁ : P₁ ∈ rowStochastic ℝ X) (hP₂ : P₂ ∈ rowStochastic ℝ X)
    {α : ℝ} (hα : |α| < 1) (v₁ v₂ : X → ℝ)
    (heq : ∀ t < affineKrylovDim P₁ α v₁,
      (stochResolvent P₁ α) ^ t *ᵥ v₁ = (stochResolvent P₂ α) ^ t *ᵥ v₂) :
    ∀ t : ℕ, (stochResolvent P₁ α) ^ t *ᵥ v₁ =
      (stochResolvent P₂ α) ^ t *ᵥ v₂ := by
  set d := affineKrylovDim P₁ α v₁
  have hd_pos := affineKrylovDim_pos P₁ α v₁
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  have hli : LinearIndependent ℝ (fun i : Fin (m + 1) ↦
      affineKrylovVec (stochResolvent P₁ α) v₁ i.val) :=
    hm ▸ linearIndependent_affineKrylovVec_of_le P₁ α v₁ le_rfl
  have hnot : ¬ LinearIndependent ℝ (fun i : Fin (m + 2) ↦
      affineKrylovVec (stochResolvent P₁ α) v₁ i.val) := by
    have hn : ¬ LinearIndependent ℝ (fun i : Fin (d + 1) ↦
        affineKrylovVec (stochResolvent P₁ α) v₁ i.val) :=
      not_linearIndependent_affineKrylovVec_succ P₁ α v₁
    rwa [hm] at hn
  rw [Fintype.linearIndependent_iff] at hnot; push Not at hnot
  obtain ⟨g, hgsum, idx, hidx⟩ := hnot
  have hglast : g (Fin.last (m + 1)) ≠ 0 := fun h0 ↦ by
    rw [Fin.sum_univ_castSucc, h0, zero_smul, add_zero] at hgsum
    have hall := Fintype.linearIndependent_iff.mp hli (fun i : Fin (m + 1) ↦ g i.castSucc) hgsum
    rcases Fin.eq_castSucc_or_eq_last idx with ⟨j, rfl⟩ | rfl
    · exact hidx (hall j)
    · exact hidx h0
  let c : Fin (m + 1) → ℝ := fun i ↦ -(g (Fin.last (m + 1)))⁻¹ * g i.castSucc
  have hbase₁ : (stochResolvent P₁ α) ^ m *ᵥ v₁ = c 0 • (1 : X → ℝ) +
      ∑ j : Fin m, c j.succ • ((stochResolvent P₁ α) ^ j.val *ᵥ v₁) := by
    rw [Fin.sum_univ_castSucc] at hgsum
    have h2 := congrArg ((g (Fin.last (m + 1)))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hgsum)
    simp only [smul_smul, inv_mul_cancel₀ hglast, one_smul, Finset.smul_sum,
      ← Finset.sum_neg_distrib, ← neg_smul] at h2
    have h3 : (stochResolvent P₁ α) ^ m *ᵥ v₁ =
        ∑ i : Fin (m + 1), c i • affineKrylovVec (stochResolvent P₁ α) v₁ i.val := by
      simpa [c, neg_mul] using h2
    rw [h3, Fin.sum_univ_succ]; rfl
  have hbase₂ : (stochResolvent P₂ α) ^ m *ᵥ v₂ = c 0 • (1 : X → ℝ) +
      ∑ j : Fin m, c j.succ • ((stochResolvent P₂ α) ^ j.val *ᵥ v₂) := by
    rw [← heq m (by omega), hbase₁]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [heq j.val (by omega)])
  have hstep : ∀ {R : Matrix X X ℝ}, R ∈ rowStochastic ℝ X → ∀ (w : X → ℝ),
      (stochResolvent R α) ^ m *ᵥ w = c 0 • (1 : X → ℝ) +
        ∑ j : Fin m, c j.succ • ((stochResolvent R α) ^ j.val *ᵥ w) →
      ∀ n : ℕ, (stochResolvent R α) ^ (n + m) *ᵥ w =
        c 0 • ((1 - α)⁻¹ ^ n • (1 : X → ℝ)) +
          ∑ j : Fin m, c j.succ • ((stochResolvent R α) ^ (n + j.val) *ᵥ w) :=
    fun hR w hb n ↦ by
      rw [pow_add, ← mulVec_mulVec, hb, mulVec_add, mulVec_smul, mulVec_sum,
        stochResolvent_pow_mulVec_one hR hα n]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
        rw [mulVec_smul, mulVec_mulVec, ← pow_add])
  intro t; induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < d
    · exact heq t ht
    · rw [show t = (t - m) + m by omega, hstep hP₁ v₁ hbase₁, hstep hP₂ v₂ hbase₂]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [ih ((t - m) + j.val) (by omega)])

private lemma stochResolvent_pow_mulVec_eq_of_eq_all {P₁ P₂ : Matrix X X ℝ}
    (hP₁ : P₁ ∈ rowStochastic ℝ X) (hP₂ : P₂ ∈ rowStochastic ℝ X)
    {α β : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1) (v₁ v₂ : X → ℝ)
    (hall : ∀ t : ℕ, (stochResolvent P₁ α) ^ t *ᵥ v₁ = (stochResolvent P₂ α) ^ t *ᵥ v₂) :
    (((1 : Matrix X X ℝ) - (β - α) • stochResolvent P₁ α)⁻¹ *ᵥ v₁ =
        ((1 : Matrix X X ℝ) - (β - α) • stochResolvent P₂ α)⁻¹ *ᵥ v₂) ∧
      ∀ t : ℕ, (stochResolvent P₁ β) ^ t *ᵥ v₁ = (stochResolvent P₂ β) ^ t *ᵥ v₂ := by
  have hα_abs : |α| < 1 := abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩
  have hβ_abs : |β| < 1 := abs_lt.mpr ⟨by linarith [hβ.1], hβ.2⟩
  set Q₁ := stochResolvent P₁ α; set Q₂ := stochResolvent P₂ α
  let E : Submodule ℝ (X → ℝ) :=
    { carrier := {w | ∀ t : ℕ, Q₁ ^ t *ᵥ w = Q₂ ^ t *ᵥ w}
      add_mem' := fun ha hb t ↦ by simp only [mulVec_add, ha t, hb t]
      zero_mem' := fun t ↦ by simp
      smul_mem' := fun c _ ha t ↦ by simp only [mulVec_smul, ha t] }
  have hv_eq : v₁ = v₂ := by simpa using hall 0
  have hQ_eq : ∀ w ∈ E, Q₁ *ᵥ w = Q₂ *ᵥ w := fun w hw ↦ by simpa using hw 1
  have hQ_mem : ∀ w ∈ E, Q₁ *ᵥ w ∈ E := fun w hw t ↦ by
    have h1 := hw (t + 1)
    rwa [pow_succ, ← mulVec_mulVec, pow_succ, ← mulVec_mulVec, ← hQ_eq w hw] at h1
  set L₁ : Matrix X X ℝ := (1 : Matrix X X ℝ) - (β - α) • Q₁
  set L₂ : Matrix X X ℝ := (1 : Matrix X X ℝ) - (β - α) • Q₂
  have hdet₁ := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_sub_smul_stochResolvent hP₁ hα_abs hβ_abs)
  have hdet₂ := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_sub_smul_stochResolvent hP₂ hα_abs hβ_abs)
  let fE : E →ₗ[ℝ] E :=
    { toFun := fun w ↦ ⟨L₁ *ᵥ w.val, by
        rw [show L₁ *ᵥ w.val = w.val - (β - α) • (Q₁ *ᵥ w.val) by
          simp [L₁, sub_mulVec, Matrix.smul_mulVec]]
        exact E.sub_mem w.property (E.smul_mem _ (hQ_mem w.val w.property))⟩
      map_add' := fun a b ↦ Subtype.ext (mulVec_add L₁ a.val b.val)
      map_smul' := fun c a ↦ Subtype.ext (mulVec_smul L₁ c a.val) }
  have hfE_surj : Function.Surjective fE := LinearMap.injective_iff_surjective.mp fun a b hab ↦ by
    have h1 : L₁⁻¹ *ᵥ (L₁ *ᵥ a.val) = L₁⁻¹ *ᵥ (L₁ *ᵥ b.val) :=
      congrArg (L₁⁻¹ *ᵥ ·) (congrArg Subtype.val hab)
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet₁,
      one_mulVec, one_mulVec] at h1; exact Subtype.ext h1
  obtain ⟨u₀, hu₀⟩ := hfE_surj ⟨v₁, by simpa [E, hv_eq] using hall⟩
  have hu₀_eq₁ : L₁ *ᵥ u₀.val = v₁ := congrArg Subtype.val hu₀
  have hu₀_eq₂ : L₂ *ᵥ u₀.val = v₂ := by
    rw [← hv_eq, ← hu₀_eq₁]
    simp [L₁, L₂, sub_mulVec, Matrix.smul_mulVec, hQ_eq u₀.val u₀.property]
  have hshift_eq : L₁⁻¹ *ᵥ v₁ = L₂⁻¹ *ᵥ v₂ := by
    have h1 : L₁⁻¹ *ᵥ v₁ = u₀.val := by
      rw [← hu₀_eq₁, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet₁, one_mulVec]
    have h2 : L₂⁻¹ *ᵥ v₂ = u₀.val := by
      rw [← hu₀_eq₂, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet₂, one_mulVec]
    exact h1.trans h2.symm
  have hiter : ∀ t : ℕ, (stochResolvent P₁ β) ^ t *ᵥ v₁ ∈ E ∧
      (stochResolvent P₁ β) ^ t *ᵥ v₁ = (stochResolvent P₂ β) ^ t *ᵥ v₂ := fun t ↦ by
    induction t with
    | zero => exact ⟨by simpa [E, hv_eq] using hall, by simp [hv_eq]⟩
    | succ t ih =>
      let wt := (stochResolvent P₁ β) ^ t *ᵥ v₁
      obtain ⟨u, hu⟩ := hfE_surj ⟨Q₁ *ᵥ wt, hQ_mem wt ih.1⟩
      have hu₁ : L₁ *ᵥ u.val = Q₁ *ᵥ wt := congrArg Subtype.val hu
      have hu₂ : L₂ *ᵥ u.val = Q₂ *ᵥ wt := by
        simp only [L₂, sub_mulVec, one_mulVec, Matrix.smul_mulVec,
          ← hQ_eq u.val u.property, ← hQ_eq wt ih.1]
        simpa [L₁, sub_mulVec, Matrix.smul_mulVec] using hu₁
      have h1 : stochResolvent P₁ β *ᵥ wt = u.val := by
        rw [stochResolvent_eq_inv_mul_stochResolvent hP₁ hα_abs hβ_abs, ← mulVec_mulVec,
          ← hu₁, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet₁, one_mulVec]
      have h2 : stochResolvent P₂ β *ᵥ wt = u.val := by
        rw [stochResolvent_eq_inv_mul_stochResolvent hP₂ hα_abs hβ_abs, ← mulVec_mulVec,
          ← hu₂, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet₂, one_mulVec]
      rw [pow_succ', ← mulVec_mulVec, pow_succ', ← mulVec_mulVec, ← ih.2]
      exact ⟨h1 ▸ u.property, h1.trans h2.symm⟩
  exact ⟨hshift_eq, fun t ↦ (hiter t).2⟩

/-- **Finite-horizon equality characterization across discount factors**: for row-stochastic
`P₁, P₂`, `α ∈ [0, 1)`, and `v₁, v₂`, the iterates `(stochResolvent P₁ β) ^ t *ᵥ v₁` and
`(stochResolvent P₂ β) ^ t *ᵥ v₂` agree for all `β ∈ [0, 1)` and `t : ℕ` iff they agree
at `α` for all `t < min (affineKrylovDim P₁ 0 v₁) (affineKrylovDim P₂ 0 v₂)`. -/
theorem forall_stochResolvent_pow_mulVec_eq_iff {P₁ P₂ : Matrix X X ℝ}
    (hP₁ : P₁ ∈ rowStochastic ℝ X) (hP₂ : P₂ ∈ rowStochastic ℝ X)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (v₁ v₂ : X → ℝ) :
    (∀ β ∈ Set.Ico (0 : ℝ) 1, ∀ t : ℕ,
      (stochResolvent P₁ β) ^ t *ᵥ v₁ = (stochResolvent P₂ β) ^ t *ᵥ v₂) ↔
    ∀ t < min (affineKrylovDim P₁ 0 v₁) (affineKrylovDim P₂ 0 v₂),
      (stochResolvent P₁ α) ^ t *ᵥ v₁ = (stochResolvent P₂ α) ^ t *ᵥ v₂ := by
  refine ⟨fun h t _ ↦ h α hα t, fun heq β hβ t ↦ ?_⟩
  have hα_abs : |α| < 1 := abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩
  have h1 := affineKrylovDim_eq_zero hP₁ hα_abs v₁
  have h2 := affineKrylovDim_eq_zero hP₂ hα_abs v₂
  refine (stochResolvent_pow_mulVec_eq_of_eq_all hP₁ hP₂ hα hβ v₁ v₂ ?_).2 t
  rcases le_total (affineKrylovDim P₁ 0 v₁) (affineKrylovDim P₂ 0 v₂) with hle | hle
  · exact stochResolvent_pow_mulVec_eq_all_of_lt hP₁ hP₂ hα_abs v₁ v₂
      fun s hs ↦ heq s (by omega)
  · exact fun s ↦ (stochResolvent_pow_mulVec_eq_all_of_lt hP₂ hP₁ hα_abs v₂ v₁
      (fun r hr ↦ (heq r (by omega)).symm) s).symm

/-- **Discounted resolvent value equality across all discount factors**: for row-stochastic
`P₁, P₂` and reward vectors `r₁, r₂`, `(1 - β • P₁)⁻¹ *ᵥ r₁ = (1 - β • P₂)⁻¹ *ᵥ r₂` for all
`β ∈ [0, 1)` iff there exists `α ∈ [0, 1)` at which the first
`min (affineKrylovDim P₁ 0 v₁) (affineKrylovDim P₂ 0 v₂)` resolvent iterates agree on
`vᵢ = (1 - α • Pᵢ)⁻¹ *ᵥ rᵢ`. -/
theorem forall_inv_one_sub_smul_mulVec_eq_iff {P₁ P₂ : Matrix X X ℝ}
    (hP₁ : P₁ ∈ rowStochastic ℝ X) (hP₂ : P₂ ∈ rowStochastic ℝ X) (r₁ r₂ : X → ℝ) :
    (∀ β ∈ Set.Ico (0 : ℝ) 1,
      ((1 : Matrix X X ℝ) - β • P₁)⁻¹ *ᵥ r₁ = ((1 : Matrix X X ℝ) - β • P₂)⁻¹ *ᵥ r₂) ↔
    ∃ α ∈ Set.Ico (0 : ℝ) 1,
      ∀ k < min (affineKrylovDim P₁ 0 (((1 : Matrix X X ℝ) - α • P₁)⁻¹ *ᵥ r₁))
          (affineKrylovDim P₂ 0 (((1 : Matrix X X ℝ) - α • P₂)⁻¹ *ᵥ r₂)),
        (stochResolvent P₁ α) ^ k *ᵥ (((1 : Matrix X X ℝ) - α • P₁)⁻¹ *ᵥ r₁) =
          (stochResolvent P₂ α) ^ k *ᵥ (((1 : Matrix X X ℝ) - α • P₂)⁻¹ *ᵥ r₂) := by
  have hbell : ∀ {P : Matrix X X ℝ} (_ : P ∈ rowStochastic ℝ X) {β : ℝ} (_ : |β| < 1) (w : X → ℝ),
      ((1 : Matrix X X ℝ) - β • P)⁻¹ *ᵥ w =
        w + β • (P *ᵥ (((1 : Matrix X X ℝ) - β • P)⁻¹ *ᵥ w)) := fun {P} hP {β} hβ w ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_smul_of_mem_rowStochastic hP hβ)
    have hid : ((1 : Matrix X X ℝ) - β • P)⁻¹ = 1 + β • (P * ((1 : Matrix X X ℝ) - β • P)⁻¹) := by
      have h1 := Matrix.nonsing_inv_mul ((1 : Matrix X X ℝ) - β • P) hdet
      rw [mul_sub, Matrix.mul_one, Matrix.mul_smul,
        (commute_inv_one_sub_smul_self hP hβ).eq] at h1
      exact (sub_eq_iff_eq_add.mp h1).trans (by abel)
    conv_lhs => rw [hid]
    simp [add_mulVec, Matrix.smul_mulVec, mulVec_mulVec]
  constructor
  · intro hall
    refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun k _ ↦ ?_⟩
    simp only [zero_smul, sub_zero, inv_one, one_mulVec, stochResolvent_zero]
    suffices hstep : ∀ n : ℕ, ∀ β ∈ Set.Ico (0 : ℝ) 1,
        P₁ ^ n *ᵥ r₁ = P₂ ^ n *ᵥ r₂ ∧
          ((1 : Matrix X X ℝ) - β • P₁)⁻¹ *ᵥ (P₁ ^ n *ᵥ r₁) =
            ((1 : Matrix X X ℝ) - β • P₂)⁻¹ *ᵥ (P₂ ^ n *ᵥ r₂) from
      (hstep k 0 ⟨le_rfl, zero_lt_one⟩).1
    intro n; induction n with
    | zero =>
      have hr : r₁ = r₂ := by simpa [inv_one] using hall 0 ⟨le_rfl, zero_lt_one⟩
      exact fun β hβ ↦ ⟨by simp [hr], by simpa using hall β hβ⟩
    | succ n ih =>
      have hn_eq : P₁ ^ n *ᵥ r₁ = P₂ ^ n *ᵥ r₂ := (ih 0 ⟨le_rfl, zero_lt_one⟩).1
      set w := P₂ ^ n *ᵥ r₂
      have hpw_eq : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
          P₁ *ᵥ (((1 : Matrix X X ℝ) - γ • P₁)⁻¹ *ᵥ w) =
            P₂ *ᵥ (((1 : Matrix X X ℝ) - γ • P₂)⁻¹ *ᵥ w) := fun γ hγ ↦ by
        have hγ_abs : |γ| < 1 := abs_lt.mpr ⟨by linarith [hγ.1], hγ.2⟩
        have hres_eq : ((1 : Matrix X X ℝ) - γ • P₁)⁻¹ *ᵥ w =
            ((1 : Matrix X X ℝ) - γ • P₂)⁻¹ *ᵥ w := by
          simpa [hn_eq, w] using (ih γ ⟨hγ.1.le, hγ.2⟩).2
        have hsmul : γ • (P₁ *ᵥ (((1 : Matrix X X ℝ) - γ • P₁)⁻¹ *ᵥ w)) =
            γ • (P₂ *ᵥ (((1 : Matrix X X ℝ) - γ • P₂)⁻¹ *ᵥ w)) := by
          have h := hres_eq; rw [hbell hP₁ hγ_abs w, hbell hP₂ hγ_abs w] at h
          exact add_left_cancel h
        simpa [smul_smul, inv_mul_cancel₀ hγ.1.ne'] using congrArg (γ⁻¹ • ·) hsmul
      have htend : ∀ {P : Matrix X X ℝ} (_ : P ∈ rowStochastic ℝ X),
          Tendsto (fun γ : ℝ ↦ P *ᵥ (((1 : Matrix X X ℝ) - γ • P)⁻¹ *ᵥ w))
            (𝓝[>] 0) (𝓝 (P *ᵥ w)) := fun {P} hP ↦ by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        refine ⟨min (1 / 2) (ε / (2 * (‖w‖ + 1))), lt_min (by norm_num) (by positivity),
          fun γ hγ0 hγd ↦ ?_⟩
        have hγ_pos : 0 < γ := hγ0
        have hγ_half : γ < 1 / 2 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos] at hγd
          exact hγd.trans_le (min_le_left _ _)
        have hγ_eps : γ < ε / (2 * (‖w‖ + 1)) := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hγ_pos] at hγd
          exact hγd.trans_le (min_le_right _ _)
        have hγ_abs : |γ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hdiff : P *ᵥ (((1 : Matrix X X ℝ) - γ • P)⁻¹ *ᵥ w) - P *ᵥ w =
            γ • ((stochResolvent P γ) ^ 1 *ᵥ (P *ᵥ w)) := by
          have hm : P * (P * ((1 : Matrix X X ℝ) - γ • P)⁻¹) =
              ((1 : Matrix X X ℝ) - γ • P)⁻¹ * P * P := by
            rw [← Matrix.mul_assoc, ((commute_inv_one_sub_smul_self hP hγ_abs).symm.mul_left
              (commute_inv_one_sub_smul_self hP hγ_abs).symm).eq, Matrix.mul_assoc]
          conv_lhs => rw [hbell hP hγ_abs w]
          rw [mulVec_add, add_sub_cancel_left, mulVec_smul, pow_one, stochResolvent_def]
          exact congrArg (γ • ·) (by
            rw [mulVec_mulVec w P, mulVec_mulVec w P, hm, ← mulVec_mulVec w])
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hγ_pos.le]
        have hPw : ‖P *ᵥ w‖ ≤ ‖w‖ := by
          simpa [stochResolvent_zero] using
            norm_stochResolvent_pow_mulVec_le hP ⟨le_rfl, zero_lt_one⟩ 1 w
        have hbd := norm_stochResolvent_pow_mulVec_le hP ⟨hγ_pos.le, by linarith⟩ 1 (P *ᵥ w)
        have h1γ : (1 - γ)⁻¹ ^ 1 ≤ 2 := by
          rw [pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        calc γ * ‖(stochResolvent P γ) ^ 1 *ᵥ (P *ᵥ w)‖
            ≤ γ * ((1 - γ)⁻¹ ^ 1 * ‖P *ᵥ w‖) :=
              mul_le_mul_of_nonneg_left hbd hγ_pos.le
          _ ≤ γ * (2 * ‖w‖) :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_right h1γ (norm_nonneg _)).trans
                  (mul_le_mul_of_nonneg_left hPw (by norm_num))) hγ_pos.le
          _ < ε := by
              have hpos : 0 < 2 * (‖w‖ + 1) := by positivity
              have hlt := (lt_div_iff₀ hpos).mp hγ_eps
              nlinarith [norm_nonneg w]
      have hp1 : P₁ ^ (n + 1) *ᵥ r₁ = P₂ ^ (n + 1) *ᵥ r₂ := by
        have hev : (fun γ : ℝ ↦ P₁ *ᵥ (((1 : Matrix X X ℝ) - γ • P₁)⁻¹ *ᵥ w)) =ᶠ[𝓝[>] 0]
            (fun γ : ℝ ↦ P₂ *ᵥ (((1 : Matrix X X ℝ) - γ • P₂)⁻¹ *ᵥ w)) :=
          Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun γ hγ ↦ hpw_eq γ hγ
        have h12 : P₁ *ᵥ w = P₂ *ᵥ w :=
          tendsto_nhds_unique ((htend hP₁).congr' hev) (htend hP₂)
        rw [pow_succ', ← mulVec_mulVec, hn_eq, pow_succ', ← mulVec_mulVec]
        exact h12
      intro β hβ
      refine ⟨hp1, ?_⟩
      rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
      · simp [inv_one, hp1]
      · have hβ_abs : |β| < 1 := abs_lt.mpr ⟨by linarith, hβ.2⟩
        have hcomm : ∀ {P : Matrix X X ℝ} (_ : P ∈ rowStochastic ℝ X) (u : X → ℝ),
            ((1 : Matrix X X ℝ) - β • P)⁻¹ *ᵥ (P *ᵥ u) =
              P *ᵥ (((1 : Matrix X X ℝ) - β • P)⁻¹ *ᵥ u) := fun {P} hP u ↦ by
          rw [mulVec_mulVec, (commute_inv_one_sub_smul_self hP hβ_abs).eq, ← mulVec_mulVec]
        rw [pow_succ', ← mulVec_mulVec, hn_eq, pow_succ', ← mulVec_mulVec, hcomm hP₁, hcomm hP₂]
        exact hpw_eq β ⟨hβ0, hβ.2⟩
  · rintro ⟨α, hα, heq⟩ β hβ
    set v₁ := ((1 : Matrix X X ℝ) - α • P₁)⁻¹ *ᵥ r₁
    set v₂ := ((1 : Matrix X X ℝ) - α • P₂)⁻¹ *ᵥ r₂
    have hall_t := (forall_stochResolvent_pow_mulVec_eq_iff hP₁ hP₂ hα v₁ v₂).mpr heq α hα
    have hα_abs : |α| < 1 := abs_lt.mpr ⟨by linarith [hα.1], hα.2⟩
    have hβ_abs : |β| < 1 := abs_lt.mpr ⟨by linarith [hβ.1], hβ.2⟩
    rw [inv_one_sub_smul_eq_inv_mul_inv hP₁ hα_abs hβ_abs,
      inv_one_sub_smul_eq_inv_mul_inv hP₂ hα_abs hβ_abs, ← mulVec_mulVec, ← mulVec_mulVec]
    exact (stochResolvent_pow_mulVec_eq_of_eq_all hP₁ hP₂ hα hβ v₁ v₂ hall_t).1
end AffineKrylov

/-! ### 6. Concrete nontrivial witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` witnesses showing `spanSeminorm` vanishes on constants and is positive on
nonconstant vectors. -/
theorem spanSeminorm_fin_two_witness :
    spanSeminorm (fun _ : Fin 2 ↦ (3 : ℝ)) = 0 ∧ spanSeminorm (![(1 : ℝ), 4]) = 3 := by
  refine ⟨spanSeminorm_const 3, ?_⟩
  rw [spanSeminorm_def,
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' (f := ![(1 : ℝ), 4]) (Finset.mem_univ 1)),
    le_antisymm (Finset.inf'_le (f := ![(1 : ℝ), 4]) (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)]
  norm_num

/-- Concrete `Fin 2` row-stochastic matrices realizing Dobrushin coefficients `1`, `0`, and `1/2`.
-/
theorem dobrushinCoeff_fin_two_witnesses :
    let P_id : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P_unif : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let P_half : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4
    P_id ∈ rowStochastic ℝ (Fin 2) ∧ dobrushinCoeff P_id = 1 ∧
      P_unif ∈ rowStochastic ℝ (Fin 2) ∧ dobrushinCoeff P_unif = 0 ∧
      P_half ∈ rowStochastic ℝ (Fin 2) ∧ dobrushinCoeff P_half = 1 / 2 := by
  intro P_id P_unif P_half
  have hid_mem : P_id ∈ rowStochastic ℝ (Fin 2) := Submonoid.one_mem _
  have hunif_mem : P_unif ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ by simp [P_unif],
      fun _ ↦ by rw [Fin.sum_univ_two]; norm_num [P_unif]⟩
  have hhalf_mem : P_half ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_half],
       fun i ↦ by fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [P_half]⟩
  refine ⟨hid_mem, le_antisymm (dobrushinCoeff_le_one hid_mem) (dobrushinCoeff_eq_sup' P_id ▸
      le_trans (by rw [Fin.sum_univ_two]; norm_num [P_id]) (Finset.le_sup'
        (f := fun xy : Fin 2 × Fin 2 ↦ 1 - ∑ z : Fin 2, min (P_id xy.1 z) (P_id xy.2 z))
        (Finset.mem_univ (0, 1)))),
    hunif_mem, le_antisymm (dobrushinCoeff_eq_sup' P_unif ▸ Finset.sup'_le _ _ fun _ _ ↦ by
        rw [Fin.sum_univ_two]; norm_num [P_unif]) (dobrushinCoeff_nonneg hunif_mem),
    hhalf_mem, ?_⟩
  rw [dobrushinCoeff_eq_sup']
  exact le_antisymm (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
      fin_cases i <;> fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [P_half])
    (le_trans (by rw [Fin.sum_univ_two]; norm_num [P_half]) (Finset.le_sup'
      (f := fun xy : Fin 2 × Fin 2 ↦ 1 - ∑ z : Fin 2, min (P_half xy.1 z) (P_half xy.2 z))
      (Finset.mem_univ (0, 1))))

/-- Concrete `Fin 2` witnesses achieving `affineKrylovDim = 1` and `affineKrylovDim = 2`. -/
theorem affineKrylovDim_fin_two_witnesses :
    affineKrylovDim (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (fun _ : Fin 2 ↦ (2 : ℝ)) = 1 ∧
      affineKrylovDim (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (![(0 : ℝ), 1]) = 2 := by
  refine ⟨(affineKrylovDim_eq_one_iff _ _ _).mpr ⟨2, by ext; simp⟩,
    le_antisymm (affineKrylovDim_le_card _ _ _) ((two_le_affineKrylovDim_iff _ _ _).mpr
      fun c hc ↦ ?_)⟩
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; norm_num at h0 h1; linarith
end Witnesses

end Matrix
