module

public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Tychonoff Quadratic-Exponential Growth Classes, Gaussian Barriers, and Time-Shift Regularity

Foundational definitions, barrier calculus, and parabolic time-shift lemmas for Tychonoff
uniqueness on `[0, T] × ℝⁿ` (`ℝⁿ = EuclideanSpace ℝ ι`):

- One-sided and two-sided quadratic-exponential growth classes `HasTychonoffUpperBoundOn` and
  `HasTychonoffGrowthOn`, together with algebraic closure, sub-horizon monotonicity, bounded and
  polynomial inclusions, forward time-shifting, and unbounded/super-quadratic witnesses.
- The accelerating Tychonoff upward-Gaussian barrier
  `Ψ(t, x) = exp (K t + μ ‖x‖² / (1 - κ t))`, its spatial and temporal derivative formulas,
  quantitative spatial-infinity domination of `M exp (A ‖x‖²)` (`A < μ`), and the strict
  non-divergence parabolic supersolution inequality `Ψ ≤ P Ψ` on short slabs `κ τ ≤ 1 / 2`.
- Forward time-shift preservation of joint continuity, time differentiability, and time-derivative
  continuity on parabolic slabs.

## Main declarations

* `TauCeti.PDE.HasTychonoffUpperBoundOn`, `TauCeti.PDE.HasTychonoffGrowthOn`,
  `TauCeti.PDE.hasTychonoffGrowthOn_iff_upper_and_neg`: one-sided and two-sided Tychonoff
  quadratic-exponential growth predicates on `[0, T] × ℝⁿ`.
* `TauCeti.PDE.tychonoffBarrier`, `TauCeti.PDE.contDiff_tychonoffBarrier`,
  `TauCeti.PDE.contDiffOn_uncurry_tychonoffBarrier`, `TauCeti.PDE.hasDerivAt_tychonoffBarrier`,
  `TauCeti.PDE.fderiv_tychonoffBarrier_apply`, `TauCeti.PDE.fderiv_fderiv_tychonoffBarrier_apply`:
  the Tychonoff Gaussian barrier and its smoothness and derivative calculus.
* `TauCeti.PDE.exists_pos_sub_mul_tychonoffBarrier_neg`,
  `TauCeti.PDE.exists_pos_sub_mul_tychonoffBarrier_add_one_neg`,
  `TauCeti.PDE.exp_mul_norm_sq_div_tychonoffBarrier_le`,
  `TauCeti.PDE.tychonoffBarrier_le_deriv_sub`: spatial-infinity domination and the strict parabolic
  supersolution inequality on short slabs.
* `TauCeti.PDE.continuousOn_uncurry_add_time`, `TauCeti.PDE.differentiableAt_add_time`,
  `TauCeti.PDE.continuousOn_deriv_add_time`: forward time-shift regularity helpers on slabs.

## References

* Roy Burson, *The Navier-Stokes Equation and Helmholtz Decomposition*, arXiv:2302.14852 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open InnerProductSpace Matrix RealInnerProductSpace Set
open scoped ContDiff

/-! ### Tychonoff quadratic-exponential growth classes -/

section Growth

variable {ι : Type*} [Fintype ι] {u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T T' : ℝ}

/-- One-sided quadratic-exponential (Tychonoff) upper bound on `[0, T] × ℝⁿ`: there exist `M ≥ 0`
and `A ≥ 0` such that `u t x ≤ M * exp (A * ‖x‖ ^ 2)` for all `t ∈ [0, T]` and `x`. -/
def HasTychonoffUpperBoundOn (u : ℝ → EuclideanSpace ℝ ι → ℝ) (T : ℝ) : Prop :=
  ∃ M ≥ 0, ∃ A ≥ 0, ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ M * Real.exp (A * ‖x‖ ^ 2)

/-- Definitional characterization of `HasTychonoffUpperBoundOn`. -/
@[grind =]
theorem hasTychonoffUpperBoundOn_iff :
    HasTychonoffUpperBoundOn u T ↔
      ∃ M ≥ 0, ∃ A ≥ 0, ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ M * Real.exp (A * ‖x‖ ^ 2) := Iff.rfl

/-- Two-sided quadratic-exponential (Tychonoff) growth on `[0, T] × ℝⁿ`: there exist `M ≥ 0` and
`A ≥ 0` such that `|u t x| ≤ M * exp (A * ‖x‖ ^ 2)` for all `t ∈ [0, T]` and `x`. -/
def HasTychonoffGrowthOn (u : ℝ → EuclideanSpace ℝ ι → ℝ) (T : ℝ) : Prop :=
  ∃ M ≥ 0, ∃ A ≥ 0, ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ M * Real.exp (A * ‖x‖ ^ 2)

/-- Definitional characterization of `HasTychonoffGrowthOn`. -/
@[grind =]
theorem hasTychonoffGrowthOn_iff :
    HasTychonoffGrowthOn u T ↔
      ∃ M ≥ 0, ∃ A ≥ 0, ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ M * Real.exp (A * ‖x‖ ^ 2) := Iff.rfl

/-- Two-sided Tychonoff growth implies the one-sided Tychonoff upper bound. -/
theorem HasTychonoffGrowthOn.hasTychonoffUpperBoundOn (hu : HasTychonoffGrowthOn u T) :
    HasTychonoffUpperBoundOn u T := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨M, hM, A, hA, fun _ ht x ↦ (le_abs_self _).trans (hub ht x)⟩

/-- Two-sided Tychonoff growth is equivalent to one-sided Tychonoff upper bounds on `u` and `-u`. -/
theorem hasTychonoffGrowthOn_iff_upper_and_neg :
    HasTychonoffGrowthOn u T ↔ HasTychonoffUpperBoundOn u T ∧ HasTychonoffUpperBoundOn (-u) T := by
  refine ⟨fun ⟨M, hM, A, hA, hub⟩ ↦ ⟨⟨M, hM, A, hA, fun _ ht x ↦ (le_abs_self _).trans (hub ht x)⟩,
    ⟨M, hM, A, hA, fun _ ht x ↦ (neg_le_abs _).trans (hub ht x)⟩⟩, ?_⟩
  rintro ⟨⟨M₁, hM₁, A₁, hA₁, h₁⟩, ⟨M₂, _, A₂, _, h₂⟩⟩
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁, max A₁ A₂, le_max_of_le_left hA₁, fun t ht x ↦ ?_⟩
  have hexp₁ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (sq_nonneg ‖x‖))
  have hexp₂ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) (sq_nonneg ‖x‖))
  have hu₁ := (h₁ ht x).trans (mul_le_mul (le_max_left M₁ M₂) hexp₁ (Real.exp_pos _).le
    (le_max_of_le_left hM₁))
  have hu₂ := (h₂ ht x).trans (mul_le_mul (le_max_right M₁ M₂) hexp₂ (Real.exp_pos _).le
    (le_max_of_le_left hM₁))
  exact abs_le.mpr ⟨by simp only [Pi.neg_apply] at hu₂; linarith, hu₁⟩

/-- `HasTychonoffUpperBoundOn` is monotone on sub-horizons `T' ≤ T`. -/
theorem HasTychonoffUpperBoundOn.mono (hu : HasTychonoffUpperBoundOn u T) (hT : T' ≤ T) :
    HasTychonoffUpperBoundOn u T' := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨M, hM, A, hA, fun _ ht x ↦ hub ⟨ht.1, ht.2.trans hT⟩ x⟩

/-- `HasTychonoffGrowthOn` is monotone on sub-horizons `T' ≤ T`. -/
theorem HasTychonoffGrowthOn.mono (hu : HasTychonoffGrowthOn u T) (hT : T' ≤ T) :
    HasTychonoffGrowthOn u T' := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨M, hM, A, hA, fun _ ht x ↦ hub ⟨ht.1, ht.2.trans hT⟩ x⟩

/-- `HasTychonoffUpperBoundOn` is closed under addition. -/
theorem HasTychonoffUpperBoundOn.add (hu : HasTychonoffUpperBoundOn u T)
    (hv : HasTychonoffUpperBoundOn v T) : HasTychonoffUpperBoundOn (u + v) T := by
  obtain ⟨M₁, hM₁, A₁, hA₁, h₁⟩ := hu
  obtain ⟨M₂, hM₂, A₂, _, h₂⟩ := hv
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, max A₁ A₂, le_max_of_le_left hA₁, fun t ht x ↦ ?_⟩
  have hexp₁ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (sq_nonneg ‖x‖))
  have hexp₂ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) (sq_nonneg ‖x‖))
  simp only [Pi.add_apply, add_mul]
  exact add_le_add ((h₁ ht x).trans (mul_le_mul_of_nonneg_left hexp₁ hM₁))
    ((h₂ ht x).trans (mul_le_mul_of_nonneg_left hexp₂ hM₂))

/-- `HasTychonoffGrowthOn` is closed under negation. -/
theorem HasTychonoffGrowthOn.neg (hu : HasTychonoffGrowthOn u T) : HasTychonoffGrowthOn (-u) T := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨M, hM, A, hA, fun _ ht x ↦ by simpa using hub ht x⟩

/-- `HasTychonoffGrowthOn` is closed under addition. -/
theorem HasTychonoffGrowthOn.add (hu : HasTychonoffGrowthOn u T) (hv : HasTychonoffGrowthOn v T) :
    HasTychonoffGrowthOn (u + v) T := by
  rw [hasTychonoffGrowthOn_iff_upper_and_neg] at hu hv ⊢
  exact ⟨hu.1.add hv.1, neg_add u v ▸ hu.2.add hv.2⟩

/-- `HasTychonoffGrowthOn` is closed under subtraction. -/
theorem HasTychonoffGrowthOn.sub (hu : HasTychonoffGrowthOn u T) (hv : HasTychonoffGrowthOn v T) :
    HasTychonoffGrowthOn (u - v) T := sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Nonnegative constant multiplication preserves `HasTychonoffUpperBoundOn`. -/
theorem HasTychonoffUpperBoundOn.const_mul_of_nonneg {c : ℝ} (hu : HasTychonoffUpperBoundOn u T)
    (hc : 0 ≤ c) : HasTychonoffUpperBoundOn (fun t x ↦ c * u t x) T := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨c * M, mul_nonneg hc hM, A, hA, fun t ht x ↦
    mul_assoc c M _ ▸ mul_le_mul_of_nonneg_left (hub ht x) hc⟩

/-- Nonnegative scalar multiplication preserves `HasTychonoffUpperBoundOn`. -/
theorem HasTychonoffUpperBoundOn.smul_of_nonneg {c : ℝ} (hu : HasTychonoffUpperBoundOn u T)
    (hc : 0 ≤ c) : HasTychonoffUpperBoundOn (c • u) T := hu.const_mul_of_nonneg hc

/-- Multiplication by any real constant preserves `HasTychonoffGrowthOn`. -/
theorem HasTychonoffGrowthOn.const_mul (hu : HasTychonoffGrowthOn u T) (c : ℝ) :
    HasTychonoffGrowthOn (fun t x ↦ c * u t x) T := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, A, hA, fun t ht x ↦ by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hub ht x) (abs_nonneg c)⟩

/-- Scalar multiplication by any real constant preserves `HasTychonoffGrowthOn`. -/
theorem HasTychonoffGrowthOn.smul (hu : HasTychonoffGrowthOn u T) (c : ℝ) :
    HasTychonoffGrowthOn (c • u) T := hu.const_mul c

/-- Any function bounded above on `[0, T] × ℝⁿ` satisfies `HasTychonoffUpperBoundOn` (`A = 0`). -/
theorem hasTychonoffUpperBoundOn_of_bddAbove
    (h : BddAbove (Function.uncurry u '' (Icc 0 T ×ˢ univ))) : HasTychonoffUpperBoundOn u T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B 0, le_max_right B 0, 0, le_rfl, fun t ht x ↦ ?_⟩
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact (hB ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left B 0)

/-- Any function bounded on `[0, T] × ℝⁿ` satisfies `HasTychonoffGrowthOn` (`A = 0`). -/
theorem hasTychonoffGrowthOn_of_isBounded
    (h : Bornology.IsBounded (Function.uncurry u '' (Icc 0 T ×ˢ univ))) :
    HasTychonoffGrowthOn u T := by
  rw [isBounded_iff_forall_norm_le] at h
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right C 0, 0, le_rfl, fun t ht x ↦ ?_⟩
  simp only [zero_mul, Real.exp_zero, mul_one]
  exact (Real.norm_eq_abs (u t x) ▸ hC (u t x) ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans
    (le_max_left C 0)

/-- Every spatial polynomial profile `‖x‖ ^ k` satisfies `HasTychonoffGrowthOn`. -/
theorem hasTychonoffGrowthOn_norm_pow (k : ℕ) (T : ℝ) :
    HasTychonoffGrowthOn (fun _ (x : EuclideanSpace ℝ ι) ↦ ‖x‖ ^ k) T := by
  refine ⟨1, zero_le_one, k, Nat.cast_nonneg k, fun _ _ x ↦ ?_⟩
  rw [abs_of_nonneg (pow_nonneg (norm_nonneg x) k), one_mul]
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact (pow_le_one₀ (norm_nonneg x) hx).trans (Real.one_le_exp (by positivity))
  · have hexp : ‖x‖ ≤ Real.exp (‖x‖ ^ 2) := by nlinarith [Real.add_one_le_exp (‖x‖ ^ 2)]
    exact (pow_le_pow_left₀ (norm_nonneg x) hexp k).trans_eq (Real.exp_natCast_mul k (‖x‖ ^ 2)).symm

/-- Forward time-shifting by `t₀ ≥ 0` preserves `HasTychonoffUpperBoundOn` when `t₀ + τ ≤ T`. -/
theorem HasTychonoffUpperBoundOn.comp_add_time {t₀ τ : ℝ} (hu : HasTychonoffUpperBoundOn u T)
    (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T) : HasTychonoffUpperBoundOn (fun t x ↦ u (t + t₀) x) τ := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨M, hM, A, hA, fun t ht x ↦ hub ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩

/-- Forward time-shifting by `t₀ ≥ 0` preserves `HasTychonoffGrowthOn` when `t₀ + τ ≤ T`. -/
theorem HasTychonoffGrowthOn.comp_add_time {t₀ τ : ℝ} (hu : HasTychonoffGrowthOn u T)
    (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T) : HasTychonoffGrowthOn (fun t x ↦ u (t + t₀) x) τ := by
  obtain ⟨M, hM, A, hA, hub⟩ := hu
  exact ⟨M, hM, A, hA, fun t ht x ↦ hub ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩

/-- The quadratic exponential `exp (‖x‖ ^ 2)` satisfies `HasTychonoffGrowthOn` on every horizon. -/
theorem hasTychonoffGrowthOn_exp_norm_sq (T : ℝ) :
    HasTychonoffGrowthOn (fun _ (x : EuclideanSpace ℝ ι) ↦ Real.exp (‖x‖ ^ 2)) T :=
  ⟨1, zero_le_one, 1, zero_le_one, fun _ _ x ↦ by
    rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul]⟩

/-- In positive spatial dimension, `exp (‖x‖ ^ 2)` is not bounded on `[0, T] × ℝⁿ` (`0 ≤ T`). -/
theorem not_isBounded_exp_norm_sq [Nonempty ι] (hT : 0 ≤ T) :
    ¬ Bornology.IsBounded (Function.uncurry (fun _ (x : EuclideanSpace ℝ ι) ↦ Real.exp (‖x‖ ^ 2)) ''
      (Icc 0 T ×ˢ univ)) := by
  rw [isBounded_iff_bddBelow_bddAbove]
  rintro ⟨_, B, hB⟩
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ ι) zero_le_one
  set r : ℝ := max B 0 + 1
  have hr : 1 ≤ r := by simp only [r]; linarith [le_max_right B 0]
  have hle : Real.exp (‖r • e‖ ^ 2) ≤ B := hB ⟨(0, r • e), ⟨⟨le_rfl, hT⟩, mem_univ _⟩, rfl⟩
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)] at hle
  nlinarith [Real.add_one_le_exp (r ^ 2), le_max_left B 0]

/-- Super-quadratic growth `exp (‖x‖ ^ 4)` fails `HasTychonoffUpperBoundOn` on `[0, T] × ℝⁿ`
(`0 ≤ T`) in positive spatial dimension. -/
theorem not_hasTychonoffUpperBoundOn_exp_norm_pow_four [Nonempty ι] (hT : 0 ≤ T) :
    ¬ HasTychonoffUpperBoundOn (fun _ (x : EuclideanSpace ℝ ι) ↦ Real.exp (‖x‖ ^ 4)) T := by
  rintro ⟨M, hM, A, hA, hub⟩
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ ι) zero_le_one
  set r : ℝ := A + M + 2
  have hr : 0 ≤ r := by positivity
  have hle : Real.exp (‖r • e‖ ^ 4) ≤ M * Real.exp (A * ‖r • e‖ ^ 2) := hub ⟨le_rfl, hT⟩ (r • e)
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr] at hle
  have hMr : M ≤ Real.exp r := by simp only [r] at *; linarith [Real.add_one_le_exp r]
  have hpow : r ^ 4 ≤ r + A * r ^ 2 := Real.exp_le_exp.mp
    (hle.trans (Real.exp_add r (A * r ^ 2) ▸ mul_le_mul_of_nonneg_right hMr (Real.exp_pos _).le))
  have hr2 : 2 ≤ r := by simp only [r]; linarith
  have h3 : (A + 2) * r ^ 2 ≤ r ^ 3 :=
    (mul_le_mul_of_nonneg_right (by simp only [r]; linarith : A + 2 ≤ r) (sq_nonneg r)).trans_eq
      (by ring)
  have h4 : r ^ 3 ≤ r ^ 4 :=
    (le_mul_of_one_le_left (pow_nonneg hr 3) (by linarith : 1 ≤ r)).trans_eq (by ring)
  nlinarith [sq_nonneg (r - 1)]

/-- On `[Nontrivial ι]` and `0 ≤ T`, there exists an unbounded function satisfying
`HasTychonoffGrowthOn`. -/
theorem exists_hasTychonoffGrowthOn_and_not_isBounded [Nontrivial ι] (hT : 0 ≤ T) :
    ∃ u : ℝ → EuclideanSpace ℝ ι → ℝ, HasTychonoffGrowthOn u T ∧
      ¬ Bornology.IsBounded (Function.uncurry u '' (Icc 0 T ×ˢ univ)) :=
  ⟨fun _ x ↦ Real.exp (‖x‖ ^ 2), hasTychonoffGrowthOn_exp_norm_sq T, not_isBounded_exp_norm_sq hT⟩

/-- On `[Nontrivial ι]` and `0 ≤ T`, there exists a smooth profile failing
`HasTychonoffUpperBoundOn`. -/
theorem exists_not_hasTychonoffUpperBoundOn [Nontrivial ι] (hT : 0 ≤ T) :
    ∃ u : ℝ → EuclideanSpace ℝ ι → ℝ, ¬ HasTychonoffUpperBoundOn u T :=
  ⟨fun _ x ↦ Real.exp (‖x‖ ^ 4), not_hasTychonoffUpperBoundOn_exp_norm_pow_four hT⟩

/-- On `[Nontrivial ι]` and `0 ≤ T`, there exists a smooth profile failing
`HasTychonoffGrowthOn`. -/
theorem exists_not_hasTychonoffGrowthOn [Nontrivial ι] (hT : 0 ≤ T) :
    ∃ u : ℝ → EuclideanSpace ℝ ι → ℝ, ¬ HasTychonoffGrowthOn u T :=
  ⟨fun _ x ↦ Real.exp (‖x‖ ^ 4), fun h ↦
    not_hasTychonoffUpperBoundOn_exp_norm_pow_four hT h.hasTychonoffUpperBoundOn⟩

end Growth

/-! ### The accelerating Tychonoff Gaussian barrier -/

section BarrierCalculus

variable {ι : Type*} [Fintype ι]

/-- The Tychonoff upward-Gaussian barrier `exp (K * t + μ * ‖x‖ ^ 2 / (1 - κ * t))`. -/
def tychonoffBarrier (K μ κ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (K * t + μ * ‖x‖ ^ 2 / (1 - κ * t))

/-- Definitional formula for `tychonoffBarrier`. -/
theorem tychonoffBarrier_def (K μ κ t : ℝ) (x : EuclideanSpace ℝ ι) :
    tychonoffBarrier K μ κ t x = Real.exp (K * t + μ * ‖x‖ ^ 2 / (1 - κ * t)) := by rfl

/-- At initial time `t = 0`, `tychonoffBarrier K μ κ 0 x` reduces to `exp (μ * ‖x‖ ^ 2)`. -/
@[simp, grind =]
theorem tychonoffBarrier_zero (K μ κ : ℝ) (x : EuclideanSpace ℝ ι) :
    tychonoffBarrier K μ κ 0 x = Real.exp (μ * ‖x‖ ^ 2) := by simp [tychonoffBarrier_def]

/-- At the spatial origin `x = 0`, `tychonoffBarrier K μ κ t 0` reduces to `exp (K * t)`. -/
@[simp, grind =]
theorem tychonoffBarrier_origin (K μ κ t : ℝ) :
    tychonoffBarrier K μ κ t (0 : EuclideanSpace ℝ ι) = Real.exp (K * t) := by
  simp [tychonoffBarrier_def]

/-- `tychonoffBarrier` is radially even in the spatial variable: `Ψ(t, -x) = Ψ(t, x)`. -/
@[simp, grind =]
theorem tychonoffBarrier_neg (K μ κ t : ℝ) (x : EuclideanSpace ℝ ι) :
    tychonoffBarrier K μ κ t (-x) = tychonoffBarrier K μ κ t x := by simp [tychonoffBarrier_def]

/-- `tychonoffBarrier` is strictly positive everywhere. -/
theorem tychonoffBarrier_pos (K μ κ t : ℝ) (x : EuclideanSpace ℝ ι) :
    0 < tychonoffBarrier K μ κ t x := Real.exp_pos _

/-- `tychonoffBarrier K μ κ t` is `C^k` (for any `k`, including `2` and `∞`) in `x`. -/
theorem contDiff_tychonoffBarrier (K μ κ t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (tychonoffBarrier (ι := ι) K μ κ t) :=
  (contDiff_const.add
    (((contDiff_const.mul (contDiff_norm_sq (E := EuclideanSpace ℝ ι) ℝ)).div_const _))).exp

/-- `tychonoffBarrier K μ κ t` is `C²` in space for every `t`. -/
theorem contDiff_two_tychonoffBarrier (K μ κ t : ℝ) :
    ContDiff ℝ 2 (tychonoffBarrier (ι := ι) K μ κ t) := contDiff_tychonoffBarrier K μ κ t

/-- `tychonoffBarrier` is jointly `C^k` (including `C^∞`) in space and time on `s ×ˢ univ`
whenever `1 - κ * t ≠ 0` on `s`. -/
theorem contDiffOn_uncurry_tychonoffBarrier {s : Set ℝ} (K μ κ : ℝ)
    (hs : ∀ t ∈ s, 1 - κ * t ≠ 0) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (Function.uncurry (tychonoffBarrier (ι := ι) K μ κ)) (s ×ˢ univ) := by
  have hnorm : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ ι ↦ ‖p.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have h1 : ContDiffOn ℝ k (fun p : ℝ × EuclideanSpace ℝ ι ↦ K * p.1) (s ×ˢ univ) :=
    (contDiff_const.mul contDiff_fst).contDiffOn
  have h2 : ContDiffOn ℝ k
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ μ * ‖p.2‖ ^ 2 / (1 - κ * p.1)) (s ×ˢ univ) :=
    ((contDiff_const.mul hnorm).contDiffOn).div
      (contDiff_const.sub (contDiff_const.mul contDiff_fst)).contDiffOn fun p hp ↦ hs p.1 hp.1
  exact ((h1.add h2).exp).congr fun p _ ↦ tychonoffBarrier_def K μ κ p.1 p.2

/-- `tychonoffBarrier` is jointly continuous on `s ×ˢ univ` whenever `1 - κ * t ≠ 0` on `s`. -/
theorem continuousOn_uncurry_tychonoffBarrier {s : Set ℝ} (K μ κ : ℝ)
    (hs : ∀ t ∈ s, 1 - κ * t ≠ 0) :
    ContinuousOn (Function.uncurry (tychonoffBarrier (ι := ι) K μ κ)) (s ×ˢ univ) :=
  (contDiffOn_uncurry_tychonoffBarrier K μ κ hs (k := 0)).continuousOn

/-- Time derivative of `tychonoffBarrier` at any `t` with `1 - κ * t ≠ 0`. -/
theorem hasDerivAt_tychonoffBarrier {K μ κ t : ℝ} (ht : 1 - κ * t ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ tychonoffBarrier K μ κ s x)
      ((K + μ * κ * ‖x‖ ^ 2 / (1 - κ * t) ^ 2) * tychonoffBarrier K μ κ t x) t := by
  have hsub : HasDerivAt (fun s ↦ 1 - κ * s) (-κ) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).const_mul κ)).congr_deriv (by ring)
  have hinv : HasDerivAt (fun s ↦ (1 - κ * s)⁻¹) (κ / (1 - κ * t) ^ 2) t :=
    (hsub.fun_inv ht).congr_deriv (by ring)
  have hlin : HasDerivAt (fun s ↦ K * s + μ * ‖x‖ ^ 2 * (1 - κ * s)⁻¹)
      (K + μ * κ * ‖x‖ ^ 2 / (1 - κ * t) ^ 2) t :=
    (((hasDerivAt_id t).const_mul K).fun_add (hinv.const_mul (μ * ‖x‖ ^ 2))).congr_deriv (by ring)
  have hfun : (fun s ↦ tychonoffBarrier K μ κ s x) =
      fun s ↦ Real.exp (K * s + μ * ‖x‖ ^ 2 * (1 - κ * s)⁻¹) :=
    funext fun s ↦ by simp [tychonoffBarrier_def, div_eq_mul_inv]
  rw [hfun]
  refine hlin.exp.congr_deriv ?_
  rw [tychonoffBarrier_def]
  simp only [div_eq_mul_inv]; ring

/-- Explicit time `deriv` of `tychonoffBarrier` when `1 - κ * t ≠ 0`. -/
theorem deriv_tychonoffBarrier {K μ κ t : ℝ} (ht : 1 - κ * t ≠ 0) (x : EuclideanSpace ℝ ι) :
    deriv (fun s ↦ tychonoffBarrier K μ κ s x) t =
      (K + μ * κ * ‖x‖ ^ 2 / (1 - κ * t) ^ 2) * tychonoffBarrier K μ κ t x :=
  (hasDerivAt_tychonoffBarrier ht x).deriv

private theorem tychonoffBarrier_eq_exp_mul_exp (K μ κ t : ℝ) :
    tychonoffBarrier (ι := ι) K μ κ t = fun z : EuclideanSpace ℝ ι ↦
      Real.exp (K * t) * Real.exp (-(-(μ / (1 - κ * t))) * ‖z - 0‖ ^ 2) := by
  funext z; rw [tychonoffBarrier_def, ← Real.exp_add, sub_zero]; congr 1; ring

/-- Spatial Fréchet derivative of `tychonoffBarrier K μ κ t` at `x`. -/
theorem hasFDerivAt_tychonoffBarrier (K μ κ t : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (tychonoffBarrier K μ κ t)
      ((2 * μ / (1 - κ * t) * tychonoffBarrier K μ κ t x) • innerSL ℝ x) x := by
  rw [tychonoffBarrier_eq_exp_mul_exp]
  refine ((TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq
    (-(μ / (1 - κ * t))) 0 x).const_mul (Real.exp (K * t))).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sub_zero]; ring

/-- Directional spatial derivative formula for `tychonoffBarrier`. -/
theorem fderiv_tychonoffBarrier_apply (K μ κ t : ℝ) (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (tychonoffBarrier K μ κ t) x v =
      2 * μ / (1 - κ * t) * ⟪x, v⟫ * tychonoffBarrier K μ κ t x := by
  rw [(hasFDerivAt_tychonoffBarrier K μ κ t x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

/-- Spatial Hessian (second Fréchet derivative) formula for `tychonoffBarrier`. -/
theorem fderiv_fderiv_tychonoffBarrier_apply (K μ κ t : ℝ) (x v w : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (tychonoffBarrier K μ κ t)) x v w =
      (4 * μ ^ 2 / (1 - κ * t) ^ 2 * ⟪x, v⟫ * ⟪x, w⟫ + 2 * μ / (1 - κ * t) * ⟪v, w⟫) *
        tychonoffBarrier K μ κ t x := by
  have hfun : tychonoffBarrier (ι := ι) K μ κ t =
      Real.exp (K * t) • fun z ↦ Real.exp (-(-(μ / (1 - κ * t))) * ‖z - 0‖ ^ 2) :=
    tychonoffBarrier_eq_exp_mul_exp K μ κ t
  rw [hfun, fderiv_fderiv_const_smul]
  simp only [smul_apply, smul_eq_mul, Pi.smul_apply]
  rw [TauCeti.fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply, sub_zero]
  simp only [neg_sq, neg_neg, div_pow]; ring

/-- **Spatial-infinity domination by `tychonoffBarrier`.** If `u t x ≤ M * exp (A * ‖x‖ ^ 2)` on
`[0, τ]` with `0 ≤ M`, `0 ≤ A < μ`, `0 ≤ κ`, and `κ * τ < 1`, then for every `ε > 0` there exists
`R > 0` outside which `u - ε * tychonoffBarrier K μ κ < 0` on `[0, τ]`. -/
theorem exists_pos_sub_mul_tychonoffBarrier_neg {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {M A K μ κ τ ε : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hAμ : A < μ) (hκ : 0 ≤ κ)
    (hτ : κ * τ < 1) (hε : 0 < ε)
    (hu : ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ x, u t x ≤ M * Real.exp (A * ‖x‖ ^ 2)) :
    ∃ R > 0, ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ x, R ≤ ‖x‖ →
      u t x - ε * tychonoffBarrier K μ κ t x < 0 := by
  have hμA : 0 < μ - A := sub_pos.mpr hAμ
  have hμ : 0 < μ := hA.trans_lt hAμ
  set δ : ℝ := ε * Real.exp (-(|K| * |τ|))
  have hδ : 0 < δ := mul_pos hε (Real.exp_pos _)
  set R : ℝ := M / δ / (μ - A) + 1
  have hR₁ : 1 ≤ R := by linarith [show 0 ≤ M / δ / (μ - A) by positivity]
  refine ⟨R, by positivity, fun t ht x hx ↦ ?_⟩
  have hθ_pos : 0 < 1 - κ * t := by linarith [mul_le_mul_of_nonneg_left ht.2 hκ]
  have hθ_le : 1 - κ * t ≤ 1 := by linarith [mul_nonneg hκ ht.1]
  have hq : μ * ‖x‖ ^ 2 ≤ μ * ‖x‖ ^ 2 / (1 - κ * t) :=
    (div_one (μ * ‖x‖ ^ 2)).symm.trans_le
      (div_le_div_of_nonneg_left (by positivity) hθ_pos hθ_le)
  have hKt : -(|K| * |τ|) ≤ K * t := by
    have habs : |K * t| ≤ |K| * |τ| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self τ)) (abs_nonneg K)
    linarith [(abs_le.mp habs).1]
  have hbar : δ * Real.exp ((μ - A) * ‖x‖ ^ 2) * Real.exp (A * ‖x‖ ^ 2) ≤
      ε * tychonoffBarrier K μ κ t x := by
    rw [show δ * Real.exp ((μ - A) * ‖x‖ ^ 2) * Real.exp (A * ‖x‖ ^ 2) =
      ε * Real.exp (-(|K| * |τ|) + μ * ‖x‖ ^ 2) by
      simp only [δ, mul_assoc, ← Real.exp_add]; congr 2; ring, tychonoffBarrier_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add hKt hq)) hε.le
  have hx₁ : 1 ≤ ‖x‖ := hR₁.trans hx
  have h1 : M / δ / (μ - A) < ‖x‖ ^ 2 :=
    (show M / δ / (μ - A) < R by simp only [R]; linarith).trans_le (hx.trans (by nlinarith))
  have h2 : M / δ < (μ - A) * ‖x‖ ^ 2 := by rwa [div_lt_iff₀ hμA, mul_comm] at h1
  have h3 : M / δ < Real.exp ((μ - A) * ‖x‖ ^ 2) :=
    h2.trans_le (by linarith [Real.add_one_le_exp ((μ - A) * ‖x‖ ^ 2)])
  have hMlt : M < δ * Real.exp ((μ - A) * ‖x‖ ^ 2) := by rwa [div_lt_iff₀ hδ, mul_comm] at h3
  linarith [(hu ht x).trans_lt (mul_lt_mul_of_pos_right hMlt (Real.exp_pos _))]

/-- Spatial-infinity domination specialized to `μ = A + 1` and short slabs `κ * τ ≤ 1 / 2`. -/
theorem exists_pos_sub_mul_tychonoffBarrier_add_one_neg {u : ℝ → EuclideanSpace ℝ ι → ℝ}
    {M A K μ κ τ ε : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hμ : μ = A + 1) (hκ : 0 ≤ κ)
    (hτ : κ * τ ≤ 1 / 2) (hε : 0 < ε)
    (hu : ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ x, u t x ≤ M * Real.exp (A * ‖x‖ ^ 2)) :
    ∃ R > 0, ∀ ⦃t⦄, t ∈ Icc 0 τ → ∀ x, R ≤ ‖x‖ →
      u t x - ε * tychonoffBarrier K μ κ t x < 0 :=
  exists_pos_sub_mul_tychonoffBarrier_neg hM hA (by linarith) hκ (by linarith) hε hu

/-- **Quantitative Gaussian ratio domination by `tychonoffBarrier` (`μ = A + 1`).** For `0 ≤ A`,
`0 ≤ K`, `0 ≤ κ`, `κ * τ < 1`, and every `t ∈ [0, τ]` and `x : EuclideanSpace ℝ ι`,
`exp (A * ‖x‖ ^ 2) / tychonoffBarrier K (A + 1) κ t x ≤ exp (-‖x‖ ^ 2)`. -/
theorem exp_mul_norm_sq_div_tychonoffBarrier_le {A K κ τ t : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hτ : κ * τ < 1)
    (ht : t ∈ Icc 0 τ) (x : EuclideanSpace ℝ ι) :
    Real.exp (A * ‖x‖ ^ 2) / tychonoffBarrier K (A + 1) κ t x ≤ Real.exp (-‖x‖ ^ 2) := by
  have hθ_pos : 0 < 1 - κ * t := by linarith [mul_le_mul_of_nonneg_left ht.2 hκ]
  have hθ_le : 1 - κ * t ≤ 1 := by linarith [mul_nonneg hκ ht.1]
  have hq : (A + 1) * ‖x‖ ^ 2 ≤ (A + 1) * ‖x‖ ^ 2 / (1 - κ * t) :=
    (div_one ((A + 1) * ‖x‖ ^ 2)).symm.trans_le
      (div_le_div_of_nonneg_left (by positivity) hθ_pos hθ_le)
  have hKt : 0 ≤ K * t := mul_nonneg hK ht.1
  rw [tychonoffBarrier_def, ← Real.exp_sub]
  exact Real.exp_le_exp.mpr (by linarith)

end BarrierCalculus

section BarrierSupersolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2` for all `ξ`, then `A.trace ≤ card ι * max Lam 0`. -/
theorem trace_le_card_mul_max_of_toQuadraticForm'_le {A : Matrix ι ι ℝ} {Lam : ℝ}
    (hLam : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    A.trace ≤ (Fintype.card ι : ℝ) * max Lam 0 := by
  have hdiag (i : ι) : A i i ≤ max Lam 0 := by
    have h1 := hLam (EuclideanSpace.single i 1)
    have hq : A.toQuadraticForm' (EuclideanSpace.single i 1) = A i i := by
      simp [toQuadraticForm'_apply, dotProduct, mulVec, Pi.single_apply]
    have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by simp
    rw [hq, hn, mul_one] at h1; exact h1.trans (le_max_left Lam 0)
  exact (Finset.sum_le_sum fun i _ ↦ hdiag i).trans_eq (by simp)

/-- **Strict parabolic supersolution inequality for `tychonoffBarrier`.** On `t ∈ (0, τ)` with
`κ * τ ≤ 1 / 2`, `0 < μ`, `κ = 4 * max Lam 0 * μ + 3 * max β 0 + 1`, and
`K = 4 * card ι * max Lam 0 * μ + 2 * μ * max β 0 + 1`, `Ψ = tychonoffBarrier K μ κ` satisfies
`Ψ ≤ P Ψ` whenever `ξᵀ a(t, x) ξ ≤ Lam * ‖ξ‖ ^ 2`, `‖b(t, x)‖ ≤ β * (1 + ‖x‖)`, and `c ≤ 0`. -/
theorem tychonoffBarrier_le_deriv_sub
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
    {K μ κ τ Lam β t : ℝ} {x : EuclideanSpace ℝ ι} (hμ : 0 < μ)
    (hκ : κ = 4 * max Lam 0 * μ + 3 * max β 0 + 1)
    (hK : K = 4 * (Fintype.card ι : ℝ) * max Lam 0 * μ + 2 * μ * max β 0 + 1)
    (hτ : κ * τ ≤ 1 / 2) (ht : t ∈ Ioo 0 τ)
    (hLam : ∀ ξ : EuclideanSpace ℝ ι, (a t x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2)
    (hb : ‖b t x‖ ≤ β * (1 + ‖x‖)) (hc : c t x ≤ 0) :
    tychonoffBarrier K μ κ t x ≤
      deriv (fun s ↦ tychonoffBarrier K μ κ s x) t -
        (∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (tychonoffBarrier K μ κ t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ (tychonoffBarrier K μ κ t) x (b t x) +
          c t x * tychonoffBarrier K μ κ t x) := by
  set L : ℝ := max Lam 0
  set B : ℝ := max β 0
  set θ : ℝ := 1 - κ * t
  set q : ℝ := ‖x‖
  set Ψ : ℝ := tychonoffBarrier K μ κ t x
  have hL : 0 ≤ L := le_max_right Lam 0
  have hB : 0 ≤ B := le_max_right β 0
  have hκ_pos : 0 < κ := by rw [hκ]; positivity
  have hθ_half : 1 / 2 ≤ θ := by simp only [θ]; linarith [mul_lt_mul_of_pos_left ht.2 hκ_pos]
  have hθ_pos : 0 < θ := by linarith
  have hθ_le_one : θ ≤ 1 := by simp only [θ]; linarith [mul_pos hκ_pos ht.1]
  have hΨ_pos : 0 < Ψ := tychonoffBarrier_pos K μ κ t x
  have hprin_eq : ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (tychonoffBarrier K μ κ t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (4 * μ ^ 2 / θ ^ 2 * (a t x).toQuadraticForm' x + 2 * μ / θ * (a t x).trace) * Ψ := by
    simp only [fderiv_fderiv_tychonoffBarrier_apply, Ψ, θ, EuclideanSpace.inner_single_right,
      one_mul, conj_trivial]
    have h1 : ∑ i, ∑ j, a t x i j * ((4 * μ ^ 2 / θ ^ 2 * x i * x j +
        2 * μ / θ * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) j) * Ψ) =
        (4 * μ ^ 2 / θ ^ 2) * Ψ * (∑ i, ∑ j, a t x i j * (x i * x j)) +
        (2 * μ / θ) * Ψ * ∑ i, ∑ j, a t x i j *
          (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) j := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hquad : ∑ i, ∑ j, a t x i j * (x i * x j) = (a t x).toQuadraticForm' x := by
      simp only [toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hquad, show ∑ i, ∑ j, a t x i j *
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ ι) j = (a t x).trace by
      simp [Matrix.trace]]; ring
  have hquad_le : (a t x).toQuadraticForm' x ≤ L * q ^ 2 :=
    (hLam x).trans (mul_le_mul_of_nonneg_right (le_max_left Lam 0) (sq_nonneg q))
  have htr_le : 2 * μ / θ * (a t x).trace ≤ 4 * (Fintype.card ι : ℝ) * L * μ := by
    have htr0 := trace_le_card_mul_max_of_toQuadraticForm'_le hLam
    have hinv : θ⁻¹ ≤ 2 := (inv_le_comm₀ hθ_pos two_pos).mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left htr0 (by positivity)).trans ?_
    rw [div_eq_mul_inv]
    have hc0 : 0 ≤ 2 * μ * ((Fintype.card ι : ℝ) * L) := by positivity
    linarith [mul_le_mul_of_nonneg_left hinv hc0,
      show 2 * μ * ((Fintype.card ι : ℝ) * L) * 2 = 4 * (Fintype.card ι : ℝ) * L * μ by ring,
      show 2 * μ * θ⁻¹ * ((Fintype.card ι : ℝ) * L) =
        2 * μ * ((Fintype.card ι : ℝ) * L) * θ⁻¹ by ring]
  have hprin_le : 4 * μ ^ 2 / θ ^ 2 * (a t x).toQuadraticForm' x + 2 * μ / θ * (a t x).trace ≤
      4 * L * μ ^ 2 * q ^ 2 / θ ^ 2 + 4 * (Fintype.card ι : ℝ) * L * μ :=
    add_le_add ((mul_le_mul_of_nonneg_left hquad_le (by positivity)).trans_eq (by ring)) htr_le
  have hdrift_le : 2 * μ / θ * ⟪x, b t x⟫ ≤ 2 * μ * B + 3 * B * μ * q ^ 2 / θ ^ 2 := by
    have hb' : ‖b t x‖ ≤ B * (1 + q) :=
      hb.trans (mul_le_mul_of_nonneg_right (le_max_left β 0) (by positivity))
    have hin : ⟪x, b t x⟫ ≤ B * (q + q ^ 2) := by
      linarith [(real_inner_le_norm x (b t x)).trans
        (mul_le_mul_of_nonneg_left hb' (norm_nonneg x)),
        show q * (B * (1 + q)) = B * (q + q ^ 2) by ring]
    have hpoly : 2 * θ * (q + q ^ 2) ≤ 2 * θ ^ 2 + 3 * q ^ 2 := by
      have : 0 ≤ 1 - θ := by linarith
      linarith [show 0 ≤ (θ - q) ^ 2 + θ ^ 2 + 2 * (1 - θ) * q ^ 2 by positivity]
    have hdiv : 2 * (q + q ^ 2) / θ ≤ 2 + 3 * q ^ 2 / θ ^ 2 := by
      rw [div_le_iff₀ hθ_pos,
        show (2 + 3 * q ^ 2 / θ ^ 2) * θ = (2 * θ ^ 2 + 3 * q ^ 2) / θ by field_simp,
        le_div_iff₀ hθ_pos]; linarith
    calc 2 * μ / θ * ⟪x, b t x⟫
        ≤ 2 * μ / θ * (B * (q + q ^ 2)) := mul_le_mul_of_nonneg_left hin (by positivity)
      _ = μ * B * (2 * (q + q ^ 2) / θ) := by ring
      _ ≤ μ * B * (2 + 3 * q ^ 2 / θ ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * μ * B + 3 * B * μ * q ^ 2 / θ ^ 2 := by ring
  have hcΨ : c t x * Ψ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hΨ_pos.le
  rw [deriv_tychonoffBarrier hθ_pos.ne' x, hprin_eq, fderiv_tychonoffBarrier_apply]
  change Ψ ≤ (K + μ * κ * q ^ 2 / θ ^ 2) * Ψ -
    ((4 * μ ^ 2 / θ ^ 2 * (a t x).toQuadraticForm' x + 2 * μ / θ * (a t x).trace) * Ψ +
      2 * μ / θ * ⟪x, b t x⟫ * Ψ + c t x * Ψ)
  have hsum_coeff : (4 * μ ^ 2 / θ ^ 2 * (a t x).toQuadraticForm' x + 2 * μ / θ * (a t x).trace) +
      2 * μ / θ * ⟪x, b t x⟫ ≤ (K - 1) + μ * (κ - 1) * q ^ 2 / θ ^ 2 :=
    (add_le_add hprin_le hdrift_le).trans_eq (by rw [hK, hκ]; simp only [L, B]; ring)
  have hmul := mul_le_mul_of_nonneg_right hsum_coeff hΨ_pos.le
  have hpos_rem : 0 ≤ (μ * q ^ 2 / θ ^ 2) * Ψ := by positivity
  linarith [show ((4 * μ ^ 2 / θ ^ 2 * (a t x).toQuadraticForm' x +
      2 * μ / θ * (a t x).trace) + 2 * μ / θ * ⟪x, b t x⟫) * Ψ =
    (4 * μ ^ 2 / θ ^ 2 * (a t x).toQuadraticForm' x + 2 * μ / θ * (a t x).trace) * Ψ +
      2 * μ / θ * ⟪x, b t x⟫ * Ψ by ring,
    show ((K - 1) + μ * (κ - 1) * q ^ 2 / θ ^ 2) * Ψ =
      (K + μ * κ * q ^ 2 / θ ^ 2) * Ψ - Ψ - (μ * q ^ 2 / θ ^ 2) * Ψ by ring]

end BarrierSupersolution

/-! ### Time-shift regularity on parabolic slabs -/

section TimeShift

/-- Forward time-shifting by `t₀ ≥ 0` preserves joint continuity of `Function.uncurry u` from
`[0, T] × E` to `[0, τ] × E` whenever `t₀ + τ ≤ T`. -/
theorem continuousOn_uncurry_add_time {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {u : ℝ → E → F} {T t₀ τ : ℝ} (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T) :
    ContinuousOn (Function.uncurry fun t x ↦ u (t + t₀) x) (Icc 0 τ ×ˢ univ) := by
  have hmap : Continuous fun p : ℝ × E ↦ (p.1 + t₀, p.2) :=
    Continuous.prodMk (continuous_fst.add continuous_const) continuous_snd
  exact hcont.comp hmap.continuousOn fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩

/-- Forward time-shifting by `t₀ ≥ 0` preserves time differentiability from `(0, T) × E` to
`(0, τ) × E` whenever `t₀ + τ ≤ T`. -/
theorem differentiableAt_add_time {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → E → F} {T t₀ τ : ℝ}
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T) ⦃t : ℝ⦄ (ht : t ∈ Ioo 0 τ) (x : E) :
    DifferentiableAt ℝ (fun s ↦ u (s + t₀) x) t := by
  have ht' : t + t₀ ∈ Ioo 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact DifferentiableAt.comp (g := fun s ↦ u s x) (f := fun s ↦ s + t₀) t (hdiff ht' x)
    (by fun_prop)

/-- Forward time-shifting by `t₀ ≥ 0` preserves joint continuity of the time derivative
`(t, x) ↦ deriv (fun s ↦ u s x) t` from `(0, T) × E` to `(0, τ) × E` whenever `t₀ + τ ≤ T`. -/
theorem continuousOn_deriv_add_time {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : ℝ → E → F} {T t₀ τ : ℝ}
    (hdcont : ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u s p.2) p.1) (Ioo 0 T ×ˢ univ))
    (ht₀ : 0 ≤ t₀) (hτ : t₀ + τ ≤ T) :
    ContinuousOn (fun p : ℝ × E ↦ deriv (fun s ↦ u (s + t₀) p.2) p.1) (Ioo 0 τ ×ˢ univ) := by
  have hmap : Continuous fun p : ℝ × E ↦ (p.1 + t₀, p.2) :=
    Continuous.prodMk (continuous_fst.add continuous_const) continuous_snd
  refine (hdcont.comp hmap.continuousOn fun p hp ↦
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩).congr fun p _ ↦ ?_
  exact deriv_comp_add_const (fun s ↦ u s p.2) t₀ p.1

end TimeShift

end PDE

end TauCeti

end
