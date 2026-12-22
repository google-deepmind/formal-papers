module

public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Lp

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Sobolev.Circle.Algebra
import TauCeti.Analysis.Sobolev.Circle.Rotation

/-!
# Real Integer-Order Periodic Hilbert Sobolev Spaces on `AddCircle T`

This module constructs the real integer-order periodic Hilbert Sobolev space
`AddCircle.Sobolev T m` ($H^m(\mathrm{AddCircle}\,T; \mathbb{R})$) for period `T : ℝ`
(`[Fact (0 < T)]`) and integer regularity order `m : ℕ`, built over `TauCeti.CircleSobolev`.

An element `u : AddCircle.Sobolev T m` wraps `u.toCircleSobolev : TauCeti.CircleSobolev (m : ℝ) ℂ`
together with conjugate symmetry `u.coeff (-n) = star (u.coeff n)`. Equipping modes with
`derivWeightSq T m n = ∑ j ∈ Finset.range (m + 1), (2 * π * n / T) ^ (2 * j)` and
`derivWeight T m n = √(T * derivWeightSq T m n)` identifies `AddCircle.Sobolev T m` isometrically
with `ℓ²(ℤ, ℝ)` (`toRealℓ2ₗᵢ`) so that its inner product equals the sum of physical-space
`L²(AddCircle T, volume)` inner products of iterated derivatives of order `0` through `m`.

## Main declarations

* Carrier, weights, and Hilbert structure: `AddCircle.Sobolev`, `AddCircle.Sobolev.coeff`,
  `AddCircle.Sobolev.derivWeightSq`, `AddCircle.Sobolev.derivWeight`,
  `AddCircle.Sobolev.weightLowerConst`, `AddCircle.Sobolev.weightUpperConst`,
  `AddCircle.Sobolev.mul_circleWeight_le_derivWeight`,
  `AddCircle.Sobolev.derivWeight_le_mul_circleWeight`, `AddCircle.Sobolev.toRealℓ2`,
  `AddCircle.Sobolev.toRealℓ2ₗᵢ`, `AddCircle.Sobolev.toCircleSobolevCLM`,
  `AddCircle.Sobolev.hasSum_inner`, `AddCircle.Sobolev.inner_eq_tsum`,
  `AddCircle.Sobolev.hasSum_norm_sq`, `AddCircle.Sobolev.norm_sq_eq_tsum`.
* Inclusions, differentiation, `L²` bridge, and physical-space inner product:
  `AddCircle.Sobolev.inclusion`, `AddCircle.Sobolev.denseRange_inclusion`,
  `AddCircle.Sobolev.derivCLM`, `AddCircle.Sobolev.deriv2CLM`,
  `AddCircle.Sobolev.iterDerivCLM`, `AddCircle.Sobolev.equivLpZero`, `AddCircle.Sobolev.toLp`,
  `AddCircle.Sobolev.inner_eq_sum_integral_iterDeriv`,
  `AddCircle.Sobolev.norm_sq_eq_sum_integral_iterDeriv`,
  `AddCircle.Sobolev.inner_two_eq_integral`, `AddCircle.Sobolev.norm_sq_two_eq_integral`.

## References

* Masashi Aiki, Mitsuo Higaki, *Lyapunov Unstable Motion Bifurcating from a Circular Vortex
  Filament*, arXiv:2604.15655 (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace Real
namespace AddCircle

/-- The real integer-order periodic Hilbert Sobolev space $H^m(\mathrm{AddCircle}\,T; \mathbb{R})$,
represented as the real subspace of `TauCeti.CircleSobolev (m : ℝ) ℂ` whose Fourier coefficients
satisfy `c_{-n} = conj(c_n)`. -/
@[ext]
structure Sobolev (T : ℝ) (m : ℕ) where
  /-- The underlying complex Fourier-coefficient Sobolev element on the circle. -/
  toCircleSobolev : TauCeti.CircleSobolev (m : ℝ) ℂ
  /-- Conjugate symmetry characterizing real-valued periodic distributions. -/
  coeff_neg_eq_conj : ∀ n : ℤ, toCircleSobolev.coeff (-n) = star (toCircleSobolev.coeff n)

namespace Sobolev

section Algebra

variable {T : ℝ} {m : ℕ}

/-- The forgetful map to `TauCeti.CircleSobolev (m : ℝ) ℂ` is injective. -/
theorem toCircleSobolev_injective :
    Function.Injective (toCircleSobolev : Sobolev T m → TauCeti.CircleSobolev (m : ℝ) ℂ) :=
  fun _ _ ↦ Sobolev.ext

/-- Zero element of `Sobolev T m`. -/
instance instZero : Zero (Sobolev T m) := ⟨⟨0, fun _ ↦ by simp⟩⟩

/-- Addition on `Sobolev T m`. -/
instance instAdd : Add (Sobolev T m) :=
  ⟨fun u v ↦ ⟨u.toCircleSobolev + v.toCircleSobolev,
    fun n ↦ by simp [u.coeff_neg_eq_conj n, v.coeff_neg_eq_conj n]⟩⟩

/-- Negation on `Sobolev T m`. -/
instance instNeg : Neg (Sobolev T m) :=
  ⟨fun u ↦ ⟨-u.toCircleSobolev, fun n ↦ by simp [u.coeff_neg_eq_conj n]⟩⟩

/-- Subtraction on `Sobolev T m`. -/
instance instSub : Sub (Sobolev T m) :=
  ⟨fun u v ↦ ⟨u.toCircleSobolev - v.toCircleSobolev,
    fun n ↦ by simp [u.coeff_neg_eq_conj n, v.coeff_neg_eq_conj n]⟩⟩

/-- Real scalar multiplication on `Sobolev T m`. -/
instance instSMulReal : SMul ℝ (Sobolev T m) :=
  ⟨fun r u ↦ ⟨(r : ℂ) • u.toCircleSobolev, fun n ↦ by simp [u.coeff_neg_eq_conj n]⟩⟩

/-- Natural-number scalar multiplication on `Sobolev T m`. -/
instance instSMulNat : SMul ℕ (Sobolev T m) := ⟨fun k u ↦ (k : ℝ) • u⟩

/-- Integer scalar multiplication on `Sobolev T m`. -/
instance instSMulInt : SMul ℤ (Sobolev T m) := ⟨fun k u ↦ (k : ℝ) • u⟩

@[simp] theorem toCircleSobolev_zero : (0 : Sobolev T m).toCircleSobolev = 0 := rfl

@[simp] theorem toCircleSobolev_add (u v : Sobolev T m) :
    (u + v).toCircleSobolev = u.toCircleSobolev + v.toCircleSobolev := rfl

@[simp] theorem toCircleSobolev_neg (u : Sobolev T m) :
    (-u).toCircleSobolev = -u.toCircleSobolev := rfl

@[simp] theorem toCircleSobolev_sub (u v : Sobolev T m) :
    (u - v).toCircleSobolev = u.toCircleSobolev - v.toCircleSobolev := rfl

@[simp] theorem toCircleSobolev_smul (r : ℝ) (u : Sobolev T m) :
    (r • u).toCircleSobolev = r • u.toCircleSobolev :=
  Complex.coe_smul r u.toCircleSobolev

/-- Additive commutative group structure on `Sobolev T m`. -/
instance instAddCommGroup : AddCommGroup (Sobolev T m) :=
  toCircleSobolev_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u k ↦ by
      change ((k : ℝ) : ℂ) • u.toCircleSobolev = k • u.toCircleSobolev
      rw [Complex.ofReal_natCast, Nat.cast_smul_eq_nsmul])
    (fun u k ↦ by
      change ((k : ℝ) : ℂ) • u.toCircleSobolev = k • u.toCircleSobolev
      rw [Complex.ofReal_intCast, Int.cast_smul_eq_zsmul])

/-- Real vector space structure on `Sobolev T m`. -/
instance instModule : Module ℝ (Sobolev T m) :=
  toCircleSobolev_injective.module ℝ ⟨⟨toCircleSobolev, rfl⟩, fun _ _ ↦ rfl⟩ toCircleSobolev_smul

/-- The `n`-th complex Fourier coefficient of `u : Sobolev T m`. -/
def coeff (u : Sobolev T m) (n : ℤ) : ℂ := u.toCircleSobolev.coeff n

/-- Definitional unfolding of `coeff`. -/
theorem coeff_def (u : Sobolev T m) (n : ℤ) : u.coeff n = u.toCircleSobolev.coeff n := rfl

/-- Elements of `Sobolev T m` are uniquely determined by their Fourier coefficients. -/
theorem coeff_injective : Function.Injective (coeff : Sobolev T m → ℤ → ℂ) :=
  fun _ _ h ↦ Sobolev.ext (TauCeti.CircleSobolev.ext h)

/-- Extensionality for `Sobolev T m` at the level of Fourier coefficients. -/
theorem ext_coeff {u v : Sobolev T m} (h : ∀ n : ℤ, u.coeff n = v.coeff n) : u = v :=
  coeff_injective (funext h)

@[simp, grind =] theorem coeff_zero (n : ℤ) : (0 : Sobolev T m).coeff n = 0 := rfl

@[simp, grind =] theorem coeff_add (u v : Sobolev T m) (n : ℤ) :
    (u + v).coeff n = u.coeff n + v.coeff n := rfl

@[simp, grind =] theorem coeff_sub (u v : Sobolev T m) (n : ℤ) :
    (u - v).coeff n = u.coeff n - v.coeff n := rfl

@[simp, grind =] theorem coeff_neg (u : Sobolev T m) (n : ℤ) : (-u).coeff n = -u.coeff n := rfl

@[simp, grind =] theorem coeff_smul (r : ℝ) (u : Sobolev T m) (n : ℤ) :
    (r • u).coeff n = r • u.coeff n := by simp [coeff_def]

@[simp]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Sobolev T m) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

@[simp, grind =]
theorem coeff_neg_index (u : Sobolev T m) (n : ℤ) : u.coeff (-n) = star (u.coeff n) :=
  u.coeff_neg_eq_conj n

@[simp, grind =]
theorem im_coeff_zero (u : Sobolev T m) : (u.coeff 0).im = 0 := by
  have h := congrArg Complex.im (u.coeff_neg_index 0)
  simp only [neg_zero, RCLike.star_def, Complex.conj_im] at h
  linarith

/-- The zeroth Fourier coefficient of a real Sobolev element equals its real part coerced to `ℂ`. -/
theorem ofReal_re_coeff_zero (u : Sobolev T m) : ((u.coeff 0).re : ℂ) = u.coeff 0 := by
  apply Complex.ext <;> simp

end Algebra

/-! ### Derivative-Sum Weights and Comparability -/

section Weights

/-- Squared derivative-sum weight `∑_{j=0}^m (2π n / T)^{2j}` at Fourier mode `n`. -/
def derivWeightSq (T : ℝ) (m : ℕ) (n : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (2 * Real.pi * (n : ℝ) / T) ^ (2 * j)

/-- Definitional unfolding of `derivWeightSq`. -/
theorem derivWeightSq_def (T : ℝ) (m : ℕ) (n : ℤ) :
    derivWeightSq T m n = ∑ j ∈ Finset.range (m + 1), (2 * Real.pi * (n : ℝ) / T) ^ (2 * j) := rfl

private theorem even_pow_nonneg (x : ℝ) (j : ℕ) : 0 ≤ x ^ (2 * j) := by
  rw [mul_comm, pow_mul]; exact sq_nonneg _

/-- Every derivative-sum weight squared is at least `1` (from the `j = 0` term). -/
theorem one_le_derivWeightSq (T : ℝ) (m : ℕ) (n : ℤ) : 1 ≤ derivWeightSq T m n := by
  rw [derivWeightSq_def, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero]
  refine le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]
  exact mul_nonneg (even_pow_nonneg _ j) (sq_nonneg _)

/-- Strict positivity of `derivWeightSq`. -/
theorem derivWeightSq_pos (T : ℝ) (m : ℕ) (n : ℤ) : 0 < derivWeightSq T m n :=
  zero_lt_one.trans_le (one_le_derivWeightSq T m n)

/-- Nonnegativity of `derivWeightSq`. -/
theorem derivWeightSq_nonneg (T : ℝ) (m : ℕ) (n : ℤ) : 0 ≤ derivWeightSq T m n :=
  (derivWeightSq_pos T m n).le

@[simp, grind =] theorem derivWeightSq_zero_right (T : ℝ) (m : ℕ) : derivWeightSq T m 0 = 1 := by
  rw [derivWeightSq_def, Finset.sum_range_succ']; simp

@[simp, grind =] theorem derivWeightSq_zero_order (T : ℝ) (n : ℤ) : derivWeightSq T 0 n = 1 := by
  simp [derivWeightSq_def]

@[simp, grind =] theorem derivWeightSq_neg (T : ℝ) (m : ℕ) (n : ℤ) :
    derivWeightSq T m (-n) = derivWeightSq T m n := by
  simp only [derivWeightSq_def, Int.cast_neg, mul_neg, neg_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul, pow_mul, neg_sq]

/-- Monotonicity of `derivWeightSq` in the Sobolev order `m`. -/
theorem derivWeightSq_mono (T : ℝ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (n : ℤ) :
    derivWeightSq T m₁ n ≤ derivWeightSq T m₂ n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right h 1))
    fun j _ _ ↦ even_pow_nonneg _ j

/-- Multiplicative step recurrence for `derivWeightSq`:
`derivWeightSq T (m + 1) n = 1 + (2π n / T)^2 * derivWeightSq T m n`. -/
theorem derivWeightSq_succ (T : ℝ) (m : ℕ) (n : ℤ) :
    derivWeightSq T (m + 1) n =
      1 + (2 * Real.pi * (n : ℝ) / T) ^ 2 * derivWeightSq T m n := by
  rw [derivWeightSq_def, Finset.sum_range_succ', derivWeightSq_def, Finset.mul_sum]
  simp only [mul_zero, pow_zero, add_comm _ (1 : ℝ)]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_add, mul_one, pow_add]; ring

/-- The derivative-sum Sobolev weight `√(T * derivWeightSq T m n)` at mode `n`. -/
def derivWeight (T : ℝ) (m : ℕ) (n : ℤ) : ℝ := Real.sqrt (T * derivWeightSq T m n)

/-- Definitional unfolding of `derivWeight`. -/
theorem derivWeight_def (T : ℝ) (m : ℕ) (n : ℤ) :
    derivWeight T m n = Real.sqrt (T * derivWeightSq T m n) := rfl

/-- Nonnegativity of `derivWeight`. -/
theorem derivWeight_nonneg (T : ℝ) (m : ℕ) (n : ℤ) : 0 ≤ derivWeight T m n := Real.sqrt_nonneg _

/-- Strict positivity of `derivWeight` when `0 < T`. -/
theorem derivWeight_pos (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) (n : ℤ) : 0 < derivWeight T m n :=
  Real.sqrt_pos.2 (mul_pos hT.out (derivWeightSq_pos T m n))

/-- Squaring `derivWeight` recovers `T * derivWeightSq` when `0 < T`. -/
theorem sq_derivWeight (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) (n : ℤ) :
    derivWeight T m n ^ 2 = T * derivWeightSq T m n :=
  Real.sq_sqrt (mul_nonneg hT.out.le (derivWeightSq_nonneg T m n))

@[simp, grind =] theorem derivWeight_zero_right (T : ℝ) (m : ℕ) :
    derivWeight T m 0 = Real.sqrt T := by simp [derivWeight_def]

@[simp, grind =] theorem derivWeight_zero_order (T : ℝ) (n : ℤ) :
    derivWeight T 0 n = Real.sqrt T := by simp [derivWeight_def]

@[simp, grind =] theorem derivWeight_neg (T : ℝ) (m : ℕ) (n : ℤ) :
    derivWeight T m (-n) = derivWeight T m n := by simp [derivWeight_def]

/-- Monotonicity of `derivWeight` in `m` when `0 < T`. -/
theorem derivWeight_mono (T : ℝ) [hT : Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (n : ℤ) :
    derivWeight T m₁ n ≤ derivWeight T m₂ n :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (derivWeightSq_mono T h n) hT.out.le)

/-- Explicit positive constant bounding `TauCeti.CircleSobolev.weight (m : ℝ) n` below
`derivWeight T m n`. -/
def weightLowerConst (T : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt T * (min 1 (2 * Real.pi / T) / 2) ^ m

/-- Explicit positive constant bounding `derivWeight T m n` above by
`TauCeti.CircleSobolev.weight (m : ℝ) n`. -/
def weightUpperConst (T : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (T * (m + 1 : ℝ)) * max 1 (2 * Real.pi / T) ^ m

/-- Strict positivity of `weightLowerConst` when `0 < T`. -/
theorem weightLowerConst_pos (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) : 0 < weightLowerConst T m :=
  mul_pos (Real.sqrt_pos.2 hT.out)
    (pow_pos (div_pos (lt_min zero_lt_one (div_pos (by positivity) hT.out)) zero_lt_two) m)

/-- Strict positivity of `weightUpperConst` when `0 < T`. -/
theorem weightUpperConst_pos (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) : 0 < weightUpperConst T m :=
  mul_pos (Real.sqrt_pos.2 (mul_pos hT.out (by positivity)))
    (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) m)

/-- Lower comparability bound: `weightLowerConst T m * CircleSobolev.weight m n ≤ derivWeight T m n`
for every frequency `n : ℤ`. -/
theorem mul_circleWeight_le_derivWeight (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) (n : ℤ) :
    weightLowerConst T m * TauCeti.CircleSobolev.weight (m : ℝ) n ≤ derivWeight T m n := by
  have hT0 : 0 < T := hT.out
  set α : ℝ := 2 * Real.pi / T
  have hα : 0 < α := div_pos (by positivity) hT0
  set μ : ℝ := min 1 α
  have hμ0 : 0 ≤ μ := le_min zero_le_one hα.le
  have hterm_m : (α * |(n : ℝ)|) ^ (2 * m) ≤ derivWeightSq T m n := by
    have habs : |2 * Real.pi * (n : ℝ) / T| = α * |(n : ℝ)| := by
      simp only [α, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        abs_of_pos hT0]; ring
    have hpt : (α * |(n : ℝ)|) ^ (2 * m) = (2 * Real.pi * (n : ℝ) / T) ^ (2 * m) := by
      rw [← habs, pow_mul, pow_mul, sq_abs]
    rw [hpt, derivWeightSq_def]
    exact Finset.single_le_sum (f := fun j ↦ (2 * Real.pi * (n : ℝ) / T) ^ (2 * j))
      (fun j _ ↦ even_pow_nonneg _ j) (Finset.mem_range.2 (Nat.lt_succ_self m))
  have hsq_key : (1 + α * |(n : ℝ)|) ^ (2 * m) ≤ 2 ^ (2 * m) * derivWeightSq T m n := by
    rcases le_or_gt (α * |(n : ℝ)|) 1 with hx | hx
    · calc (1 + α * |(n : ℝ)|) ^ (2 * m)
          ≤ 2 ^ (2 * m) * 1 := by
            rw [mul_one]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ 2 ^ (2 * m) * derivWeightSq T m n :=
            mul_le_mul_of_nonneg_left (one_le_derivWeightSq T m n) (by positivity)
    · calc (1 + α * |(n : ℝ)|) ^ (2 * m)
          ≤ (2 * (α * |(n : ℝ)|)) ^ (2 * m) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2 ^ (2 * m) * (α * |(n : ℝ)|) ^ (2 * m) := mul_pow _ _ _
        _ ≤ 2 ^ (2 * m) * derivWeightSq T m n :=
            mul_le_mul_of_nonneg_left hterm_m (by positivity)
  have hμ_step : μ * (1 + |(n : ℝ)|) ≤ 1 + α * |(n : ℝ)| := by
    nlinarith [min_le_left 1 α, min_le_right 1 α, abs_nonneg (n : ℝ)]
  rw [← Real.sqrt_sq (mul_nonneg (weightLowerConst_pos T m).le
    (TauCeti.CircleSobolev.weight_nonneg _ n)), derivWeight_def]
  refine Real.sqrt_le_sqrt ?_
  rw [weightLowerConst, TauCeti.CircleSobolev.weight_def, Real.rpow_natCast]
  have hbase : ((μ / 2) ^ m * (1 + |(n : ℝ)|) ^ m) ^ 2 ≤ derivWeightSq T m n := by
    have h1 : ((μ / 2) ^ m * (1 + |(n : ℝ)|) ^ m) ^ 2 * 2 ^ (2 * m) =
        (μ * (1 + |(n : ℝ)|)) ^ (2 * m) := by
      have : ((μ / 2) ^ m * (1 + |(n : ℝ)|) ^ m) ^ 2 * (2 ^ m) ^ 2 =
          ((μ / 2 * 2) ^ m * (1 + |(n : ℝ)|) ^ m) ^ 2 := by
        rw [← mul_pow _ (2 ^ m) 2, mul_right_comm _ _ (2 ^ m), ← mul_pow (μ / 2) 2 m]
      rw [show 2 ^ (2 * m) = (2 ^ m : ℝ) ^ 2 by rw [← pow_mul, mul_comm], this,
        div_mul_cancel₀ _ two_ne_zero, ← mul_pow, ← pow_mul, mul_comm m 2]
    have h2 : (μ * (1 + |(n : ℝ)|)) ^ (2 * m) ≤ 2 ^ (2 * m) * derivWeightSq T m n :=
      (pow_le_pow_left₀ (by positivity) hμ_step (2 * m)).trans hsq_key
    nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) (2 * m)]
  have hsqT : (Real.sqrt T * (μ / 2) ^ m * (1 + |(n : ℝ)|) ^ m) ^ 2 =
      T * ((μ / 2) ^ m * (1 + |(n : ℝ)|) ^ m) ^ 2 := by
    rw [mul_assoc, mul_pow, Real.sq_sqrt hT0.le]
  rw [hsqT]
  exact mul_le_mul_of_nonneg_left hbase hT0.le

/-- Upper comparability bound: `derivWeight T m n ≤ weightUpperConst T m * CircleSobolev.weight m n`
for every frequency `n : ℤ`. -/
theorem derivWeight_le_mul_circleWeight (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) (n : ℤ) :
    derivWeight T m n ≤ weightUpperConst T m * TauCeti.CircleSobolev.weight (m : ℝ) n := by
  have hT0 : 0 < T := hT.out
  set M : ℝ := max 1 (2 * Real.pi / T)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMα : 2 * Real.pi / T ≤ M := le_max_right _ _
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      (2 * Real.pi * (n : ℝ) / T) ^ (2 * j) ≤ (M * (1 + |(n : ℝ)|)) ^ (2 * m) := by
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have habs : |2 * Real.pi * (n : ℝ) / T| ≤ M * (1 + |(n : ℝ)|) := by
      have h1 : |2 * Real.pi * (n : ℝ) / T| = (2 * Real.pi / T) * |(n : ℝ)| := by
        simp only [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          abs_of_pos hT0]; ring
      rw [h1]; nlinarith [abs_nonneg (n : ℝ)]
    calc (2 * Real.pi * (n : ℝ) / T) ^ (2 * j)
        = |2 * Real.pi * (n : ℝ) / T| ^ (2 * j) := by rw [pow_mul, pow_mul, sq_abs]
      _ ≤ (M * (1 + |(n : ℝ)|)) ^ (2 * j) := pow_le_pow_left₀ (abs_nonneg _) habs _
      _ ≤ (M * (1 + |(n : ℝ)|)) ^ (2 * m) :=
          pow_le_pow_right₀ (by nlinarith [abs_nonneg (n : ℝ)]) (by omega)
  have hsum : derivWeightSq T m n ≤ (m + 1 : ℝ) * (M * (1 + |(n : ℝ)|)) ^ (2 * m) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    simp [Finset.sum_const, Nat.cast_add, Nat.cast_one]
  rw [derivWeight_def, ← Real.sqrt_sq (mul_nonneg (weightUpperConst_pos T m).le
    (TauCeti.CircleSobolev.weight_nonneg _ n))]
  refine Real.sqrt_le_sqrt ?_
  rw [weightUpperConst, TauCeti.CircleSobolev.weight_def, Real.rpow_natCast]
  have hrhs : (Real.sqrt (T * (m + 1 : ℝ)) * M ^ m * (1 + |(n : ℝ)|) ^ m) ^ 2 =
      T * ((m + 1 : ℝ) * (M * (1 + |(n : ℝ)|)) ^ (2 * m)) := by
    have hTm : 0 ≤ T * (m + 1 : ℝ) := by positivity
    rw [mul_assoc (Real.sqrt _), mul_pow, Real.sq_sqrt hTm, ← mul_pow, ← pow_mul,
      mul_comm m 2, mul_assoc]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hsum hT0.le

end Weights

/-! ### Isometric Identification with `ℓ²(ℤ, ℝ)` and Hilbert Space Structure -/

section HilbertSpace

/-- Real `ℓ²(ℤ, ℝ)` coordinate sequence associated to `u : Sobolev T m`. -/
def toRealℓ2Seq (T : ℝ) (m : ℕ) (u : Sobolev T m) : ℤ → ℝ
  | (0 : ℤ) => Real.sqrt T * (u.toCircleSobolev.coeff 0).re
  | ((k + 1 : ℕ) : ℤ) =>
      Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) *
        (u.toCircleSobolev.coeff ((k + 1 : ℕ) : ℤ)).re
  | Int.negSucc k =>
      Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) *
        (-(u.toCircleSobolev.coeff ((k + 1 : ℕ) : ℤ)).im)

private theorem norm_toRealℓ2Seq_le (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) (n : ℤ) :
    ‖toRealℓ2Seq T m u n‖ ≤
      Real.sqrt 2 * weightUpperConst T m *
        (TauCeti.CircleSobolev.weight (m : ℝ) n * ‖u.toCircleSobolev.coeff n‖) := by
  have hw (k : ℤ) := derivWeight_le_mul_circleWeight T m k
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hC0 : 0 ≤ weightUpperConst T m := (weightUpperConst_pos T m).le
  match n with
  | (0 : ℤ) =>
    dsimp only [toRealℓ2Seq]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg T),
      TauCeti.CircleSobolev.weight_def, Int.cast_zero, abs_zero, add_zero, Real.one_rpow, one_mul]
    have h0 : Real.sqrt T ≤ weightUpperConst T m := by
      have h := hw 0
      rwa [derivWeight_zero_right, TauCeti.CircleSobolev.weight_def, Int.cast_zero, abs_zero,
        add_zero, Real.one_rpow, mul_one] at h
    calc Real.sqrt T * |(u.toCircleSobolev.coeff 0).re|
        ≤ weightUpperConst T m * ‖u.toCircleSobolev.coeff 0‖ :=
          mul_le_mul h0 (Complex.abs_re_le_norm _) (abs_nonneg _) hC0
      _ ≤ Real.sqrt 2 * (weightUpperConst T m * ‖u.toCircleSobolev.coeff 0‖) :=
          le_mul_of_one_le_left (mul_nonneg hC0 (norm_nonneg _)) hsqrt2
      _ = _ := by ring
  | ((k + 1 : ℕ) : ℤ) =>
    set idx : ℤ := ((k + 1 : ℕ) : ℤ)
    change ‖Real.sqrt 2 * derivWeight T m idx * (u.toCircleSobolev.coeff idx).re‖ ≤
      Real.sqrt 2 * weightUpperConst T m *
        (TauCeti.CircleSobolev.weight (m : ℝ) idx * ‖u.toCircleSobolev.coeff idx‖)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_nonneg (derivWeight_nonneg T m idx)]
    have h1 := mul_le_mul (hw idx) (Complex.abs_re_le_norm (u.toCircleSobolev.coeff idx))
      (abs_nonneg _) (mul_nonneg hC0 (TauCeti.CircleSobolev.weight_nonneg _ idx))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    linarith
  | Int.negSucc k =>
    set idx : ℤ := ((k + 1 : ℕ) : ℤ)
    have hneg : (Int.negSucc k : ℤ) = -idx := Int.negSucc_eq k
    change ‖Real.sqrt 2 * derivWeight T m idx * (-(u.toCircleSobolev.coeff idx).im)‖ ≤
      Real.sqrt 2 * weightUpperConst T m *
        (TauCeti.CircleSobolev.weight (m : ℝ) (Int.negSucc k) *
          ‖u.toCircleSobolev.coeff (Int.negSucc k)‖)
    rw [hneg, TauCeti.CircleSobolev.weight_neg_right, u.coeff_neg_eq_conj, norm_star,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_nonneg (derivWeight_nonneg T m idx)]
    have h1 := mul_le_mul (hw idx) (Complex.abs_im_le_norm (u.toCircleSobolev.coeff idx))
      (abs_nonneg _) (mul_nonneg hC0 (TauCeti.CircleSobolev.weight_nonneg _ idx))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    linarith

theorem memℓp_toRealℓ2Seq (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    Memℓp (toRealℓ2Seq T m u) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hdom := (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff u.toCircleSobolev).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hdom.mul_left ((Real.sqrt 2 * weightUpperConst T m) ^ 2))
  rw [ENNReal.toReal_ofNat, Real.rpow_two, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toRealℓ2Seq_le T m u n) 2

/-- Conjugate-symmetric complex Fourier sequence reconstructed from `y : lp (fun _ : ℤ ↦ ℝ) 2`. -/
def ofRealℓ2Coeff (T : ℝ) (m : ℕ) (y : lp (fun _ : ℤ ↦ ℝ) 2) : ℤ → ℂ
  | (0 : ℤ) => ((y 0 / Real.sqrt T : ℝ) : ℂ)
  | ((k + 1 : ℕ) : ℤ) =>
      ⟨y ((k + 1 : ℕ) : ℤ) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ)),
        -(y (Int.negSucc k) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ)))⟩
  | Int.negSucc k =>
      ⟨y ((k + 1 : ℕ) : ℤ) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ)),
        y (Int.negSucc k) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ))⟩

theorem ofRealℓ2Coeff_neg (T : ℝ) (m : ℕ) (y : lp (fun _ : ℤ ↦ ℝ) 2) (n : ℤ) :
    ofRealℓ2Coeff T m y (-n) = star (ofRealℓ2Coeff T m y n) := by
  match n with
  | (0 : ℤ) => simp [ofRealℓ2Coeff]
  | ((k + 1 : ℕ) : ℤ) =>
    change ofRealℓ2Coeff T m y (Int.negSucc k) = star (ofRealℓ2Coeff T m y ((k + 1 : ℕ) : ℤ))
    apply Complex.ext <;> simp [ofRealℓ2Coeff]
  | Int.negSucc k =>
    change ofRealℓ2Coeff T m y ((k + 1 : ℕ) : ℤ) = star (ofRealℓ2Coeff T m y (Int.negSucc k))
    apply Complex.ext <;> simp [ofRealℓ2Coeff]

private theorem sq_derivWeight_mul_norm_ofRealℓ2Coeff_succ (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (y : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℕ) :
    (derivWeight T m ((k + 1 : ℕ) : ℤ) * ‖ofRealℓ2Coeff T m y ((k + 1 : ℕ) : ℤ)‖) ^ 2 =
      (y ((k + 1 : ℕ) : ℤ) ^ 2 + y (Int.negSucc k) ^ 2) / 2 := by
  set idx : ℤ := ((k + 1 : ℕ) : ℤ)
  set w := derivWeight T m idx
  have hw : w ≠ 0 := (derivWeight_pos T m idx).ne'
  have hnorm_sq : ‖ofRealℓ2Coeff T m y idx‖ ^ 2 =
      (y idx / (Real.sqrt 2 * w)) ^ 2 + (y (Int.negSucc k) / (Real.sqrt 2 * w)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [idx, ofRealℓ2Coeff]
    ring
  rw [mul_pow, hnorm_sq, div_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  field_simp

theorem memℓp_ofRealℓ2Coeff (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (y : lp (fun _ : ℤ ↦ ℝ) 2) :
    Memℓp (fun n ↦ TauCeti.CircleSobolev.weight (m : ℝ) n • ofRealℓ2Coeff T m y n) 2 := by
  rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
  have hy : Summable fun n : ℤ ↦ y n ^ 2 := by
    simpa [Real.rpow_two] using (lp.hasSum_norm (p := 2) (by norm_num) y).summable
  have hsum_half : Summable fun k : ℕ ↦
      (y ((k + 1 : ℕ) : ℤ) ^ 2 + y (Int.negSucc k) ^ 2) / 2 :=
    ((hy.comp_injective fun a b hab ↦ by omega).add
      (hy.comp_injective (@Int.negSucc.inj))).div_const 2
  have hsum_dw : Summable fun n : ℤ ↦ (derivWeight T m n * ‖ofRealℓ2Coeff T m y n‖) ^ 2 := by
    refine Summable.of_add_one_of_neg_add_one ?_ ?_
    · refine hsum_half.congr fun k ↦ ?_
      rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact (sq_derivWeight_mul_norm_ofRealℓ2Coeff_succ T m y k).symm
    · refine hsum_half.congr fun k ↦ ?_
      rw [show -((k : ℤ) + 1) = -(((k + 1 : ℕ) : ℤ)) by push_cast; rfl,
        derivWeight_neg, ofRealℓ2Coeff_neg, norm_star]
      exact (sq_derivWeight_mul_norm_ofRealℓ2Coeff_succ T m y k).symm
  have hc : 0 < weightLowerConst T m := weightLowerConst_pos T m
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (hsum_dw.mul_left ((weightLowerConst T m)⁻¹ ^ 2))
  have hle : TauCeti.CircleSobolev.weight (m : ℝ) n * ‖ofRealℓ2Coeff T m y n‖ ≤
      (weightLowerConst T m)⁻¹ * (derivWeight T m n * ‖ofRealℓ2Coeff T m y n‖) := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm _ (weightLowerConst T m), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_circleWeight_le_derivWeight T m n) (norm_nonneg _)
  rw [← mul_pow]
  exact pow_le_pow_left₀
    (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ n) (norm_nonneg _)) hle 2

/-- Inverse reconstruction map from `lp (fun _ : ℤ ↦ ℝ) 2` into `Sobolev T m`. -/
def ofRealℓ2 (T : ℝ) [Fact (0 < T)] (m : ℕ) (y : lp (fun _ : ℤ ↦ ℝ) 2) : Sobolev T m :=
  ⟨⟨ofRealℓ2Coeff T m y, memℓp_ofRealℓ2Coeff T m y⟩, ofRealℓ2Coeff_neg T m y⟩

/-- Linear equivalence between `Sobolev T m` and real `ℓ²(ℤ, ℝ)` matching the real trigonometric
coordinates at frequency `0`, `k + 1`, and `-[1+ k]`. -/
def toRealℓ2 (T : ℝ) [hT : Fact (0 < T)] (m : ℕ) :
    Sobolev T m ≃ₗ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 where
  toFun u := ⟨toRealℓ2Seq T m u, memℓp_toRealℓ2Seq T m u⟩
  map_add' u v := by
    ext n
    rw [FunLike.coe_add, Pi.add_apply]
    match n with
    | (0 : ℤ) =>
      change toRealℓ2Seq T m (u + v) 0 = toRealℓ2Seq T m u 0 + toRealℓ2Seq T m v 0
      simp only [toRealℓ2Seq, toCircleSobolev_add, TauCeti.CircleSobolev.coeff_add,
        Pi.add_apply, Complex.add_re]; ring
    | ((k + 1 : ℕ) : ℤ) =>
      change toRealℓ2Seq T m (u + v) ((k + 1 : ℕ) : ℤ) =
        toRealℓ2Seq T m u ((k + 1 : ℕ) : ℤ) + toRealℓ2Seq T m v ((k + 1 : ℕ) : ℤ)
      simp only [toRealℓ2Seq, toCircleSobolev_add, TauCeti.CircleSobolev.coeff_add,
        Pi.add_apply, Complex.add_re]; ring
    | Int.negSucc k =>
      change toRealℓ2Seq T m (u + v) (Int.negSucc k) =
        toRealℓ2Seq T m u (Int.negSucc k) + toRealℓ2Seq T m v (Int.negSucc k)
      simp only [toRealℓ2Seq, toCircleSobolev_add, TauCeti.CircleSobolev.coeff_add,
        Pi.add_apply, Complex.add_im]; ring
  map_smul' r u := by
    ext n
    rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    match n with
    | (0 : ℤ) =>
      change toRealℓ2Seq T m (r • u) 0 = r * toRealℓ2Seq T m u 0
      simp only [toRealℓ2Seq, toCircleSobolev_smul, TauCeti.CircleSobolev.coeff_real_smul,
        Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul]; ring
    | ((k + 1 : ℕ) : ℤ) =>
      change toRealℓ2Seq T m (r • u) ((k + 1 : ℕ) : ℤ) =
        r * toRealℓ2Seq T m u ((k + 1 : ℕ) : ℤ)
      simp only [toRealℓ2Seq, toCircleSobolev_smul, TauCeti.CircleSobolev.coeff_real_smul,
        Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul]; ring
    | Int.negSucc k =>
      change toRealℓ2Seq T m (r • u) (Int.negSucc k) = r * toRealℓ2Seq T m u (Int.negSucc k)
      simp only [toRealℓ2Seq, toCircleSobolev_smul, TauCeti.CircleSobolev.coeff_real_smul,
        Pi.smul_apply, Complex.real_smul, Complex.im_ofReal_mul]; ring
  invFun := ofRealℓ2 T m
  left_inv u := by
    have hsqrtT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hT.out).ne'
    apply ext_coeff; intro n
    match n with
    | (0 : ℤ) =>
      change ((Real.sqrt T * (u.coeff 0).re / Real.sqrt T : ℝ) : ℂ) = u.coeff 0
      rw [mul_div_cancel_left₀ _ hsqrtT, ofReal_re_coeff_zero]
    | ((k + 1 : ℕ) : ℤ) =>
      set idx : ℤ := ((k + 1 : ℕ) : ℤ)
      have hw : Real.sqrt 2 * derivWeight T m idx ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne' (derivWeight_pos T m idx).ne'
      change (⟨Real.sqrt 2 * derivWeight T m idx * (u.coeff idx).re /
          (Real.sqrt 2 * derivWeight T m idx),
        -(Real.sqrt 2 * derivWeight T m idx * (-(u.coeff idx).im) /
          (Real.sqrt 2 * derivWeight T m idx))⟩ : ℂ) = u.coeff idx
      rw [mul_div_cancel_left₀ _ hw, mul_neg, neg_div, mul_div_cancel_left₀ _ hw, neg_neg]
    | Int.negSucc k =>
      set idx : ℤ := ((k + 1 : ℕ) : ℤ)
      have hw : Real.sqrt 2 * derivWeight T m idx ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne' (derivWeight_pos T m idx).ne'
      rw [Int.negSucc_eq k, u.coeff_neg_index]
      change (⟨Real.sqrt 2 * derivWeight T m idx * (u.coeff idx).re /
          (Real.sqrt 2 * derivWeight T m idx),
        Real.sqrt 2 * derivWeight T m idx * (-(u.coeff idx).im) /
          (Real.sqrt 2 * derivWeight T m idx)⟩ : ℂ) = star (u.coeff idx)
      rw [mul_div_cancel_left₀ _ hw, mul_neg, neg_div, mul_div_cancel_left₀ _ hw]
      apply Complex.ext <;> simp
  right_inv y := by
    have hsqrtT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.2 hT.out).ne'
    ext n
    match n with
    | (0 : ℤ) =>
      change Real.sqrt T * (((y 0 / Real.sqrt T : ℝ) : ℂ)).re = y 0
      simp [mul_div_cancel₀ _ hsqrtT]
    | ((k + 1 : ℕ) : ℤ) =>
      set idx : ℤ := ((k + 1 : ℕ) : ℤ)
      have hw : Real.sqrt 2 * derivWeight T m idx ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne' (derivWeight_pos T m idx).ne'
      change Real.sqrt 2 * derivWeight T m idx * (y idx / (Real.sqrt 2 * derivWeight T m idx)) =
        y idx
      exact mul_div_cancel₀ _ hw
    | Int.negSucc k =>
      set idx : ℤ := ((k + 1 : ℕ) : ℤ)
      have hw : Real.sqrt 2 * derivWeight T m idx ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne' (derivWeight_pos T m idx).ne'
      change Real.sqrt 2 * derivWeight T m idx *
        -(-(y (Int.negSucc k) / (Real.sqrt 2 * derivWeight T m idx))) = y (Int.negSucc k)
      rw [neg_neg, mul_div_cancel₀ _ hw]

@[simp, grind =] theorem toRealℓ2_apply_zero (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    toRealℓ2 T m u 0 = Real.sqrt T * (u.coeff 0).re := rfl

/-- Evaluation of `toRealℓ2` at a positive integer frequency `(k + 1 : ℕ)`. -/
@[grind =] theorem toRealℓ2_apply_nat_succ (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (u : Sobolev T m) (k : ℕ) :
    toRealℓ2 T m u ((k + 1 : ℕ) : ℤ) =
      Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) *
        (u.coeff ((k + 1 : ℕ) : ℤ)).re := rfl

@[simp, grind =] theorem toRealℓ2_apply_negSucc (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (u : Sobolev T m) (k : ℕ) :
    toRealℓ2 T m u (Int.negSucc k) =
      Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) *
        (-(u.coeff ((k + 1 : ℕ) : ℤ)).im) := rfl

@[simp, grind =] theorem coeff_toRealℓ2_symm_zero (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (y : lp (fun _ : ℤ ↦ ℝ) 2) :
    ((toRealℓ2 T m).symm y).coeff 0 = ((y 0 / Real.sqrt T : ℝ) : ℂ) := rfl

/-- Fourier coefficient of `(toRealℓ2 T m).symm` at a positive integer frequency `(k + 1 : ℕ)`. -/
@[grind =] theorem coeff_toRealℓ2_symm_nat_succ (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (y : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℕ) :
    ((toRealℓ2 T m).symm y).coeff ((k + 1 : ℕ) : ℤ) =
      ⟨y ((k + 1 : ℕ) : ℤ) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ)),
        -(y (Int.negSucc k) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ)))⟩ := rfl

@[simp, grind =] theorem coeff_toRealℓ2_symm_negSucc (T : ℝ) [Fact (0 < T)] (m : ℕ)
    (y : lp (fun _ : ℤ ↦ ℝ) 2) (k : ℕ) :
    ((toRealℓ2 T m).symm y).coeff (Int.negSucc k) =
      ⟨y ((k + 1 : ℕ) : ℤ) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ)),
        y (Int.negSucc k) / (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ))⟩ := rfl

/-- Normed additive commutative group structure on `Sobolev T m` induced by `toRealℓ2`. -/
instance instNormedAddCommGroup (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    NormedAddCommGroup (Sobolev T m) :=
  NormedAddCommGroup.induced _ _ (toRealℓ2 T m) (toRealℓ2 T m).injective

/-- Real inner product space structure on `Sobolev T m` induced by `toRealℓ2`. -/
instance instInnerProductSpace (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    InnerProductSpace ℝ (Sobolev T m) :=
  InnerProductSpace.induced (toRealℓ2 T m)

@[simp] theorem norm_toRealℓ2 (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    ‖toRealℓ2 T m u‖ = ‖u‖ := rfl

@[simp] theorem inner_toRealℓ2 (T : ℝ) [Fact (0 < T)] (m : ℕ) (u v : Sobolev T m) :
    ⟪toRealℓ2 T m u, toRealℓ2 T m v⟫_ℝ = ⟪u, v⟫_ℝ := rfl

/-- Isometric linear equivalence between `Sobolev T m` and `ℓ²(ℤ, ℝ)`. -/
def toRealℓ2ₗᵢ (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    Sobolev T m ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  { toRealℓ2 T m with norm_map' := norm_toRealℓ2 T m }

@[simp] theorem coe_toRealℓ2ₗᵢ (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    ⇑(toRealℓ2ₗᵢ T m) = toRealℓ2 T m := rfl

@[simp] theorem coe_toRealℓ2ₗᵢ_symm (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    ⇑(toRealℓ2ₗᵢ T m).symm = (toRealℓ2 T m).symm := rfl

/-- Completeness of the Hilbert Sobolev space `Sobolev T m`. -/
instance instCompleteSpace (T : ℝ) [Fact (0 < T)] (m : ℕ) : CompleteSpace (Sobolev T m) :=
  (toRealℓ2ₗᵢ T m).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Parseval series representation of the real inner product on `Sobolev T m`. -/
theorem hasSum_inner {T : ℝ} [hT : Fact (0 < T)] {m : ℕ} (u v : Sobolev T m) :
    HasSum (fun n : ℤ ↦ (T * derivWeightSq T m n) * ((u.coeff n) * star (v.coeff n)).re)
      ⟪u, v⟫_ℝ := by
  have hlp := lp.hasSum_inner (𝕜 := ℝ) (toRealℓ2 T m u) (toRealℓ2 T m v)
  rw [inner_toRealℓ2] at hlp
  set f : ℤ → ℝ := fun n ↦ inner ℝ (toRealℓ2 T m u n) (toRealℓ2 T m v n)
  have hf_pos : Summable fun k : ℕ ↦ f ((k : ℤ) + 1) :=
    hlp.summable.comp_injective fun a b hab ↦ by omega
  have hf_neg : Summable fun k : ℕ ↦ f (-((k : ℤ) + 1)) :=
    hlp.summable.comp_injective fun a b hab ↦ by omega
  have htsum : ⟪u, v⟫_ℝ =
      (∑' k : ℕ, f ((k : ℤ) + 1)) + f 0 + ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
    rw [← hlp.tsum_eq]; exact tsum_of_add_one_of_neg_add_one hf_pos hf_neg
  set g : ℤ → ℝ := fun n ↦ (T * derivWeightSq T m n) * ((u.coeff n) * star (v.coeff n)).re
  have hg0 : g 0 = f 0 := by
    simp only [g, f, derivWeightSq_zero_right, mul_one, RCLike.inner_apply, conj_trivial,
      toRealℓ2_apply_zero, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      im_coeff_zero, mul_zero, neg_zero, sub_zero]
    have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.out.le
    linear_combination -(u.coeff 0).re * (v.coeff 0).re * hsq
  have hg_pair (k : ℕ) : g ((k : ℤ) + 1) = (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) / 2 := by
    set idx : ℤ := ((k + 1 : ℕ) : ℤ)
    have hk_pos : ((k : ℤ) + 1) = idx := rfl
    have hneg_idx : -idx = Int.negSucc k := (Int.negSucc_eq k).symm
    rw [hk_pos]
    change g idx = (f idx + f (-idx)) / 2
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hdw : derivWeight T m idx ^ 2 = T * derivWeightSq T m idx := sq_derivWeight T m _
    have hf1 : f idx = 2 * (T * derivWeightSq T m idx) *
        ((u.coeff idx).re * (v.coeff idx).re) := by
      simp only [f, idx, RCLike.inner_apply, conj_trivial, toRealℓ2_apply_nat_succ]
      calc (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * (v.coeff ((k + 1 : ℕ) : ℤ)).re) *
            (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * (u.coeff ((k + 1 : ℕ) : ℤ)).re)
          = (Real.sqrt 2 * Real.sqrt 2) * derivWeight T m ((k + 1 : ℕ) : ℤ) ^ 2 *
              ((u.coeff ((k + 1 : ℕ) : ℤ)).re * (v.coeff ((k + 1 : ℕ) : ℤ)).re) := by ring
        _ = 2 * (T * derivWeightSq T m ((k + 1 : ℕ) : ℤ)) *
              ((u.coeff ((k + 1 : ℕ) : ℤ)).re * (v.coeff ((k + 1 : ℕ) : ℤ)).re) := by
            rw [hsq2, hdw]
    have hf2 : f (Int.negSucc k) = 2 * (T * derivWeightSq T m idx) *
        ((u.coeff idx).im * (v.coeff idx).im) := by
      simp only [f, idx, RCLike.inner_apply, conj_trivial, toRealℓ2_apply_negSucc]
      calc (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * -(v.coeff ((k + 1 : ℕ) : ℤ)).im) *
            (Real.sqrt 2 * derivWeight T m ((k + 1 : ℕ) : ℤ) * -(u.coeff ((k + 1 : ℕ) : ℤ)).im)
          = (Real.sqrt 2 * Real.sqrt 2) * derivWeight T m ((k + 1 : ℕ) : ℤ) ^ 2 *
              ((u.coeff ((k + 1 : ℕ) : ℤ)).im * (v.coeff ((k + 1 : ℕ) : ℤ)).im) := by ring
        _ = 2 * (T * derivWeightSq T m ((k + 1 : ℕ) : ℤ)) *
              ((u.coeff ((k + 1 : ℕ) : ℤ)).im * (v.coeff ((k + 1 : ℕ) : ℤ)).im) := by
            rw [hsq2, hdw]
    have hg1 : g idx = (T * derivWeightSq T m idx) *
        ((u.coeff idx).re * (v.coeff idx).re + (u.coeff idx).im * (v.coeff idx).im) := by
      simp only [g, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [show (-idx : ℤ) = Int.negSucc k from hneg_idx, hf1, hf2, hg1]; ring
  have hg_even (n : ℤ) : g (-n) = g n := by
    simp only [g, derivWeightSq_neg, coeff_neg_index, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hS : HasSum (fun k : ℕ ↦ g ((k : ℤ) + 1))
      (((∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1))) / 2) := by
    simp_rw [hg_pair]; exact (hf_pos.hasSum.add hf_neg.hasSum).div_const 2
  have hS_neg : HasSum (fun k : ℕ ↦ g (-((k : ℤ) + 1)))
      (((∑' k : ℕ, f ((k : ℤ) + 1)) + ∑' k : ℕ, f (-((k : ℤ) + 1))) / 2) := by
    simp_rw [hg_even]; exact hS
  convert HasSum.of_add_one_of_neg_add_one hS hS_neg using 1
  rw [htsum, hg0]; ring

/-- Series formula for the real inner product on `Sobolev T m`. -/
theorem inner_eq_tsum {T : ℝ} [Fact (0 < T)] {m : ℕ} (u v : Sobolev T m) :
    ⟪u, v⟫_ℝ = ∑' n : ℤ, (T * derivWeightSq T m n) * ((u.coeff n) * star (v.coeff n)).re :=
  (hasSum_inner u v).tsum_eq.symm

/-- Parseval series representation of the squared norm on `Sobolev T m`. -/
theorem hasSum_norm_sq {T : ℝ} [Fact (0 < T)] {m : ℕ} (u : Sobolev T m) :
    HasSum (fun n : ℤ ↦ (T * derivWeightSq T m n) * ‖u.coeff n‖ ^ 2) (‖u‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  refine (hasSum_inner u u).congr_fun fun n ↦ ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Series formula for the squared norm on `Sobolev T m`. -/
theorem norm_sq_eq_tsum {T : ℝ} [Fact (0 < T)] {m : ℕ} (u : Sobolev T m) :
    ‖u‖ ^ 2 = ∑' n : ℤ, (T * derivWeightSq T m n) * ‖u.coeff n‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Lower norm bound comparing `‖u.toCircleSobolev‖` against `‖u‖`. -/
theorem mul_norm_toCircleSobolev_le_norm (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    weightLowerConst T m * ‖u.toCircleSobolev‖ ≤ ‖u‖ := by
  have hc : 0 ≤ weightLowerConst T m := (weightLowerConst_pos T m).le
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow]
  refine hasSum_le (fun n ↦ ?_)
    ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff u.toCircleSobolev).mul_left
      (weightLowerConst T m ^ 2)) (hasSum_norm_sq u)
  rw [← coeff_def, ← sq_derivWeight T m n, ← mul_pow, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity [TauCeti.CircleSobolev.weight_nonneg (m : ℝ) n])
    (mul_le_mul_of_nonneg_right (mul_circleWeight_le_derivWeight T m n) (norm_nonneg _)) 2

/-- Upper bound on `‖u.toCircleSobolev‖` in terms of `‖u‖`. -/
theorem norm_toCircleSobolev_le (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    ‖u.toCircleSobolev‖ ≤ (weightLowerConst T m)⁻¹ * ‖u‖ := by
  rw [inv_mul_eq_div, le_div_iff₀ (weightLowerConst_pos T m), mul_comm]
  exact mul_norm_toCircleSobolev_le_norm T m u

/-- Upper bound on `‖u‖` in terms of `‖u.toCircleSobolev‖`. -/
theorem norm_le_mul_norm_toCircleSobolev (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    ‖u‖ ≤ weightUpperConst T m * ‖u.toCircleSobolev‖ := by
  have hc : 0 ≤ weightUpperConst T m := (weightUpperConst_pos T m).le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]
  refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq u)
    ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff u.toCircleSobolev).mul_left
      (weightUpperConst T m ^ 2))
  rw [← coeff_def, ← sq_derivWeight T m n, ← mul_pow, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (derivWeight_nonneg T m n) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (derivWeight_le_mul_circleWeight T m n) (norm_nonneg _)) 2

/-- Continuous real-linear embedding of `Sobolev T m` into `TauCeti.CircleSobolev (m : ℝ) ℂ`. -/
def toCircleSobolevCLM (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    Sobolev T m →L[ℝ] TauCeti.CircleSobolev (m : ℝ) ℂ :=
  LinearMap.mkContinuous
    { toFun := toCircleSobolev
      map_add' _ _ := rfl
      map_smul' r u := toCircleSobolev_smul r u }
    (weightLowerConst T m)⁻¹ (norm_toCircleSobolev_le T m)

@[simp, grind =] theorem toCircleSobolevCLM_apply (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    toCircleSobolevCLM T m u = u.toCircleSobolev := rfl

end HilbertSpace

/-! ### Inclusions and Iterated Derivatives -/

section Operators

/-- Continuous linear inclusion `Sobolev T m₂ →L[ℝ] Sobolev T m₁` for `m₁ ≤ m₂`, with operator
norm at most `1`. -/
def inclusion {T : ℝ} [hT : Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Sobolev T m₂ →L[ℝ] Sobolev T m₁ :=
  LinearMap.mkContinuous
    { toFun u := ⟨TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h) u.toCircleSobolev,
        fun n ↦ by simp [u.coeff_neg_eq_conj n]⟩
      map_add' u v := by
        apply ext_coeff; intro n
        change (TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h)
          (u + v).toCircleSobolev).coeff n =
          (TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h) u.toCircleSobolev).coeff n +
            (TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h) v.toCircleSobolev).coeff n
        simp
      map_smul' r u := by
        apply ext_coeff; intro n
        change (TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h)
          (r • u).toCircleSobolev).coeff n =
          r • (TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h) u.toCircleSobolev).coeff n
        simp }
    1 fun u ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [coeff_def, TauCeti.CircleSobolev.coeff_inclusion, ← coeff_def]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (derivWeightSq_mono T h n) hT.out.le) (sq_nonneg _)

@[simp, grind =] theorem coeff_inclusion {T : ℝ} [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : Sobolev T m₂) (n : ℤ) : (inclusion h u).coeff n = u.coeff n := by
  simp [inclusion, coeff_def]

@[simp] theorem toCircleSobolev_inclusion {T : ℝ} [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : Sobolev T m₂) :
    (inclusion h u).toCircleSobolev =
      TauCeti.CircleSobolev.inclusion (Nat.cast_le.2 h) u.toCircleSobolev := rfl

@[simp, grind =] theorem inclusion_refl {T : ℝ} [Fact (0 < T)] {m : ℕ} (u : Sobolev T m) :
    inclusion (le_refl m) u = u := ext_coeff fun n ↦ coeff_inclusion (le_refl m) u n

@[simp, grind =] theorem inclusion_inclusion {T : ℝ} [Fact (0 < T)] {m₁ m₂ m₃ : ℕ}
    (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) (u : Sobolev T m₃) :
    inclusion h₁ (inclusion h₂ u) = inclusion (h₁.trans h₂) u := ext_coeff fun _ ↦ by simp

/-- Operator norm bound `‖inclusion h‖ ≤ 1`. -/
theorem opNorm_inclusion_le {T : ℝ} [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ‖(inclusion h : Sobolev T m₂ →L[ℝ] Sobolev T m₁)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `inclusion h` is norm-nonincreasing (`‖inclusion h u‖ ≤ ‖u‖`). -/
theorem norm_inclusion_le {T : ℝ} [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : Sobolev T m₂) :
    ‖inclusion h u‖ ≤ ‖u‖ :=
  (inclusion h).le_opNorm u |>.trans (mul_le_of_le_one_left (norm_nonneg u) (opNorm_inclusion_le h))

/-- Injectivity of `inclusion h`. -/
theorem inclusion_injective {T : ℝ} [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Function.Injective (inclusion h : Sobolev T m₂ →L[ℝ] Sobolev T m₁) :=
  fun _ _ hab ↦ ext_coeff fun n ↦ by simpa using congrArg (fun w ↦ w.coeff n) hab

/-- Density of `Sobolev T m₂` inside `Sobolev T m₁` along `inclusion h`. -/
theorem denseRange_inclusion {T : ℝ} [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    DenseRange (inclusion h : Sobolev T m₂ →L[ℝ] Sobolev T m₁) := by
  intro u
  let scale (k : ℤ) : ℝ :=
    match k with
    | (0 : ℤ) => 1
    | ((j + 1 : ℕ) : ℤ) =>
        derivWeight T m₂ ((j + 1 : ℕ) : ℤ) / derivWeight T m₁ ((j + 1 : ℕ) : ℤ)
    | Int.negSucc j =>
        derivWeight T m₂ ((j + 1 : ℕ) : ℤ) / derivWeight T m₁ ((j + 1 : ℕ) : ℤ)
  have hsingle (k : ℤ) (r : ℝ) :
      ∃ w : Sobolev T m₂, inclusion h w = (toRealℓ2 T m₁).symm (lp.single 2 k r) := by
    refine ⟨(toRealℓ2 T m₂).symm (lp.single 2 k (scale k * r)), ext_coeff fun n ↦ ?_⟩
    rw [coeff_inclusion]
    match n with
    | (0 : ℤ) =>
      simp only [coeff_toRealℓ2_symm_zero, lp.single_apply, Pi.single_apply]
      by_cases hk : k = 0
      · subst hk; simp [scale]
      · have h0 : (0 : ℤ) ≠ k := Ne.symm hk
        change (((if (0 : ℤ) = k then scale k * r else 0) / Real.sqrt T : ℝ) : ℂ) =
          (((if (0 : ℤ) = k then r else 0) / Real.sqrt T : ℝ) : ℂ)
        simp [h0]
    | ((j + 1 : ℕ) : ℤ) =>
      let idx : ℤ := ((j + 1 : ℕ) : ℤ)
      have hw₂ : derivWeight T m₂ idx ≠ 0 := (derivWeight_pos T m₂ idx).ne'
      have hre (m : ℕ) (c : ℝ) :
          (((toRealℓ2 T m).symm (lp.single 2 k c)).coeff ((j + 1 : ℕ) : ℤ)).re =
            (if idx = k then c else 0) / (Real.sqrt 2 * derivWeight T m idx) := by
        rw [coeff_toRealℓ2_symm_nat_succ, lp.single_apply, Pi.single_apply]
      have him (m : ℕ) (c : ℝ) :
          (((toRealℓ2 T m).symm (lp.single 2 k c)).coeff ((j + 1 : ℕ) : ℤ)).im =
            -((if Int.negSucc j = k then c else 0) / (Real.sqrt 2 * derivWeight T m idx)) := by
        simp only [coeff_toRealℓ2_symm_nat_succ, lp.single_apply, Pi.single_apply]; rfl
      apply Complex.ext
      · rw [hre, hre]
        by_cases hk : idx = k
        · subst hk
          have hsc : scale ((j + 1 : ℕ) : ℤ) =
              derivWeight T m₂ idx / derivWeight T m₁ idx := rfl
          simp only [ite_true]; rw [hsc]; field_simp
        · simp [hk]
      · rw [him, him]
        by_cases hneg : Int.negSucc j = k
        · subst hneg
          have hsc : scale (Int.negSucc j) = derivWeight T m₂ idx / derivWeight T m₁ idx := rfl
          simp only [ite_true]; rw [hsc]; field_simp
        · simp [hneg]
    | Int.negSucc j =>
      let idx : ℤ := ((j + 1 : ℕ) : ℤ)
      have hw₂ : derivWeight T m₂ idx ≠ 0 := (derivWeight_pos T m₂ idx).ne'
      have hre (m : ℕ) (c : ℝ) :
          (((toRealℓ2 T m).symm (lp.single 2 k c)).coeff (Int.negSucc j)).re =
            (if idx = k then c else 0) / (Real.sqrt 2 * derivWeight T m idx) := by
        rw [coeff_toRealℓ2_symm_negSucc, lp.single_apply, Pi.single_apply]
      have him (m : ℕ) (c : ℝ) :
          (((toRealℓ2 T m).symm (lp.single 2 k c)).coeff (Int.negSucc j)).im =
            (if Int.negSucc j = k then c else 0) / (Real.sqrt 2 * derivWeight T m idx) := by
        simp only [coeff_toRealℓ2_symm_negSucc, lp.single_apply, Pi.single_apply]; rfl
      apply Complex.ext
      · rw [hre, hre]
        by_cases hk : idx = k
        · subst hk
          have hsc : scale ((j + 1 : ℕ) : ℤ) =
              derivWeight T m₂ idx / derivWeight T m₁ idx := rfl
          simp only [ite_true]; rw [hsc]; field_simp
        · simp [hk]
      · rw [him, him]
        by_cases hneg : Int.negSucc j = k
        · subst hneg
          have hsc : scale (Int.negSucc j) = derivWeight T m₂ idx / derivWeight T m₁ idx := rfl
          simp only [ite_true]; rw [hsc]; field_simp
        · simp [hneg]
  have hsum := (lp.hasSum_single (p := 2) (by norm_num) (toRealℓ2 T m₁ u)).mapL
    ((toRealℓ2ₗᵢ T m₁).symm.toContinuousLinearEquiv : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] Sobolev T m₁)
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    coe_toRealℓ2ₗᵢ_symm, LinearEquiv.symm_apply_apply] at hsum
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun S ↦ ?_)
  choose w hw using fun k : ℤ ↦ hsingle k (toRealℓ2 T m₁ u k)
  exact ⟨∑ k ∈ S, w k, by simp [map_sum, hw]⟩

private theorem star_derivFactor (T : ℝ) (n : ℤ) :
    star (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) =
      (2 * Real.pi * Complex.I * (-n : ℤ) / T : ℂ) := by
  simp [RCLike.star_def, div_eq_mul_inv]

/-- First-order periodic derivative `Sobolev T (m + 1) →L[ℝ] Sobolev T m`, delegating to
`TauCeti.CircleSobolev.derivative` (Fourier multiplier `2π i n / T`). -/
def derivCLM (T : ℝ) [hT : Fact (0 < T)] {m : ℕ} :
    Sobolev T (m + 1) →L[ℝ] Sobolev T m :=
  LinearMap.mkContinuous
    { toFun u :=
        ⟨TauCeti.CircleSobolev.derivative T (by push_cast; rfl) u.toCircleSobolev,
          fun n ↦ by
            simp only [TauCeti.CircleSobolev.coeff_derivative, smul_eq_mul, u.coeff_neg_eq_conj n,
              star_mul', star_derivFactor T n]⟩
      map_add' u v := by
        apply ext_coeff; intro n
        change (TauCeti.CircleSobolev.derivative T (by push_cast; rfl)
          (u + v).toCircleSobolev).coeff n =
          (TauCeti.CircleSobolev.derivative T (by push_cast; rfl) u.toCircleSobolev).coeff n +
            (TauCeti.CircleSobolev.derivative T (by push_cast; rfl) v.toCircleSobolev).coeff n
        simp
      map_smul' r u := by
        apply ext_coeff; intro n
        change (TauCeti.CircleSobolev.derivative T (by push_cast; rfl)
          (r • u).toCircleSobolev).coeff n =
          r • (TauCeti.CircleSobolev.derivative T (by push_cast; rfl) u.toCircleSobolev).coeff n
        rw [TauCeti.CircleSobolev.coeff_derivative, TauCeti.CircleSobolev.coeff_derivative,
          toCircleSobolev_smul, TauCeti.CircleSobolev.coeff_real_smul, Pi.smul_apply,
          Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul]
        ring }
    1 fun u ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [coeff_def, TauCeti.CircleSobolev.coeff_derivative, smul_eq_mul, norm_mul,
        TauCeti.norm_two_pi_I_mul_intCast_div hT.out, ← coeff_def, derivWeightSq_succ, mul_pow]
      have hsq : (2 * Real.pi / T * |(n : ℝ)|) ^ 2 = (2 * Real.pi * (n : ℝ) / T) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [hsq]
      nlinarith [hT.out.le, sq_nonneg ‖u.coeff n‖]

@[simp, grind =] theorem coeff_derivCLM (T : ℝ) [Fact (0 < T)] {m : ℕ}
    (u : Sobolev T (m + 1)) (n : ℤ) :
    (derivCLM T u).coeff n = (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) * u.coeff n := by
  change (TauCeti.CircleSobolev.derivative T (by push_cast; rfl) u.toCircleSobolev).coeff n = _
  rw [TauCeti.CircleSobolev.coeff_derivative, smul_eq_mul, coeff_def]

@[simp] theorem toCircleSobolev_derivCLM (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T (m + 1)) :
    (derivCLM T u).toCircleSobolev =
      TauCeti.CircleSobolev.derivative T (by push_cast; rfl) u.toCircleSobolev := rfl

/-- `derivCLM` is norm-nonincreasing (`‖derivCLM T u‖ ≤ ‖u‖`). -/
theorem norm_derivCLM_le (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T (m + 1)) :
    ‖derivCLM T u‖ ≤ ‖u‖ :=
  (derivCLM T).le_opNorm u |>.trans
    (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

@[simp] theorem inclusion_derivCLM (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : Sobolev T (m₂ + 1)) :
    inclusion h (derivCLM T u) = derivCLM T (inclusion (Nat.add_le_add_right h 1) u) :=
  ext_coeff fun _ ↦ by simp

/-- Second-order periodic derivative `Sobolev T (m + 2) →L[ℝ] Sobolev T m`. -/
def deriv2CLM (T : ℝ) [Fact (0 < T)] {m : ℕ} : Sobolev T (m + 2) →L[ℝ] Sobolev T m :=
  (derivCLM T (m := m)).comp (derivCLM T (m := m + 1))

/-- Definitional unfolding of `deriv2CLM`. -/
theorem deriv2CLM_def (T : ℝ) [Fact (0 < T)] {m : ℕ} :
    (deriv2CLM T : Sobolev T (m + 2) →L[ℝ] Sobolev T m) =
      (derivCLM T (m := m)).comp (derivCLM T (m := m + 1)) := rfl

@[simp, grind =] theorem deriv2CLM_apply (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T (m + 2)) :
    deriv2CLM T u = derivCLM T (derivCLM T u) := rfl

theorem memℓp_iterDeriv (T : ℝ) [hT : Fact (0 < T)] {m : ℕ} (j : ℕ) (hj : j ≤ m)
    (u : Sobolev T m) :
    Memℓp (fun n ↦ TauCeti.CircleSobolev.weight ((m - j : ℕ) : ℝ) n •
      ((2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j • u.coeff n)) 2 := by
  refine TauCeti.CircleSobolev.memℓp_of_forall_le (a := u.toCircleSobolev)
    (C := max 1 (2 * Real.pi / T) ^ j) fun n ↦ ?_
  rw [smul_eq_mul, norm_mul, norm_pow, TauCeti.norm_two_pi_I_mul_intCast_div hT.out, mul_pow]
  have hM : (2 * Real.pi / T) ^ j ≤ max 1 (2 * Real.pi / T) ^ j :=
    pow_le_pow_left₀ (div_nonneg (by positivity) hT.out.le) (le_max_right _ _) j
  have hw : TauCeti.CircleSobolev.weight ((m - j : ℕ) : ℝ) n * |(n : ℝ)| ^ j ≤
      TauCeti.CircleSobolev.weight (m : ℝ) n := by
    have hm_eq : (m : ℝ) = ((m - j : ℕ) : ℝ) + (j : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hj).symm
    rw [hm_eq, TauCeti.CircleSobolev.weight_add, TauCeti.CircleSobolev.weight_def (j : ℝ),
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) j)
      (TauCeti.CircleSobolev.weight_nonneg _ n)
  have h1 := mul_le_mul hM hw
    (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ n) (pow_nonneg (abs_nonneg _) j))
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) j)
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (u.coeff n))
  calc TauCeti.CircleSobolev.weight ((m - j : ℕ) : ℝ) n *
        ((2 * Real.pi / T) ^ j * |(n : ℝ)| ^ j * ‖u.coeff n‖)
      = (2 * Real.pi / T) ^ j *
          (TauCeti.CircleSobolev.weight ((m - j : ℕ) : ℝ) n * |(n : ℝ)| ^ j) * ‖u.coeff n‖ := by
        ring
    _ ≤ max 1 (2 * Real.pi / T) ^ j *
          TauCeti.CircleSobolev.weight (m : ℝ) n * ‖u.coeff n‖ := h2
    _ = max 1 (2 * Real.pi / T) ^ j *
          (TauCeti.CircleSobolev.weight (m : ℝ) n * ‖u.toCircleSobolev.coeff n‖) := by
        rw [coeff_def]; ring

/-- Underlying ℝ-linear map for iterated periodic differentiation of order `j ≤ m`. -/
def iterDerivLinear (T : ℝ) [Fact (0 < T)] {m : ℕ} (j : ℕ) (hj : j ≤ m) :
    Sobolev T m →ₗ[ℝ] Sobolev T (m - j) where
  toFun u :=
    ⟨⟨fun n ↦ (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j • u.coeff n,
        memℓp_iterDeriv T j hj u⟩,
      fun n ↦ by
        simp only [smul_eq_mul, u.coeff_neg_index n, star_mul', star_pow, star_derivFactor T n]⟩
  map_add' u v := by
    apply ext_coeff; intro n
    change (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j • (u + v).coeff n =
      (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j • u.coeff n +
        (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j • v.coeff n
    rw [coeff_add, smul_add]
  map_smul' r u := by
    apply ext_coeff; intro n
    change (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j • (r • u).coeff n =
      r • ((2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j • u.coeff n)
    rw [coeff_smul, smul_comm]

/-- Iterated periodic derivative of order `j ≤ m` (`Sobolev T m →L[ℝ] Sobolev T (m - j)`),
multiplying the `n`-th Fourier coefficient by `(2π i n / T) ^ j`. -/
def iterDerivCLM (T : ℝ) [hT : Fact (0 < T)] {m : ℕ} (j : ℕ) (hj : j ≤ m) :
    Sobolev T m →L[ℝ] Sobolev T (m - j) :=
  LinearMap.mkContinuous (iterDerivLinear T j hj) 1 fun u ↦ by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
    have hc : (iterDerivLinear T j hj u).coeff n =
        (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j * u.coeff n := rfl
    rw [hc, norm_mul, norm_pow, TauCeti.norm_two_pi_I_mul_intCast_div hT.out]
    have hpow_sq : ((2 * Real.pi / T * |(n : ℝ)|) ^ j) ^ 2 =
        (2 * Real.pi * (n : ℝ) / T) ^ (2 * j) := by
      rw [← pow_mul, mul_comm j 2, pow_mul, pow_mul, mul_pow, sq_abs]
      congr 1; ring
    have hshift : (2 * Real.pi * (n : ℝ) / T) ^ (2 * j) * derivWeightSq T (m - j) n ≤
        derivWeightSq T m n := by
      rw [derivWeightSq_def, Finset.mul_sum, derivWeightSq_def]
      have himg : Finset.image (fun k ↦ j + k) (Finset.range (m - j + 1)) ⊆
          Finset.range (m + 1) := by
        intro l hl
        rcases Finset.mem_image.1 hl with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk ⊢; omega
      calc ∑ k ∈ Finset.range (m - j + 1),
            (2 * Real.pi * (n : ℝ) / T) ^ (2 * j) * (2 * Real.pi * (n : ℝ) / T) ^ (2 * k)
          = ∑ l ∈ Finset.image (fun k ↦ j + k) (Finset.range (m - j + 1)),
              (2 * Real.pi * (n : ℝ) / T) ^ (2 * l) := by
            rw [Finset.sum_image fun a _ b _ hab ↦ Nat.add_left_cancel hab]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_add, pow_add]
        _ ≤ ∑ l ∈ Finset.range (m + 1), (2 * Real.pi * (n : ℝ) / T) ^ (2 * l) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun l _ _ ↦ even_pow_nonneg _ l
    rw [mul_pow, hpow_sq, show T * derivWeightSq T (m - j) n *
      ((2 * Real.pi * (n : ℝ) / T) ^ (2 * j) * ‖u.coeff n‖ ^ 2) =
      T * ((2 * Real.pi * (n : ℝ) / T) ^ (2 * j) * derivWeightSq T (m - j) n) *
      ‖u.coeff n‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hT.out.le) (sq_nonneg _)

@[simp, grind =] theorem coeff_iterDerivCLM (T : ℝ) [Fact (0 < T)] {m : ℕ} (j : ℕ) (hj : j ≤ m)
    (u : Sobolev T m) (n : ℤ) :
    (iterDerivCLM T j hj u).coeff n =
      (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j * u.coeff n := rfl

/-- Order-zero iterated derivative is the identity on `Sobolev T m`. -/
theorem iterDerivCLM_zero (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T m) :
    iterDerivCLM T 0 (Nat.zero_le m) u = u :=
  ext_coeff fun n ↦ by rw [coeff_iterDerivCLM, pow_zero, one_mul]

/-- Order-one iterated derivative coincides with `derivCLM`. -/
theorem iterDerivCLM_one (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T (m + 1)) :
    iterDerivCLM T 1 (Nat.le_add_left 1 m) u = derivCLM T u :=
  ext_coeff fun n ↦ by rw [coeff_iterDerivCLM, pow_one, coeff_derivCLM]

/-- Order-two iterated derivative coincides with `deriv2CLM`. -/
theorem iterDerivCLM_two (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T (m + 2)) :
    iterDerivCLM T 2 (Nat.le_add_left 2 m) u = deriv2CLM T u :=
  ext_coeff fun n ↦ by
    rw [coeff_iterDerivCLM, deriv2CLM_apply, coeff_derivCLM, coeff_derivCLM, sq, mul_assoc]

/-- Recursive compatibility: `iterDerivCLM T (j + 1)` on `Sobolev T (m + 1)` agrees with
`iterDerivCLM T j` composed with `derivCLM T`. -/
theorem iterDerivCLM_succ (T : ℝ) [Fact (0 < T)] {m j : ℕ} (hj : j ≤ m)
    (u : Sobolev T (m + 1)) :
    (iterDerivCLM T (j + 1) (Nat.succ_le_succ hj) u : Sobolev T (m + 1 - (j + 1))) =
      (Nat.succ_sub_succ m j).symm ▸ iterDerivCLM T j hj (derivCLM T u) := by
  have hcast : ∀ (a b : ℕ) (h : a = b) (w : Sobolev T a) (n : ℤ),
      (h ▸ w).coeff n = w.coeff n := by
    rintro a _ rfl w n; rfl
  apply ext_coeff; intro n
  rw [hcast _ _ (Nat.succ_sub_succ m j).symm, coeff_iterDerivCLM, coeff_iterDerivCLM,
    coeff_derivCLM, pow_succ]
  ring

end Operators

/-! ### `L²` Identification (`equivLpZero`, `toLp`) and Physical-Space Inner Product -/

section LpBridge

private theorem ae_volume_iff_haar (T : ℝ) [hT : Fact (0 < T)] {P : AddCircle T → Prop} :
    (∀ᵐ x ∂(volume : Measure (AddCircle T)), P x) ↔
      ∀ᵐ x ∂AddCircle.haarAddCircle (T := T), P x := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 hT.out).ne'

/-- Inclusion of `Sobolev T m` into complex `TauCeti.CircleSobolev 0 ℂ`. -/
def toCircleZero (T : ℝ) (m : ℕ) (u : Sobolev T m) : TauCeti.CircleSobolev 0 ℂ :=
  TauCeti.CircleSobolev.inclusion (Nat.cast_nonneg m) u.toCircleSobolev

private theorem star_toLpₗᵢ_eq_self (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    star (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T m u)) =
      TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T m u) := by
  refine fourierBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [fourierBasis_repr, fourierBasis_repr, Lp.fourierCoeff_star,
    TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ, TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ,
    toCircleZero, TauCeti.CircleSobolev.coeff_inclusion]
  have hconj : star (u.toCircleSobolev.coeff (-n)) = u.toCircleSobolev.coeff n := by
    rw [u.coeff_neg_eq_conj, star_star]
  simpa [RCLike.star_def] using hconj

private theorem ae_im_toLpₗᵢ_eq_zero (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    ∀ᵐ x ∂AddCircle.haarAddCircle (T := T),
      (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T m u) x).im = 0 := by
  have hae : star (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T m u)) =ᵐ[AddCircle.haarAddCircle]
      TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T m u) := by
    rw [star_toLpₗᵢ_eq_self T m u]
  filter_upwards [Lp.coeFn_star (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T m u)), hae]
    with x hx₁ hx₂
  rw [hx₁, Pi.star_apply, RCLike.star_def] at hx₂
  have him := congrArg Complex.im hx₂
  simp only [Complex.conj_im] at him; linarith

theorem memLp_volume_of_haar (T : ℝ) [Fact (0 < T)]
    {f : AddCircle T → ℝ} (hf : MemLp f 2 (AddCircle.haarAddCircle (T := T))) :
    MemLp f 2 (volume : Measure (AddCircle T)) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem memLp_haar_of_volume (T : ℝ) [hT : Fact (0 < T)]
    {g : AddCircle T → ℝ} (hg : MemLp g 2 (volume : Measure (AddCircle T))) :
    MemLp g 2 (AddCircle.haarAddCircle (T := T)) := by
  have hc0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT.out).ne'
  have hmem := hg.smul_measure (c := (ENNReal.ofReal T)⁻¹) (ENNReal.inv_ne_top.2 hc0)
  rwa [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul] at hmem

/-- Underlying map from `Sobolev T 0` to `Lp ℝ 2 (volume : Measure (AddCircle T))`. -/
def toLpZeroFun (T : ℝ) [Fact (0 < T)] (u : Sobolev T 0) :
    Lp ℝ 2 (volume : Measure (AddCircle T)) :=
  let fHaar := Complex.reCLM.compLpL 2 AddCircle.haarAddCircle
    (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u))
  (memLp_volume_of_haar T (Lp.memLp fHaar)).toLp (⇑fHaar)

private theorem coeFn_toLpZeroFun_haar (T : ℝ) [Fact (0 < T)] (u : Sobolev T 0) :
    (toLpZeroFun T u : AddCircle T → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u) x).re := by
  let fHaar : Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) :=
    Complex.reCLM.compLpL 2 AddCircle.haarAddCircle
      (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u))
  have h1' : (toLpZeroFun T u : AddCircle T → ℝ) =ᵐ[AddCircle.haarAddCircle] fHaar :=
    (ae_volume_iff_haar T).1 (MemLp.coeFn_toLp (memLp_volume_of_haar T (Lp.memLp fHaar)))
  exact h1'.trans (Complex.reCLM.coeFn_compLpL (p := 2) (μ := AddCircle.haarAddCircle)
    (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u)))

/-- Inverse map from `Lp ℝ 2 (volume : Measure (AddCircle T))` to `Sobolev T 0`. -/
def ofLpZeroFun (T : ℝ) [Fact (0 < T)]
    (g : Lp ℝ 2 (volume : Measure (AddCircle T))) : Sobolev T 0 :=
  let gHaar : Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) :=
    (memLp_haar_of_volume T (Lp.memLp g)).toLp (⇑g)
  let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
    Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle gHaar
  ⟨⟨((TauCeti.CircleSobolev.toLpₗᵢ T).symm F).coeff,
      by simpa using ((TauCeti.CircleSobolev.toLpₗᵢ T).symm F).memℓp_weight_smul_coeff⟩,
    fun n ↦ by
      have hstar : star F = F := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_star F,
          ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM gHaar]
          with x hx₁ hx₂
        rw [hx₁, Pi.star_apply, hx₂, Complex.ofRealCLM_apply, RCLike.star_def,
          Complex.conj_ofReal]
      change ((TauCeti.CircleSobolev.toLpₗᵢ T).symm F).coeff (-n) =
        star (((TauCeti.CircleSobolev.toLpₗᵢ T).symm F).coeff n)
      rw [TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm, TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm]
      have hfc : star (fourierCoeff (F : AddCircle T → ℂ) n) =
          fourierCoeff (F : AddCircle T → ℂ) (-n) := by
        rw [← neg_neg n, ← Lp.fourierCoeff_star, hstar, neg_neg]
      exact hfc.symm⟩

/-- Isometric linear equivalence `Sobolev T 0 ≃ₗᵢ[ℝ] Lp ℝ 2 volume` identifying order-`0` real
periodic Sobolev elements with square-integrable real functions for `volume` on `AddCircle T`. -/
def equivLpZero (T : ℝ) [hT : Fact (0 < T)] :
    Sobolev T 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (AddCircle T)) where
  toFun := toLpZeroFun T
  map_add' u v := by
    apply Lp.ext
    rw [Filter.EventuallyEq, ae_volume_iff_haar T]
    have hadd : ((toLpZeroFun T u + toLpZeroFun T v : Lp ℝ 2 (volume : Measure (AddCircle T))) :
        AddCircle T → ℝ) =ᵐ[AddCircle.haarAddCircle]
        fun x ↦ toLpZeroFun T u x + toLpZeroFun T v x :=
      (ae_volume_iff_haar T).1 (Lp.coeFn_add _ _)
    have hmap : TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 (u + v)) =
        TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u) +
          TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 v) := by
      have h0 : toCircleZero T 0 (u + v) = toCircleZero T 0 u + toCircleZero T 0 v := by
        apply TauCeti.CircleSobolev.ext; ext n; simp [toCircleZero]
      rw [h0, map_add]
    filter_upwards [coeFn_toLpZeroFun_haar T (u + v), hadd, coeFn_toLpZeroFun_haar T u,
      coeFn_toLpZeroFun_haar T v,
      Lp.coeFn_add (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u))
        (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 v))] with x h1 h2 h3 h4 h5
    rw [hmap] at h1
    rw [h1, h2, h3, h4, h5, Pi.add_apply, Complex.add_re]
  map_smul' r u := by
    apply Lp.ext
    rw [Filter.EventuallyEq, ae_volume_iff_haar T]
    have hsmul : ((r • toLpZeroFun T u : Lp ℝ 2 (volume : Measure (AddCircle T))) :
        AddCircle T → ℝ) =ᵐ[AddCircle.haarAddCircle] fun x ↦ r • toLpZeroFun T u x :=
      (ae_volume_iff_haar T).1 (Lp.coeFn_smul r _)
    have hmap : TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 (r • u)) =
        (r : ℂ) • TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u) := by
      have h0 : toCircleZero T 0 (r • u) = (r : ℂ) • toCircleZero T 0 u := by
        apply TauCeti.CircleSobolev.ext; ext n; simp [toCircleZero, Complex.coe_smul]
      rw [h0, map_smul]
    filter_upwards [coeFn_toLpZeroFun_haar T (r • u), hsmul, coeFn_toLpZeroFun_haar T u,
      Lp.coeFn_smul (r : ℂ) (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u))]
      with x h1 h2 h3 h4
    rw [hmap] at h1
    rw [RingHom.id_apply, h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul]
  invFun := ofLpZeroFun T
  left_inv u := by
    apply ext_coeff; intro n
    let gHaar : Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) :=
      (memLp_haar_of_volume T (Lp.memLp (toLpZeroFun T u))).toLp (⇑(toLpZeroFun T u))
    have hF : (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle gHaar :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) =
        TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u) := by
      apply Lp.ext
      filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM gHaar,
        MemLp.coeFn_toLp (memLp_haar_of_volume T (Lp.memLp (toLpZeroFun T u))),
        coeFn_toLpZeroFun_haar T u, ae_im_toLpₗᵢ_eq_zero T 0 u] with x h1 h2 h3 h4
      rw [h1, h2, h3, Complex.ofRealCLM_apply]
      exact Complex.ext rfl h4.symm
    have hcoeff : (ofLpZeroFun T (toLpZeroFun T u)).coeff n =
        ((TauCeti.CircleSobolev.toLpₗᵢ T).symm
          (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle gHaar)).coeff n := rfl
    rw [hcoeff, hF, TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm,
      TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ]
    simp [toCircleZero, coeff_def]
  right_inv g := by
    apply Lp.ext
    rw [Filter.EventuallyEq, ae_volume_iff_haar T]
    let gHaar : Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) :=
      (memLp_haar_of_volume T (Lp.memLp g)).toLp (⇑g)
    have hg : (gHaar : AddCircle T → ℝ) =ᵐ[AddCircle.haarAddCircle] g := MemLp.coeFn_toLp _
    have hinc : toCircleZero T 0 (ofLpZeroFun T g) =
        (TauCeti.CircleSobolev.toLpₗᵢ T).symm
          (Complex.ofRealCLM.compLpL 2 AddCircle.haarAddCircle gHaar) := by
      apply TauCeti.CircleSobolev.ext; ext n
      rw [toCircleZero, TauCeti.CircleSobolev.coeff_inclusion]; rfl
    filter_upwards [coeFn_toLpZeroFun_haar T (ofLpZeroFun T g),
      ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM gHaar, hg] with x h1 h2 h3
    rw [hinc, LinearIsometryEquiv.apply_symm_apply] at h1
    rw [h1, h2, Complex.ofRealCLM_apply, Complex.ofReal_re, h3]
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    set F := TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T 0 u)
    have hnorm_u : ‖u‖ ^ 2 = T * ‖F‖ ^ 2 := by
      have hF : ‖F‖ = ‖toCircleZero T 0 u‖ := (TauCeti.CircleSobolev.toLpₗᵢ T).norm_map _
      rw [hF]
      refine (hasSum_norm_sq u).unique
        (((TauCeti.CircleSobolev.hasSum_norm_sq (toCircleZero T 0 u)).mul_left T).congr_fun
          fun n ↦ ?_)
      simp [toCircleZero, coeff_def]
    change ‖toLpZeroFun T u‖ ^ 2 = ‖u‖ ^ 2
    rw [← real_inner_self_eq_norm_sq (toLpZeroFun T u), MeasureTheory.L2.inner_def, hnorm_u]
    have hint_smul : (∫ a : AddCircle T, inner ℝ (toLpZeroFun T u a) (toLpZeroFun T u a)) =
        T * ∫ a : AddCircle T, inner ℝ (toLpZeroFun T u a) (toLpZeroFun T u a)
          ∂AddCircle.haarAddCircle := by
      have hvol : (volume : Measure (AddCircle T)) =
          ENNReal.ofReal T • AddCircle.haarAddCircle := AddCircle.volume_eq_smul_haarAddCircle
      conv_lhs => arg 1; rw [hvol]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hT.out.le, smul_eq_mul]
    rw [hint_smul]
    congr 1
    have hF_sq : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle := by
      rw [@norm_sq_eq_re_inner ℂ _ _ _ _ F, MeasureTheory.L2.inner_def, RCLike.re_to_complex]
      change Complex.reCLM (∫ a, inner ℂ (F a) (F a) ∂AddCircle.haarAddCircle) = _
      rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner F F)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_re _
    rw [hF_sq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toLpZeroFun_haar T u, ae_im_toLpₗᵢ_eq_zero T 0 u] with x hx₁ hx₂
    rw [hx₁, RCLike.inner_apply, conj_trivial, Complex.sq_norm, Complex.normSq_apply, hx₂]
    ring

/-- Continuous linear map `Sobolev T m →L[ℝ] Lp ℝ 2 volume` sending a real periodic Sobolev element
to its underlying `L²(AddCircle T, volume; ℝ)` function. -/
def toLp (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    Sobolev T m →L[ℝ] Lp ℝ 2 (volume : Measure (AddCircle T)) :=
  (equivLpZero T).toContinuousLinearEquiv.toContinuousLinearMap.comp (inclusion (Nat.zero_le m))

/-- Definitional unfolding of `toLp`. -/
theorem toLp_def (T : ℝ) [Fact (0 < T)] (m : ℕ) :
    toLp T m =
      (equivLpZero T).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (inclusion (Nat.zero_le m)) := rfl

@[simp, grind =] theorem toLp_zero (T : ℝ) [Fact (0 < T)] (u : Sobolev T 0) :
    toLp T 0 u = equivLpZero T u := by simp [toLp_def]

@[simp, grind =] theorem toLp_inclusion (T : ℝ) [Fact (0 < T)] {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : Sobolev T m₂) : toLp T m₁ (inclusion h u) = toLp T m₂ u := by simp [toLp_def]

private theorem coeFn_toLp_haar (T : ℝ) [Fact (0 < T)] (m : ℕ) (u : Sobolev T m) :
    (toLp T m u : AddCircle T → ℝ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleZero T m u) x).re := by
  have h := coeFn_toLpZeroFun_haar T (inclusion (Nat.zero_le m) u)
  have hinc : toCircleZero T 0 (inclusion (Nat.zero_le m) u) = toCircleZero T m u := by
    simp [toCircleZero]
  rw [hinc] at h
  change (equivLpZero T (inclusion (Nat.zero_le m) u) : AddCircle T → ℝ)
    =ᵐ[AddCircle.haarAddCircle] _
  exact h

private theorem iterDeriv_coeff_mul_star_re (T : ℝ) [hT : Fact (0 < T)] {m : ℕ}
    (u v : Sobolev T m) (j : ℕ) (hj : j ≤ m) (n : ℤ) :
    (((iterDerivCLM T j hj u).coeff n) * star ((iterDerivCLM T j hj v).coeff n)).re =
      (2 * Real.pi * (n : ℝ) / T) ^ (2 * j) * ((u.coeff n) * star (v.coeff n)).re := by
  rw [coeff_iterDerivCLM, coeff_iterDerivCLM]
  set c : ℂ := (2 * Real.pi * Complex.I * (n : ℤ) / T : ℂ) ^ j
  have hc : c * star c = (((2 * Real.pi * (n : ℝ) / T) ^ (2 * j) : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_inj,
      norm_pow, TauCeti.norm_two_pi_I_mul_intCast_div hT.out, ← pow_mul, mul_comm j 2,
      pow_mul, pow_mul, mul_pow, sq_abs]
    congr 1; ring
  have hmul : (c * u.coeff n) * star (c * v.coeff n) =
      (c * star c) * (u.coeff n * star (v.coeff n)) := by rw [star_mul']; ring
  rw [hmul, hc, Complex.re_ofReal_mul]

/-- **Exact Physical-Space Inner Product Theorem**: the Fourier derivative-sum inner product on
`Sobolev T m` equals the sum over `j = 0, …, m` of the `L²(AddCircle T, volume)` inner products of
the `j`-th derivatives `iterDerivCLM T j`. -/
theorem inner_eq_sum_integral_iterDeriv (T : ℝ) [Fact (0 < T)] {m : ℕ} (u v : Sobolev T m) :
    ⟪u, v⟫_ℝ = ∑ j : Fin (m + 1),
      ∫ s : AddCircle T,
        toLp T (m - j.val) (iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) u) s *
          toLp T (m - j.val) (iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) v) s := by
  have hterm (j : Fin (m + 1)) :
      (∫ s : AddCircle T,
        toLp T (m - j.val) (iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) u) s *
          toLp T (m - j.val) (iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) v) s) =
        ∑' n : ℤ, T * (2 * Real.pi * (n : ℝ) / T) ^ (2 * j.val) *
          ((u.coeff n) * star (v.coeff n)).re := by
    set uj := iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) u
    set vj := iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) v
    have hint_eq :
        (∫ s : AddCircle T, toLp T (m - j.val) uj s * toLp T (m - j.val) vj s) =
          ⟪inclusion (Nat.zero_le (m - j.val)) uj,
            inclusion (Nat.zero_le (m - j.val)) vj⟫_ℝ := by
      rw [← (equivLpZero T).inner_map_map (inclusion (Nat.zero_le _) uj)
        (inclusion (Nat.zero_le _) vj), ← toLp_zero, ← toLp_zero, toLp_inclusion, toLp_inclusion,
        MeasureTheory.L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [mul_comm])
    rw [hint_eq, inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [derivWeightSq_zero_order, mul_one, coeff_inclusion, coeff_inclusion,
      iterDeriv_coeff_mul_star_re, ← mul_assoc]
  have hsummable (j : Fin (m + 1)) :
      Summable fun n : ℤ ↦ T * (2 * Real.pi * (n : ℝ) / T) ^ (2 * j.val) *
        ((u.coeff n) * star (v.coeff n)).re := by
    refine (hasSum_inner
      (inclusion (Nat.zero_le _) (iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) u))
      (inclusion (Nat.zero_le _) (iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) v))).summable
        |>.congr fun n ↦ ?_
    rw [derivWeightSq_zero_order, mul_one, coeff_inclusion, coeff_inclusion,
      iterDeriv_coeff_mul_star_re, ← mul_assoc]
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (fun j _ ↦ hsummable j), inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ T * (2 * Real.pi * (n : ℝ) / T) ^ (2 * k) *
    ((u.coeff n) * star (v.coeff n)).re), derivWeightSq_def, Finset.mul_sum, Finset.sum_mul]

/-- **Exact Physical-Space Norm Theorem**: the squared norm on `Sobolev T m` equals the sum over
`j = 0, …, m` of the `L²(AddCircle T, volume)` squared norms of the `j`-th derivatives. -/
theorem norm_sq_eq_sum_integral_iterDeriv (T : ℝ) [Fact (0 < T)] {m : ℕ} (u : Sobolev T m) :
    ‖u‖ ^ 2 = ∑ j : Fin (m + 1),
      ∫ s : AddCircle T,
        (toLp T (m - j.val) (iterDerivCLM T j.val (Nat.lt_succ_iff.mp j.isLt) u) s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_integral_iterDeriv]
  exact Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun s ↦ by ring)

/-- Second-order specialization (`m = 2`) of the physical-space inner product:
`⟪u, v⟫_ℝ = ∫ u * v + ∫ u' * v' + ∫ u'' * v''` on `AddCircle T`. -/
theorem inner_two_eq_integral (T : ℝ) [Fact (0 < T)] (u v : Sobolev T 2) :
    ⟪u, v⟫_ℝ =
      (∫ s : AddCircle T, toLp T 2 u s * toLp T 2 v s) +
        (∫ s : AddCircle T, toLp T 1 (derivCLM T u) s * toLp T 1 (derivCLM T v) s) +
        ∫ s : AddCircle T, toLp T 0 (deriv2CLM T u) s * toLp T 0 (deriv2CLM T v) s := by
  rw [inner_eq_sum_integral_iterDeriv T u v, Fin.sum_univ_three]
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h0u : iterDerivCLM T 0 (Nat.lt_succ_iff.mp (0 : Fin 3).isLt) u = u :=
    iterDerivCLM_zero T u
  have h0v : iterDerivCLM T 0 (Nat.lt_succ_iff.mp (0 : Fin 3).isLt) v = v :=
    iterDerivCLM_zero T v
  have h1u : iterDerivCLM T 1 (Nat.lt_succ_iff.mp (1 : Fin 3).isLt) u = derivCLM T u :=
    iterDerivCLM_one T u
  have h1v : iterDerivCLM T 1 (Nat.lt_succ_iff.mp (1 : Fin 3).isLt) v = derivCLM T v :=
    iterDerivCLM_one T v
  have h2u : iterDerivCLM T 2 (Nat.lt_succ_iff.mp (2 : Fin 3).isLt) u = deriv2CLM T u :=
    iterDerivCLM_two T u
  have h2v : iterDerivCLM T 2 (Nat.lt_succ_iff.mp (2 : Fin 3).isLt) v = deriv2CLM T v :=
    iterDerivCLM_two T v
  rw [h0u, h0v, h1u, h1v, h2u, h2v]

/-- Second-order specialization (`m = 2`) of the physical-space squared norm:
`‖u‖ ^ 2 = ∫ u^2 + ∫ (u')^2 + ∫ (u'')^2` on `AddCircle T`. -/
theorem norm_sq_two_eq_integral (T : ℝ) [Fact (0 < T)] (u : Sobolev T 2) :
    ‖u‖ ^ 2 =
      (∫ s : AddCircle T, (toLp T 2 u s) ^ 2) +
        (∫ s : AddCircle T, (toLp T 1 (derivCLM T u) s) ^ 2) +
        ∫ s : AddCircle T, (toLp T 0 (deriv2CLM T u) s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_two_eq_integral]
  simp only [sq]

end LpBridge

end Sobolev

end AddCircle
