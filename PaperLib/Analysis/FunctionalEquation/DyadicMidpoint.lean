module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Dyadic Midpoint Functional Equation

Foundational real-analytic theory of the **dyadic midpoint functional operator** (centered
second-difference / Jensen midpoint defect at basepoint `a : ℝ`)
$$\Delta_a(u)(x) = u(x) + u(a) - 2 u\!\left(\frac{x + a}{2}\right) \qquad (x \in \mathbb{R})$$
and its **telescoping dyadic inverse series**
$$\mathcal{S}_a(T)(x) = \sum_{k = 0}^{\infty} 2^k T\!\left(a + \frac{x - a}{2^k}\right).$$

We establish the `ℝ`-linear API and exact finite telescoping identity for `Real.dyadicMidpointOp`,
classify homogeneous solutions differentiable at `a` on dyadically star-shaped sets and on `ℝ`,
prove basepoint tangency `deriv (dyadicMidpointOp a u) a = 0`, construct the right-inverse series
`Real.dyadicMidpointSeries` with quadratic summability/norm bounds and uniqueness on star-shaped
and convex neighborhoods of `a`, prove $C^2$ Taylor integral remainder and solvability `iff`
theorems on `Set.Ioo l r`, and exhibit explicit positive, kernel-sharpness, and obstruction
witnesses.

## Main declarations

- `Real.dyadicMidpointOp`, `Real.dyadicMidpointLinearMap`, `Real.dyadicMidpointOp_self`,
  `Real.dyadicMidpointOp_affine`: definition and `ℝ`-linear API of the dyadic midpoint operator.
- `Real.two_pow_mul_dyadicMidpointOp`, `Real.sum_range_two_pow_mul_dyadicMidpointOp`:
  single-step dyadic difference identity and exact finite telescoping sum.
- `Real.tendsto_two_pow_mul_sub_atTop`, `Real.eq_add_mul_sub_of_dyadicMidpointOp_eq_zero_on`,
  `Real.eq_add_mul_sub_of_dyadicMidpointOp_eq_zero`,
  `Real.dyadicMidpointOp_eq_zero_iff_exists_affine`, `Real.hasDerivAt_dyadicMidpointOp_self`,
  `Real.deriv_dyadicMidpointOp_self`: kernel classification and basepoint tangency.
- `Real.dyadicMidpointSeries`, `Real.dyadicMidpointOp_dyadicMidpointSeries`,
  `Real.summable_dyadicMidpointSeries_of_abs_le_sq`,
  `Real.tsum_abs_dyadicMidpointSeries_le_of_abs_le_sq`,
  `Real.hasDerivAt_dyadicMidpointSeries_of_abs_le_sq`,
  `Real.eq_dyadicMidpointSeries_iff_of_abs_le_sq`,
  `Real.eq_dyadicMidpointSeries_iff_of_convex_of_abs_le_sq`:
  telescoping dyadic inverse series, quadratic bounds, tangency, and uniqueness.
- `Real.eq_integral_iteratedDeriv_two_mul_sub`, `Real.two_pow_mul_eq_integral_iteratedDeriv_two`,
  `Real.abs_le_half_mul_sub_sq_of_iteratedDeriv_two_le`,
  `Real.tsum_abs_dyadicMidpointSeries_le_of_iteratedDeriv_two_le`,
  `Real.exists_differentiableAt_dyadicMidpointOp_eq_iff`:
  $C^2$ Taylor integral remainder, sharp quadratic bounds, and complete solvability
  characterization on open intervals `Set.Ioo l r`.
- `Real.dyadicMidpointSeries_sub_sq`,
  `Real.continuous_abs_sub_and_dyadicMidpointOp_eq_zero_and_not_affine`,
  `Real.not_exists_differentiableAt_dyadicMidpointOp_eq_sub`,
  `Real.not_summable_two_pow_mul_sub_of_ne`:
  explicit positive witness, continuous non-differentiable kernel sharpness counterexample, and
  first-order tangency obstruction witness.

## References

* Léonard Dekens, Florian Lavigne, *Front propagation of a sexual population with evolution of
  dispersion: a formal analysis*, arXiv:2105.02523 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace Real

section Operator

/-- The **dyadic midpoint operator** (centered second-difference / Jensen midpoint defect) at
basepoint `a : ℝ`, sending `u : ℝ → ℝ` to `x ↦ u x + u a - 2 * u ((x + a) / 2)`. -/
def dyadicMidpointOp (a : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x + u a - 2 * u ((x + a) / 2)

/-- Function-level definitional equality for `Real.dyadicMidpointOp`. -/
theorem dyadicMidpointOp_def (a : ℝ) (u : ℝ → ℝ) :
    dyadicMidpointOp a u = fun x ↦ u x + u a - 2 * u ((x + a) / 2) := rfl

/-- Pointwise evaluation formula for `Real.dyadicMidpointOp`. -/
@[simp low, grind =]
theorem dyadicMidpointOp_apply (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    dyadicMidpointOp a u x = u x + u a - 2 * u ((x + a) / 2) := rfl

/-- Pointwise congruence for `Real.dyadicMidpointOp` when `u` and `v` agree at `x`, `a`, and
`(x + a) / 2`. -/
theorem dyadicMidpointOp_congr {a x : ℝ} {u v : ℝ → ℝ} (hx : u x = v x) (ha : u a = v a)
    (hm : u ((x + a) / 2) = v ((x + a) / 2)) :
    dyadicMidpointOp a u x = dyadicMidpointOp a v x := by
  rw [dyadicMidpointOp_apply, dyadicMidpointOp_apply, hx, ha, hm]

/-- Evaluating `Real.dyadicMidpointOp a u` at the basepoint `a` yields `0`. -/
@[simp]
theorem dyadicMidpointOp_self (a : ℝ) (u : ℝ → ℝ) : dyadicMidpointOp a u a = 0 := by
  rw [dyadicMidpointOp_apply, add_self_div_two]; ring

/-- `Real.dyadicMidpointOp a` preserves pointwise addition of functions. -/
theorem dyadicMidpointOp_add (a : ℝ) (u v : ℝ → ℝ) :
    dyadicMidpointOp a (u + v) = dyadicMidpointOp a u + dyadicMidpointOp a v := by
  ext x; simp only [Pi.add_apply, dyadicMidpointOp_apply]; ring

/-- Pointwise additivity of `Real.dyadicMidpointOp a`. -/
theorem dyadicMidpointOp_add_apply (a : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    dyadicMidpointOp a (fun t ↦ u t + v t) x = dyadicMidpointOp a u x + dyadicMidpointOp a v x :=
  congrFun (dyadicMidpointOp_add a u v) x

/-- `Real.dyadicMidpointOp a` preserves pointwise subtraction of functions. -/
theorem dyadicMidpointOp_sub (a : ℝ) (u v : ℝ → ℝ) :
    dyadicMidpointOp a (u - v) = dyadicMidpointOp a u - dyadicMidpointOp a v := by
  ext x; simp only [Pi.sub_apply, dyadicMidpointOp_apply]; ring

/-- Pointwise compatibility of `Real.dyadicMidpointOp a` with subtraction. -/
theorem dyadicMidpointOp_sub_apply (a : ℝ) (u v : ℝ → ℝ) (x : ℝ) :
    dyadicMidpointOp a (fun t ↦ u t - v t) x = dyadicMidpointOp a u x - dyadicMidpointOp a v x :=
  congrFun (dyadicMidpointOp_sub a u v) x

/-- `Real.dyadicMidpointOp a` commutes with pointwise negation of functions. -/
theorem dyadicMidpointOp_neg (a : ℝ) (u : ℝ → ℝ) :
    dyadicMidpointOp a (-u) = -dyadicMidpointOp a u := by
  ext x; simp only [Pi.neg_apply, dyadicMidpointOp_apply]; ring

/-- Pointwise compatibility of `Real.dyadicMidpointOp a` with negation. -/
theorem dyadicMidpointOp_neg_apply (a : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    dyadicMidpointOp a (fun t ↦ -u t) x = -dyadicMidpointOp a u x :=
  congrFun (dyadicMidpointOp_neg a u) x

/-- `Real.dyadicMidpointOp a` commutes with real scalar multiplication. -/
theorem dyadicMidpointOp_smul (a c : ℝ) (u : ℝ → ℝ) :
    dyadicMidpointOp a (c • u) = c • dyadicMidpointOp a u := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul, dyadicMidpointOp_apply]; ring

/-- Pointwise compatibility of `Real.dyadicMidpointOp a` with scalar multiplication. -/
theorem dyadicMidpointOp_smul_apply (a c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    dyadicMidpointOp a (c • u) x = c * dyadicMidpointOp a u x :=
  congrFun (dyadicMidpointOp_smul a c u) x

/-- Pointwise compatibility of `Real.dyadicMidpointOp a` with constant left multiplication. -/
theorem dyadicMidpointOp_const_mul (a c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    dyadicMidpointOp a (fun t ↦ c * u t) x = c * dyadicMidpointOp a u x :=
  congrFun (dyadicMidpointOp_smul a c u) x

/-- `Real.dyadicMidpointOp a` maps the zero function to `0`. -/
@[simp]
theorem dyadicMidpointOp_zero (a : ℝ) : dyadicMidpointOp a 0 = 0 := by
  ext x; simp only [Pi.zero_apply, dyadicMidpointOp_apply]; ring

/-- `Real.dyadicMidpointOp a` annihilates every constant function. -/
@[simp]
theorem dyadicMidpointOp_const (a c : ℝ) : dyadicMidpointOp a (fun _ ↦ c) = 0 := by
  ext x; simp only [Pi.zero_apply, dyadicMidpointOp_apply]; ring

/-- Every affine function `t ↦ c₀ + c₁ * t` lies in the kernel of `Real.dyadicMidpointOp a`. -/
@[simp]
theorem dyadicMidpointOp_affine (a c₀ c₁ x : ℝ) :
    dyadicMidpointOp a (fun t ↦ c₀ + c₁ * t) x = 0 := by
  rw [dyadicMidpointOp_apply]; ring

/-- Function-level vanishing of `Real.dyadicMidpointOp a` on affine functions. -/
theorem dyadicMidpointOp_affine_fun (a c₀ c₁ : ℝ) :
    dyadicMidpointOp a (fun t ↦ c₀ + c₁ * t) = 0 :=
  funext (dyadicMidpointOp_affine a c₀ c₁)

/-- `Real.dyadicMidpointOp a` bundled as an `ℝ`-linear endomorphism of `ℝ → ℝ`. -/
def dyadicMidpointLinearMap (a : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := dyadicMidpointOp a
  map_add' := dyadicMidpointOp_add a
  map_smul' c u := by rw [RingHom.id_apply]; exact dyadicMidpointOp_smul a c u

/-- Definitional equality for `Real.dyadicMidpointLinearMap`. -/
theorem dyadicMidpointLinearMap_def (a : ℝ) (u : ℝ → ℝ) :
    dyadicMidpointLinearMap a u = dyadicMidpointOp a u := rfl

/-- Applying `Real.dyadicMidpointLinearMap a` evaluates `Real.dyadicMidpointOp a`. -/
@[simp, grind =]
theorem dyadicMidpointLinearMap_apply (a : ℝ) (u : ℝ → ℝ) :
    dyadicMidpointLinearMap a u = dyadicMidpointOp a u := rfl

end Operator

section Telescoping

private lemma dyadic_midpoint_step (a x : ℝ) (k : ℕ) :
    (a + (x - a) / (2 : ℝ) ^ k + a) / 2 = a + (x - a) / (2 : ℝ) ^ (k + 1) := by
  rw [pow_succ]; ring

/-- Single-step dyadic difference identity expressing the `k`-th weighted midpoint defect as a
telescoping difference between scales `2 ^ k` and `2 ^ (k + 1)`. -/
theorem two_pow_mul_dyadicMidpointOp (a : ℝ) (u : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * dyadicMidpointOp a u (a + (x - a) / (2 : ℝ) ^ k) =
      (2 : ℝ) ^ k * (u (a + (x - a) / (2 : ℝ) ^ k) - u a) -
        (2 : ℝ) ^ (k + 1) * (u (a + (x - a) / (2 : ℝ) ^ (k + 1)) - u a) := by
  rw [dyadicMidpointOp_apply, dyadic_midpoint_step, pow_succ]; ring

/-- **Exact finite telescoping identity** for `Real.dyadicMidpointOp`: summing the weighted
midpoint defects `2 ^ k * dyadicMidpointOp a u (a + (x - a) / 2 ^ k)` over `k ∈ Finset.range n`
yields `u x - u a - 2 ^ n * (u (a + (x - a) / 2 ^ n) - u a)`. -/
theorem sum_range_two_pow_mul_dyadicMidpointOp (a : ℝ) (u : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ k * dyadicMidpointOp a u (a + (x - a) / (2 : ℝ) ^ k) =
      u x - u a - (2 : ℝ) ^ n * (u (a + (x - a) / (2 : ℝ) ^ n) - u a) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, div_one, add_sub_cancel, one_mul,
      sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, two_pow_mul_dyadicMidpointOp]; ring

end Telescoping

section Kernel

/-- If `HasDerivAt u d a`, the rescaled dyadic secant increments
`2 ^ n * (u (a + (x - a) / 2 ^ n) - u a)` converge to `d * (x - a)` as `n → ∞`. -/
theorem tendsto_two_pow_mul_sub_atTop {a d : ℝ} {u : ℝ → ℝ} (hu : HasDerivAt u d a) (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (u (a + (x - a) / (2 : ℝ) ^ n) - u a))
      Filter.atTop (𝓝 (d * (x - a))) := by
  by_cases hx : x = a
  · subst hx
    simp only [sub_self, zero_div, add_zero, mul_zero]
    exact tendsto_const_nhds
  · have hsub_ne : x - a ≠ 0 := sub_ne_zero.mpr hx
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hstep_nhds : Filter.Tendsto (fun n : ℕ ↦ (x - a) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ (x - a) / (2 : ℝ) ^ n) = fun n : ℕ ↦ (x - a) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [one_div, inv_pow, div_eq_mul_inv]
      rw [heq]
      simpa only [mul_zero] using hpow.const_mul (x - a)
    have hstep : Filter.Tendsto (fun n : ℕ ↦ (x - a) / (2 : ℝ) ^ n)
        Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hstep_nhds, Filter.Eventually.of_forall fun n ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero hsub_ne (pow_ne_zero n two_ne_zero)
    have hslope := (hu.tendsto_slope_zero.comp hstep).const_mul (x - a)
    rw [mul_comm (x - a) d] at hslope
    refine hslope.congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul]
    have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    field_simp [hsub_ne, h2]

/-- Any set `S ⊆ ℝ` closed under taking midpoints with `a` contains the entire dyadic orbit
`a + (x - a) / 2 ^ k` of every `x ∈ S`. -/
theorem mem_of_dyadic_midpoint_closed {a x : ℝ} {S : Set ℝ}
    (hS : ∀ y ∈ S, (y + a) / 2 ∈ S) (hx : x ∈ S) (k : ℕ) :
    a + (x - a) / (2 : ℝ) ^ k ∈ S := by
  induction k with
  | zero => simpa only [pow_zero, div_one, add_sub_cancel] using hx
  | succ k ih => rw [← dyadic_midpoint_step]; exact hS _ ih

/-- Every convex set `S ⊆ ℝ` containing `a` is closed under dyadic contraction toward `a`. -/
theorem convex_dyadic_contraction_mem {a x : ℝ} {S : Set ℝ} (hS : Convex ℝ S) (ha : a ∈ S)
    (hx : x ∈ S) (k : ℕ) : a + (x - a) / (2 : ℝ) ^ k ∈ S := by
  refine mem_of_dyadic_midpoint_closed (fun y hy ↦ ?_) hx k
  have hmid : (y + a) / 2 = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • a := by
    simp only [smul_eq_mul]; ring
  rw [hmid]
  exact hS hy ha (by positivity) (by positivity) (by norm_num)

/-- **Local differentiable kernel classification** on a dyadically star-shaped set: if
`HasDerivAt u d a`, `S` is closed under `(y + a) / 2`, and `dyadicMidpointOp a u` vanishes on `S`,
then `u x = u a + d * (x - a)` for all `x ∈ S`. -/
theorem eq_add_mul_sub_of_dyadicMidpointOp_eq_zero_on {a d : ℝ} {u : ℝ → ℝ} {S : Set ℝ}
    (hu : HasDerivAt u d a) (hS : ∀ y ∈ S, (y + a) / 2 ∈ S)
    (hker : ∀ y ∈ S, dyadicMidpointOp a u y = 0) {x : ℝ} (hx : x ∈ S) :
    u x = u a + d * (x - a) := by
  have hconst : ∀ n : ℕ,
      (2 : ℝ) ^ n * (u (a + (x - a) / (2 : ℝ) ^ n) - u a) = u x - u a := fun n ↦ by
    have htel := sum_range_two_pow_mul_dyadicMidpointOp a u x n
    have hsum_zero : ∑ k ∈ Finset.range n,
        (2 : ℝ) ^ k * dyadicMidpointOp a u (a + (x - a) / (2 : ℝ) ^ k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hker _ (mem_of_dyadic_midpoint_closed hS hx k), mul_zero]
    linarith
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ n * (u (a + (x - a) / (2 : ℝ) ^ n) - u a))
      Filter.atTop (𝓝 (u x - u a)) := by
    simpa only [hconst] using (tendsto_const_nhds (x := u x - u a))
  have heq : u x - u a = d * (x - a) :=
    tendsto_nhds_unique htend (tendsto_two_pow_mul_sub_atTop hu x)
  linarith

/-- **Convex-set differentiable kernel classification**: if `S` is convex with `a ∈ S`,
`HasDerivAt u d a`, and `dyadicMidpointOp a u` vanishes on `S`, then `u x = u a + d * (x - a)` for
all `x ∈ S`. -/
theorem eq_add_mul_sub_of_dyadicMidpointOp_eq_zero_of_convex {a d : ℝ} {u : ℝ → ℝ} {S : Set ℝ}
    (hu : HasDerivAt u d a) (hS : Convex ℝ S) (ha : a ∈ S)
    (hker : ∀ y ∈ S, dyadicMidpointOp a u y = 0) {x : ℝ} (hx : x ∈ S) :
    u x = u a + d * (x - a) :=
  eq_add_mul_sub_of_dyadicMidpointOp_eq_zero_on hu (fun y hy ↦ by
    have h1 := convex_dyadic_contraction_mem hS ha hy 1
    have harg : a + (y - a) / (2 : ℝ) ^ 1 = (y + a) / 2 := by ring
    rwa [harg] at h1) hker hx

/-- **Global differentiable kernel theorem**: if `HasDerivAt u d a` and
`∀ x, dyadicMidpointOp a u x = 0`, then `u x = u a + d * (x - a)` for all `x : ℝ`. -/
theorem eq_add_mul_sub_of_dyadicMidpointOp_eq_zero {a d : ℝ} {u : ℝ → ℝ}
    (hu : HasDerivAt u d a) (hker : ∀ x, dyadicMidpointOp a u x = 0) (x : ℝ) :
    u x = u a + d * (x - a) :=
  eq_add_mul_sub_of_dyadicMidpointOp_eq_zero_on (S := Set.univ) hu
    (fun _ _ ↦ Set.mem_univ _) (fun y _ ↦ hker y) (Set.mem_univ x)

/-- **Affine kernel characterization** for functions differentiable at the basepoint `a`:
`dyadicMidpointOp a u` vanishes identically on `ℝ` if and only if `u` is affine. -/
theorem dyadicMidpointOp_eq_zero_iff_exists_affine {a : ℝ} {u : ℝ → ℝ}
    (hu : DifferentiableAt ℝ u a) :
    (∀ x, dyadicMidpointOp a u x = 0) ↔ ∃ c₀ c₁ : ℝ, ∀ x, u x = c₀ + c₁ * x := by
  constructor
  · intro hker
    refine ⟨u a - deriv u a * a, deriv u a, fun x ↦ ?_⟩
    have hx := eq_add_mul_sub_of_dyadicMidpointOp_eq_zero hu.hasDerivAt hker x
    linarith
  · rintro ⟨c₀, c₁, hc⟩ x
    rw [funext hc, dyadicMidpointOp_affine]

/-- **Necessary basepoint tangency**: if `HasDerivAt u d a`, then `dyadicMidpointOp a u` is
differentiable at `a` with derivative `0`. -/
theorem hasDerivAt_dyadicMidpointOp_self {a d : ℝ} {u : ℝ → ℝ} (hu : HasDerivAt u d a) :
    HasDerivAt (dyadicMidpointOp a u) 0 a := by
  have hmid : HasDerivAt (fun x : ℝ ↦ (x + a) / 2) (1 / 2) a := by
    simpa only [one_div, id_eq] using HasDerivAt.div_const ((hasDerivAt_id a).add_const a) (2 : ℝ)
  have hu_at_mid : HasDerivAt u d ((a + a) / 2) := by simpa only [add_self_div_two] using hu
  have hcomp : HasDerivAt (fun x : ℝ ↦ u ((x + a) / 2)) (d * (1 / 2)) a := hu_at_mid.comp a hmid
  have hcomb := (hu.add (hasDerivAt_const a (u a))).sub (HasDerivAt.const_mul (2 : ℝ) hcomp)
  rw [dyadicMidpointOp_def]
  convert hcomb using 1
  ring

/-- If `u` is differentiable at `a`, then `deriv (dyadicMidpointOp a u) a = 0`. -/
theorem deriv_dyadicMidpointOp_self {a : ℝ} {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u a) :
    deriv (dyadicMidpointOp a u) a = 0 :=
  (hasDerivAt_dyadicMidpointOp_self hu.hasDerivAt).deriv

end Kernel

section InverseSeries

/-- The **telescoping dyadic inverse series** associated to `T : ℝ → ℝ` at basepoint `a : ℝ`,
defined by `∑' k : ℕ, 2 ^ k * T (a + (x - a) / 2 ^ k)`. -/
def dyadicMidpointSeries (a : ℝ) (T : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)

/-- Function-level definitional equality for `Real.dyadicMidpointSeries`. -/
theorem dyadicMidpointSeries_def (a : ℝ) (T : ℝ → ℝ) :
    dyadicMidpointSeries a T = fun x ↦ ∑' k : ℕ, (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k) :=
  rfl

/-- Pointwise evaluation formula for `Real.dyadicMidpointSeries`. -/
@[grind =]
theorem dyadicMidpointSeries_apply (a : ℝ) (T : ℝ → ℝ) (x : ℝ) :
    dyadicMidpointSeries a T x = ∑' k : ℕ, (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k) := rfl

/-- If `T a = 0`, then `Real.dyadicMidpointSeries a T a = 0`. -/
@[simp]
theorem dyadicMidpointSeries_self_of_apply_eq_zero {a : ℝ} {T : ℝ → ℝ} (hTa : T a = 0) :
    dyadicMidpointSeries a T a = 0 := by
  simp [dyadicMidpointSeries_apply, hTa]

/-- **Pointwise right-inverse theorem**: if `T a = 0` and the dyadic series for `T` at `x` is
summable, then `dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x`. -/
theorem dyadicMidpointOp_dyadicMidpointSeries {a x : ℝ} {T : ℝ → ℝ} (hTa : T a = 0)
    (hsum : Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k))) :
    dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x := by
  rw [dyadicMidpointOp_apply, dyadicMidpointSeries_self_of_apply_eq_zero hTa, add_zero]
  have hhead := hsum.tsum_eq_zero_add
  simp only [pow_zero, div_one, add_sub_cancel, one_mul] at hhead
  have hshift : (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * T (a + (x - a) / (2 : ℝ) ^ (k + 1))) =
      fun k : ℕ ↦ 2 * ((2 : ℝ) ^ k * T (a + ((x + a) / 2 - a) / (2 : ℝ) ^ k)) := by
    ext k
    have harg : a + ((x + a) / 2 - a) / (2 : ℝ) ^ k = a + (x - a) / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [harg, pow_succ]; ring
  rw [dyadicMidpointSeries_apply a T x, hhead, hshift, tsum_mul_left, ← dyadicMidpointSeries_apply]
  ring

/-- Any function `T` satisfying `|T y| ≤ M * (y - a) ^ 2` on `S` with `a ∈ S` vanishes at `a`. -/
theorem apply_eq_zero_of_abs_le_mul_sub_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (ha : a ∈ S) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) : T a = 0 := by
  have h0 := hT a ha
  simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    abs_nonpos_iff] using h0

private lemma abs_dyadic_term_le {a M x : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) (hx : x ∈ S) (k : ℕ) :
    |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)| ≤ M * (x - a) ^ 2 * (1 / 2 : ℝ) ^ k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [abs_mul, abs_of_pos hpos]
  have hy := hT (a + (x - a) / (2 : ℝ) ^ k) (hS x hx k)
  have hsub : a + (x - a) / (2 : ℝ) ^ k - a = (x - a) / (2 : ℝ) ^ k := by ring
  rw [hsub] at hy
  calc (2 : ℝ) ^ k * |T (a + (x - a) / (2 : ℝ) ^ k)|
      ≤ (2 : ℝ) ^ k * (M * ((x - a) / (2 : ℝ) ^ k) ^ 2) := mul_le_mul_of_nonneg_left hy hpos.le
    _ = M * (x - a) ^ 2 * (1 / 2 : ℝ) ^ k := by
        have hne : (2 : ℝ) ^ k ≠ 0 := hpos.ne'
        rw [one_div, inv_pow]; field_simp [hne]

/-- **Absolute summability under a quadratic bound** on a set closed under dyadic contraction
toward `a`. -/
theorem summable_abs_dyadicMidpointSeries_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    Summable (fun k : ℕ ↦ |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_dyadic_term_le hS hT hx)
    (hasSum_geometric_two.mul_left (M * (x - a) ^ 2)).summable

/-- **Summability of `Real.dyadicMidpointSeries`** under a quadratic bound on a set closed under
dyadic contraction toward `a`. -/
theorem summable_dyadicMidpointSeries_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)) :=
  (summable_abs_dyadicMidpointSeries_of_abs_le_sq hS hT hx).of_abs

/-- Triangle-inequality bound `|dyadicMidpointSeries a T x| ≤ ∑' k, |2^k * T (...)|` under a
quadratic bound on `S`. -/
theorem abs_dyadicMidpointSeries_le_tsum_abs_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    |dyadicMidpointSeries a T x| ≤
      ∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)| := by
  simpa only [Real.norm_eq_abs, dyadicMidpointSeries_apply] using
    norm_tsum_le_tsum_norm (summable_dyadicMidpointSeries_of_abs_le_sq hS hT hx).norm

/-- Quantitative series bound `∑' k, |2^k * T (a + (x - a) / 2^k)| ≤ 2 * M * (x - a) ^ 2` under
`|T y| ≤ M * (y - a) ^ 2` on `S`. -/
theorem tsum_abs_dyadicMidpointSeries_le_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    (∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)|) ≤ 2 * M * (x - a) ^ 2 := by
  have hmaj : HasSum (fun k : ℕ ↦ M * (x - a) ^ 2 * (1 / 2 : ℝ) ^ k) (M * (x - a) ^ 2 * 2) :=
    hasSum_geometric_two.mul_left (M * (x - a) ^ 2)
  calc (∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)|)
      ≤ M * (x - a) ^ 2 * 2 := by
        rw [← hmaj.tsum_eq]
        exact Summable.tsum_le_tsum (abs_dyadic_term_le hS hT hx)
          (summable_abs_dyadicMidpointSeries_of_abs_le_sq hS hT hx) hmaj.summable
    _ = 2 * M * (x - a) ^ 2 := by ring

/-- Quantitative pointwise bound `|dyadicMidpointSeries a T x| ≤ 2 * M * (x - a) ^ 2` under
`|T y| ≤ M * (y - a) ^ 2` on `S`. -/
theorem abs_dyadicMidpointSeries_le_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    |dyadicMidpointSeries a T x| ≤ 2 * M * (x - a) ^ 2 :=
  (abs_dyadicMidpointSeries_le_tsum_abs_of_abs_le_sq hS hT hx).trans
    (tsum_abs_dyadicMidpointSeries_le_of_abs_le_sq hS hT hx)

/-- Exact inversion `dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x` on any set `S`
containing `a` and closed under dyadic contraction where `|T y| ≤ M * (y - a) ^ 2`. -/
theorem dyadicMidpointOp_dyadicMidpointSeries_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (ha : a ∈ S) (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x :=
  dyadicMidpointOp_dyadicMidpointSeries (apply_eq_zero_of_abs_le_mul_sub_sq ha hT)
    (summable_dyadicMidpointSeries_of_abs_le_sq hS hT hx)

/-- **Basepoint differentiability** of `Real.dyadicMidpointSeries`: if `S ∈ 𝓝 a` is closed under
dyadic contraction toward `a` and `|T y| ≤ M * (y - a) ^ 2` on `S`, then
`HasDerivAt (dyadicMidpointSeries a T) 0 a`. -/
theorem hasDerivAt_dyadicMidpointSeries_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS_nhds : S ∈ 𝓝 a) (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) :
    HasDerivAt (dyadicMidpointSeries a T) 0 a := by
  have ha : a ∈ S := mem_of_mem_nhds hS_nhds
  have hTa : T a = 0 := apply_eq_zero_of_abs_le_mul_sub_sq ha hT
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS_nhds
  have hy_mem : a + δ / 2 ∈ S := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
  have hM_nonneg : 0 ≤ M := by
    have hy := hT (a + δ / 2) hy_mem
    rw [add_sub_cancel_left] at hy
    nlinarith [abs_nonneg (T (a + δ / 2)), sq_pos_of_pos (half_pos hδ)]
  rw [hasDerivAt_iff_tendsto]
  have hupper : Filter.Tendsto (fun x : ℝ ↦ 2 * M * |x - a|) (𝓝 a) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ 2 * M * |x - a|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa only [sub_self, abs_zero, mul_zero] using (hcont.continuousAt (x := a)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun x ↦ by positivity) ?_
  filter_upwards [hS_nhds] with x hx
  rw [dyadicMidpointSeries_self_of_apply_eq_zero hTa, sub_zero, smul_zero, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hxa : x = a
  · subst hxa; simp only [sub_self, abs_zero, inv_zero, zero_mul, mul_zero, le_refl]
  · have habs_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
    have hbound := abs_dyadicMidpointSeries_le_of_abs_le_sq hS hT hx
    rw [← sq_abs] at hbound
    calc |x - a|⁻¹ * |dyadicMidpointSeries a T x|
        ≤ |x - a|⁻¹ * (2 * M * |x - a| ^ 2) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr habs_pos.le)
      _ = 2 * M * |x - a| := by field_simp [habs_pos.ne']

/-- **Uniqueness on a dyadically star-shaped neighborhood**: under `|T y| ≤ M * (y - a) ^ 2` on
`S ∈ 𝓝 a` closed under dyadic contraction, any `u` with `u a = 0`, `HasDerivAt u 0 a`, and
`∀ y ∈ S, dyadicMidpointOp a u y = T y` agrees with `dyadicMidpointSeries a T` on `S`. -/
theorem eq_dyadicMidpointSeries_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T u : ℝ → ℝ}
    (hS_nhds : S ∈ 𝓝 a) (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) (hua : u a = 0) (hud : HasDerivAt u 0 a)
    (huT : ∀ y ∈ S, dyadicMidpointOp a u y = T y) {x : ℝ} (hx : x ∈ S) :
    u x = dyadicMidpointSeries a T x := by
  have ha : a ∈ S := mem_of_mem_nhds hS_nhds
  have hTa : T a = 0 := apply_eq_zero_of_abs_le_mul_sub_sq ha hT
  have hSd := hasDerivAt_dyadicMidpointSeries_of_abs_le_sq hS_nhds hS hT
  have hdiff_d : HasDerivAt (u - dyadicMidpointSeries a T) 0 a := by
    simpa only [sub_zero] using hud.sub hSd
  have hmid : ∀ y ∈ S, (y + a) / 2 ∈ S := fun y hy ↦ by
    have h1 := hS y hy 1
    have heq : a + (y - a) / (2 : ℝ) ^ 1 = (y + a) / 2 := by ring
    rwa [heq] at h1
  have hker : ∀ y ∈ S, dyadicMidpointOp a (u - dyadicMidpointSeries a T) y = 0 := fun y hy ↦ by
    rw [dyadicMidpointOp_sub, Pi.sub_apply, huT y hy,
      dyadicMidpointOp_dyadicMidpointSeries_of_abs_le_sq ha hS hT hy, sub_self]
  have hval := eq_add_mul_sub_of_dyadicMidpointOp_eq_zero_on hdiff_d hmid hker hx
  simpa only [Pi.sub_apply, hua, dyadicMidpointSeries_self_of_apply_eq_zero hTa, sub_self,
    zero_mul, add_zero, sub_eq_zero] using hval

/-- **Full existence-and-uniqueness characterization** on a dyadically star-shaped neighborhood
`S ∈ 𝓝 a` under `|T y| ≤ M * (y - a) ^ 2`: `u` solves `u a = 0`, `HasDerivAt u 0 a`, and
`∀ y ∈ S, dyadicMidpointOp a u y = T y` if and only if `u` agrees with `dyadicMidpointSeries a T`
on `S`. -/
theorem eq_dyadicMidpointSeries_iff_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T u : ℝ → ℝ}
    (hS_nhds : S ∈ 𝓝 a) (hS : ∀ y ∈ S, ∀ k : ℕ, a + (y - a) / (2 : ℝ) ^ k ∈ S)
    (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) :
    (u a = 0 ∧ HasDerivAt u 0 a ∧ ∀ y ∈ S, dyadicMidpointOp a u y = T y) ↔
      ∀ x ∈ S, u x = dyadicMidpointSeries a T x := by
  have ha : a ∈ S := mem_of_mem_nhds hS_nhds
  have hTa : T a = 0 := apply_eq_zero_of_abs_le_mul_sub_sq ha hT
  constructor
  · rintro ⟨hua, hud, huT⟩ x hx
    exact eq_dyadicMidpointSeries_of_abs_le_sq hS_nhds hS hT hua hud huT hx
  · intro heq
    refine ⟨by rw [heq a ha, dyadicMidpointSeries_self_of_apply_eq_zero hTa], ?_, fun y hy ↦ ?_⟩
    · refine (hasDerivAt_dyadicMidpointSeries_of_abs_le_sq hS_nhds hS hT).congr_of_eventuallyEq ?_
      filter_upwards [hS_nhds] with y hy using heq y hy
    · have hmid : (y + a) / 2 ∈ S := by
        have h1 := hS y hy 1
        have harg : a + (y - a) / (2 : ℝ) ^ 1 = (y + a) / 2 := by ring
        rwa [harg] at h1
      rw [dyadicMidpointOp_congr (heq y hy) (heq a ha) (heq _ hmid)]
      exact dyadicMidpointOp_dyadicMidpointSeries_of_abs_le_sq ha hS hT hy

/-- Absolute summability of `dyadicMidpointSeries` on convex `S` (`a ∈ S`) under quadratic bound. -/
theorem summable_abs_dyadicMidpointSeries_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : Convex ℝ S) (ha : a ∈ S) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    Summable (fun k : ℕ ↦ |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)|) :=
  summable_abs_dyadicMidpointSeries_of_abs_le_sq
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS ha hy k) hT hx

/-- Summability of `dyadicMidpointSeries` on convex `S` (`a ∈ S`) under a quadratic bound. -/
theorem summable_dyadicMidpointSeries_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : Convex ℝ S) (ha : a ∈ S) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)) :=
  summable_dyadicMidpointSeries_of_abs_le_sq
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS ha hy k) hT hx

/-- Triangle-inequality bound for `dyadicMidpointSeries` on convex `S` (`a ∈ S`). -/
theorem abs_dyadicMidpointSeries_le_tsum_abs_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ}
    {T : ℝ → ℝ} (hS : Convex ℝ S) (ha : a ∈ S) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2)
    {x : ℝ} (hx : x ∈ S) :
    |dyadicMidpointSeries a T x| ≤
      ∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)| :=
  abs_dyadicMidpointSeries_le_tsum_abs_of_abs_le_sq
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS ha hy k) hT hx

/-- Absolute-series bound `≤ 2 * M * (x - a) ^ 2` on convex `S` (`a ∈ S`). -/
theorem tsum_abs_dyadicMidpointSeries_le_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : Convex ℝ S) (ha : a ∈ S) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    (∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)|) ≤ 2 * M * (x - a) ^ 2 :=
  tsum_abs_dyadicMidpointSeries_le_of_abs_le_sq
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS ha hy k) hT hx

/-- Pointwise bound `|dyadicMidpointSeries a T x| ≤ 2 * M * (x - a) ^ 2` on convex `S` (`a ∈ S`). -/
theorem abs_dyadicMidpointSeries_le_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : Convex ℝ S) (ha : a ∈ S) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) {x : ℝ} (hx : x ∈ S) :
    |dyadicMidpointSeries a T x| ≤ 2 * M * (x - a) ^ 2 :=
  abs_dyadicMidpointSeries_le_of_abs_le_sq
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS ha hy k) hT hx

/-- Exact inversion `dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x` on convex `S`. -/
theorem dyadicMidpointOp_dyadicMidpointSeries_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ}
    {T : ℝ → ℝ} (hS : Convex ℝ S) (ha : a ∈ S) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2)
    {x : ℝ} (hx : x ∈ S) : dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x :=
  dyadicMidpointOp_dyadicMidpointSeries_of_abs_le_sq ha
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS ha hy k) hT hx

/-- Basepoint differentiability `HasDerivAt (dyadicMidpointSeries a T) 0 a` on convex `S ∈ 𝓝 a`. -/
theorem hasDerivAt_dyadicMidpointSeries_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T : ℝ → ℝ}
    (hS : Convex ℝ S) (hS_nhds : S ∈ 𝓝 a) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) :
    HasDerivAt (dyadicMidpointSeries a T) 0 a :=
  hasDerivAt_dyadicMidpointSeries_of_abs_le_sq hS_nhds
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS (mem_of_mem_nhds hS_nhds) hy k) hT

/-- Uniqueness of `dyadicMidpointSeries a T` on a convex neighborhood `S ∈ 𝓝 a`. -/
theorem eq_dyadicMidpointSeries_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T u : ℝ → ℝ}
    (hS : Convex ℝ S) (hS_nhds : S ∈ 𝓝 a) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2)
    (hua : u a = 0) (hud : HasDerivAt u 0 a)
    (huT : ∀ y ∈ S, dyadicMidpointOp a u y = T y) {x : ℝ} (hx : x ∈ S) :
    u x = dyadicMidpointSeries a T x :=
  eq_dyadicMidpointSeries_of_abs_le_sq hS_nhds
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS (mem_of_mem_nhds hS_nhds) hy k)
    hT hua hud huT hx

/-- Existence-and-uniqueness characterization of `dyadicMidpointSeries a T` on convex `S ∈ 𝓝 a`. -/
theorem eq_dyadicMidpointSeries_iff_of_convex_of_abs_le_sq {a M : ℝ} {S : Set ℝ} {T u : ℝ → ℝ}
    (hS : Convex ℝ S) (hS_nhds : S ∈ 𝓝 a) (hT : ∀ y ∈ S, |T y| ≤ M * (y - a) ^ 2) :
    (u a = 0 ∧ HasDerivAt u 0 a ∧ ∀ y ∈ S, dyadicMidpointOp a u y = T y) ↔
      ∀ x ∈ S, u x = dyadicMidpointSeries a T x :=
  eq_dyadicMidpointSeries_iff_of_abs_le_sq hS_nhds
    (fun _ hy k ↦ convex_dyadic_contraction_mem hS (mem_of_mem_nhds hS_nhds) hy k) hT

end InverseSeries

section TaylorSolvability

private lemma uIcc_subset_Ioo {l r a x : ℝ} (ha : a ∈ Set.Ioo l r) (hx : x ∈ Set.Ioo l r) :
    Set.uIcc a x ⊆ Set.Ioo l r := by
  intro t ht
  rcases Set.mem_uIcc.mp ht with ⟨hat, htx⟩ | ⟨hxt, hta⟩
  · exact ⟨lt_of_lt_of_le ha.1 hat, lt_of_le_of_lt htx hx.2⟩
  · exact ⟨lt_of_lt_of_le hx.1 hxt, lt_of_le_of_lt hta ha.2⟩

private lemma continuousOn_iteratedDeriv_two_Ioo {l r : ℝ} {T : ℝ → ℝ}
    (hT : ContDiffOn ℝ 2 T (Set.Ioo l r)) : ContinuousOn (iteratedDeriv 2 T) (Set.Ioo l r) := by
  have hd1 : ContDiffOn ℝ 1 (deriv T) (Set.Ioo l r) :=
    hT.deriv_of_isOpen isOpen_Ioo (by norm_num)
  simpa only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq] using hd1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

/-- **Integral Taylor remainder identity** on `Set.Ioo l r`: if `T` is $C^2$ on `Set.Ioo l r` with
`T a = 0` and `deriv T a = 0`, then `T x = ∫ t in a..x, iteratedDeriv 2 T t * (x - t)` for every
`x ∈ Set.Ioo l r`. -/
theorem eq_integral_iteratedDeriv_two_mul_sub {l r a x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0) (hx : x ∈ Set.Ioo l r) :
    T x = ∫ t in a..x, iteratedDeriv 2 T t * (x - t) := by
  have hsub : Set.uIcc a x ⊆ Set.Ioo l r := uIcc_subset_Ioo ha hx
  have hd1 : ContDiffOn ℝ 1 (deriv T) (Set.Ioo l r) :=
    hT.deriv_of_isOpen isOpen_Ioo (by norm_num)
  let F : ℝ → ℝ := fun t ↦ T t + deriv T t * (x - t)
  have hF_deriv : ∀ t ∈ Set.uIcc a x, HasDerivAt F (iteratedDeriv 2 T t * (x - t)) t := by
    intro t ht
    have ht_mem : t ∈ Set.Ioo l r := hsub ht
    have hnhds : Set.Ioo l r ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht_mem
    have hTd : HasDerivAt T (deriv T t) t :=
      ((hT.differentiableOn (by norm_num) t ht_mem).differentiableAt hnhds).hasDerivAt
    have hdTd : HasDerivAt (deriv T) (deriv (deriv T) t) t :=
      ((hd1.differentiableOn one_ne_zero t ht_mem).differentiableAt hnhds).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := (hasDerivAt_id t).const_sub x
    have hcomb := hTd.add (hdTd.mul hlin)
    have hit : iteratedDeriv 2 T t = deriv (deriv T) t := by simp [iteratedDeriv_eq_iterate]
    rw [hit]; convert hcomb using 1; ring
  have hint : IntervalIntegrable (fun t ↦ iteratedDeriv 2 T t * (x - t))
      MeasureTheory.volume a x :=
    (((continuousOn_iteratedDeriv_two_Ioo hT).mono hsub).mul
      (continuousOn_const.sub continuousOn_id)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint
  simp only [F, sub_self, mul_zero, add_zero, hTa, hdTa, zero_mul] at hftc
  linarith

/-- **Rescaled dyadic integral remainder identity**: for $C^2$ `T` on `Set.Ioo l r` with `T a = 0`
and `deriv T a = 0`, the `k`-th summand of `Real.dyadicMidpointSeries` equals
`∫ s in 0..(x - a), iteratedDeriv 2 T (a + s / 2^k) * ((x - a - s) / 2^k)`. -/
theorem two_pow_mul_eq_integral_iteratedDeriv_two {l r a x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0) (hx : x ∈ Set.Ioo l r) (k : ℕ) :
    (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k) =
      ∫ s in (0 : ℝ)..(x - a),
        iteratedDeriv 2 T (a + s / (2 : ℝ) ^ k) * ((x - a - s) / (2 : ℝ) ^ k) := by
  set yk : ℝ := a + (x - a) / (2 : ℝ) ^ k
  have hyk : yk ∈ Set.Ioo l r := convex_dyadic_contraction_mem (convex_Ioo l r) ha hx k
  have hrem := eq_integral_iteratedDeriv_two_mul_sub ha hT hTa hdTa hyk
  set c : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (pow_ne_zero k two_ne_zero)
  let g : ℝ → ℝ := fun t ↦ iteratedDeriv 2 T t * (yk - t)
  have hcomp := intervalIntegral.integral_comp_mul_add g hc_ne a (a := (0 : ℝ)) (b := x - a)
  have h0 : c * 0 + a = a := by ring
  have h1 : c * (x - a) + a = yk := by simp only [c, yk, div_eq_mul_inv]; ring
  rw [h0, h1, inv_inv ((2 : ℝ) ^ k), smul_eq_mul, ← hrem] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [g, c, yk, div_eq_mul_inv]
  congr 1; · congr 1; ring
  · ring

/-- **Quadratic Taylor remainder bound** on `Set.Ioo l r`: if `T` is $C^2$ on `Set.Ioo l r` with
`T a = 0`, `deriv T a = 0`, and `∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M`, then
`|T x| ≤ (M / 2) * (x - a) ^ 2` for every `x ∈ Set.Ioo l r`. -/
theorem abs_le_half_mul_sub_sq_of_iteratedDeriv_two_le {l r a M x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0)
    (hM : ∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M) (hx : x ∈ Set.Ioo l r) :
    |T x| ≤ (M / 2) * (x - a) ^ 2 := by
  rw [eq_integral_iteratedDeriv_two_mul_sub ha hT hTa hdTa hx]
  have hsub : Set.uIcc a x ⊆ Set.Ioo l r := uIcc_subset_Ioo ha hx
  rcases le_total a x with hax | hxa
  · have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ M * (x - t)) MeasureTheory.volume a x :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable a x
    have hle : ‖∫ t in a..x, iteratedDeriv 2 T t * (x - t)‖ ≤ ∫ t in a..x, M * (x - t) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hax ?_ hmaj_int
      filter_upwards with t ht
      have ht_uIcc : t ∈ Set.uIcc a x := Set.Ioc_subset_Icc_self.trans (by simp [hax]) ht
      have ht_nonneg : 0 ≤ x - t := sub_nonneg.mpr ht.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nonneg]
      exact mul_le_mul_of_nonneg_right (hM t (hsub ht_uIcc)) ht_nonneg
    have heval : ∫ t in a..x, M * (x - t) = (M / 2) * (x - a) ^ 2 := by
      have hderiv : ∀ t ∈ Set.uIcc a x,
          HasDerivAt (fun s : ℝ ↦ -(M / 2) * (x - s) ^ 2) (M * (x - t)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := (hasDerivAt_id t).const_sub x
        convert HasDerivAt.const_mul (-(M / 2)) (HasDerivAt.pow hlin 2) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hmaj_int]; ring
    rwa [Real.norm_eq_abs, heval] at hle
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ M * (t - x)) MeasureTheory.volume x a :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable x a
    have hle : ‖∫ t in x..a, iteratedDeriv 2 T t * (x - t)‖ ≤ ∫ t in x..a, M * (t - x) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hxa ?_ hmaj_int
      filter_upwards with t ht
      have ht_uIcc : t ∈ Set.uIcc a x := by
        rw [Set.uIcc_comm]; exact Set.Ioc_subset_Icc_self.trans (by simp [hxa]) ht
      have ht_nonneg : 0 ≤ t - x := sub_nonneg.mpr ht.1.le
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, abs_of_nonneg ht_nonneg]
      exact mul_le_mul_of_nonneg_right (hM t (hsub ht_uIcc)) ht_nonneg
    have heval : ∫ t in x..a, M * (t - x) = (M / 2) * (x - a) ^ 2 := by
      have hderiv : ∀ t ∈ Set.uIcc x a,
          HasDerivAt (fun s : ℝ ↦ (M / 2) * (s - x) ^ 2) (M * (t - x)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := (hasDerivAt_id t).sub_const x
        convert HasDerivAt.const_mul (M / 2) (HasDerivAt.pow hlin 2) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hmaj_int]; ring
    rwa [Real.norm_eq_abs, heval] at hle

/-- Absolute summability of `Real.dyadicMidpointSeries` on `Set.Ioo l r` for $C^2$ `T` with
`T a = 0`, `deriv T a = 0`, and `|iteratedDeriv 2 T| ≤ M`. -/
theorem summable_abs_dyadicMidpointSeries_of_iteratedDeriv_two_le {l r a M x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0)
    (hM : ∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M) (hx : x ∈ Set.Ioo l r) :
    Summable (fun k : ℕ ↦ |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)|) :=
  summable_abs_dyadicMidpointSeries_of_convex_of_abs_le_sq (convex_Ioo l r) ha
    (fun _ hy ↦ abs_le_half_mul_sub_sq_of_iteratedDeriv_two_le ha hT hTa hdTa hM hy) hx

/-- Summability of `Real.dyadicMidpointSeries` on `Set.Ioo l r` for $C^2$ `T` with `T a = 0`,
`deriv T a = 0`, and `|iteratedDeriv 2 T| ≤ M`. -/
theorem summable_dyadicMidpointSeries_of_iteratedDeriv_two_le {l r a M x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0)
    (hM : ∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M) (hx : x ∈ Set.Ioo l r) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)) :=
  (summable_abs_dyadicMidpointSeries_of_iteratedDeriv_two_le ha hT hTa hdTa hM hx).of_abs

/-- Exact inversion `dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x` on `Set.Ioo l r` for
$C^2$ `T` with `T a = 0`, `deriv T a = 0`, and `|iteratedDeriv 2 T| ≤ M`. -/
theorem dyadicMidpointOp_dyadicMidpointSeries_of_iteratedDeriv_two_le {l r a M x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0)
    (hM : ∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M) (hx : x ∈ Set.Ioo l r) :
    dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x :=
  dyadicMidpointOp_dyadicMidpointSeries hTa
    (summable_dyadicMidpointSeries_of_iteratedDeriv_two_le ha hT hTa hdTa hM hx)

/-- Triangle-inequality bound `|dyadicMidpointSeries a T x| ≤ ∑' k, |2^k * T (...)|` on
`Set.Ioo l r` for $C^2$ `T` with `T a = 0`, `deriv T a = 0`, and `|iteratedDeriv 2 T| ≤ M`. -/
theorem abs_dyadicMidpointSeries_le_tsum_abs_of_iteratedDeriv_two_le {l r a M x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0)
    (hM : ∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M) (hx : x ∈ Set.Ioo l r) :
    |dyadicMidpointSeries a T x| ≤
      ∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)| :=
  abs_dyadicMidpointSeries_le_tsum_abs_of_convex_of_abs_le_sq (convex_Ioo l r) ha
    (fun _ hy ↦ abs_le_half_mul_sub_sq_of_iteratedDeriv_two_le ha hT hTa hdTa hM hy) hx

/-- **Sharp absolute-series bound** `∑' k, |2^k * T (a + (x - a) / 2^k)| ≤ M * (x - a) ^ 2` on
`Set.Ioo l r` for $C^2$ `T` with `T a = 0`, `deriv T a = 0`, and `|iteratedDeriv 2 T| ≤ M`. -/
theorem tsum_abs_dyadicMidpointSeries_le_of_iteratedDeriv_two_le {l r a M x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0)
    (hM : ∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M) (hx : x ∈ Set.Ioo l r) :
    (∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)|) ≤ M * (x - a) ^ 2 := by
  have h := tsum_abs_dyadicMidpointSeries_le_of_convex_of_abs_le_sq (convex_Ioo l r) ha
    (fun _ hy ↦ abs_le_half_mul_sub_sq_of_iteratedDeriv_two_le ha hT hTa hdTa hM hy) hx
  linarith

/-- **Sharp pointwise bound** `|dyadicMidpointSeries a T x| ≤ M * (x - a) ^ 2` on `Set.Ioo l r` for
$C^2$ `T` with `T a = 0`, `deriv T a = 0`, and `|iteratedDeriv 2 T| ≤ M`. -/
theorem abs_dyadicMidpointSeries_le_of_iteratedDeriv_two_le {l r a M x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0)
    (hM : ∀ t ∈ Set.Ioo l r, |iteratedDeriv 2 T t| ≤ M) (hx : x ∈ Set.Ioo l r) :
    |dyadicMidpointSeries a T x| ≤ M * (x - a) ^ 2 :=
  (abs_dyadicMidpointSeries_le_tsum_abs_of_iteratedDeriv_two_le ha hT hTa hdTa hM hx).trans
    (tsum_abs_dyadicMidpointSeries_le_of_iteratedDeriv_two_le ha hT hTa hdTa hM hx)

private lemma exists_subinterval_bound_iteratedDeriv_two {l r a x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r)) (hx : x ∈ Set.Ioo l r) :
    ∃ l' r' M : ℝ, a ∈ Set.Ioo l' r' ∧ x ∈ Set.Ioo l' r' ∧ Set.Ioo l' r' ⊆ Set.Ioo l r ∧
      ∀ t ∈ Set.Ioo l' r', |iteratedDeriv 2 T t| ≤ M := by
  set l' : ℝ := (l + min a x) / 2 with hl'_def
  set r' : ℝ := (max a x + r) / 2 with hr'_def
  have hl_min : l < min a x := lt_min ha.1 hx.1
  have hmax_r : max a x < r := max_lt ha.2 hx.2
  have hmin_a : min a x ≤ a := min_le_left a x
  have hmin_x : min a x ≤ x := min_le_right a x
  have ha_max : a ≤ max a x := le_max_left a x
  have hx_max : x ≤ max a x := le_max_right a x
  have ha' : a ∈ Set.Ioo l' r' := ⟨by linarith [hl'_def], by linarith [hr'_def]⟩
  have hx' : x ∈ Set.Ioo l' r' := ⟨by linarith [hl'_def], by linarith [hr'_def]⟩
  have hIcc_sub : Set.Icc l' r' ⊆ Set.Ioo l r := fun t ht ↦
    ⟨by linarith [ht.1, hl'_def], by linarith [ht.2, hr'_def]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_iteratedDeriv_two_Ioo hT).mono hIcc_sub)
  refine ⟨l', r', M, ha', hx', Set.Ioo_subset_Icc_self.trans hIcc_sub, fun t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hM t (Set.Ioo_subset_Icc_self ht)

/-- Pointwise summability of `Real.dyadicMidpointSeries` on `Set.Ioo l r` for every $C^2$ function
`T` with `T a = 0` and `deriv T a = 0` (without requiring a global bound on `iteratedDeriv 2 T`). -/
theorem summable_dyadicMidpointSeries_of_contDiffOn_two {l r a x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0) (hx : x ∈ Set.Ioo l r) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * T (a + (x - a) / (2 : ℝ) ^ k)) := by
  obtain ⟨l', r', M, ha', hx', hsub, hM⟩ := exists_subinterval_bound_iteratedDeriv_two ha hT hx
  exact summable_dyadicMidpointSeries_of_iteratedDeriv_two_le ha' (hT.mono hsub) hTa hdTa hM hx'

/-- Basepoint differentiability `HasDerivAt (dyadicMidpointSeries a T) 0 a` for every $C^2$
function `T` on `Set.Ioo l r` (`a ∈ Set.Ioo l r`) with `T a = 0` and `deriv T a = 0`. -/
theorem hasDerivAt_dyadicMidpointSeries_of_contDiffOn_two {l r a : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0) :
    HasDerivAt (dyadicMidpointSeries a T) 0 a := by
  obtain ⟨l', r', M, ha', _, hsub, hM⟩ := exists_subinterval_bound_iteratedDeriv_two ha hT ha
  exact hasDerivAt_dyadicMidpointSeries_of_convex_of_abs_le_sq (convex_Ioo l' r')
    (isOpen_Ioo.mem_nhds ha')
    (fun _ hy ↦ abs_le_half_mul_sub_sq_of_iteratedDeriv_two_le ha' (hT.mono hsub) hTa hdTa hM hy)

/-- Exact inversion `dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x` across `Set.Ioo l r`
for every $C^2$ function `T` with `T a = 0` and `deriv T a = 0`. -/
theorem dyadicMidpointOp_dyadicMidpointSeries_of_contDiffOn_two {l r a x : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r))
    (hTa : T a = 0) (hdTa : deriv T a = 0) (hx : x ∈ Set.Ioo l r) :
    dyadicMidpointOp a (dyadicMidpointSeries a T) x = T x :=
  dyadicMidpointOp_dyadicMidpointSeries hTa
    (summable_dyadicMidpointSeries_of_contDiffOn_two ha hT hTa hdTa hx)

/-- **Complete $C^2$ solvability characterization** on `Set.Ioo l r`: for `a ∈ Set.Ioo l r` and
`ContDiffOn ℝ 2 T (Set.Ioo l r)`, there exists `u : ℝ → ℝ` differentiable at `a` solving
`dyadicMidpointOp a u x = T x` on `Set.Ioo l r` if and only if `T a = 0 ∧ deriv T a = 0`. -/
theorem exists_differentiableAt_dyadicMidpointOp_eq_iff {l r a : ℝ} {T : ℝ → ℝ}
    (ha : a ∈ Set.Ioo l r) (hT : ContDiffOn ℝ 2 T (Set.Ioo l r)) :
    (∃ u : ℝ → ℝ, DifferentiableAt ℝ u a ∧ ∀ x ∈ Set.Ioo l r, dyadicMidpointOp a u x = T x) ↔
      T a = 0 ∧ deriv T a = 0 := by
  constructor
  · rintro ⟨u, hu, heq⟩
    refine ⟨by rw [← heq a ha, dyadicMidpointOp_self], ?_⟩
    have hTd : HasDerivAt T 0 a := by
      refine (hasDerivAt_dyadicMidpointOp_self hu.hasDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx using (heq x hx).symm
    exact hTd.deriv
  · rintro ⟨hTa, hdTa⟩
    exact ⟨dyadicMidpointSeries a T,
      (hasDerivAt_dyadicMidpointSeries_of_contDiffOn_two ha hT hTa hdTa).differentiableAt,
      fun x hx ↦ dyadicMidpointOp_dyadicMidpointSeries_of_contDiffOn_two ha hT hTa hdTa hx⟩

end TaylorSolvability

section Witnesses

/-- Explicit evaluation of `Real.dyadicMidpointOp` on the quadratic `t ↦ (t - a) ^ 2`:
`dyadicMidpointOp a (fun t ↦ (t - a) ^ 2) x = (x - a) ^ 2 / 2`. -/
theorem dyadicMidpointOp_sub_sq (a x : ℝ) :
    dyadicMidpointOp a (fun t ↦ (t - a) ^ 2) x = (x - a) ^ 2 / 2 := by
  rw [dyadicMidpointOp_apply]; ring

/-- **Positive explicit witness**: the dyadic inverse series of `t ↦ (t - a) ^ 2` evaluates in
closed form to `2 * (x - a) ^ 2` for all `a, x : ℝ`. -/
theorem dyadicMidpointSeries_sub_sq (a x : ℝ) :
    dyadicMidpointSeries a (fun t ↦ (t - a) ^ 2) x = 2 * (x - a) ^ 2 := by
  rw [dyadicMidpointSeries_apply]
  have hterm : (fun k : ℕ ↦ (2 : ℝ) ^ k * (a + (x - a) / (2 : ℝ) ^ k - a) ^ 2) =
      fun k : ℕ ↦ (x - a) ^ 2 * (1 / 2 : ℝ) ^ k := by
    ext k
    have hne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [one_div, inv_pow]; field_simp [hne]; ring
  rw [hterm]
  have hsum : HasSum (fun k : ℕ ↦ (x - a) ^ 2 * (1 / 2 : ℝ) ^ k) ((x - a) ^ 2 * 2) :=
    hasSum_geometric_two.mul_left ((x - a) ^ 2)
  rw [hsum.tsum_eq]; ring

/-- The continuous non-differentiable function `t ↦ |t - a|` lies in the kernel of
`Real.dyadicMidpointOp a` for every `x : ℝ`. -/
theorem dyadicMidpointOp_abs_sub (a x : ℝ) :
    dyadicMidpointOp a (fun t ↦ |t - a|) x = 0 := by
  rw [dyadicMidpointOp_apply]
  have hmid : (x + a) / 2 - a = (x - a) / 2 := by ring
  rw [sub_self, abs_zero, add_zero, hmid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- `t ↦ |t - a|` is not globally affine on `ℝ`. -/
theorem not_exists_affine_eq_abs_sub (a : ℝ) :
    ¬ ∃ c₀ c₁ : ℝ, ∀ x : ℝ, |x - a| = c₀ + c₁ * x := by
  rintro ⟨c₀, c₁, h⟩
  have h0 := h a
  have h1 := h (a + 1)
  have h2 := h (a - 1)
  have habs0 : |a - a| = 0 := by simp
  have habs1 : |a + 1 - a| = 1 := by ring_nf; norm_num
  have habs2 : |a - 1 - a| = 1 := by ring_nf; norm_num
  rw [habs0] at h0; rw [habs1] at h1; rw [habs2] at h2; linarith

/-- **Kernel sharpness counterexample**: `x ↦ |x - a|` is continuous on `ℝ` and annihilated by
`Real.dyadicMidpointOp a`, yet is not affine, demonstrating that basepoint differentiability in
`Real.dyadicMidpointOp_eq_zero_iff_exists_affine` cannot be weakened to continuity. -/
theorem continuous_abs_sub_and_dyadicMidpointOp_eq_zero_and_not_affine (a : ℝ) :
    Continuous (fun x : ℝ ↦ |x - a|) ∧
      (∀ x : ℝ, dyadicMidpointOp a (fun t ↦ |t - a|) x = 0) ∧
      ¬ ∃ c₀ c₁ : ℝ, ∀ x : ℝ, |x - a| = c₀ + c₁ * x :=
  ⟨(continuous_id.sub continuous_const).abs, dyadicMidpointOp_abs_sub a,
    not_exists_affine_eq_abs_sub a⟩

/-- **First-order tangency obstruction**: for `T = fun x ↦ x - a`, there exists no function
`u : ℝ → ℝ` differentiable at `a` solving `∀ x, dyadicMidpointOp a u x = x - a`. -/
theorem not_exists_differentiableAt_dyadicMidpointOp_eq_sub (a : ℝ) :
    ¬ ∃ u : ℝ → ℝ, DifferentiableAt ℝ u a ∧ ∀ x : ℝ, dyadicMidpointOp a u x = x - a := by
  rintro ⟨u, hu, heq⟩
  have hd0 : deriv (dyadicMidpointOp a u) a = 0 := deriv_dyadicMidpointOp_self hu
  rw [funext heq] at hd0
  have hd1 : deriv (fun x : ℝ ↦ x - a) a = 1 := ((hasDerivAt_id a).sub_const a).deriv
  linarith

/-- For `T = fun t ↦ t - a` and any `x ≠ a`, the formal dyadic inverse series summands equal the
nonzero constant `x - a` and hence fail to be summable. -/
theorem not_summable_two_pow_mul_sub_of_ne {a x : ℝ} (hx : x ≠ a) :
    ¬ Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * ((a + (x - a) / (2 : ℝ) ^ k) - a)) := by
  intro hsum
  have hconst : (fun k : ℕ ↦ (2 : ℝ) ^ k * ((a + (x - a) / (2 : ℝ) ^ k) - a)) =
      fun _ : ℕ ↦ x - a := by
    ext k; have hne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero; field_simp [hne]; ring
  rw [hconst] at hsum
  have ht0 : Filter.Tendsto (fun _ : ℕ ↦ x - a) Filter.atTop (𝓝 0) := hsum.tendsto_atTop_zero
  exact hx (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht0))

end Witnesses

end Real

end
end
