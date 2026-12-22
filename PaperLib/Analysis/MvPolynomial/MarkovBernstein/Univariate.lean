module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Univariate Markov, Bernstein, and Schur Inequalities

This module develops M. Riesz's discrete interpolation formula for trigonometric polynomials,
Bernstein's trigonometric and algebraic derivative inequalities, I. Schur's weighted polynomial
inequality, and A. A. Markov's univariate derivative inequalities on $[-1, 1]$ and $[a, b]$,
together with Chebyshev sharpness witnesses.

## Main declarations

* `Complex.IsTrigPolyDegLE`, `Complex.rieszNode`, `Complex.rieszInterp_deriv_zero`,
  `Complex.norm_deriv_le_of_isTrigPolyDegLE`, `Real.abs_deriv_le_of_isTrigPolyDegLE`:
  trigonometric polynomials of degree $\le d$, M. Riesz interpolation, and Bernstein's inequality.
* `Polynomial.isTrigPolyDegLE_eval_cos_affine`, `Polynomial.sqrt_one_sub_sq_mul_abs_deriv_le`,
  `Polynomial.abs_eval_derivative_zero_le`, `Polynomial.abs_eval_le_of_sqrt_one_sub_sq_mul_le`,
  `Polynomial.abs_eval_derivative_le`, `Polynomial.abs_eval_derivative_le_on_Icc`,
  `Polynomial.Chebyshev.natDegree_T_real`, `Polynomial.Chebyshev.abs_eval_T_real_le_one_on_Icc`,
  `Polynomial.Chebyshev.eval_derivative_T_one`,
  `Polynomial.Chebyshev.sqrt_one_sub_sq_mul_abs_deriv_T_cos`:
  univariate Bernstein, Schur, and Markov inequalities on $[-1, 1]$ and $[a, b]$, with Chebyshev
  sharpness.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Polynomial

/-! ### Part 1: Trigonometric polynomials, Riesz interpolation, and Bernstein's inequality -/

namespace Complex

/-- A function $f \colon \mathbb{R} \to \mathbb{C}$ is a trigonometric polynomial of degree at most
$d$ if $f(\theta) = \sum_{k = 0}^d (a_k \cos(k\theta) + b_k \sin(k\theta))$ for some $a_k, b_k \in
\mathbb{C}$. -/
def IsTrigPolyDegLE (d : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ a b : ℕ → ℂ, ∀ θ : ℝ, f θ = ∑ k ∈ range (d + 1), (a k * cos (k * θ) + b k * sin (k * θ))

/-- Unfolding characterization of `Complex.IsTrigPolyDegLE`. -/
@[grind =]
theorem isTrigPolyDegLE_iff {d : ℕ} {f : ℝ → ℂ} :
    IsTrigPolyDegLE d f ↔ ∃ a b : ℕ → ℂ, ∀ θ : ℝ,
      f θ = ∑ k ∈ range (d + 1), (a k * cos (k * θ) + b k * sin (k * θ)) := Iff.rfl

/-- Pointwise congruence for `Complex.IsTrigPolyDegLE`. -/
theorem IsTrigPolyDegLE.congr {d : ℕ} {f g : ℝ → ℂ} (hf : IsTrigPolyDegLE d f)
    (hfg : ∀ θ, f θ = g θ) : IsTrigPolyDegLE d g :=
  let ⟨a, b, h⟩ := hf; ⟨a, b, fun θ ↦ (hfg θ).symm.trans (h θ)⟩

/-- Monotonicity of `Complex.IsTrigPolyDegLE` in the degree bound $d$. -/
theorem IsTrigPolyDegLE.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : ℝ → ℂ}
    (hf : IsTrigPolyDegLE d₁ f) : IsTrigPolyDegLE d₂ f := by
  rcases hf with ⟨a, b, hfab⟩
  refine ⟨fun k ↦ if k ≤ d₁ then a k else 0, fun k ↦ if k ≤ d₁ then b k else 0, fun θ ↦ ?_⟩
  rw [hfab θ, ← sum_subset (range_mono (Nat.add_le_add_right hd 1))]
  · exact sum_congr rfl fun k hk ↦ by simp [Nat.lt_succ_iff.mp (mem_range.mp hk)]
  · exact fun k _ hk ↦ by simp [show ¬ k ≤ d₁ from fun h ↦ hk (mem_range.mpr (Nat.lt_succ_of_le h))]

/-- Every constant function is a trigonometric polynomial of degree at most $d$. -/
theorem isTrigPolyDegLE_const (c : ℂ) (d : ℕ) : IsTrigPolyDegLE d (fun _ ↦ c) :=
  ⟨fun k ↦ if k = 0 then c else 0, fun _ ↦ 0, fun _ ↦ by
    rw [sum_eq_single 0]; · simp
    · intro k _ hk0; simp [hk0]
    · intro h0; exact (h0 (mem_range.mpr (Nat.succ_pos d))).elim⟩

/-- Degree-$0$ trigonometric polynomials are constant functions. -/
theorem isTrigPolyDegLE_zero_iff {f : ℝ → ℂ} : IsTrigPolyDegLE 0 f ↔ ∃ c : ℂ, ∀ θ, f θ = c :=
  ⟨fun ⟨a, _, h⟩ ↦ ⟨a 0, fun θ ↦ by simpa using h θ⟩,
    fun ⟨c, hc⟩ ↦ (isTrigPolyDegLE_const c 0).congr fun θ ↦ (hc θ).symm⟩

/-- A single harmonic pair $\alpha \cos(k\theta) + \beta \sin(k\theta)$ with $k \le d$ is a
trigonometric polynomial of degree at most $d$. -/
theorem isTrigPolyDegLE_cos_sin {k d : ℕ} (hk : k ≤ d) (α β : ℂ) :
    IsTrigPolyDegLE d (fun θ ↦ α * cos (k * θ) + β * sin (k * θ)) :=
  ⟨fun m ↦ if m = k then α else 0, fun m ↦ if m = k then β else 0, fun _ ↦ by
    rw [sum_eq_single k]; · simp
    · intro m _ hmk; simp [hmk]
    · intro h; exact (h (mem_range.mpr (Nat.lt_succ_of_le hk))).elim⟩

/-- Closure of `Complex.IsTrigPolyDegLE` under addition. -/
theorem IsTrigPolyDegLE.add {d : ℕ} {f g : ℝ → ℂ} (hf : IsTrigPolyDegLE d f)
    (hg : IsTrigPolyDegLE d g) : IsTrigPolyDegLE d (f + g) := by
  rcases hf with ⟨af, bf, hff⟩; rcases hg with ⟨ag, bg, hgg⟩
  refine ⟨fun k ↦ af k + ag k, fun k ↦ bf k + bg k, fun θ ↦ ?_⟩
  simp only [Pi.add_apply, hff θ, hgg θ, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Closure of `Complex.IsTrigPolyDegLE` under complex scalar multiplication. -/
theorem IsTrigPolyDegLE.smul {d : ℕ} (c : ℂ) {f : ℝ → ℂ} (hf : IsTrigPolyDegLE d f) :
    IsTrigPolyDegLE d (c • f) := by
  rcases hf with ⟨a, b, hfab⟩
  refine ⟨fun k ↦ c * a k, fun k ↦ c * b k, fun θ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hfab θ, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Closure of `Complex.IsTrigPolyDegLE` under finite sums. -/
theorem isTrigPolyDegLE_finsetSum {ι : Type*} (s : Finset ι) {d : ℕ} {F : ι → ℝ → ℂ}
    (hF : ∀ i ∈ s, IsTrigPolyDegLE d (F i)) :
    IsTrigPolyDegLE d (fun θ ↦ ∑ i ∈ s, F i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (isTrigPolyDegLE_const 0 d).congr fun _ ↦ sum_empty.symm
  | insert i s hi ih =>
    exact ((hF i (mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (mem_insert_of_mem hj))).congr fun _ ↦ by simp [sum_insert hi]

/-- Closure of `Complex.IsTrigPolyDegLE` under argument translation. -/
theorem IsTrigPolyDegLE.comp_add {d : ℕ} (θ₀ : ℝ) {f : ℝ → ℂ} (hf : IsTrigPolyDegLE d f) :
    IsTrigPolyDegLE d (fun θ ↦ f (θ₀ + θ)) := by
  rcases hf with ⟨a, b, hfab⟩
  refine ⟨fun k ↦ a k * cos (k * θ₀) + b k * sin (k * θ₀),
    fun k ↦ -a k * sin (k * θ₀) + b k * cos (k * θ₀), fun θ ↦ ?_⟩
  change f (θ₀ + θ) = _; rw [hfab (θ₀ + θ)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show (k : ℂ) * ↑(θ₀ + θ) = (k : ℂ) * ↑θ₀ + (k : ℂ) * ↑θ by push_cast; ring, cos_add, sin_add]
  ring

private lemma isTrigPolyDegLE_term_mul {d₁ d₂ j k : ℕ} (hj : j ≤ d₁) (hk : k ≤ d₂)
    (aj bj ak bk : ℂ) :
    IsTrigPolyDegLE (d₁ + d₂) (fun θ ↦ (aj * cos (j * θ) + bj * sin (j * θ)) *
      (ak * cos (k * θ) + bk * sin (k * θ))) := by
  wlog hjk : k ≤ j generalizing d₁ d₂ j k aj bj ak bk
  · exact (Nat.add_comm d₂ d₁ ▸ this hk hj ak bk aj bj (by omega)).congr fun _ ↦ mul_comm _ _
  refine ((isTrigPolyDegLE_cos_sin (Nat.add_le_add hj hk) ((aj * ak - bj * bk) / 2)
    ((aj * bk + bj * ak) / 2)).add (isTrigPolyDegLE_cos_sin (by omega : j - k ≤ d₁ + d₂)
    ((aj * ak + bj * bk) / 2) ((bj * ak - aj * bk) / 2))).congr fun θ ↦ ?_
  simp only [Pi.add_apply]
  rw [show (↑(j + k) : ℂ) * ↑θ = ↑j * ↑θ + ↑k * ↑θ by push_cast; ring,
    show (↑(j - k) : ℂ) * ↑θ = ↑j * ↑θ - ↑k * ↑θ by rw [Nat.cast_sub hjk]; ring,
    cos_add, sin_add, cos_sub, sin_sub]
  ring

/-- Product closure for `Complex.IsTrigPolyDegLE`: degrees add under pointwise multiplication. -/
theorem IsTrigPolyDegLE.mul {d₁ d₂ : ℕ} {f g : ℝ → ℂ} (hf : IsTrigPolyDegLE d₁ f)
    (hg : IsTrigPolyDegLE d₂ g) : IsTrigPolyDegLE (d₁ + d₂) (f * g) := by
  rcases hf with ⟨af, bf, hff⟩; rcases hg with ⟨ag, bg, hgg⟩
  refine (isTrigPolyDegLE_finsetSum (range (d₁ + 1) ×ˢ range (d₂ + 1))
    (F := fun jk θ ↦ (af jk.1 * cos (jk.1 * θ) + bf jk.1 * sin (jk.1 * θ)) *
      (ag jk.2 * cos (jk.2 * θ) + bg jk.2 * sin (jk.2 * θ))) fun jk hjk ↦ ?_).congr
    fun θ ↦ by rw [Pi.mul_apply, hff θ, hgg θ, sum_mul_sum, ← sum_product']
  rw [mem_product, mem_range, mem_range] at hjk
  exact isTrigPolyDegLE_term_mul (Nat.lt_succ_iff.mp hjk.1) (Nat.lt_succ_iff.mp hjk.2) _ _ _ _

/-- Power closure for `Complex.IsTrigPolyDegLE`: $f^n$ has degree at most $n d$. -/
theorem IsTrigPolyDegLE.pow {d : ℕ} {f : ℝ → ℂ} (hf : IsTrigPolyDegLE d f) (n : ℕ) :
    IsTrigPolyDegLE (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.zero_mul, pow_zero]; exact isTrigPolyDegLE_const 1 0
  | succ n ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hf

/-- Positive witness: $\theta \mapsto \cos(2\theta)$ is in `Complex.IsTrigPolyDegLE 2`. -/
theorem isTrigPolyDegLE_two_cos_two_mul : IsTrigPolyDegLE 2 (fun θ ↦ cos (2 * θ)) := by
  simpa using isTrigPolyDegLE_cos_sin (k := 2) (d := 2) le_rfl 1 0

/-- Negative witness: $\theta \mapsto \cos(2\theta)$ is not in `Complex.IsTrigPolyDegLE 1`. -/
theorem not_isTrigPolyDegLE_one_cos_two_mul : ¬ IsTrigPolyDegLE 1 (fun θ ↦ cos (2 * θ)) := by
  rintro ⟨a, b, hfab⟩
  have hev (θ : ℝ) : ((Real.cos (2 * θ) : ℝ) : ℂ) = a 0 + a 1 * Real.cos θ + b 1 * Real.sin θ := by
    rw [ofReal_cos, show ((2 * θ : ℝ) : ℂ) = 2 * θ by push_cast; rfl]
    exact (hfab θ).trans (by simp [sum_range_succ, ofReal_cos, ofReal_sin, add_assoc])
  have h0 := hev 0; have hpi := hev Real.pi
  have hpi2 := hev (Real.pi / 2); have hmpi2 := hev (-(Real.pi / 2))
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_two_pi,
    mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_neg, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two, ofReal_zero, ofReal_one, ofReal_neg] at h0 hpi hpi2 hmpi2
  exact two_ne_zero (by linear_combination (h0 + hpi - hpi2 - hmpi2) / 2 : (2 : ℂ) = 0)

/-- The $j$-th M. Riesz interpolation node $\theta_j = \frac{(2 j + 1)\pi}{2 d} \in \mathbb{R}$. -/
def rieszNode (d j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * Real.pi / (2 * d)

/-- Definitional formula for the $j$-th M. Riesz interpolation node $\theta_j$. -/
theorem rieszNode_def (d j : ℕ) : rieszNode d j = (2 * (j : ℝ) + 1) * Real.pi / (2 * d) := rfl

/-- The initial M. Riesz interpolation node ($j = 0$) is $\theta_0 = \frac{\pi}{2 d}$. -/
@[simp, grind =]
theorem rieszNode_zero_right (d : ℕ) : rieszNode d 0 = Real.pi / (2 * d) := by simp [rieszNode]

private def rieszCircleNode (d j : ℕ) : ℂ := exp (I * rieszNode d j)

private lemma rieszCircleNode_pow_two_mul {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    rieszCircleNode d j ^ (2 * d) = -1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rieszCircleNode, ← exp_natCast_mul, rieszNode]; push_cast
  rw [show 2 * (d : ℂ) * (I * ((2 * (j : ℂ) + 1) * ↑Real.pi / (2 * ↑d))) =
    ↑(2 * j) * (↑Real.pi * I) + ↑Real.pi * I by push_cast; field_simp [hd0],
    exp_add, exp_natCast_mul, exp_pi_mul_I]
  simp [pow_mul]

private lemma rieszCircleNode_pow {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    rieszCircleNode d j ^ d = I * (-1 : ℂ) ^ j := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rieszCircleNode, ← exp_natCast_mul, rieszNode]; push_cast
  rw [show (d : ℂ) * (I * ((2 * (j : ℂ) + 1) * ↑Real.pi / (2 * ↑d))) =
    (j : ℂ) * (↑Real.pi * I) + ↑(Real.pi / 2) * I by push_cast; field_simp [hd0],
    exp_add, exp_natCast_mul, exp_pi_mul_I, exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_comm]

private lemma rieszCircleNode_ne_one {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    rieszCircleNode d j ≠ 1 := fun h1 ↦ two_ne_zero
  (by have h := rieszCircleNode_pow_two_mul hd j; rw [h1, one_pow] at h; linear_combination h :
    (2 : ℂ) = 0)

private lemma rieszCircleNode_injOn {d : ℕ} (hd : 1 ≤ d) :
    Set.InjOn (rieszCircleNode d) (range (2 * d)) := by
  intro j hj k hk hjk
  simp only [mem_coe, mem_range] at hj hk
  rcases exp_eq_exp_iff_exists_int.mp hjk with ⟨m, hm⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreal : rieszNode d j - rieszNode d k = 2 * m * Real.pi :=
    ofReal_injective (mul_left_cancel₀ I_ne_zero (by push_cast; linear_combination hm))
  have hdiff : (j : ℝ) - k = m * (2 * d) := by
    dsimp [rieszNode] at hreal; field_simp [hd0, Real.pi_ne_zero] at hreal; linarith
  have h1 : -(2 * (d : ℝ)) < (j : ℝ) - k := by exact_mod_cast (by omega : -(2 * d : ℤ) < j - k)
  have h2 : (j : ℝ) - k < 2 * d := by exact_mod_cast (by omega : (j : ℤ) - k < 2 * d)
  have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith : (-1 : ℝ) < m)
  have hm2 : m < 1 := by exact_mod_cast (by nlinarith : (m : ℝ) < 1)
  exact Nat.cast_injective
    (by rw [show m = 0 by omega, Int.cast_zero, zero_mul] at hdiff; linarith : (j : ℝ) = k)

private lemma nodal_rieszCircleNode {d : ℕ} (hd : 1 ≤ d) :
    Lagrange.nodal (range (2 * d)) (rieszCircleNode d) = Polynomial.X ^ (2 * d) + 1 := by
  have hlt : (1 : ℂ[X]).degree < ((Polynomial.X : ℂ[X]) ^ (2 * d)).degree := by simp; omega
  refine Polynomial.eq_of_degree_le_of_eval_index_eq (range (2 * d)) (rieszCircleNode_injOn hd)
    (by simp) ?_ ?_ fun j hj ↦ by
      simp [Lagrange.eval_nodal_at_node hj, rieszCircleNode_pow_two_mul hd j]
  · simp [Polynomial.degree_add_eq_left_of_degree_lt hlt, Lagrange.degree_nodal]
  · rw [Lagrange.nodal_monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt,
      Polynomial.monic_X_pow]

private lemma one_sub_rieszCircleNode_sq (d j : ℕ) :
    (1 - rieszCircleNode d j) ^ 2 =
      -4 * rieszCircleNode d j * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2 := by
  let φ : ℝ := rieszNode d j / 2
  have hzeta : rieszCircleNode d j = exp (I * φ) ^ 2 := by
    rw [rieszCircleNode, show rieszNode d j = 2 * φ by ring, ← exp_natCast_mul]
    congr 1; push_cast; ring
  rw [hzeta, ofReal_sin, sin, show -(φ : ℂ) * I = -(I * φ) by ring,
    show (φ : ℂ) * I = I * φ by ring, exp_neg]
  field_simp [exp_ne_zero (I * φ)]; rw [I_sq]; ring

private lemma sin_rieszNode_div_two_pos {d j : ℕ} (hj : j ∈ range (2 * d)) :
    0 < Real.sin (rieszNode d j / 2) := by
  have hj' : j < 2 * d := mem_range.mp hj
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine Real.sin_pos_of_pos_of_lt_pi (by dsimp [rieszNode]; positivity) ?_
  have h1 : (2 * (j : ℝ) + 1) < 4 * d := by exact_mod_cast (by omega : 2 * j + 1 < 4 * d)
  calc rieszNode d j / 2 = (2 * (j : ℝ) + 1) * Real.pi / (4 * d) := by dsimp [rieszNode]; ring
    _ < (4 * (d : ℝ)) * Real.pi / (4 * d) := by gcongr
    _ = Real.pi := by field_simp

private lemma basis_riesz_deriv_sub_eval_one {d : ℕ} (hd : 1 ≤ d) {j : ℕ}
    (hj : j ∈ range (2 * d)) :
    (Polynomial.derivative (Lagrange.basis (range (2 * d)) (rieszCircleNode d) j)).eval 1 -
        (d : ℂ) * (Lagrange.basis (range (2 * d)) (rieszCircleNode d) j).eval 1 =
      -(1 / (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2)) := by
  let ζ := rieszCircleNode d j
  let ℓ := Lagrange.basis (range (2 * d)) (rieszCircleNode d) j
  have hζ0 : ζ ≠ 0 := exp_ne_zero _
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (rieszCircleNode_ne_one hd j).symm
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw : Lagrange.nodalWeight (range (2 * d)) (rieszCircleNode d) j = -ζ / (2 * d) := by
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hj, nodal_rieszCircleNode hd]
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
      mul_one, Polynomial.derivative_one, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, Nat.cast_ofNat]
    have hpow : ζ ^ (2 * d - 1) * ζ = -1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]; exact rieszCircleNode_pow_two_mul hd j
    rw [show (2 * (d : ℂ)) * ζ ^ (2 * d - 1) = -(2 * d) / ζ by
      rw [eq_div_iff hζ0]; linear_combination (2 * (d : ℂ)) * hpow, inv_div, div_neg, neg_div]
  have hpoly : (Polynomial.X - Polynomial.C ζ) * ℓ =
      Polynomial.C (-ζ / (2 * d)) * (Polynomial.X ^ (2 * d) + 1) := by
    dsimp only [ℓ, ζ]
    rw [← hw, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hj, ← mul_assoc,
      mul_comm (Polynomial.X - Polynomial.C (rieszCircleNode d j)), mul_assoc,
      ← Lagrange.nodal_erase_eq_nodal_div hj, ← Lagrange.nodal_eq_mul_nodal_erase hj,
      nodal_rieszCircleNode hd]
  have heval1 : (d : ℂ) * (1 - ζ) * ℓ.eval 1 = -ζ := by
    have h := congrArg (Polynomial.eval 1) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, one_pow] at h
    calc (d : ℂ) * (1 - ζ) * ℓ.eval 1 = d * (-ζ / (2 * d) * (1 + 1)) := by rw [← h]; ring
      _ = -ζ := by field_simp [hd0]; ring
  have hderiv1 : ℓ.eval 1 + (1 - ζ) * (Polynomial.derivative ℓ).eval 1 = -ζ := by
    have h := congrArg (Polynomial.eval 1 ∘ Polynomial.derivative) hpoly
    simp only [Function.comp_apply, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_one, add_zero,
      mul_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, one_pow, Nat.cast_mul, Nat.cast_ofNat, zero_mul,
      zero_add] at h
    rwa [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hd0)] at h
  have hcomb : (d : ℂ) * (1 - ζ) ^ 2 * ((Polynomial.derivative ℓ).eval 1 - d * ℓ.eval 1) = ζ := by
    linear_combination (d : ℂ) * (1 - ζ) * hderiv1 - (1 + d * (1 - ζ)) * heval1
  have hsin_ne : (Real.sin (rieszNode d j / 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sin_rieszNode_div_two_pos hj).ne'
  apply mul_left_cancel₀ (mul_ne_zero hd0 (pow_ne_zero 2 h1ζ))
  rw [hcomb, mul_assoc (d : ℂ)]; dsimp only [ζ]
  rw [one_sub_rieszCircleNode_sq]; field_simp [hd0, hsin_ne]

private lemma poly_riesz_deriv_sub_eval_one {d : ℕ} (hd : 1 ≤ d) {A : ℂ[X]}
    (hA : A.natDegree ≤ 2 * d) :
    (Polynomial.derivative A).eval 1 - (d : ℂ) * A.eval 1 =
      -∑ j ∈ range (2 * d),
        A.eval (rieszCircleNode d j) /
          (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2) := by
  let B : ℂ[X] := A - Polynomial.C (A.coeff (2 * d)) * (Polynomial.X ^ (2 * d) + 1)
  have hB_deg : B.degree < #(range (2 * d)) := by
    rw [card_range]; by_cases hB0 : B = 0
    · rw [hB0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hB0, Nat.cast_lt]
      refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans (max_le hA ?_))
        fun h_eq ↦ hB0 (Polynomial.leadingCoeff_eq_zero.mp ?_)
      · rw [mul_add, mul_one]; exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (Polynomial.natDegree_C_mul_X_pow_le _ _) (by simp))
      · rw [Polynomial.leadingCoeff, h_eq]; simp [B, Polynomial.coeff_one, show 2 * d ≠ 0 by omega]
  have hAB_one : (Polynomial.derivative A).eval 1 - (d : ℂ) * A.eval 1 =
      (Polynomial.derivative B).eval 1 - (d : ℂ) * B.eval 1 := by
    simp only [B, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_one, add_zero, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, one_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hAB_one, Lagrange.eq_interpolate (rieszCircleNode_injOn hd) hB_deg,
    Lagrange.interpolate_apply]
  simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_C_mul, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [show B.eval (rieszCircleNode d j) = A.eval (rieszCircleNode d j) by
    simp [B, rieszCircleNode_pow_two_mul hd j]]
  linear_combination A.eval (rieszCircleNode d j) * basis_riesz_deriv_sub_eval_one hd hj

/-- M. Riesz's discrete interpolation identity at $0$ for $d \ge 1$ and $f \in
\mathrm{TrigPoly}_{\le d}$: $f'(0) = \sum_{j = 0}^{2 d - 1} \frac{(-1)^j}{4 d \sin^2(\theta_j / 2)}
f(\theta_j)$. -/
theorem rieszInterp_deriv_zero {d : ℕ} (hd : 1 ≤ d) {f : ℝ → ℂ} (hf : IsTrigPolyDegLE d f) :
    deriv f 0 = ∑ j ∈ range (2 * d),
      ((-1 : ℂ) ^ j / (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2)) *
        f (rieszNode d j) := by
  rcases hf with ⟨a, b, hfab⟩
  let A : ℂ[X] := ∑ k ∈ range (d + 1),
    (Polynomial.C ((a k - I * b k) / 2) * Polynomial.X ^ (d + k) +
      Polynomial.C ((a k + I * b k) / 2) * Polynomial.X ^ (d - k))
  have hA_deg : A.natDegree ≤ 2 * d := (Polynomial.natDegree_sum_le _ _).trans
    (by rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
        have hkd := Nat.lt_succ_iff.mp (mem_range.mp hk)
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
            ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))))
  have heq (t : ℝ) : exp (I * d * t) * f t = A.eval (exp (I * t)) := by
    rw [hfab t, mul_sum]
    simp only [A, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkd := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← exp_natCast_mul, ← exp_natCast_mul, cos, sin,
      show ↑(d + k) * (I * ↑t) = I * ↑d * ↑t + ↑k * ↑t * I by push_cast; ring,
      show ↑(d - k) * (I * ↑t) = I * ↑d * ↑t + -↑k * ↑t * I by rw [Nat.cast_sub hkd]; ring,
      exp_add, exp_add, show -((k : ℂ) * ↑t) * I = -↑k * ↑t * I by ring]
    ring
  have hd_f : HasDerivAt f (I * ((Polynomial.derivative A).eval 1 - (d : ℂ) * A.eval 1)) 0 := by
    have hd_r := ((((hasDerivAt_id (0 : ℂ)).const_mul (-(I * d))).cexp.mul
      (HasDerivAt.comp (0 : ℂ) (Polynomial.hasDerivAt A (exp (I * (0 : ℂ))))
        ((hasDerivAt_id (0 : ℂ)).const_mul I).cexp)).comp_ofReal (z := (0 : ℝ)))
    refine (hd_r.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t : ℝ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, Function.comp_apply, id_eq]
      rw [← heq t, ← mul_assoc, ← exp_add, show -(I * (d : ℂ)) * ↑t + I * ↑d * ↑t = 0 by ring,
        exp_zero, one_mul]
    · simp only [id_eq, Function.comp_apply, mul_zero, exp_zero, mul_one, one_mul]; ring
  rw [hd_f.deriv, poly_riesz_deriv_sub_eval_one hd hA_deg, mul_neg, ← neg_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hval : A.eval (rieszCircleNode d j) = I * (-1 : ℂ) ^ j * f (rieszNode d j) := by
    rw [← rieszCircleNode_pow hd j]; dsimp only [rieszCircleNode]
    rw [← heq (rieszNode d j), ← exp_natCast_mul]; congr 2; ring
  rw [hval, show -I * (I * (-1 : ℂ) ^ j * f (rieszNode d j) /
      (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2)) =
    (-I * I) * ((-1 : ℂ) ^ j / (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2)) *
      f (rieszNode d j) by ring]
  simp

private lemma sum_riesz_weights {d : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ range (2 * d), 1 / (4 * (d : ℝ) * Real.sin (rieszNode d j / 2) ^ 2) = (d : ℝ) := by
  have hriesz := rieszInterp_deriv_zero hd
    (by simpa using isTrigPolyDegLE_cos_sin (k := d) (d := d) le_rfl 0 1 :
      IsTrigPolyDegLE d (fun θ ↦ sin (d * θ)))
  have hderiv : deriv (fun θ : ℝ ↦ sin ((d : ℂ) * θ)) 0 = d := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (d : ℂ)).csin.comp_ofReal (z := (0 : ℝ))).deriv
  rw [hderiv] at hriesz
  apply ofReal_injective
  rw [ofReal_sum, ofReal_natCast, hriesz]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsin : sin ((d : ℂ) * rieszNode d j) = (-1 : ℂ) ^ j := by
    rw [show (d : ℂ) * rieszNode d j = ((j * Real.pi + Real.pi / 2 : ℝ) : ℂ) by
      dsimp [rieszNode]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)],
      ← ofReal_sin, add_comm, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    push_cast; ring
  rw [hsin, show ((-1 : ℂ) ^ j / (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2)) *
      (-1 : ℂ) ^ j = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) /
      (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2) by ring,
    ← mul_pow]; push_cast; simp

/-- **Bernstein's Trigonometric Inequality**: if $f$ has trigonometric degree $\le d$ and $\lVert f
\rVert \le M$ on $\mathbb{R}$, then $\lVert f'(\theta_0) \rVert \le d M$ for all $\theta_0$. -/
theorem norm_deriv_le_of_isTrigPolyDegLE {d : ℕ} {M : ℝ} {f : ℝ → ℂ}
    (hf : IsTrigPolyDegLE d f) (hM : ∀ θ : ℝ, ‖f θ‖ ≤ M) (θ₀ : ℝ) :
    ‖deriv f θ₀‖ ≤ d * M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, hc⟩ := isTrigPolyDegLE_zero_iff.mp hf; rw [funext hc, deriv_const]; simp
  · rw [← show deriv (fun θ ↦ f (θ₀ + θ)) 0 = deriv f θ₀ by simpa using deriv_comp_const_add f θ₀ 0,
      rieszInterp_deriv_zero hd (hf.comp_add θ₀)]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [← sum_mul, sum_riesz_weights hd]))
    have hw_pos : 0 ≤ 4 * (d : ℝ) * Real.sin (rieszNode d j / 2) ^ 2 :=
      by have := sin_rieszNode_div_two_pos hj; positivity
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      show (4 * (d : ℂ) * (Real.sin (rieszNode d j / 2) : ℂ) ^ 2) =
        ((4 * (d : ℝ) * Real.sin (rieszNode d j / 2) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_of_nonneg hw_pos]
    exact mul_le_mul_of_nonneg_left (hM (θ₀ + rieszNode d j)) (by positivity)

end Complex

namespace Real

/-- Real-valued Bernstein trigonometric inequality: if $\theta \mapsto (f(\theta) : \mathbb{C})$ has
degree $\le d$ and $\lvert f \rvert \le M$, then $\lvert f'(\theta_0) \rvert \le d M$. -/
theorem abs_deriv_le_of_isTrigPolyDegLE {d : ℕ} {M : ℝ} {f : ℝ → ℝ}
    (hf : Complex.IsTrigPolyDegLE d (fun θ ↦ (f θ : ℂ)))
    (hM : ∀ θ : ℝ, |f θ| ≤ M) (θ₀ : ℝ) :
    |deriv f θ₀| ≤ d * M := by
  by_cases hdf : DifferentiableAt ℝ f θ₀
  · simpa [hdf.hasDerivAt.ofReal_comp.deriv, Complex.norm_real] using
      Complex.norm_deriv_le_of_isTrigPolyDegLE hf (fun θ ↦ by simpa [Complex.norm_real] using hM θ)
        θ₀
  · rw [deriv_zero_of_not_differentiableAt hdf, abs_zero]
    have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
    positivity

end Real

/-! ### Part 2: Univariate algebraic Bernstein, Schur, and Markov inequalities -/

namespace Polynomial

/-- Composing a real polynomial $P$ of degree at most $d$ with $r \cos\theta + c$ yields a
trigonometric polynomial of degree at most $d$. -/
theorem isTrigPolyDegLE_eval_cos_affine {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (r c : ℝ) :
    Complex.IsTrigPolyDegLE d (fun θ ↦ ((P.eval (r * Real.cos θ + c) : ℝ) : ℂ)) := by
  have hlin : Complex.IsTrigPolyDegLE 1 (fun θ ↦ ((r * Real.cos θ + c : ℝ) : ℂ)) :=
    ((Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl r 0).add
      (Complex.isTrigPolyDegLE_const c 1)).congr fun _ ↦ by simp [Complex.ofReal_cos]
  refine (Complex.isTrigPolyDegLE_finsetSum (range (P.natDegree + 1))
    (F := fun k θ ↦ (P.coeff k : ℂ) * ((r * Real.cos θ + c : ℝ) : ℂ) ^ k) fun k hk ↦ ?_).congr
    fun θ ↦ by rw [eval_eq_sum_range]; push_cast; rfl
  have hkd : k ≤ d := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hP
  exact (((hlin.pow k).mono (by simpa using hkd)).smul (P.coeff k : ℂ)).congr fun _ ↦ rfl

/-- **Algebraic Bernstein Inequality on $[-1, 1]$**: if $\deg(P) \le d$ and $\lvert P \rvert \le M$
on $[-1, 1]$, then $\sqrt{1 - t^2}\,\lvert P'(t) \rvert \le d M$ on $[-1, 1]$. -/
theorem sqrt_one_sub_sq_mul_abs_deriv_le {d : ℕ} {M : ℝ} {P : ℝ[X]}
    (hP : P.natDegree ≤ d) (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Real.sqrt (1 - t ^ 2) * |(derivative P).eval t| ≤ d * M := by
  let θ := Real.arccos t
  have hdf : HasDerivAt (fun φ ↦ P.eval (Real.cos φ))
      ((derivative P).eval (Real.cos θ) * (-Real.sin θ)) θ :=
    HasDerivAt.comp θ (Polynomial.hasDerivAt P (Real.cos θ)) (Real.hasDerivAt_cos θ)
  have hbern := Real.abs_deriv_le_of_isTrigPolyDegLE
    (by simpa using isTrigPolyDegLE_eval_cos_affine hP 1 0)
    (fun φ ↦ hM (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩) θ
  rwa [hdf.deriv, Real.cos_arccos ht.1 ht.2, Real.sin_arccos t, abs_mul, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_comm] at hbern

/-- Origin specialization of Bernstein's algebraic inequality: if $\deg(P) \le d$ and
$\lvert P(t) \rvert \le M$ on $[-1, 1]$, then $\lvert P'(0) \rvert \le d M$. -/
theorem abs_eval_derivative_zero_le {d : ℕ} {M : ℝ} {P : ℝ[X]}
    (hP : P.natDegree ≤ d) (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ M) :
    |(derivative P).eval 0| ≤ d * M := by
  simpa using sqrt_one_sub_sq_mul_abs_deriv_le hP hM
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)

/-- **I. Schur's Weighted Polynomial Inequality**: if $\deg(R) \le m$ and $\sqrt{1 - s^2}\,\lvert
R(s) \rvert \le L$ on $[-1, 1]$, then $\lvert R(t) \rvert \le (m + 1) L$ on $[-1, 1]$. -/
theorem abs_eval_le_of_sqrt_one_sub_sq_mul_le {m : ℕ} {L : ℝ} {R : ℝ[X]}
    (hR : R.natDegree ≤ m)
    (hL : ∀ s ∈ Set.Icc (-1 : ℝ) 1, Real.sqrt (1 - s ^ 2) * |R.eval s| ≤ L)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |R.eval t| ≤ (m + 1) * L := by
  let g : ℝ → ℝ := fun φ ↦ Real.sin φ * R.eval (t * Real.cos φ)
  have hg_trig : Complex.IsTrigPolyDegLE (m + 1) (fun φ ↦ (g φ : ℂ)) := by
    have hsin : Complex.IsTrigPolyDegLE 1 (fun φ ↦ (Real.sin φ : ℂ)) := by
      simpa [Complex.ofReal_sin] using Complex.isTrigPolyDegLE_cos_sin (k := 1) (d := 1) le_rfl 0 1
    exact (Nat.add_comm 1 m ▸ hsin.mul (by simpa using isTrigPolyDegLE_eval_cos_affine hR t 0))
      |>.congr fun φ ↦ by simp [g]
  have hg_bound (φ : ℝ) : |g φ| ≤ L := by
    have hs_abs : |t * Real.cos φ| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (abs_le.mpr ht) (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
    have hsin_le : |Real.sin φ| ≤ Real.sqrt (1 - (t * Real.cos φ) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, Real.sin_sq]
      exact Real.sqrt_le_sqrt (by
        linarith [mul_le_of_le_one_left (sq_nonneg (Real.cos φ)) (by nlinarith [ht.1, ht.2] :
          t ^ 2 ≤ 1), show (t * Real.cos φ) ^ 2 = t ^ 2 * Real.cos φ ^ 2 by ring])
    exact (abs_mul _ _).le.trans ((mul_le_mul_of_nonneg_right hsin_le (abs_nonneg _)).trans
      (hL _ (abs_le.mp hs_abs)))
  have hdg : HasDerivAt g (R.eval t) 0 := by
    have hd_R := HasDerivAt.comp (0 : ℝ) (Polynomial.hasDerivAt R (t * Real.cos 0))
      ((Real.hasDerivAt_cos 0).const_mul t)
    exact (((Real.hasDerivAt_sin 0).mul hd_R).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [Function.comp_apply])
  have hbern := Real.abs_deriv_le_of_isTrigPolyDegLE hg_trig hg_bound 0
  rw [hdg.deriv] at hbern; exact_mod_cast hbern

/-- **A. A. Markov's Inequality on $[-1, 1]$**: if $\deg(P) \le d$ and $\lvert P \rvert \le M$ on
$[-1, 1]$, then $\lvert P'(t) \rvert \le d^2 M$ on $[-1, 1]$. -/
theorem abs_eval_derivative_le {d : ℕ} {M : ℝ} {P : ℝ[X]}
    (hP : P.natDegree ≤ d) (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative P).eval t| ≤ (d : ℝ) ^ 2 * M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [eq_C_of_natDegree_le_zero hP]; simp
  · have hschur := abs_eval_le_of_sqrt_one_sub_sq_mul_le
      ((natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP 1))
      (fun _ hs ↦ sqrt_one_sub_sq_mul_abs_deriv_le hP hM hs) ht
    rw [show ((d - 1 : ℕ) : ℝ) + 1 = d by exact_mod_cast Nat.sub_add_cancel hd] at hschur
    linarith [show (d : ℝ) * (d * M) = (d : ℝ) ^ 2 * M by ring]

/-- **A. A. Markov's Inequality on $[a, b]$**: for $a < b$, if $\deg(Q) \le d$ and $\lvert Q \rvert
\le M$ on $[a, b]$, then $\lvert Q'(s) \rvert \le \frac{2 d^2}{b - a} M$ on $[a, b]$. -/
theorem abs_eval_derivative_le_on_Icc {d : ℕ} {a b M : ℝ} (hab : a < b) {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ d) (hM : ∀ s ∈ Set.Icc a b, |Q.eval s| ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    |(derivative Q).eval s| ≤ 2 * (d : ℝ) ^ 2 / (b - a) * M := by
  let L : ℝ[X] := C ((a + b) / 2) + C ((b - a) / 2) * X
  let P : ℝ[X] := Q.comp L
  have hP_deg : P.natDegree ≤ d := natDegree_comp_le.trans
    ((Nat.mul_le_mul hQ ((natDegree_add_le _ _).trans
      (max_le (by simp) (natDegree_mul_le.trans (by simp))))).trans (Nat.mul_one d).le)
  have hP_bound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |P.eval u| ≤ M := fun u hu ↦ by
    simpa [P, eval_comp] using hM (L.eval u) (by
      simp only [L, eval_add, eval_mul, eval_C, eval_X]
      exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩)
  let u₀ : ℝ := (2 * s - (a + b)) / (b - a)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hu₀_mem : u₀ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, le_div_iff₀ hba_pos, div_le_iff₀ hba_pos]
    exact ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hLu₀ : L.eval u₀ = s := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X, u₀]; field_simp [hba_pos.ne']; ring
  have hderivP : (derivative P).eval u₀ = (derivative Q).eval s * ((b - a) / 2) := by
    dsimp [P, L]
    rw [derivative_comp, derivative_add, derivative_C, zero_add, derivative_C_mul, derivative_X,
      mul_one, eval_mul, eval_comp, hLu₀, eval_C]; ring
  have hmarkov := abs_eval_derivative_le hP_deg hP_bound hu₀_mem
  rw [hderivP, abs_mul, abs_of_pos (half_pos hba_pos)] at hmarkov
  rw [div_mul_eq_mul_div, le_div_iff₀ hba_pos]; linarith

/-! ### Chebyshev sharpness for univariate Markov and Bernstein inequalities -/

/-- The $d$-th real Chebyshev polynomial of the first kind has degree $d$. -/
theorem Chebyshev.natDegree_T_real (d : ℕ) : (Chebyshev.T ℝ d).natDegree = d := by simp

/-- On $[-1, 1]$, the $d$-th real Chebyshev polynomial satisfies $\lvert T_d(t) \rvert \le 1$. -/
theorem Chebyshev.abs_eval_T_real_le_one_on_Icc (d : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Chebyshev.T ℝ d).eval t| ≤ 1 :=
  Chebyshev.abs_eval_T_real_le_one d (abs_le.mpr ht)

/-- At $t = 1$, the derivative of $T_d$ attains Markov's bound $T_d'(1) = d^2$. -/
@[simp, grind =]
theorem Chebyshev.eval_derivative_T_one {R : Type*} [CommRing R] (n : ℤ) :
    (derivative (Chebyshev.T R n)).eval 1 = (n : R) ^ 2 := by
  rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, Chebyshev.U_eval_one]
  push_cast; ring

/-- For $d \ge 1$, at $t_0 = \cos(\pi / (2 d)) \in [0, 1]$, $T_d$ attains Bernstein's weighted
bound $\sqrt{1 - t_0^2}\,\lvert T_d'(t_0) \rvert = d$. -/
theorem Chebyshev.sqrt_one_sub_sq_mul_abs_deriv_T_cos {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (1 - Real.cos (Real.pi / (2 * d)) ^ 2) *
      |(derivative (Chebyshev.T ℝ d)).eval (Real.cos (Real.pi / (2 * d)))| = d := by
  set t₀ := Real.cos (Real.pi / (2 * d))
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hθ_le : Real.pi / (2 * d) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by exact_mod_cast (by omega : 2 ≤ 2 * d))
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * d)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (hθ_le.trans_lt (by linarith [Real.pi_pos]))
  have hderiv : Real.sin (Real.pi / (2 * d)) * (derivative (Chebyshev.T ℝ d)).eval t₀ = d := by
    dsimp [t₀]; rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
    have hU := Chebyshev.U_real_cos (Real.pi / (2 * d)) ((d : ℤ) - 1)
    rw [show (((d : ℤ) - 1 : ℤ) : ℝ) + 1 = (d : ℝ) by push_cast; ring,
      show (d : ℝ) * (Real.pi / (2 * d)) = Real.pi / 2 by field_simp [hd0],
      Real.sin_pi_div_two] at hU
    linear_combination (d : ℝ) * hU
  rw [← Real.sin_sq, Real.sqrt_sq hsin_pos.le,
    abs_of_nonneg (nonneg_of_mul_nonneg_right (by rw [hderiv]; positivity) hsin_pos), hderiv]

end Polynomial
end
end
