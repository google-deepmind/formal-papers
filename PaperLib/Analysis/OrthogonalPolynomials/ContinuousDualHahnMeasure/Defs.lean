module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Core Definitions and Integrability for the Continuous Dual Hahn Orthogonality Measure

This module defines the continuous density `weight`, continuous integral `contIntegral`, discrete
mass count `massCount`, discrete mass points `massPoint`, discrete masses `discreteMass`, and
combined linear functional `functional` for the continuous dual Hahn orthogonality measure with
real parameters `a > 0`, `b > 0`, and `c ∈ ℝ`:
$$
  \Lambda_{a, b, c}(f)
  = \frac{1}{2\pi} \int_0^\infty f(y)\, w_{a,b,c}(y)\,\mathrm{d}y
    + \sum_{0 \le j < J(c)} \lambda_j(a, b, c)\, f\bigl(i (c + j)\bigr),
$$
where $w_{a,b,c}(y) = \lvert \Gamma(a + iy)\Gamma(b + iy)\Gamma(c + iy) / \Gamma(2iy) \rvert^2$
and $J(c) = \max(0, \lceil -c \rceil)$.

We prove basic symmetry and linearity properties of `functional`, uniform exponential decay of
`weight a b c y` across compact `c`-intervals (including nonpositive integer values of `c`), and
Lebesgue integrability of `(1 + |y|) ^ N * weight a b c y` on `(0, ∞)` for every `N : ℕ`.

## Main declarations

* `ContinuousDualHahn.weight`, `ContinuousDualHahn.weight_def`,
  `ContinuousDualHahn.weight_nonneg`, `ContinuousDualHahn.weight_swap_ab`,
  `ContinuousDualHahn.weight_neg`: continuous density and symmetry properties.
* `ContinuousDualHahn.contIntegral`, `ContinuousDualHahn.contIntegral_def`,
  `ContinuousDualHahn.massCount`, `ContinuousDualHahn.massCount_def`,
  `ContinuousDualHahn.lt_massCount_iff`, `ContinuousDualHahn.massCount_eq_zero_of_nonneg`,
  `ContinuousDualHahn.massCount_add_one_of_neg`, `ContinuousDualHahn.massPoint`,
  `ContinuousDualHahn.massPoint_def`, `ContinuousDualHahn.discreteMass`,
  `ContinuousDualHahn.discreteMass_def`, `ContinuousDualHahn.discreteMass_zero`,
  `ContinuousDualHahn.discreteMass_swap_ab`: discrete support and residues.
* `ContinuousDualHahn.functional`, `ContinuousDualHahn.functional_def`,
  `ContinuousDualHahn.functional_eq_contIntegral_of_nonneg`,
  `ContinuousDualHahn.functional_swap_ab`, `ContinuousDualHahn.functional_add`,
  `ContinuousDualHahn.functional_smul`, `ContinuousDualHahn.functional_sum`:
  combined orthogonality linear functional and its linearity.
* `ContinuousDualHahn.integrableOn_poly_mul_weight`: exponential decay and polynomial-moment
  integrability of `weight a b c` on `(0, ∞)`.
-/

@[expose] public section

open Complex MeasureTheory Filter Set Topology Finset
open scoped Nat Real

namespace ContinuousDualHahn

/-! ### Section 1: Core Definitions and Basic API -/

/-- The continuous dual Hahn density on `(0, ∞)` for real parameters `a, b, c`:
`w_{a,b,c}(y) = ‖Γ(a + iy) Γ(b + iy) Γ(c + iy) / Γ(2iy)‖ ^ 2`. -/
noncomputable def weight (a b c : ℝ) (y : ℝ) : ℝ :=
  ‖Complex.Gamma (a + Complex.I * y) * Complex.Gamma (b + Complex.I * y) *
    Complex.Gamma (c + Complex.I * y) / Complex.Gamma (2 * Complex.I * y)‖ ^ 2

/-- Definitional expansion of `ContinuousDualHahn.weight`. -/
theorem weight_def (a b c y : ℝ) :
    weight a b c y =
      ‖Complex.Gamma (a + Complex.I * y) * Complex.Gamma (b + Complex.I * y) *
        Complex.Gamma (c + Complex.I * y) / Complex.Gamma (2 * Complex.I * y)‖ ^ 2 :=
  rfl

/-- The continuous weight is nonnegative everywhere. -/
theorem weight_nonneg (a b c y : ℝ) : 0 ≤ weight a b c y :=
  sq_nonneg _

/-- The continuous weight is symmetric in `(a, b)`. -/
theorem weight_swap_ab (a b c y : ℝ) : weight a b c y = weight b a c y := by
  rw [weight_def, weight_def]
  congr 2
  ring

/-- The continuous weight is even in `y`. -/
theorem weight_neg (a b c y : ℝ) : weight a b c (-y) = weight a b c y := by
  rw [weight_def, weight_def]
  have hconj (x : ℝ) : Complex.Gamma ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) =
      (starRingEnd ℂ) (Complex.Gamma ((x : ℂ) + Complex.I * (y : ℂ))) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [Complex.conj_I]
  have h2 : Complex.Gamma (2 * Complex.I * ((-y : ℝ) : ℂ)) =
      (starRingEnd ℂ) (Complex.Gamma (2 * Complex.I * (y : ℂ))) := by
    rw [← Complex.Gamma_conj]
    congr 1
    apply Complex.ext <;> simp
  rw [hconj a, hconj b, hconj c, h2, ← map_mul, ← map_mul, ← map_div₀, Complex.norm_conj]

/-- Parameter shift `c ↦ c + 1` of the continuous weight:
`weight a b (c + 1) y = (c ^ 2 + y ^ 2) * weight a b c y`. -/
theorem weight_add_one_c (a b c y : ℝ) :
    weight a b (c + 1) y = (c ^ 2 + y ^ 2) * weight a b c y := by
  by_cases hy : y = 0
  · subst hy; simp [weight_def]
  · rw [weight_def, weight_def]
    have hne : (c : ℂ) + Complex.I * y ≠ 0 := fun h ↦ hy (by simpa using congrArg Complex.im h)
    have hG : Complex.Gamma (((c + 1 : ℝ) : ℂ) + Complex.I * y) =
        ((c : ℂ) + Complex.I * y) * Complex.Gamma ((c : ℂ) + Complex.I * y) := by
      rw [show ((c + 1 : ℝ) : ℂ) + Complex.I * y = ((c : ℂ) + Complex.I * y) + 1 by
        push_cast; ring, Complex.Gamma_add_one _ hne]
    have hnorm : ‖(c : ℂ) + Complex.I * y‖ ^ 2 = c ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hG]
    have hrew : Complex.Gamma ((a : ℂ) + Complex.I * y) * Complex.Gamma ((b : ℂ) + Complex.I * y) *
        (((c : ℂ) + Complex.I * y) * Complex.Gamma ((c : ℂ) + Complex.I * y)) /
        Complex.Gamma (2 * Complex.I * y) =
      ((c : ℂ) + Complex.I * y) * (Complex.Gamma ((a : ℂ) + Complex.I * y) *
        Complex.Gamma ((b : ℂ) + Complex.I * y) * Complex.Gamma ((c : ℂ) + Complex.I * y) /
        Complex.Gamma (2 * Complex.I * y)) := by ring
    rw [hrew, norm_mul, mul_pow, hnorm]

/-- Parameter shift `a ↦ a + 1` of the continuous weight:
`weight (a + 1) b c y = (a ^ 2 + y ^ 2) * weight a b c y`. -/
theorem weight_add_one_a (a b c y : ℝ) :
    weight (a + 1) b c y = (a ^ 2 + y ^ 2) * weight a b c y := by
  have hswap : ∀ x y' z : ℝ, weight x y' z y = weight z y' x y := fun x y' z ↦ by
    rw [weight_def, weight_def]; congr 2; ring
  rw [hswap (a + 1) b c, weight_add_one_c, hswap c b a]

/-- The continuous part of the continuous dual Hahn orthogonality functional:
`(1 / (2π)) ∫_{y > 0} f(y) w_{a,b,c}(y) dy`. -/
noncomputable def contIntegral (a b c : ℝ) (f : ℂ → ℂ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ y in Set.Ioi (0 : ℝ), f y * (weight a b c y : ℂ)

/-- Definitional expansion of `ContinuousDualHahn.contIntegral`. -/
theorem contIntegral_def (a b c : ℝ) (f : ℂ → ℂ) :
    contIntegral a b c f =
      (1 / (2 * Real.pi : ℂ)) * ∫ y in Set.Ioi (0 : ℝ), f y * (weight a b c y : ℂ) :=
  rfl

/-- Number of discrete mass points `i(c + j)` with `c + j < 0`: `max 0 ⌈-c⌉`. -/
noncomputable def massCount (c : ℝ) : ℕ :=
  Int.toNat ⌈-c⌉

/-- Definitional expansion of `ContinuousDualHahn.massCount`. -/
theorem massCount_def (c : ℝ) : massCount c = Int.toNat ⌈-c⌉ :=
  rfl

/-- A natural number `j` indexes an active discrete mass iff `c + j < 0`. -/
@[simp, grind =]
theorem lt_massCount_iff (c : ℝ) (j : ℕ) : j < massCount c ↔ c + (j : ℝ) < 0 := by
  rw [massCount_def, Int.lt_toNat, Int.lt_ceil]
  constructor <;> intro h
  · have h' : (j : ℝ) < -c := by exact_mod_cast h
    linarith
  · exact_mod_cast (show (j : ℝ) < -c by linarith)

/-- For `c ≥ 0`, there are no discrete masses. -/
@[simp, grind =]
theorem massCount_eq_zero_of_nonneg {c : ℝ} (hc : 0 ≤ c) : massCount c = 0 := by
  rw [massCount_def, Int.toNat_eq_zero, Int.ceil_le]
  exact_mod_cast neg_nonpos.mpr hc

/-- Shifting `c` by `1` decrements `massCount` when `c < 0`. -/
theorem massCount_add_one_of_neg {c : ℝ} (hc : c < 0) :
    massCount c = massCount (c + 1) + 1 := by
  have hpos : 0 < massCount c := (lt_massCount_iff c 0).mpr (by simpa using hc)
  have h1 : ∀ j : ℕ, j < massCount c ↔ j < massCount (c + 1) + 1 := fun j ↦ by
    cases j with
    | zero => simp [hpos]
    | succ k =>
      rw [Nat.succ_lt_succ_iff, lt_massCount_iff, lt_massCount_iff]
      push_cast
      constructor <;> intro h <;> linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lt_irrefl _) ((h1 _).mpr hlt)
  · exact (lt_irrefl _) ((h1 _).mp hgt)

/-- The `j`-th discrete mass point `i (c + j)`. -/
def massPoint (c : ℝ) (j : ℕ) : ℂ :=
  Complex.I * ((c : ℂ) + (j : ℂ))

/-- Definitional expansion of `ContinuousDualHahn.massPoint`. -/
theorem massPoint_def (c : ℝ) (j : ℕ) : massPoint c j = Complex.I * ((c : ℂ) + (j : ℂ)) :=
  rfl

/-- The `j`-th discrete mass `λ_j(a, b, c)` of the continuous dual Hahn orthogonality measure. -/
noncomputable def discreteMass (a b c : ℝ) (j : ℕ) : ℂ :=
  (Complex.Gamma (a - c) * Complex.Gamma (b - c) *
    Complex.Gamma (a + c) * Complex.Gamma (b + c) / Complex.Gamma (-2 * c)) *
  ((-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval (2 * (c : ℂ)) *
    (ascPochhammer ℂ j).eval ((c : ℂ) + 1) *
    (ascPochhammer ℂ j).eval ((a : ℂ) + (c : ℂ)) *
    (ascPochhammer ℂ j).eval ((b : ℂ) + (c : ℂ)) /
    ((j ! : ℂ) * (ascPochhammer ℂ j).eval (c : ℂ) *
      (ascPochhammer ℂ j).eval ((c : ℂ) - (a : ℂ) + 1) *
      (ascPochhammer ℂ j).eval ((c : ℂ) - (b : ℂ) + 1)))

/-- Definitional expansion of `ContinuousDualHahn.discreteMass`. -/
theorem discreteMass_def (a b c : ℝ) (j : ℕ) :
    discreteMass a b c j =
      (Complex.Gamma (a - c) * Complex.Gamma (b - c) *
        Complex.Gamma (a + c) * Complex.Gamma (b + c) / Complex.Gamma (-2 * c)) *
      ((-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval (2 * (c : ℂ)) *
        (ascPochhammer ℂ j).eval ((c : ℂ) + 1) *
        (ascPochhammer ℂ j).eval ((a : ℂ) + (c : ℂ)) *
        (ascPochhammer ℂ j).eval ((b : ℂ) + (c : ℂ)) /
        ((j ! : ℂ) * (ascPochhammer ℂ j).eval (c : ℂ) *
          (ascPochhammer ℂ j).eval ((c : ℂ) - (a : ℂ) + 1) *
          (ascPochhammer ℂ j).eval ((c : ℂ) - (b : ℂ) + 1))) :=
  rfl

/-- At `j = 0`, the discrete mass simplifies to `Γ(a - c) Γ(b - c) Γ(a + c) Γ(b + c) / Γ(-2c)`. -/
@[simp, grind =]
theorem discreteMass_zero (a b c : ℝ) :
    discreteMass a b c 0 =
      Complex.Gamma (a - c) * Complex.Gamma (b - c) *
        Complex.Gamma (a + c) * Complex.Gamma (b + c) / Complex.Gamma (-2 * c) := by
  rw [discreteMass_def]
  simp

/-- The discrete mass is symmetric in `(a, b)`. -/
theorem discreteMass_swap_ab (a b c : ℝ) (j : ℕ) :
    discreteMass a b c j = discreteMass b a c j := by
  rw [discreteMass_def, discreteMass_def]
  ring

/-- The full continuous dual Hahn orthogonality linear functional combining the continuous
integral on `(0, ∞)` and the finite discrete sum over `0 ≤ j < massCount c`. -/
noncomputable def functional (a b c : ℝ) (f : ℂ → ℂ) : ℂ :=
  contIntegral a b c f +
    ∑ j ∈ Finset.range (massCount c), discreteMass a b c j * f (massPoint c j)

/-- Definitional expansion of `ContinuousDualHahn.functional`. -/
theorem functional_def (a b c : ℝ) (f : ℂ → ℂ) :
    functional a b c f =
      contIntegral a b c f +
        ∑ j ∈ Finset.range (massCount c), discreteMass a b c j * f (massPoint c j) :=
  rfl

/-- For `c ≥ 0`, the orthogonality functional reduces to the continuous integral. -/
theorem functional_eq_contIntegral_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) (f : ℂ → ℂ) :
    functional a b c f = contIntegral a b c f := by
  rw [functional_def, massCount_eq_zero_of_nonneg hc, Finset.range_zero, Finset.sum_empty, add_zero]

/-- The orthogonality functional is symmetric in `(a, b)`. -/
theorem functional_swap_ab (a b c : ℝ) (f : ℂ → ℂ) :
    functional a b c f = functional b a c f := by
  rw [functional_def, functional_def, contIntegral_def, contIntegral_def]
  simp_rw [weight_swap_ab, discreteMass_swap_ab]

/-- Additivity of `functional` for integrable test functions. -/
theorem functional_add {a b c : ℝ} {f g : ℂ → ℂ}
    (hf : IntegrableOn (fun y : ℝ ↦ f y * (weight a b c y : ℂ)) (Set.Ioi 0))
    (hg : IntegrableOn (fun y : ℝ ↦ g y * (weight a b c y : ℂ)) (Set.Ioi 0)) :
    functional a b c (fun z ↦ f z + g z) = functional a b c f + functional a b c g := by
  simp only [functional_def, contIntegral_def, add_mul, mul_add]
  rw [integral_add hf hg, mul_add, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `functional`. -/
theorem functional_smul (a b c : ℝ) (α : ℂ) (f : ℂ → ℂ) :
    functional a b c (fun z ↦ α * f z) = α * functional a b c f := by
  simp only [functional_def, contIntegral_def]
  have h1 : (∫ y in Set.Ioi (0 : ℝ), α * f y * (weight a b c y : ℂ)) =
      α * ∫ y in Set.Ioi (0 : ℝ), f y * (weight a b c y : ℂ) := by
    simp_rw [mul_assoc]
    exact integral_const_mul α _
  have h2 : ∑ j ∈ Finset.range (massCount c), discreteMass a b c j * (α * f (massPoint c j)) =
      α * ∑ j ∈ Finset.range (massCount c), discreteMass a b c j * f (massPoint c j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2]
  ring

/-- Finite linearity of `functional` over a `Finset`. -/
theorem functional_sum {ι : Type*} (s : Finset ι) {a b c : ℝ} (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IntegrableOn (fun y : ℝ ↦ f i y * (weight a b c y : ℂ)) (Set.Ioi 0)) :
    functional a b c (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, functional a b c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [functional_def, contIntegral_def]
  | @insert i s his ih =>
    have hfi : IntegrableOn (fun y : ℝ ↦ f i y * (weight a b c y : ℂ)) (Set.Ioi 0) :=
      hf i (Finset.mem_insert_self i s)
    have hfs : IntegrableOn (fun y : ℝ ↦ (∑ k ∈ s, f k y) * (weight a b c y : ℂ)) (Set.Ioi 0) := by
      have heq : (fun y : ℝ ↦ (∑ k ∈ s, f k y) * (weight a b c y : ℂ)) =
          ∑ k ∈ s, (fun y : ℝ ↦ f k y * (weight a b c y : ℂ)) := by
        ext y; simp [Finset.sum_mul]
      rw [heq]
      refine Finset.sum_induction (fun k (y : ℝ) ↦ f k y * (weight a b c y : ℂ))
        (fun g ↦ IntegrableOn g (Set.Ioi 0)) ?_ integrableOn_zero ?_
      · intro g₁ g₂ h₁ h₂; exact h₁.add h₂
      · intro k hk; exact hf k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.sum_insert his]
    rw [functional_add hfi hfs, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-! ### Section 2: Vertical Gamma Bounds, Exponential Decay, and Integrability -/

/-- Exact reflection formula on the imaginary axis:
`(‖Γ(2iy)‖ ^ 2)⁻¹ = (2y / π) * sinh (2πy)` for `y > 0`. -/
theorem inv_norm_Gamma_two_I_mul_sq {y : ℝ} (hy : 0 < y) :
    (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ =
      (2 * y / Real.pi) * Real.sinh (2 * Real.pi * y) := by
  have h2y : 0 < 2 * y := by linarith
  have hsq := Complex.norm_Gamma_mul_I_sq h2y.ne'
  rw [abs_of_pos h2y] at hsq
  have heq : 2 * Complex.I * (y : ℂ) = ((2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, hsq]
  have hsinh : 0 < Real.sinh (Real.pi * (2 * y)) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(Real.pi * (2 * y))) < Real.exp (Real.pi * (2 * y)) :=
      Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos, hy])
    linarith
  have harg : Real.pi * (2 * y) = 2 * Real.pi * y := by ring
  rw [harg] at hsinh ⊢
  field_simp [Real.pi_pos.ne', hsinh.ne', hy.ne']

/-- Crude upper bound on `(‖Γ(2iy)‖ ^ 2)⁻¹`: for all `y > 0`,
`(‖Γ(2iy)‖ ^ 2)⁻¹ ≤ (y / π) * exp (2πy)`. -/
theorem inv_norm_Gamma_two_I_mul_sq_le {y : ℝ} (hy : 0 < y) :
    (‖Complex.Gamma (2 * Complex.I * y)‖ ^ 2)⁻¹ ≤ (y / Real.pi) * Real.exp (2 * Real.pi * y) := by
  rw [inv_norm_Gamma_two_I_mul_sq hy]
  have hsinh : Real.sinh (2 * Real.pi * y) ≤ Real.exp (2 * Real.pi * y) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(2 * Real.pi * y))]
  calc (2 * y / Real.pi) * Real.sinh (2 * Real.pi * y)
      ≤ (2 * y / Real.pi) * (Real.exp (2 * Real.pi * y) / 2) := by gcongr
    _ = (y / Real.pi) * Real.exp (2 * Real.pi * y) := by ring

/-- Uniform bound on `‖Γ(c + iy) / Γ(2iy)‖` for `c ∈ [c₀, c₁]` and `0 < y ≤ 1`:
even when `c` hits a nonpositive integer pole of `Γ`, the simple zero of `1 / Γ(2iy)` at `y = 0`
cancels the pole of `Γ(c + iy)` uniformly in `c`. -/
private lemma exists_bound_Gamma_div_Gamma_two_I_small (c₀ c₁ : ℝ) :
    ∃ B > 0, ∀ c y : ℝ, c ∈ Set.Icc c₀ c₁ → 0 < y → y ≤ 1 →
      ‖Complex.Gamma ((c : ℂ) + Complex.I * (y : ℂ)) / Complex.Gamma (2 * Complex.I * (y : ℂ))‖ ≤
        B := by
  let n : ℕ := ⌈max (1 - c₀) 0⌉₊
  have hn : 1 ≤ c₀ + (n : ℝ) := by linarith [le_max_left (1 - c₀) 0, Nat.le_ceil (max (1 - c₀) 0)]
  have hcont_inv : Continuous fun y : ℝ ↦ (Complex.Gamma (1 + 2 * Complex.I * (y : ℂ)))⁻¹ :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_inv.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨MΓ, hMΓ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono
      (show Set.Icc (1 : ℝ) (max (c₁ + (n : ℝ)) 1) ⊆ Set.Ioi 0 from fun x hx ↦
        Set.mem_Ioi.mpr (by linarith [hx.1])))
  let B : ℝ := (2 : ℝ) ^ (n + 1) * (max MΓ 1) * (max M₁ 1)
  refine ⟨B, by positivity, fun c y hcm hy0 hy1 ↦ ?_⟩
  set s : ℂ := (c : ℂ) + Complex.I * (y : ℂ)
  have h2y_ne : (2 * Complex.I * (y : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hy0.ne')
  have hG2 : Complex.Gamma (1 + 2 * Complex.I * (y : ℂ)) =
      (2 * Complex.I * (y : ℂ)) * Complex.Gamma (2 * Complex.I * (y : ℂ)) := by
    rw [add_comm]
    exact Complex.Gamma_add_one _ h2y_ne
  have hshift : Complex.Gamma (s + (n : ℂ)) =
      (∏ j ∈ Finset.range n, (s + (j : ℂ))) * Complex.Gamma s := by
    clear hn hM₁ hMΓ M₁ MΓ B
    induction n with
    | zero => simp
    | succ k ih =>
      have hne : s + (k : ℂ) ≠ 0 := fun h ↦ by
        have him : y = 0 := by simpa [s] using congrArg Complex.im h
        linarith
      rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
      ring
  have hprod_ne : (∏ j ∈ Finset.range n, (s + (j : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h ↦ ?_
    have him : y = 0 := by simpa [s] using congrArg Complex.im h
    linarith
  have hrew : Complex.Gamma s / Complex.Gamma (2 * Complex.I * (y : ℂ)) =
      ((2 * Complex.I * (y : ℂ)) / ∏ j ∈ Finset.range n, (s + (j : ℂ))) *
        (Complex.Gamma (s + (n : ℂ)) * (Complex.Gamma (1 + 2 * Complex.I * (y : ℂ)))⁻¹) := by
    have hG2_ne : Complex.Gamma (2 * Complex.I * (y : ℂ)) ≠ 0 := by
      have : 2 * Complex.I * (y : ℂ) = ((0 : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.Gamma_add_mul_I_ne_zero (by linarith)
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    rw [hshift, hG2]
    field_simp [hprod_ne, h2y_ne, hG2_ne, hyc]
  rw [hrew, norm_mul, norm_mul, norm_div, norm_prod]
  have hfac1 : ‖2 * Complex.I * (y : ℂ)‖ / ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ ≤
      (2 : ℝ) ^ (n + 1) := by
    have hnum : ‖2 * Complex.I * (y : ℂ)‖ = 2 * y := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hy0.le]
    rw [hnum]
    have hprod_pos : 0 < ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ := by
      refine Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr fun h ↦ ?_
      have him : y = 0 := by simpa [s] using congrArg Complex.im h
      linarith
    rw [div_le_iff₀ hprod_pos]
    by_cases hex : ∃ j ∈ Finset.range n, |c + (j : ℝ)| < 1 / 2
    · obtain ⟨j₀, hj₀, hclose⟩ := hex
      have hother : ∀ j ∈ (Finset.range n).erase j₀, (1 / 2 : ℝ) ≤ ‖s + (j : ℂ)‖ := by
        intro j hj
        have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hdiff : (1 : ℝ) ≤ |(j : ℝ) - (j₀ : ℝ)| := by
          have : (1 : ℤ) ≤ |(j : ℤ) - (j₀ : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hjne))
          exact_mod_cast this
        have htri : |(j : ℝ) - (j₀ : ℝ)| ≤ |c + (j : ℝ)| + |c + (j₀ : ℝ)| := by
          have : (j : ℝ) - (j₀ : ℝ) = (c + (j : ℝ)) - (c + (j₀ : ℝ)) := by ring
          rw [this]; exact abs_sub _ _
        have hre_ge : (1 / 2 : ℝ) ≤ |c + (j : ℝ)| := by linarith
        exact hre_ge.trans (by simpa [s] using Complex.abs_re_le_norm (s + (j : ℂ)))
      have hj₀_ge : y ≤ ‖s + (j₀ : ℂ)‖ := by
        simpa [s, abs_of_pos hy0] using Complex.abs_im_le_norm (s + (j₀ : ℂ))
      have hsplit : ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ =
          ‖s + (j₀ : ℂ)‖ * ∏ j ∈ (Finset.range n).erase j₀, ‖s + (j : ℂ)‖ :=
        (Finset.mul_prod_erase (Finset.range n) _ hj₀).symm
      have hprod_other : (1 / 2 : ℝ) ^ (n - 1) ≤
          ∏ j ∈ (Finset.range n).erase j₀, ‖s + (j : ℂ)‖ := by
        calc (1 / 2 : ℝ) ^ (n - 1) = ∏ _j ∈ (Finset.range n).erase j₀, (1 / 2 : ℝ) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem hj₀, Finset.card_range]
          _ ≤ ∏ j ∈ (Finset.range n).erase j₀, ‖s + (j : ℂ)‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) hother
      have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        rw [h0] at hj₀; simp at hj₀
      rw [hsplit]
      have hpow : (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (n - 1)) = 4 := by
        have h1 : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
          ring
        rw [h1, mul_assoc, ← mul_pow]; norm_num
      calc 2 * y ≤ 4 * y := by linarith
        _ = (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n - 1) * y := by rw [hpow]
        _ = (2 : ℝ) ^ (n + 1) * (y * (1 / 2 : ℝ) ^ (n - 1)) := by ring
        _ ≤ (2 : ℝ) ^ (n + 1) *
              (‖s + (j₀ : ℂ)‖ * ∏ j ∈ (Finset.range n).erase j₀, ‖s + (j : ℂ)‖) := by gcongr
    · push Not at hex
      have hall : (1 / 2 : ℝ) ^ n ≤ ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ := by
        calc (1 / 2 : ℝ) ^ n = ∏ _j ∈ Finset.range n, (1 / 2 : ℝ) := by
              rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦
                (hex j hj).trans (by simpa [s] using Complex.abs_re_le_norm (s + (j : ℂ)))
      have hpow : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n = 2 := by
        rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, ← mul_pow]; norm_num
      calc 2 * y ≤ 2 := by linarith
        _ = (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n := hpow.symm
        _ ≤ (2 : ℝ) ^ (n + 1) * ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ := by gcongr
  have hfac2 : ‖Complex.Gamma (s + (n : ℂ))‖ ≤ max MΓ 1 := by
    have hre : (s + (n : ℂ)).re = c + (n : ℝ) := by simp [s]
    have hre_ge1 : 1 ≤ (s + (n : ℂ)).re := by rw [hre]; linarith [hcm.1]
    have hre_le : (s + (n : ℂ)).re ≤ max (c₁ + (n : ℝ)) 1 := by
      rw [hre]; exact (show c + (n : ℝ) ≤ c₁ + (n : ℝ) by linarith [hcm.2]).trans (le_max_left _ _)
    have h1 := Complex.norm_Gamma_le_Gamma_re (by linarith : 0 < (s + (n : ℂ)).re)
    have h2 : Real.Gamma (s + (n : ℂ)).re ≤ MΓ := by
      have hm := hMΓ (s + (n : ℂ)).re ⟨hre_ge1, hre_le⟩
      rwa [Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos (by linarith))] at hm
    exact (h1.trans h2).trans (le_max_left _ _)
  have hfac3 : ‖(Complex.Gamma (1 + 2 * Complex.I * (y : ℂ)))⁻¹‖ ≤ max M₁ 1 :=
    (hM₁ y ⟨hy0.le, hy1⟩).trans (le_max_left _ _)
  calc (‖2 * Complex.I * (y : ℂ)‖ / ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖) *
        (‖Complex.Gamma (s + (n : ℂ))‖ * ‖(Complex.Gamma (1 + 2 * Complex.I * (y : ℂ)))⁻¹‖)
      ≤ (2 : ℝ) ^ (n + 1) * (max MΓ 1 * max M₁ 1) := by gcongr
    _ = B := by dsimp only [B]; ring

/-- Boundedness of `y ^ p * exp (-α * y)` on `[1, ∞)` for any `p : ℝ` and `α > 0`. -/
theorem exists_rpow_mul_exp_neg_le {p α : ℝ} (hα : 0 < α) :
    ∃ D > 0, ∀ y : ℝ, 1 ≤ y → y ^ p * Real.exp (-α * y) ≤ D := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ p * Real.exp (-α * t)) atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p α hα
    exact h1.congr fun t ↦ by ring_nf
  obtain ⟨R, hR⟩ := (hlim.eventually (Metric.ball_mem_nhds 0 one_pos)).exists_forall_of_atTop
  let R' : ℝ := max R 2
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ p * Real.exp (-α * y)) (Set.Icc 1 R') :=
    (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (by simp; linarith [hy.1])).mul
      (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M₀ 1 + 1, by positivity, fun y hy ↦ ?_⟩
  by_cases hyR : y ≤ R'
  · have hm := hM₀ y ⟨hy, hyR⟩
    rw [Real.norm_of_nonneg (by positivity)] at hm
    linarith [le_max_left M₀ 1]
  · push Not at hyR
    have hball := hR y (by linarith [le_max_left R 2])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
    linarith [le_max_right M₀ 1]

/-- Uniform exponential-decay upper bound for `weight a b c y` across `c ∈ [c₀, c₁]` and `y > 0`:
there exists `C > 0` such that `weight a b c y ≤ C * exp (-π * y / 2)` for all `c ∈ [c₀, c₁]`
and `y > 0`. -/
theorem exists_weight_le_exp_neg_uniform {a b c₀ c₁ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C > 0, ∀ c y : ℝ, c ∈ Set.Icc c₀ c₁ → 0 < y →
      weight a b c y ≤ C * Real.exp (-(Real.pi / 2) * y) := by
  obtain ⟨B₀, hB₀, hsmall⟩ := exists_bound_Gamma_div_Gamma_two_I_small c₀ c₁
  obtain ⟨_, Ca, _, hCa, hGa⟩ := Complex.exists_vertical_strip_Gamma_bounds a a
  obtain ⟨_, Cb, _, hCb, hGb⟩ := Complex.exists_vertical_strip_Gamma_bounds b b
  obtain ⟨_, Cc, _, hCc, hGc⟩ := Complex.exists_vertical_strip_Gamma_bounds c₀ c₁
  let p : ℝ := 2 * a + 2 * b + 2 * c₁ - 2
  obtain ⟨D, hD, hD_bound⟩ := exists_rpow_mul_exp_neg_le (p := p) (α := Real.pi / 2) (by positivity)
  let Csmall : ℝ := (Real.Gamma a * Real.Gamma b * B₀) ^ 2 * Real.exp (Real.pi / 2)
  let Clarge : ℝ := (Ca * Cb * Cc) ^ 2 / Real.pi * D
  refine ⟨max Csmall Clarge + 1, by positivity, fun c y hcm hy ↦ ?_⟩
  rw [weight_def]
  by_cases hy1 : y ≤ 1
  · have hGa_le : ‖Complex.Gamma ((a : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.Gamma a := by
      simpa using Complex.norm_Gamma_le_Gamma_re (s := (a : ℂ) + Complex.I * (y : ℂ)) (by simpa)
    have hGb_le : ‖Complex.Gamma ((b : ℂ) + Complex.I * (y : ℂ))‖ ≤ Real.Gamma b := by
      simpa using Complex.norm_Gamma_le_Gamma_re (s := (b : ℂ) + Complex.I * (y : ℂ)) (by simpa)
    have hprod_le : ‖Complex.Gamma ((a : ℂ) + Complex.I * (y : ℂ)) *
        Complex.Gamma ((b : ℂ) + Complex.I * (y : ℂ)) *
        Complex.Gamma ((c : ℂ) + Complex.I * (y : ℂ)) /
        Complex.Gamma (2 * Complex.I * (y : ℂ))‖ ≤ Real.Gamma a * Real.Gamma b * B₀ := by
      rw [mul_div_assoc, norm_mul, norm_mul]
      have hGa_pos : 0 ≤ Real.Gamma a := (Real.Gamma_pos_of_pos ha).le
      have hGb_pos : 0 ≤ Real.Gamma b := (Real.Gamma_pos_of_pos hb).le
      have hGc_le := hsmall c y hcm hy hy1
      gcongr
    have hexp_ge : Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(Real.pi / 2) * y) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc ‖Complex.Gamma ((a : ℂ) + Complex.I * (y : ℂ)) *
          Complex.Gamma ((b : ℂ) + Complex.I * (y : ℂ)) *
          Complex.Gamma ((c : ℂ) + Complex.I * (y : ℂ)) /
          Complex.Gamma (2 * Complex.I * (y : ℂ))‖ ^ 2
        ≤ (Real.Gamma a * Real.Gamma b * B₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hprod_le 2
      _ = Csmall * Real.exp (-(Real.pi / 2)) := by
          dsimp only [Csmall]
          have h1 : Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linear_combination -((Real.Gamma a * Real.Gamma b * B₀) ^ 2) * h1
      _ ≤ Csmall * Real.exp (-(Real.pi / 2) * y) := by gcongr
      _ ≤ (max Csmall Clarge + 1) * Real.exp (-(Real.pi / 2) * y) := by
          gcongr; linarith [le_max_left Csmall Clarge]
  · push Not at hy1
    have hy1' : 1 ≤ |y| := by rw [abs_of_pos hy]; exact hy1.le
    have ha_b := (hGa a ⟨le_refl a, le_refl a⟩ y hy1').2
    have hb_b := (hGb b ⟨le_refl b, le_refl b⟩ y hy1').2
    have hc_b := (hGc c hcm y hy1').2
    rw [abs_of_pos hy] at ha_b hb_b hc_b
    have hmul_comm (x : ℝ) : (x : ℂ) + Complex.I * (y : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
      ring
    rw [hmul_comm a, hmul_comm b, hmul_comm c, norm_div, norm_mul, norm_mul, div_pow, mul_pow,
      mul_pow, div_eq_mul_inv]
    have hinv := inv_norm_Gamma_two_I_mul_sq_le hy
    have hstep1 : ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
          ‖Complex.Gamma ((b : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
          ‖Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
          (‖Complex.Gamma (2 * Complex.I * (y : ℂ))‖ ^ 2)⁻¹ ≤
        (Ca * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Cb * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Cc * y ^ (c - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          ((y / Real.pi) * Real.exp (2 * Real.pi * y)) := by
      have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha_b 2
      have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb_b 2
      have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc_b 2
      gcongr
    have hexp_comb :
        (Real.exp (-Real.pi * y / 2)) ^ 2 * (Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Real.exp (-Real.pi * y / 2)) ^ 2 * Real.exp (2 * Real.pi * y) =
          Real.exp (-(Real.pi / 2) * y) * Real.exp (-(Real.pi / 2) * y) := by
      simp_rw [sq, ← Real.exp_add]; congr 1; ring
    have hrpow_comb :
        (y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2 * (y ^ (c - 1 / 2)) ^ 2 * y ≤ y ^ p := by
      have hsq (r : ℝ) : (y ^ r) ^ 2 = y ^ (2 * r) := by
        rw [← Real.rpow_natCast (y ^ r) 2, ← Real.rpow_mul hy.le]; simp [mul_comm]
      rw [hsq, hsq, hsq, ← Real.rpow_add hy, ← Real.rpow_add hy, ← Real.rpow_add_one hy.ne']
      exact Real.rpow_le_rpow_of_exponent_le hy1.le (by dsimp only [p]; linarith [hcm.2])
    have hstep2 :
        (Ca * y ^ (a - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Cb * y ^ (b - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          (Cc * y ^ (c - 1 / 2) * Real.exp (-Real.pi * y / 2)) ^ 2 *
          ((y / Real.pi) * Real.exp (2 * Real.pi * y)) =
        (Ca * Cb * Cc) ^ 2 / Real.pi *
          ((y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2 * (y ^ (c - 1 / 2)) ^ 2 * y) *
          ((Real.exp (-Real.pi * y / 2)) ^ 2 * (Real.exp (-Real.pi * y / 2)) ^ 2 *
            (Real.exp (-Real.pi * y / 2)) ^ 2 * Real.exp (2 * Real.pi * y)) := by ring
    calc ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
          ‖Complex.Gamma ((b : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
          ‖Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
          (‖Complex.Gamma (2 * Complex.I * (y : ℂ))‖ ^ 2)⁻¹
        ≤ (Ca * Cb * Cc) ^ 2 / Real.pi *
            ((y ^ (a - 1 / 2)) ^ 2 * (y ^ (b - 1 / 2)) ^ 2 * (y ^ (c - 1 / 2)) ^ 2 * y) *
            (Real.exp (-(Real.pi / 2) * y) * Real.exp (-(Real.pi / 2) * y)) := by
          rw [← hexp_comb, ← hstep2]; exact hstep1
      _ ≤ (Ca * Cb * Cc) ^ 2 / Real.pi * y ^ p *
            (Real.exp (-(Real.pi / 2) * y) * Real.exp (-(Real.pi / 2) * y)) := by gcongr
      _ = (Ca * Cb * Cc) ^ 2 / Real.pi * (y ^ p * Real.exp (-(Real.pi / 2) * y)) *
            Real.exp (-(Real.pi / 2) * y) := by ring
      _ ≤ (Ca * Cb * Cc) ^ 2 / Real.pi * D * Real.exp (-(Real.pi / 2) * y) := by
          gcongr; exact hD_bound y hy1.le
      _ ≤ (max Csmall Clarge + 1) * Real.exp (-(Real.pi / 2) * y) := by
          dsimp only [Clarge]; gcongr; linarith [le_max_right Csmall Clarge]

/-- Continuity of `weight a b c` on `(0, ∞)` for any real `a, b, c`. -/
theorem continuousOn_weight_Ioi (a b c : ℝ) :
    ContinuousOn (weight a b c) (Set.Ioi (0 : ℝ)) := by
  intro y (hy : 0 < y)
  have hdiff (x : ℝ) :
      ContinuousAt (fun t : ℝ ↦ Complex.Gamma ((x : ℂ) + Complex.I * (t : ℂ))) y := by
    refine (Complex.continuousAt_Gamma _ fun m hm ↦ ?_).comp (by fun_prop)
    have him := congrArg Complex.im hm
    simp at him
    linarith
  have h2diff : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (2 * Complex.I * (t : ℂ))) y := by
    refine (Complex.continuousAt_Gamma _ fun m hm ↦ ?_).comp (by fun_prop)
    have him := congrArg Complex.im hm
    simp at him
    linarith
  have h2ne : Complex.Gamma (2 * Complex.I * (y : ℂ)) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have him := congrArg Complex.im hm
    simp at him
    linarith
  have hq : ContinuousAt (fun t : ℝ ↦
      Complex.Gamma ((a : ℂ) + Complex.I * (t : ℂ)) *
        Complex.Gamma ((b : ℂ) + Complex.I * (t : ℂ)) *
        Complex.Gamma ((c : ℂ) + Complex.I * (t : ℂ)) /
        Complex.Gamma (2 * Complex.I * (t : ℂ))) y :=
    (((hdiff a).mul (hdiff b)).mul (hdiff c)).div h2diff h2ne
  exact (hq.norm.pow 2).continuousWithinAt

/-- For all `a > 0`, `b > 0`, `c : ℝ`, and `N : ℕ`, the function `(1 + |y|) ^ N * weight a b c y`
is integrable on `(0, ∞)`. -/
theorem integrableOn_poly_mul_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (N : ℕ) :
    IntegrableOn (fun y : ℝ ↦ (1 + |y|) ^ N * weight a b c y) (Set.Ioi 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_weight_le_exp_neg_uniform (c₀ := c) (c₁ := c) ha hb
  have hdom : IntegrableOn (fun y : ℝ ↦ C * ((1 + y) ^ N * Real.exp (-(Real.pi / 2) * y)))
      (Set.Ioi 0) := by
    have hpow : IntegrableOn (fun y : ℝ ↦ (1 + y) ^ N * Real.exp (-(Real.pi / 2) * y))
        (Set.Ioi 0) := by
      have hexp : ∀ k : ℕ,
          IntegrableOn (fun y : ℝ ↦ y ^ k * Real.exp (-(Real.pi / 2) * y)) (Set.Ioi 0) := by
        intro k
        have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ))
          (b := Real.pi / 2) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos (by positivity)
        refine h.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
        simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
      have hbin : ∀ y : ℝ, (1 + y) ^ N * Real.exp (-(Real.pi / 2) * y) =
          ∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * (y ^ k * Real.exp (-(Real.pi / 2) * y))) := by
        intro y
        rw [add_comm, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp; ring
      have heq : (fun y : ℝ ↦ (1 + y) ^ N * Real.exp (-(Real.pi / 2) * y)) =
          ∑ k ∈ Finset.range (N + 1),
            (fun y : ℝ ↦ (N.choose k : ℝ) * (y ^ k * Real.exp (-(Real.pi / 2) * y))) := by
        ext y; rw [Finset.sum_apply, hbin]
      rw [heq]
      refine Finset.sum_induction
        (fun k (y : ℝ) ↦ (N.choose k : ℝ) * (y ^ k * Real.exp (-(Real.pi / 2) * y)))
        (fun g ↦ IntegrableOn g (Set.Ioi 0)) ?_ integrableOn_zero ?_
      · intro g₁ g₂ h₁ h₂; exact h₁.add h₂
      · intro k _; exact (hexp k).const_mul _
    exact hpow.const_mul C
  refine hdom.mono' ?_ ?_
  · exact (((continuous_const.add continuous_abs).pow N).continuousOn.mul
      (continuousOn_weight_Ioi a b c)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (weight_nonneg a b c y)),
      abs_of_pos hy]
    have hbnd := hbound c y ⟨le_refl c, le_refl c⟩ hy
    calc (1 + y) ^ N * weight a b c y
        ≤ (1 + y) ^ N * (C * Real.exp (-(Real.pi / 2) * y)) := by gcongr
      _ = C * ((1 + y) ^ N * Real.exp (-(Real.pi / 2) * y)) := by ring

/-- Integrability of `weight a b c` on `(0, ∞)` (complex-valued). -/
theorem integrableOn_weight_complex {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (weight a b c y : ℂ)) (Set.Ioi 0) := by
  have h0 := integrableOn_poly_mul_weight ha hb c 0
  simp only [pow_zero, one_mul] at h0
  exact h0.ofReal

end ContinuousDualHahn
