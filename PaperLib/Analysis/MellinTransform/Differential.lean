module

public import PaperLib.Analysis.MellinTransform.Strip

/-!
# Euler Homogeneity Calculus, Vertical Decay, and Classical Mellin Inversion

This module develops the scale-invariant differential calculus of Euler's homogeneity operator
`ϑ = t (d / dt)` on `(0, ∞)`, its operational identities under the Mellin transform, polynomial
vertical decay along lines `Re s = σ`, and universal second-order classical pointwise Mellin
inversion for functions `f : ℝ → E` valued in a complex normed or Banach space `E`:

1. **Euler's homogeneity operator and its iterates**:
   `MeasureTheory.eulerHomogOp f t = t • deriv f t` acts on `f : ℝ → E` for any real normed space
   `E` (taking the value `0` where `f` is not real-differentiable or at `t = 0`), together with
   local neighborhood/open-set congruence and canonical function iterates `eulerHomogOp^[n] f`.
2. **Algebraic rules, power eigenfunctions, multiplicative symmetries, and logarithmic pullback**:
   pointwise linearity (`eulerHomogOp_add`, `eulerHomogOp_sub`, `eulerHomogOp_linear_comb`),
   scalar-vector and algebra Leibniz rules (`eulerHomogOp_smul`, `eulerHomogOp_mul`), complex and
   real power eigenfunction laws (`eulerHomogOp_cpow`, `eulerHomogOp_iterate_cpow`,
   `eulerHomogOp_rpow`, `eulerHomogOp_iterate_rpow`), dilation invariance and inversion
   skew-symmetry (`eulerHomogOp_comp_mul_left`, `eulerHomogOp_comp_inv`, and iterates), and the
   logarithmic pullback derivative
   `deriv (mellinLogPullback σ f) u = -mellinLogPullback σ (σ • f + eulerHomogOp f) u`.
3. **Integration by parts and Mellin--Euler operational identities**:
   compact-interval integration by parts `intervalIntegral_cpow_smul_eulerHomogOp` on `[a, b] ⊂
   (0, ∞)` (for complete `E`), the global identity `mellin (eulerHomogOp f) s = -s • mellin f s`,
   its ordinary-derivative shift `mellin (deriv f) (s + 1) = -s • mellin f s`, and the iterated
   operational formula `mellin (eulerHomogOp^[n] f) s = (-s) ^ n • mellin f s`.
4. **Vertical polynomial decay and classical $C^2$ pointwise Mellin inversion**:
   order-`n` vertical decay `‖(σ : ℂ) + y * I‖ ^ n * ‖mellin f (σ + y * I)‖ ≤
   mellinL1Norm (eulerHomogOp^[n] f) σ`, the universal non-vanishing quadratic weight estimate
   `(1 + y ^ 2) * ‖mellin f (σ + y * I)‖ ≤ mellinL1Norm ((1 - σ) ^ 2 • f - (2 * (1 - σ)) •
   eulerHomogOp f + eulerHomogOp^[2] f) σ`, vertical integrability
   `Complex.VerticalIntegrable (mellin f) σ`, and everywhere-pointwise classical inversion
   `mellinInv σ (mellin f) x = f x` (`0 < x`, complete `E`).
5. **Non-vacuity and sharpness witnesses**:
   explicit verification on `t ↦ (Real.exp (-t) : ℂ)` at `σ = 1` with nonzero recovered value
   `Real.exp (-1) ≠ 0` at `x = 1`, alongside a jump-indicator witness on `(0, 1]` showing that
   `DifferentiableOn ℝ f (Set.Ioi 0)` cannot be omitted from `mellin_eulerHomogOp`.

## Main declarations

- `MeasureTheory.eulerHomogOp`, `MeasureTheory.eulerHomogOp_def`,
  `MeasureTheory.eulerHomogOp_apply`, `MeasureTheory.eulerHomogOp_zero`,
  `MeasureTheory.eulerHomogOp_const`, `MeasureTheory.eulerHomogOp_neg`,
  `MeasureTheory.eulerHomogOp_fun_neg`, `MeasureTheory.eulerHomogOp_const_smul`,
  `MeasureTheory.eulerHomogOp_fun_const_smul`,
  `MeasureTheory.eulerHomogOp_eq_zero_of_not_differentiableAt`,
  `MeasureTheory.eulerHomogOp_congr_nhds`, `MeasureTheory.eulerHomogOp_congr_open`,
  `MeasureTheory.eulerHomogOp_iterate_zero`, `MeasureTheory.eulerHomogOp_iterate_one`,
  `MeasureTheory.eulerHomogOp_iterate_succ`, `MeasureTheory.eulerHomogOp_iterate_succ'`,
  `MeasureTheory.eulerHomogOp_iterate_neg`, `MeasureTheory.eulerHomogOp_iterate_const_smul`,
  `MeasureTheory.eulerHomogOp_iterate_congr_open`: Euler's homogeneity operator and iterate API.
- `MeasureTheory.eulerHomogOp_add`, `MeasureTheory.eulerHomogOp_sub`,
  `MeasureTheory.eulerHomogOp_linear_comb`, `MeasureTheory.eulerHomogOp_smul`,
  `MeasureTheory.eulerHomogOp_mul`, `MeasureTheory.eulerHomogOp_cpow`,
  `MeasureTheory.eulerHomogOp_iterate_cpow`, `MeasureTheory.eulerHomogOp_rpow`,
  `MeasureTheory.eulerHomogOp_iterate_rpow`, `MeasureTheory.eulerHomogOp_comp_mul_left`,
  `MeasureTheory.eulerHomogOp_comp_mul_right`, `MeasureTheory.eulerHomogOp_iterate_comp_mul_left`,
  `MeasureTheory.eulerHomogOp_comp_inv`, `MeasureTheory.eulerHomogOp_iterate_comp_inv`,
  `MeasureTheory.hasDerivAt_mellinLogPullback`,
  `MeasureTheory.differentiableAt_mellinLogPullback`,
  `MeasureTheory.deriv_mellinLogPullback`: algebraic calculus laws and logarithmic pullback
  derivative.
- `MeasureTheory.intervalIntegral_cpow_smul_eulerHomogOp`,
  `MeasureTheory.hasMellin_eulerHomogOp`, `MeasureTheory.mellin_eulerHomogOp`,
  `MeasureTheory.mellinConvergent_deriv_add_one_iff`,
  `MeasureTheory.mellin_deriv_add_one_eq_mellin_eulerHomogOp`,
  `MeasureTheory.hasMellin_deriv_add_one`, `MeasureTheory.mellin_deriv_add_one`,
  `MeasureTheory.hasMellin_eulerHomogOp_iterate`,
  `MeasureTheory.mellin_eulerHomogOp_iterate`: integration by parts and Mellin--Euler identities.
- `MeasureTheory.norm_pow_mul_norm_mellin_vertical_le`,
  `MeasureTheory.one_add_sq_mul_norm_mellin_vertical_le`,
  `MeasureTheory.verticalIntegrable_mellin_of_eulerHomogOp_two`,
  `MeasureTheory.mellinInv_mellin_eq_of_eulerHomogOp_two`: polynomial vertical decay, vertical
  integrability, and classical pointwise Mellin inversion.
- `MeasureTheory.eulerHomogOp_exp_neg`, `MeasureTheory.eulerHomogOp_iterate_two_exp_neg`,
  `MeasureTheory.mellinInv_mellin_exp_neg_eq`,
  `MeasureTheory.mellinInv_mellin_exp_neg_one_ne_zero`,
  `MeasureTheory.exists_eulerHomogOp_two_mellinInv_ne_zero`,
  `MeasureTheory.exists_mellin_eulerHomogOp_ne_neg_smul`: non-vacuity and sharpness witnesses.

## References

* Xian-Jin Li, *On the spectrum of a differential operator on a Hilbert-Pólya space*,
  arXiv:2404.11902 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Real Complex Filter
open scoped Topology FourierTransform

namespace MeasureTheory

/-! ### Euler's homogeneity operator and iterate API -/

section EulerHomogOpDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euler's homogeneity (scale-invariant differential) operator `ϑ = t (d / dt)` acting on
`f : ℝ → E` by `eulerHomogOp f t = t • deriv f t`, taking the value `0` where `f` is not
real-differentiable or at `t = 0`. -/
noncomputable def eulerHomogOp (f : ℝ → E) (t : ℝ) : E :=
  t • deriv f t

/-- Function-level unfolding equation for `eulerHomogOp`. -/
theorem eulerHomogOp_def (f : ℝ → E) :
    eulerHomogOp f = fun t ↦ t • deriv f t := by rfl

/-- Pointwise evaluation of `MeasureTheory.eulerHomogOp`. -/
@[simp, grind =]
theorem eulerHomogOp_apply (f : ℝ → E) (t : ℝ) :
    eulerHomogOp f t = t • deriv f t := by rfl

/-- Euler's homogeneity operator annihilates the zero function. -/
@[simp]
theorem eulerHomogOp_zero :
    eulerHomogOp (0 : ℝ → E) = 0 := by ext t; simp [eulerHomogOp_apply]

/-- Euler's homogeneity operator annihilates every constant function. -/
@[simp]
theorem eulerHomogOp_const (c : E) :
    eulerHomogOp (fun _ : ℝ ↦ c) = 0 := by ext t; simp [eulerHomogOp_apply]

/-- Euler's homogeneity operator commutes with negation. -/
@[simp]
theorem eulerHomogOp_neg (f : ℝ → E) :
    eulerHomogOp (-f) = -eulerHomogOp f := by ext t; simp [eulerHomogOp_apply]

/-- Pointwise negation commutes with `eulerHomogOp`. -/
theorem eulerHomogOp_fun_neg (f : ℝ → E) :
    eulerHomogOp (fun t ↦ -f t) = -eulerHomogOp f :=
  eulerHomogOp_neg f

/-- Constant scalar multiplication over a normed field `𝕜` commuting with `ℝ` commutes with
`eulerHomogOp`. -/
@[simp]
theorem eulerHomogOp_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) :
    eulerHomogOp (c • f) = c • eulerHomogOp f := by
  ext t
  simp [eulerHomogOp_apply, deriv_const_smul_field, smul_comm]

/-- Scalar multiplication by a constant in a normed field `𝕜` commuting with `ℝ` commutes with
`eulerHomogOp` in lambda form. -/
theorem eulerHomogOp_fun_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) :
    eulerHomogOp (fun t ↦ c • f t) = c • eulerHomogOp f :=
  eulerHomogOp_const_smul c f

/-- At any point `t` where `f` is not real-differentiable, `eulerHomogOp f t = 0`. -/
theorem eulerHomogOp_eq_zero_of_not_differentiableAt {f : ℝ → E} {t : ℝ}
    (hf : ¬ DifferentiableAt ℝ f t) :
    eulerHomogOp f t = 0 := by
  rw [eulerHomogOp_apply, deriv_zero_of_not_differentiableAt hf, smul_zero]

/-- Local congruence: if `f` and `g` agree in a neighborhood of `t`, then `eulerHomogOp f t =
eulerHomogOp g t`. -/
theorem eulerHomogOp_congr_nhds {f g : ℝ → E} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    eulerHomogOp f t = eulerHomogOp g t := by
  rw [eulerHomogOp_apply, eulerHomogOp_apply, h.deriv_eq]

/-- Open-set congruence: if `f` and `g` agree on an open set `U ⊆ ℝ`, then `eulerHomogOp f` and
`eulerHomogOp g` agree on `U`. -/
theorem eulerHomogOp_congr_open {f g : ℝ → E} {U : Set ℝ} (hU : IsOpen U) (h : EqOn f g U) :
    EqOn (eulerHomogOp f) (eulerHomogOp g) U :=
  fun _ ht ↦ eulerHomogOp_congr_nhds (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) h)

/-- Zeroth iterate of `eulerHomogOp` is the identity on functions. -/
@[simp]
theorem eulerHomogOp_iterate_zero (f : ℝ → E) :
    eulerHomogOp^[0] f = f := by rfl

/-- First iterate of `eulerHomogOp`. -/
theorem eulerHomogOp_iterate_one (f : ℝ → E) :
    eulerHomogOp^[1] f = eulerHomogOp f := by rfl

/-- Recursive step `eulerHomogOp^[n + 1] f = eulerHomogOp (eulerHomogOp^[n] f)` for iterates of
Euler's homogeneity operator. -/
theorem eulerHomogOp_iterate_succ (n : ℕ) (f : ℝ → E) :
    eulerHomogOp^[n + 1] f = eulerHomogOp (eulerHomogOp^[n] f) :=
  Function.iterate_succ_apply' eulerHomogOp n f

/-- Inner-application recursive step `eulerHomogOp^[n + 1] f = eulerHomogOp^[n] (eulerHomogOp f)`
for iterates of Euler's homogeneity operator. -/
theorem eulerHomogOp_iterate_succ' (n : ℕ) (f : ℝ → E) :
    eulerHomogOp^[n + 1] f = eulerHomogOp^[n] (eulerHomogOp f) :=
  Function.iterate_succ_apply eulerHomogOp n f

/-- Negation commutes with `n`-fold iteration of `eulerHomogOp`. -/
theorem eulerHomogOp_iterate_neg (n : ℕ) (f : ℝ → E) :
    eulerHomogOp^[n] (-f) = -eulerHomogOp^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ, ih, eulerHomogOp_neg]

/-- Constant scalar multiplication over a normed field `𝕜` commuting with `ℝ` commutes with
`n`-fold iteration of `eulerHomogOp`. -/
theorem eulerHomogOp_iterate_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (n : ℕ) (c : 𝕜) (f : ℝ → E) :
    eulerHomogOp^[n] (c • f) = c • eulerHomogOp^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ, ih, eulerHomogOp_const_smul]

/-- Open-set congruence for `n`-fold iterates: if `f` and `g` agree on an open set `U ⊆ ℝ`, then
`eulerHomogOp^[n] f` and `eulerHomogOp^[n] g` agree on `U`. -/
theorem eulerHomogOp_iterate_congr_open (n : ℕ) {f g : ℝ → E} {U : Set ℝ}
    (hU : IsOpen U) (h : EqOn f g U) :
    EqOn (eulerHomogOp^[n] f) (eulerHomogOp^[n] g) U := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ]
    exact eulerHomogOp_congr_open hU ih

end EulerHomogOpDefs

/-! ### Algebraic calculus laws and logarithmic pullback derivative -/

section EulerHomogOpCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise additivity of `eulerHomogOp` at real-differentiable points. -/
theorem eulerHomogOp_add {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    eulerHomogOp (f + g) t = eulerHomogOp f t + eulerHomogOp g t := by
  simp [eulerHomogOp_apply, deriv_add hf hg, smul_add]

/-- Pointwise subtraction law for `eulerHomogOp` at real-differentiable points. -/
theorem eulerHomogOp_sub {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    eulerHomogOp (f - g) t = eulerHomogOp f t - eulerHomogOp g t := by
  simp [eulerHomogOp_apply, deriv_sub hf hg, smul_sub]

/-- Pointwise `𝕜`-linearity of `eulerHomogOp` on linear combinations `c₁ • f + c₂ • g` at points
where `f` and `g` are real-differentiable. -/
theorem eulerHomogOp_linear_comb {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c₁ c₂ : 𝕜) {f g : ℝ → E} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    eulerHomogOp (c₁ • f + c₂ • g) t = c₁ • eulerHomogOp f t + c₂ • eulerHomogOp g t := by
  rw [eulerHomogOp_add (hf.const_smul c₁) (hg.const_smul c₂),
    eulerHomogOp_const_smul, eulerHomogOp_const_smul]
  rfl

/-- Scalar-vector Leibniz rule for `eulerHomogOp`: if `φ : ℝ → 𝕜` and `f : ℝ → E` are
real-differentiable at `t`, then
`eulerHomogOp (fun x ↦ φ x • f x) t = φ t • eulerHomogOp f t + eulerHomogOp φ t • f t`. -/
theorem eulerHomogOp_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {φ : ℝ → 𝕜} {f : ℝ → E} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hf : DifferentiableAt ℝ f t) :
    eulerHomogOp (fun x ↦ φ x • f x) t = φ t • eulerHomogOp f t + eulerHomogOp φ t • f t := by
  have hcomm : t • (φ t • deriv f t) = φ t • (t • deriv f t) := by
    rw [← algebraMap_smul 𝕜 t (φ t • deriv f t), smul_smul, mul_comm, mul_smul,
      algebraMap_smul 𝕜 t (deriv f t)]
  rw [eulerHomogOp_apply, deriv_fun_smul hφ hf, smul_add, hcomm,
    ← smul_assoc t (deriv φ t) (f t), ← eulerHomogOp_apply, ← eulerHomogOp_apply]

/-- Product Leibniz rule for `eulerHomogOp` in a normed `ℝ`-algebra `A`: if `φ, ψ : ℝ → A` are
real-differentiable at `t`, then
`eulerHomogOp (fun x ↦ φ x * ψ x) t = φ t * eulerHomogOp ψ t + eulerHomogOp φ t * ψ t`. -/
theorem eulerHomogOp_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {φ ψ : ℝ → A} {t : ℝ} (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t) :
    eulerHomogOp (fun x ↦ φ x * ψ x) t = φ t * eulerHomogOp ψ t + eulerHomogOp φ t * ψ t := by
  rw [eulerHomogOp_apply, deriv_fun_mul hφ hψ, smul_add, add_comm,
    ← mul_smul_comm t (φ t) (deriv ψ t), ← smul_mul_assoc t (deriv φ t) (ψ t),
    ← eulerHomogOp_apply, ← eulerHomogOp_apply]

/-- Complex power eigenfunction law: for `0 < t` and `a : ℂ`,
`eulerHomogOp (fun x : ℝ ↦ (x : ℂ) ^ a) t = a * (t : ℂ) ^ a`. -/
theorem eulerHomogOp_cpow {t : ℝ} (ht : 0 < t) (a : ℂ) :
    eulerHomogOp (fun x : ℝ ↦ (x : ℂ) ^ a) t = a * (t : ℂ) ^ a := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [eulerHomogOp_apply, Complex.deriv_ofReal_cpow_const a ht.ne', Complex.real_smul]
  calc
    (t : ℂ) * (a * (t : ℂ) ^ (a - 1))
      = a * ((t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (a - 1)) := by rw [cpow_one]; ring
    _ = a * (t : ℂ) ^ a := by rw [← Complex.cpow_add _ _ ht0, add_sub_cancel]

/-- Iterated complex power eigenfunction law: for `0 < t`, `n : ℕ`, and `a : ℂ`,
`(eulerHomogOp^[n] fun x : ℝ ↦ (x : ℂ) ^ a) t = a ^ n * (t : ℂ) ^ a`. -/
theorem eulerHomogOp_iterate_cpow {t : ℝ} (ht : 0 < t) (n : ℕ) (a : ℂ) :
    (eulerHomogOp^[n] fun x : ℝ ↦ (x : ℂ) ^ a) t = a ^ n * (t : ℂ) ^ a := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have heq : EqOn (eulerHomogOp^[n] fun x : ℝ ↦ (x : ℂ) ^ a)
        (a ^ n • fun x : ℝ ↦ (x : ℂ) ^ a) (Ioi 0) :=
      fun x hx ↦ ih hx
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi heq ht,
      eulerHomogOp_const_smul, Pi.smul_apply, smul_eq_mul, eulerHomogOp_cpow ht a,
      ← mul_assoc, ← pow_succ]

/-- Real power eigenfunction law: for `0 < t` and `p : ℝ`,
`eulerHomogOp (fun x : ℝ ↦ x ^ p) t = p * t ^ p`. -/
theorem eulerHomogOp_rpow {t : ℝ} (ht : 0 < t) (p : ℝ) :
    eulerHomogOp (fun x : ℝ ↦ x ^ p) t = p * t ^ p := by
  rw [eulerHomogOp_apply, (Real.hasStrictDerivAt_rpow_const_of_ne ht.ne' p).hasDerivAt.deriv,
    smul_eq_mul]
  calc
    t * (p * t ^ (p - 1)) = p * (t ^ (1 : ℝ) * t ^ (p - 1)) := by rw [Real.rpow_one]; ring
    _ = p * t ^ p := by rw [← Real.rpow_add ht, add_sub_cancel]

/-- Iterated real power eigenfunction law: for `0 < t`, `n : ℕ`, and `p : ℝ`,
`(eulerHomogOp^[n] fun x : ℝ ↦ x ^ p) t = p ^ n * t ^ p`. -/
theorem eulerHomogOp_iterate_rpow {t : ℝ} (ht : 0 < t) (n : ℕ) (p : ℝ) :
    (eulerHomogOp^[n] fun x : ℝ ↦ x ^ p) t = p ^ n * t ^ p := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have heq : EqOn (eulerHomogOp^[n] fun x : ℝ ↦ x ^ p)
        (p ^ n • fun x : ℝ ↦ x ^ p) (Ioi 0) :=
      fun x hx ↦ ih hx
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi heq ht,
      eulerHomogOp_const_smul, Pi.smul_apply, smul_eq_mul, eulerHomogOp_rpow ht p,
      ← mul_assoc, ← pow_succ]

/-- Left dilation invariance of `eulerHomogOp`: for all `c : ℝ`, `f : ℝ → E`, and `t : ℝ`,
`eulerHomogOp (fun x ↦ f (c * x)) t = eulerHomogOp f (c * t)`. -/
theorem eulerHomogOp_comp_mul_left (c : ℝ) (f : ℝ → E) (t : ℝ) :
    eulerHomogOp (fun x ↦ f (c * x)) t = eulerHomogOp f (c * t) := by
  rw [eulerHomogOp_apply, deriv_comp_mul_left, smul_smul, mul_comm, ← eulerHomogOp_apply]

/-- Right dilation invariance of `eulerHomogOp`: for all `c : ℝ`, `f : ℝ → E`, and `t : ℝ`,
`eulerHomogOp (fun x ↦ f (x * c)) t = eulerHomogOp f (t * c)`. -/
theorem eulerHomogOp_comp_mul_right (c : ℝ) (f : ℝ → E) (t : ℝ) :
    eulerHomogOp (fun x ↦ f (x * c)) t = eulerHomogOp f (t * c) := by
  simpa only [mul_comm _ c] using eulerHomogOp_comp_mul_left c f t

/-- Left dilation invariance for `n`-fold iterates of `eulerHomogOp`. -/
theorem eulerHomogOp_iterate_comp_mul_left (n : ℕ) (c : ℝ) (f : ℝ → E) (t : ℝ) :
    (eulerHomogOp^[n] fun x ↦ f (c * x)) t = (eulerHomogOp^[n] f) (c * t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hfun : (eulerHomogOp^[n] fun x ↦ f (c * x)) = fun x ↦ (eulerHomogOp^[n] f) (c * x) :=
      funext ih
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ, hfun, eulerHomogOp_comp_mul_left]

/-- Inversion skew-symmetry of `eulerHomogOp`: for all `f : ℝ → E` and `t : ℝ` (extending `t ≠ 0`
to `t = 0` via `0⁻¹ = 0`), `eulerHomogOp (fun x ↦ f x⁻¹) t = -eulerHomogOp f t⁻¹`. -/
theorem eulerHomogOp_comp_inv (f : ℝ → E) (t : ℝ) :
    eulerHomogOp (fun x ↦ f x⁻¹) t = -eulerHomogOp f t⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · by_cases hf : DifferentiableAt ℝ f t⁻¹
    · have hd : HasDerivAt (fun x : ℝ ↦ f x⁻¹) ((-(t ^ 2)⁻¹) • deriv f t⁻¹) t :=
        hf.hasDerivAt.scomp t (hasDerivAt_inv ht)
      rw [eulerHomogOp_apply, hd.deriv, smul_smul, eulerHomogOp_apply, ← neg_smul]
      congr 1
      field_simp [ht]
    · have hnd : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ f x⁻¹) t := by
        intro hg
        apply hf
        have hg' : DifferentiableAt ℝ (fun x : ℝ ↦ f x⁻¹) t⁻¹⁻¹ := (inv_inv t).symm ▸ hg
        have hcomp := hg'.comp t⁻¹ (differentiableAt_inv (inv_ne_zero ht))
        simpa only [Function.comp_def, inv_inv] using hcomp
      rw [eulerHomogOp_eq_zero_of_not_differentiableAt hnd,
        eulerHomogOp_eq_zero_of_not_differentiableAt hf, neg_zero]

/-- Iterated inversion parity law for `eulerHomogOp`: for all `n : ℕ`, `f : ℝ → E`, and `t : ℝ`,
`(eulerHomogOp^[n] fun x ↦ f x⁻¹) t = (-1 : ℝ) ^ n • (eulerHomogOp^[n] f) t⁻¹`. -/
theorem eulerHomogOp_iterate_comp_inv (n : ℕ) (f : ℝ → E) (t : ℝ) :
    (eulerHomogOp^[n] fun x ↦ f x⁻¹) t = (-1 : ℝ) ^ n • (eulerHomogOp^[n] f) t⁻¹ := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hfun : (eulerHomogOp^[n] fun x ↦ f x⁻¹) =
        (-1 : ℝ) ^ n • fun x ↦ (eulerHomogOp^[n] f) x⁻¹ :=
      funext ih
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_iterate_succ, hfun, eulerHomogOp_const_smul,
      Pi.smul_apply, eulerHomogOp_comp_inv, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- `HasDerivAt` formula for the logarithmic Mellin pullback `mellinLogPullback σ f`: if `f` is
real-differentiable at `Real.exp (-u)`, then `mellinLogPullback σ f` has derivative
`-mellinLogPullback σ (σ • f + eulerHomogOp f) u` at `u`. -/
theorem hasDerivAt_mellinLogPullback {σ : ℝ} {f : ℝ → E} {u : ℝ}
    (hf : DifferentiableAt ℝ f (Real.exp (-u))) :
    HasDerivAt (mellinLogPullback σ f) (-mellinLogPullback σ (σ • f + eulerHomogOp f) u) u := by
  have hexp₁ : HasDerivAt (fun v : ℝ ↦ Real.exp (-σ * v)) (-σ * Real.exp (-σ * u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-σ)).exp
  have hexp₂ : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  have hf_comp : HasDerivAt (fun v : ℝ ↦ f (Real.exp (-v)))
      ((-Real.exp (-u)) • deriv f (Real.exp (-u))) u :=
    hf.hasDerivAt.scomp u hexp₂
  rw [mellinLogPullback_def]
  convert hexp₁.smul hf_comp using 1
  rw [mellinLogPullback_apply, Pi.add_apply, Pi.smul_apply, eulerHomogOp_apply,
    smul_add, neg_add_rev, neg_smul, smul_neg]
  congr 1
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

/-- If `f` is real-differentiable at `Real.exp (-u)`, then `mellinLogPullback σ f` is
real-differentiable at `u`. -/
theorem differentiableAt_mellinLogPullback {σ : ℝ} {f : ℝ → E} {u : ℝ}
    (hf : DifferentiableAt ℝ f (Real.exp (-u))) :
    DifferentiableAt ℝ (mellinLogPullback σ f) u :=
  (hasDerivAt_mellinLogPullback hf).differentiableAt

/-- Logarithmic pullback derivative formula: if `f` is real-differentiable at `Real.exp (-u)`, then
`deriv (mellinLogPullback σ f) u = -mellinLogPullback σ (σ • f + eulerHomogOp f) u`. -/
theorem deriv_mellinLogPullback {σ : ℝ} {f : ℝ → E} {u : ℝ}
    (hf : DifferentiableAt ℝ f (Real.exp (-u))) :
    deriv (mellinLogPullback σ f) u = -mellinLogPullback σ (σ • f + eulerHomogOp f) u :=
  (hasDerivAt_mellinLogPullback hf).deriv

end EulerHomogOpCalculus

/-! ### Compact-interval integration by parts and Mellin--Euler identities -/

section MellinEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma hasDerivAt_ofReal_cpow_all {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hasDerivAt_const t (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const ht.ne' hs

private lemma cpow_sub_one_smul_eulerHomogOp {f : ℝ → E} {t : ℝ} (ht : 0 < t) (s : ℂ) :
    (t : ℂ) ^ (s - 1) • eulerHomogOp f t = (t : ℂ) ^ s • deriv f t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [eulerHomogOp_apply, ← Complex.coe_smul, smul_smul]
  congr 1
  calc
    (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
    _ = (t : ℂ) ^ s := by rw [← Complex.cpow_add _ _ ht0, sub_add_cancel]

/-- **Compact-interval Mellin--Euler integration by parts**: for `0 < a ≤ b`, `s : ℂ`, and a
function `f : ℝ → E` into a complete complex normed space that is real-differentiable on `[a, b]`
with interval-integrable derivative `deriv f` on `a..b`,
`∫ t in a..b, (t : ℂ) ^ (s - 1) • eulerHomogOp f t =
  (b : ℂ) ^ s • f b - (a : ℂ) ^ s • f a - s • ∫ t in a..b, (t : ℂ) ^ (s - 1) • f t`. -/
theorem intervalIntegral_cpow_smul_eulerHomogOp [CompleteSpace E] {f : ℝ → E} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (s : ℂ)
    (hf : DifferentiableOn ℝ f (Icc a b))
    (hf' : IntervalIntegrable (deriv f) volume a b) :
    (∫ t : ℝ in a..b, (t : ℂ) ^ (s - 1) • eulerHomogOp f t) =
      (b : ℂ) ^ s • f b - (a : ℂ) ^ s • f a -
        s • ∫ t : ℝ in a..b, (t : ℂ) ^ (s - 1) • f t := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  · have hu_cont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const t s (Or.inr (ha.trans_le ht.1).ne')
    have hv_cont : ContinuousOn f (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hf.continuousOn
    have hu_deriv : ∀ t ∈ Ioo (min a b) (max a b),
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
      rw [min_eq_left hab, max_eq_right hab]
      exact fun t ht ↦ hasDerivAt_ofReal_cpow_all (ha.trans ht.1) s
    have hv_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt f (deriv f t) t := by
      rw [min_eq_left hab, max_eq_right hab]
      exact fun t ht ↦
        ((hf t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    have hu'_int : IntervalIntegrable (fun t : ℝ ↦ s * (t : ℂ) ^ (s - 1)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact continuous_const.continuousOn.mul (continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ha.trans_le ht.1).ne'))
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hf'
    have hlhs : (∫ t : ℝ in a..b, (t : ℂ) ^ (s - 1) • eulerHomogOp f t) =
        ∫ t : ℝ in a..b, (t : ℂ) ^ s • deriv f t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab] at ht
      exact cpow_sub_one_smul_eulerHomogOp (ha.trans_le ht.1) s
    have hrhs : (∫ t : ℝ in a..b, (s * (t : ℂ) ^ (s - 1)) • f t) =
        s • ∫ t : ℝ in a..b, (t : ℂ) ^ (s - 1) • f t := by
      simp_rw [mul_smul, intervalIntegral.integral_smul]
    rw [hlhs, hibp, hrhs]

private lemma cexp_neg_mul_smul_eq_mellinLogPullback (g : ℝ → E) (s : ℂ) (u : ℝ) :
    Complex.exp (-s * u) • g (Real.exp (-u)) =
      Complex.exp ((-s.im * u : ℝ) * I) • mellinLogPullback s.re g u := by
  rw [mellinLogPullback_apply, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 2
  conv_lhs => rw [← Complex.re_add_im s]
  push_cast
  ring

private lemma integrable_cexp_neg_mul_smul {g : ℝ → E} {s : ℂ} (hg : MellinConvergent g s) :
    Integrable (fun u : ℝ ↦ Complex.exp (-s * u) • g (Real.exp (-u))) volume := by
  have hint : Integrable (mellinLogPullback s.re g) volume :=
    mellinConvergent_iff_integrable_mellinLogPullback.1 hg
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp ((-s.im * u : ℝ) * I)) := by fun_prop
  refine hint.norm.mono' ?_ ?_
  · exact (hcont.aestronglyMeasurable.smul hint.aestronglyMeasurable).congr
      (.of_forall fun u ↦ (cexp_neg_mul_smul_eq_mellinLogPullback g s u).symm)
  · filter_upwards with u
    rw [cexp_neg_mul_smul_eq_mellinLogPullback, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma integral_cexp_neg_mul_smul_eq_mellin (g : ℝ → E) (s : ℂ) :
    (∫ u : ℝ, Complex.exp (-s * u) • g (Real.exp (-u))) = mellin g s := by
  rw [mellin_eq_fourier_mellinLogPullback, fourier_eq']
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [cexp_neg_mul_smul_eq_mellinLogPullback]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 3
  have h2π : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  push_cast
  field_simp [h2π]

/-- **Mellin--Euler operational identity (`HasMellin` form)**: if `f : ℝ → E` is real-differentiable
on `(0, ∞)` and both `f` and `eulerHomogOp f` are Mellin convergent at `s`, then
`HasMellin (eulerHomogOp f) s (-s • mellin f s)`. -/
theorem hasMellin_eulerHomogOp {f : ℝ → E} {s : ℂ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf : MellinConvergent f s) (hϑf : MellinConvergent (eulerHomogOp f) s) :
    HasMellin (eulerHomogOp f) s (-s • mellin f s) := by
  refine ⟨hϑf, ?_⟩
  let H : ℝ → E := fun u ↦ Complex.exp (-s * u) • f (Real.exp (-u))
  let Hϑ : ℝ → E := fun u ↦ Complex.exp (-s * u) • eulerHomogOp f (Real.exp (-u))
  let H' : ℝ → E := fun u ↦ -((s • H u) + Hϑ u)
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (H' u) u := fun u ↦ by
    have hexp₁ : HasDerivAt (fun v : ℝ ↦ Complex.exp (-s * v)) (-s * Complex.exp (-s * u)) u := by
      simpa [mul_comm] using
        (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s)).cexp)
    have hexp₂ : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have hf_at : DifferentiableAt ℝ f (Real.exp (-u)) :=
      (hf_diff _ (Real.exp_pos (-u))).differentiableAt (isOpen_Ioi.mem_nhds (Real.exp_pos (-u)))
    have hf_comp : HasDerivAt (fun v : ℝ ↦ f (Real.exp (-v)))
        ((-Real.exp (-u)) • deriv f (Real.exp (-u))) u :=
      hf_at.hasDerivAt.scomp u hexp₂
    convert hexp₁.smul hf_comp using 1
    dsimp only [H', H, Hϑ]
    rw [eulerHomogOp_apply, neg_smul, smul_neg, neg_add_rev, mul_smul, neg_smul]
  have hHf_int : Integrable H volume := integrable_cexp_neg_mul_smul hf
  have hHs_int : Integrable (fun u ↦ s • H u) volume := hHf_int.smul s
  have hHϑ_int : Integrable Hϑ volume := integrable_cexp_neg_mul_smul hϑf
  have hH'_int : Integrable H' volume := (hHs_int.add hHϑ_int).neg
  have hzero : ∫ u : ℝ, H' u = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hH_deriv hH'_int hHf_int
  have hsplit : ∫ u : ℝ, H' u = -(s • mellin f s + mellin (eulerHomogOp f) s) := by
    dsimp only [H']
    rw [integral_neg, integral_add hHs_int hHϑ_int, integral_smul,
      integral_cexp_neg_mul_smul_eq_mellin, integral_cexp_neg_mul_smul_eq_mellin]
  rw [hsplit, neg_eq_zero, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at hzero
  exact hzero

/-- **Mellin--Euler operational identity**: if `f : ℝ → E` is real-differentiable on `(0, ∞)` and
both `f` and `eulerHomogOp f` are Mellin convergent at `s`, then
`mellin (eulerHomogOp f) s = -s • mellin f s`. -/
theorem mellin_eulerHomogOp {f : ℝ → E} {s : ℂ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf : MellinConvergent f s) (hϑf : MellinConvergent (eulerHomogOp f) s) :
    mellin (eulerHomogOp f) s = -s • mellin f s :=
  (hasMellin_eulerHomogOp hf_diff hf hϑf).2

/-- Mellin convergence of `deriv f` at `s + 1` is equivalent to Mellin convergence of
`eulerHomogOp f` at `s`. -/
theorem mellinConvergent_deriv_add_one_iff {f : ℝ → E} {s : ℂ} :
    MellinConvergent (deriv f) (s + 1) ↔ MellinConvergent (eulerHomogOp f) s := by
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [add_sub_cancel_right, (cpow_sub_one_smul_eulerHomogOp ht s).symm]

/-- Unconditional integral identity `mellin (deriv f) (s + 1) = mellin (eulerHomogOp f) s`. -/
theorem mellin_deriv_add_one_eq_mellin_eulerHomogOp (f : ℝ → E) (s : ℂ) :
    mellin (deriv f) (s + 1) = mellin (eulerHomogOp f) s := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [add_sub_cancel_right, (cpow_sub_one_smul_eulerHomogOp ht s).symm]

/-- **Mellin derivative shift identity (`HasMellin` form)**: if `f : ℝ → E` is real-differentiable
on `(0, ∞)`, `MellinConvergent f s`, and `MellinConvergent (deriv f) (s + 1)`, then
`HasMellin (deriv f) (s + 1) (-s • mellin f s)`. -/
theorem hasMellin_deriv_add_one {f : ℝ → E} {s : ℂ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf : MellinConvergent f s) (hf' : MellinConvergent (deriv f) (s + 1)) :
    HasMellin (deriv f) (s + 1) (-s • mellin f s) :=
  ⟨hf', (mellin_deriv_add_one_eq_mellin_eulerHomogOp f s).trans
    (mellin_eulerHomogOp hf_diff hf (mellinConvergent_deriv_add_one_iff.1 hf'))⟩

/-- **Mellin derivative shift identity**: if `f : ℝ → E` is real-differentiable on `(0, ∞)`,
`MellinConvergent f s`, and `MellinConvergent (deriv f) (s + 1)`, then
`mellin (deriv f) (s + 1) = -s • mellin f s`. -/
theorem mellin_deriv_add_one {f : ℝ → E} {s : ℂ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf : MellinConvergent f s) (hf' : MellinConvergent (deriv f) (s + 1)) :
    mellin (deriv f) (s + 1) = -s • mellin f s :=
  (hasMellin_deriv_add_one hf_diff hf hf').2

/-- **Iterated Mellin--Euler identity (`HasMellin` form)**: if `eulerHomogOp^[k] f` is
real-differentiable on `(0, ∞)` for every `k < n` and Mellin convergent at `s` for every `k ≤ n`,
then `HasMellin (eulerHomogOp^[n] f) s ((-s) ^ n • mellin f s)`. -/
theorem hasMellin_eulerHomogOp_iterate {f : ℝ → E} {s : ℂ} {n : ℕ}
    (hdiff : ∀ k < n, DifferentiableOn ℝ (eulerHomogOp^[k] f) (Ioi 0))
    (hconv : ∀ k ≤ n, MellinConvergent (eulerHomogOp^[k] f) s) :
    HasMellin (eulerHomogOp^[n] f) s ((-s) ^ n • mellin f s) := by
  induction n with
  | zero =>
    exact ⟨hconv 0 le_rfl, by simp⟩
  | succ n ih =>
    have hih := ih (fun k hk ↦ hdiff k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hconv k (Nat.le_succ_of_le hk))
    have hnext := hasMellin_eulerHomogOp (hdiff n (Nat.lt_succ_self n)) hih.1
      (eulerHomogOp_iterate_succ n f ▸ hconv (n + 1) le_rfl)
    rw [← eulerHomogOp_iterate_succ n f, hih.2, smul_smul, ← pow_succ'] at hnext
    exact hnext

/-- **Iterated Mellin--Euler identity**: if `eulerHomogOp^[k] f` is real-differentiable on `(0, ∞)`
for every `k < n` and Mellin convergent at `s` for every `k ≤ n`, then
`mellin (eulerHomogOp^[n] f) s = (-s) ^ n • mellin f s`. -/
theorem mellin_eulerHomogOp_iterate {f : ℝ → E} {s : ℂ} {n : ℕ}
    (hdiff : ∀ k < n, DifferentiableOn ℝ (eulerHomogOp^[k] f) (Ioi 0))
    (hconv : ∀ k ≤ n, MellinConvergent (eulerHomogOp^[k] f) s) :
    mellin (eulerHomogOp^[n] f) s = (-s) ^ n • mellin f s :=
  (hasMellin_eulerHomogOp_iterate hdiff hconv).2

end MellinEuler

/-! ### Vertical polynomial decay and classical pointwise Mellin inversion -/

section VerticalDecayAndInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Order-`n` vertical polynomial decay**: if `eulerHomogOp^[k] f` is real-differentiable on
`(0, ∞)` for every `k < n` and Mellin convergent at real abscissa `σ` for every `k ≤ n`, then for
every `y : ℝ`,
`‖(σ : ℂ) + y * I‖ ^ n * ‖mellin f (σ + y * I)‖ ≤ mellinL1Norm (eulerHomogOp^[n] f) σ`. -/
theorem norm_pow_mul_norm_mellin_vertical_le {f : ℝ → E} {σ : ℝ} {n : ℕ}
    (hdiff : ∀ k < n, DifferentiableOn ℝ (eulerHomogOp^[k] f) (Ioi 0))
    (hconv : ∀ k ≤ n, MellinConvergent (eulerHomogOp^[k] f) σ) (y : ℝ) :
    ‖(σ : ℂ) + y * I‖ ^ n * ‖mellin f (σ + y * I)‖ ≤
      mellinL1Norm (eulerHomogOp^[n] f) σ := by
  have hconv_y : ∀ k ≤ n, MellinConvergent (eulerHomogOp^[k] f) ((σ : ℂ) + y * I) :=
    fun k hk ↦ (mellinConvergent_add_mul_I_iff y).2 (hconv k hk)
  have hm := mellin_eulerHomogOp_iterate hdiff hconv_y
  calc
    ‖(σ : ℂ) + y * I‖ ^ n * ‖mellin f (σ + y * I)‖
      = ‖(-((σ : ℂ) + y * I)) ^ n • mellin f (σ + y * I)‖ := by
        rw [norm_smul, norm_pow, norm_neg]
    _ = ‖mellin (eulerHomogOp^[n] f) (σ + y * I)‖ := by rw [hm]
    _ ≤ mellinL1Norm (eulerHomogOp^[n] f) ((σ + y * I).re) :=
        norm_mellin_le_mellinL1Norm _ _
    _ = mellinL1Norm (eulerHomogOp^[n] f) σ := by simp

/-- **Universal quadratic vertical decay bound**: if `f` and `eulerHomogOp f` are
real-differentiable on `(0, ∞)` and `f`, `eulerHomogOp f`, and `eulerHomogOp^[2] f` are Mellin
convergent at `σ : ℝ` (including `σ = 0`), then for every `y : ℝ`,
`(1 + y ^ 2) * ‖mellin f (σ + y * I)‖ ≤
  mellinL1Norm ((1 - σ) ^ 2 • f - (2 * (1 - σ)) • eulerHomogOp f + eulerHomogOp^[2] f) σ`. -/
theorem one_add_sq_mul_norm_mellin_vertical_le {f : ℝ → E} {σ : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (h1_diff : DifferentiableOn ℝ (eulerHomogOp f) (Ioi 0))
    (hf : MellinConvergent f σ)
    (h1 : MellinConvergent (eulerHomogOp f) σ)
    (h2 : MellinConvergent (eulerHomogOp^[2] f) σ) (y : ℝ) :
    (1 + y ^ 2) * ‖mellin f (σ + y * I)‖ ≤
      mellinL1Norm ((1 - σ) ^ 2 • f - (2 * (1 - σ)) • eulerHomogOp f + eulerHomogOp^[2] f) σ := by
  let s : ℂ := (σ : ℂ) + y * I
  let h : ℝ → E := (1 - σ) ^ 2 • f - (2 * (1 - σ)) • eulerHomogOp f + eulerHomogOp^[2] f
  have hfs : MellinConvergent f s := (mellinConvergent_add_mul_I_iff y).2 hf
  have h1s : MellinConvergent (eulerHomogOp f) s := (mellinConvergent_add_mul_I_iff y).2 h1
  have h2s : MellinConvergent (eulerHomogOp^[2] f) s := (mellinConvergent_add_mul_I_iff y).2 h2
  have hm1 : mellin (eulerHomogOp f) s = -s • mellin f s :=
    mellin_eulerHomogOp hf_diff hfs h1s
  have hm2 : mellin (eulerHomogOp^[2] f) s = (s ^ 2) • mellin f s := by
    have h2' : MellinConvergent (eulerHomogOp (eulerHomogOp f)) s := h2s
    calc
      mellin (eulerHomogOp^[2] f) s = mellin (eulerHomogOp (eulerHomogOp f)) s := rfl
      _ = -s • mellin (eulerHomogOp f) s := mellin_eulerHomogOp h1_diff h1s h2'
      _ = -s • (-s • mellin f s) := by rw [hm1]
      _ = (s ^ 2) • mellin f s := by rw [smul_smul]; ring_nf
  have hms : mellin h s = ((1 : ℂ) + y * I) ^ 2 • mellin f s := by
    have ha : HasMellin ((1 - σ) ^ 2 • f) s (((1 - σ) ^ 2 : ℝ) • mellin f s) :=
      hasMellin_const_smul hfs ((1 - σ) ^ 2)
    have hb : HasMellin ((2 * (1 - σ)) • eulerHomogOp f) s
        (((2 * (1 - σ)) : ℝ) • mellin (eulerHomogOp f) s) :=
      hasMellin_const_smul h1s (2 * (1 - σ))
    have hab := hasMellin_sub ha.1 hb.1
    have habc := hasMellin_add hab.1 h2s
    have hh_eq : mellin h s = _ := habc.2
    rw [hh_eq, hab.2, ha.2, hb.2, hm1, hm2, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_smul, ← sub_smul, ← add_smul]
    congr 1
    dsimp only [s]
    push_cast
    ring
  have hre : ((1 : ℂ) + y * I).re = 1 := by simp
  have him : ((1 : ℂ) + y * I).im = y := by simp
  have hnorm_one_add : ‖(1 : ℂ) + y * I‖ ^ 2 = 1 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  calc
    (1 + y ^ 2) * ‖mellin f s‖
      = ‖((1 : ℂ) + y * I) ^ 2 • mellin f s‖ := by
        rw [norm_smul, norm_pow, hnorm_one_add]
    _ = ‖mellin h s‖ := by rw [hms]
    _ ≤ mellinL1Norm h s.re := norm_mellin_le_mellinL1Norm h s
    _ = mellinL1Norm h σ := by simp [s]

/-- **Universal $C^2$ vertical integrability**: if `f` and `eulerHomogOp f` are real-differentiable
on `(0, ∞)` and `f`, `eulerHomogOp f`, and `eulerHomogOp^[2] f` are Mellin convergent at `σ : ℝ`,
then `mellin f` is vertically integrable along `Re s = σ`. -/
theorem verticalIntegrable_mellin_of_eulerHomogOp_two {f : ℝ → E} {σ : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (h1_diff : DifferentiableOn ℝ (eulerHomogOp f) (Ioi 0))
    (hf : MellinConvergent f σ)
    (h1 : MellinConvergent (eulerHomogOp f) σ)
    (h2 : MellinConvergent (eulerHomogOp^[2] f) σ) :
    Complex.VerticalIntegrable (mellin f) σ := by
  let C : ℝ :=
    mellinL1Norm ((1 - σ) ^ 2 • f - (2 * (1 - σ)) • eulerHomogOp f + eulerHomogOp^[2] f) σ
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_mellin_vertical hf).aestronglyMeasurable ?_
  filter_upwards with y
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀' hpos]
  exact one_add_sq_mul_norm_mellin_vertical_le hf_diff h1_diff hf h1 h2 y

/-- **Classical pointwise Mellin inversion under second-order Euler regularity**: for a complete
complex normed space `E`, if `f : ℝ → E` and `eulerHomogOp f` are real-differentiable on `(0, ∞)`
and `f`, `eulerHomogOp f`, and `eulerHomogOp^[2] f` are Mellin convergent at `σ : ℝ`, then
`mellinInv σ (mellin f) x = f x` for every `x > 0`. -/
theorem mellinInv_mellin_eq_of_eulerHomogOp_two [CompleteSpace E] {f : ℝ → E} {σ : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (h1_diff : DifferentiableOn ℝ (eulerHomogOp f) (Ioi 0))
    (hf : MellinConvergent f σ)
    (h1 : MellinConvergent (eulerHomogOp f) σ)
    (h2 : MellinConvergent (eulerHomogOp^[2] f) σ)
    {x : ℝ} (hx : 0 < x) :
    mellinInv σ (mellin f) x = f x :=
  mellinInv_mellin_eq σ f hx hf
    (verticalIntegrable_mellin_of_eulerHomogOp_two hf_diff h1_diff hf h1 h2)
    (((hf_diff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).continuousAt)

end VerticalDecayAndInversion

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma mellinConvergent_exp_neg_of_pos {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s := by
  refine mellinConvergent_of_isBigO_rpow_exp (a := 1) (b := 0) zero_lt_one ?_ ?_ ?_ hs
  · exact ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).locallyIntegrable).locallyIntegrableOn _
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards with t
    rw [Complex.norm_real, one_mul, neg_one_mul]
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_zero, Real.rpow_zero,
      Real.norm_of_nonneg zero_le_one, one_mul]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 ht0)

private lemma hasDerivAt_ofReal_exp_neg (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hexp

/-- Explicit evaluation of `eulerHomogOp` on `t ↦ (Real.exp (-t) : ℂ)`. -/
theorem eulerHomogOp_exp_neg (t : ℝ) :
    eulerHomogOp (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) t = -((t : ℂ) * (Real.exp (-t) : ℂ)) := by
  rw [eulerHomogOp_apply, (hasDerivAt_ofReal_exp_neg t).deriv, Complex.real_smul, mul_neg]

/-- Explicit evaluation of `eulerHomogOp^[2]` on `t ↦ (Real.exp (-t) : ℂ)`. -/
theorem eulerHomogOp_iterate_two_exp_neg (t : ℝ) :
    eulerHomogOp^[2] (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) t =
      ((t : ℂ) ^ 2 - (t : ℂ)) * (Real.exp (-t) : ℂ) := by
  have heq : eulerHomogOp (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) =
      fun x : ℝ ↦ -((x : ℂ) * (Real.exp (-x) : ℂ)) :=
    funext eulerHomogOp_exp_neg
  change eulerHomogOp (eulerHomogOp (fun x : ℝ ↦ (Real.exp (-x) : ℂ))) t = _
  rw [heq]
  have hd₁ : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hd : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * (Real.exp (-x) : ℂ)))
      (-(1 * (Real.exp (-t) : ℂ) + (t : ℂ) * -(Real.exp (-t) : ℂ))) t :=
    (hd₁.mul (hasDerivAt_ofReal_exp_neg t)).neg
  rw [eulerHomogOp_apply, hd.deriv, Complex.real_smul]
  ring

private lemma exp_neg_eulerHomogOp_two_hyps :
    let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
    DifferentiableOn ℝ g (Ioi 0) ∧
      DifferentiableOn ℝ (eulerHomogOp g) (Ioi 0) ∧
      MellinConvergent g (1 : ℝ) ∧
      MellinConvergent (eulerHomogOp g) (1 : ℝ) ∧
      MellinConvergent (eulerHomogOp^[2] g) (1 : ℝ) := by
  intro g
  have hg_diff : DifferentiableOn ℝ g (Ioi 0) :=
    (Complex.ofRealCLM.differentiable.comp
      (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
  have h1_eq : eulerHomogOp g = fun t : ℝ ↦ -((t : ℂ) * g t) := funext eulerHomogOp_exp_neg
  have h1_diff : DifferentiableOn ℝ (eulerHomogOp g) (Ioi 0) := by
    rw [h1_eq]
    exact (Complex.ofRealCLM.differentiable.mul
      (Complex.ofRealCLM.differentiable.comp
        (Real.differentiable_exp.comp differentiable_neg))).neg.differentiableOn
  have hg_conv : MellinConvergent g (1 : ℝ) :=
    mellinConvergent_exp_neg_of_pos (by norm_num)
  have h_mul1 : MellinConvergent (fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ) • g t) (1 : ℝ) :=
    MellinConvergent.cpow_smul.2 (mellinConvergent_exp_neg_of_pos (by norm_num))
  have h_mul2 : MellinConvergent (fun t : ℝ ↦ (t : ℂ) ^ (2 : ℂ) • g t) (1 : ℝ) :=
    MellinConvergent.cpow_smul.2 (mellinConvergent_exp_neg_of_pos (by norm_num))
  have h1_conv : MellinConvergent (eulerHomogOp g) (1 : ℝ) := by
    refine (h_mul1.const_smul (-1 : ℂ)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [eulerHomogOp_exp_neg, cpow_one, smul_eq_mul, smul_eq_mul]
    ring
  have h2_conv : MellinConvergent (eulerHomogOp^[2] g) (1 : ℝ) := by
    refine (hasMellin_sub h_mul2 h_mul1).1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    rw [eulerHomogOp_iterate_two_exp_neg, cpow_one,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, smul_eq_mul, smul_eq_mul]
    ring
  exact ⟨hg_diff, h1_diff, hg_conv, h1_conv, h2_conv⟩

/-- Pointwise classical Mellin inversion for `t ↦ (Real.exp (-t) : ℂ)` at `σ = 1` via second-order
Euler regularity. -/
theorem mellinInv_mellin_exp_neg_eq {x : ℝ} (hx : 0 < x) :
    mellinInv 1 (mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ))) x = (Real.exp (-x) : ℂ) := by
  obtain ⟨hg_diff, h1_diff, hg_conv, h1_conv, h2_conv⟩ := exp_neg_eulerHomogOp_two_hyps
  exact mellinInv_mellin_eq_of_eulerHomogOp_two hg_diff h1_diff hg_conv h1_conv h2_conv hx

/-- Concrete non-vacuity witness on `ℝ → ℂ` at `σ = 1` and `x = 1`: `mellinInv 1 (mellin ...) 1`
recovers `(Real.exp (-1) : ℂ) ≠ 0`. -/
theorem mellinInv_mellin_exp_neg_one_ne_zero :
    mellinInv 1 (mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ))) 1 = (Real.exp (-1) : ℂ) ∧
      (Real.exp (-1) : ℂ) ≠ 0 :=
  ⟨mellinInv_mellin_exp_neg_eq zero_lt_one, Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-1))⟩

/-- Active non-vacuity witness for `mellinInv_mellin_eq_of_eulerHomogOp_two` on `ℝ → ℂ`:
`t ↦ (Real.exp (-t) : ℂ)` satisfies all differentiability and second-order Mellin convergence
hypotheses at `σ = 1` with `mellinInv 1 (mellin f) 1 = f 1 ≠ 0`. -/
theorem exists_eulerHomogOp_two_mellinInv_ne_zero :
    ∃ f : ℝ → ℂ, DifferentiableOn ℝ f (Ioi 0) ∧
      DifferentiableOn ℝ (eulerHomogOp f) (Ioi 0) ∧
      MellinConvergent f (1 : ℝ) ∧
      MellinConvergent (eulerHomogOp f) (1 : ℝ) ∧
      MellinConvergent (eulerHomogOp^[2] f) (1 : ℝ) ∧
      mellinInv 1 (mellin f) 1 = f 1 ∧ f 1 ≠ 0 := by
  obtain ⟨hg_diff, h1_diff, hg_conv, h1_conv, h2_conv⟩ := exp_neg_eulerHomogOp_two_hyps
  exact ⟨fun t ↦ (Real.exp (-t) : ℂ), hg_diff, h1_diff, hg_conv, h1_conv, h2_conv,
    mellinInv_mellin_exp_neg_one_ne_zero.1, mellinInv_mellin_exp_neg_one_ne_zero.2⟩

/-- Sharpness witness on `ℝ → ℂ`: the jump indicator `Set.indicator (Set.Ioc 0 1) 1` satisfies
`MellinConvergent f 1` and `MellinConvergent (eulerHomogOp f) 1`, yet
`mellin (eulerHomogOp f) 1 = 0 ≠ -(1 : ℂ) • mellin f 1`, showing that
`DifferentiableOn ℝ f (Set.Ioi 0)` cannot be omitted from `mellin_eulerHomogOp`. -/
theorem exists_mellin_eulerHomogOp_ne_neg_smul :
    ∃ f : ℝ → ℂ, MellinConvergent f 1 ∧
      MellinConvergent (eulerHomogOp f) 1 ∧
      mellin (eulerHomogOp f) 1 ≠ -(1 : ℂ) • mellin f 1 := by
  let f : ℝ → ℂ := indicator (Ioc 0 1) (fun _ ↦ 1)
  have hae : (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • eulerHomogOp f t) =ᵐ[volume.restrict (Ioi 0)]
      (0 : ℝ → ℂ) := by
    have hne1 : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), t ≠ 1 :=
      ae_restrict_of_ae (ae_iff.2 (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne1] with t ht ht1
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have hloc : f =ᶠ[𝓝 t] fun _ ↦ (1 : ℂ) := by
        filter_upwards [Ioo_mem_nhds ht hlt] with x hx
        exact indicator_of_mem (Ioo_subset_Ioc_self hx) _
      simp [eulerHomogOp_apply, hloc.deriv_eq]
    · have hloc : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        exact indicator_of_notMem (fun (hmem : x ∈ Ioc 0 1) ↦ (not_le_of_gt hx) hmem.2) _
      simp [eulerHomogOp_apply, hloc.deriv_eq]
  refine ⟨f, (hasMellin_one_Ioc (by norm_num : 0 < (1 : ℂ).re)).1,
    Integrable.congr (integrable_zero _ _ _) hae.symm, ?_⟩
  have hm_zero : mellin (eulerHomogOp f) 1 = 0 := by
    rw [mellin, integral_congr_ae hae]
    simp
  rw [hm_zero, (hasMellin_one_Ioc (by norm_num : 0 < (1 : ℂ).re)).2]
  norm_num

end Witnesses

end MeasureTheory
