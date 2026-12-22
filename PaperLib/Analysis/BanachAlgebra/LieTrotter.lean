/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm

import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Multi-Factor Lie–Trotter Product Formula in Complete Real Normed Algebras

This module establishes the tangent-to-identity power limit and the two-factor, multi-factor
(`List` and `Fin`), and symmetric Strang Lie–Trotter product formulas in any complete real normed
algebra `A` (`[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]`), with no `‖1‖ ≤ 1` or
commutativity assumption. It also provides operator-norm-free `Matrix` specializations (product,
entrywise, and `mulVec` convergence) together with a concrete `2 × 2` noncommuting single-step
sharpness benchmark and a Frobenius-norm `‖1‖ > 1` witness.

The proof follows the derivative-and-local-logarithm strategy: differentiating `s ↦ exp (s • a)`
at `0` gives velocity `a`, product-rule induction differentiates `s ↦ (L.map (exp (s • ·))).prod`
at `0` with velocity `L.sum`, the analytic series for `NormedSpace.log` gives Fréchet derivative
`id` at `1`, and `HasDerivAt.tendsto_nsmul_sub_add_div` combined with
`NormedSpace.eventually_exp_log` and `NormedSpace.exp_nsmul` yields `(f (t / r)) ^ r → exp (t • x)`.

## Main declarations

* `NormedSpace.hasDerivAt_exp_smul`, `NormedSpace.hasDerivAt_exp_smul_right`,
  `NormedSpace.hasDerivAt_exp_smul_zero`: derivatives of real exponential rays `s ↦ exp (s • a)`
  at arbitrary `t` and at `0`.
* `NormedSpace.hasDerivAt_list_prod_exp_smul_zero`,
  `NormedSpace.hasDerivAt_ofFn_prod_exp_smul_zero`: initial derivative `L.sum` (resp. `∑ j, F j`)
  of finite ordered products of exponential rays at `0`.
* `NormedSpace.hasStrictFDerivAt_log_one`, `NormedSpace.hasFDerivAt_log_one`: strict and ordinary
  Fréchet differentiability of `NormedSpace.log` at `1` with derivative
  `ContinuousLinearMap.id ℝ A`.
* `NormedSpace.tendsto_pow_div_of_hasDerivAt_one`: tangent-to-identity power limit
  `(f (t / r)) ^ r → exp (t • x)` whenever `f 0 = 1` and `HasDerivAt f x 0`.
* `NormedSpace.tendsto_list_prod_exp_div_pow`, `NormedSpace.tendsto_exp_mul_exp_div_pow`,
  `NormedSpace.tendsto_ofFn_prod_exp_div_pow`: multi-factor (`List`), two-factor, and
  `Fin`-indexed Lie–Trotter product formulas in complete real normed algebras.
* `NormedSpace.tendsto_strang_exp_div_pow`: symmetric three-factor Strang splitting limit
  `(exp ((t / (2 * r)) • a) * exp ((t / r) • b) * exp ((t / (2 * r)) • a)) ^ r → exp (t • (a + b))`.
* `NormedSpace.exp_smul_add_of_eventually_commute_exp_div`,
  `NormedSpace.exp_add_of_eventually_commute_exp_inv_nat_smul`: recovery of exponential additivity
  from eventual commutation along Trotter rays.
* `Matrix.tendsto_list_prod_exp_div_pow`, `Matrix.tendsto_exp_mul_exp_div_pow`,
  `Matrix.tendsto_ofFn_prod_exp_div_pow`, `Matrix.tendsto_strang_exp_div_pow`: norm-free matrix
  Lie–Trotter product formulas for `Matrix ι ι ℝ`.
* `Matrix.tendsto_list_prod_exp_div_pow_apply`, `Matrix.tendsto_exp_mul_exp_div_pow_apply`,
  `Matrix.tendsto_list_prod_exp_div_pow_mulVec`, `Matrix.tendsto_exp_mul_exp_div_pow_mulVec`,
  `Matrix.tendsto_ofFn_prod_exp_div_pow_mulVec`: entrywise and matrix-vector action corollaries.
* `Matrix.matrix_fin_two_noncommuting_trotter_sharpness`,
  `Matrix.exists_fin_two_noncommute_exp_mul_ne_exp_add`,
  `Matrix.matrix_fin_two_frobenius_norm_one_gt_one_trotter`: concrete `2 × 2` noncommuting
  single-step sharpness witness and `‖1‖ > 1` Frobenius compatibility witness.

## References

* Weiqi Jiang, *Discrete Concavity of Token-Graph Spectral Radii via Lorentzian Semigroups*,
  arXiv:2609.25037 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Topology

namespace NormedSpace

section DerivativesAndLog

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- In a complete real normed algebra `A`, the exponential ray `s ↦ exp (s • a)` is
differentiable at every `t : ℝ` with derivative `exp (t • a) * a`. -/
theorem hasDerivAt_exp_smul (a : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • a)) (exp (t • a) * a) t :=
  hasDerivAt_exp_smul_const a t

/-- Right-factor companion to `NormedSpace.hasDerivAt_exp_smul`: `s ↦ exp (s • a)` has
derivative `a * exp (t • a)` at `t : ℝ`. -/
theorem hasDerivAt_exp_smul_right (a : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • a)) (a * exp (t • a)) t :=
  hasDerivAt_exp_smul_const' a t

/-- In a complete real normed algebra `A`, the exponential ray `s ↦ exp (s • a)` has initial
velocity `a` at `s = 0`. -/
theorem hasDerivAt_exp_smul_zero (a : A) :
    HasDerivAt (fun s : ℝ ↦ exp (s • a)) a 0 := by
  simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul a 0

/-- For any finite list `L : List A` in a complete real normed algebra, the ordered product of
exponential rays `s ↦ (L.map fun a ↦ exp (s • a)).prod` has derivative `L.sum` at `s = 0`. -/
theorem hasDerivAt_list_prod_exp_smul_zero (L : List A) :
    HasDerivAt (fun s : ℝ ↦ (L.map fun a ↦ exp (s • a)).prod) L.sum 0 := by
  induction L with
  | nil =>
    simpa only [List.map_nil, List.prod_nil, List.sum_nil] using hasDerivAt_const (0 : ℝ) (1 : A)
  | cons a L ih =>
    have hmul := (hasDerivAt_exp_smul_zero a).mul ih
    have hval : (L.map fun _ ↦ (1 : A)).prod = 1 := by simp
    have hmul' : HasDerivAt (fun s : ℝ ↦ exp (s • a) * (L.map fun b ↦ exp (s • b)).prod)
        (a * (L.map fun b ↦ exp ((0 : ℝ) • b)).prod + exp ((0 : ℝ) • a) * L.sum) 0 := hmul
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, zero_smul, exp_zero, one_mul,
      hval, mul_one] using hmul'

/-- `Fin`-indexed form of `NormedSpace.hasDerivAt_list_prod_exp_smul_zero`: the ordered product
`s ↦ (List.ofFn fun j ↦ exp (s • F j)).prod` has derivative `∑ j, F j` at `s = 0`. -/
theorem hasDerivAt_ofFn_prod_exp_smul_zero {m : ℕ} (F : Fin m → A) :
    HasDerivAt (fun s : ℝ ↦ (List.ofFn fun j ↦ exp (s • F j)).prod) (∑ j, F j) 0 := by
  have h := hasDerivAt_list_prod_exp_smul_zero (List.ofFn F)
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn] using h

/-- In a complete real normed algebra `A`, `NormedSpace.log` has strict Fréchet derivative
`ContinuousLinearMap.id ℝ A` at `1`. -/
theorem hasStrictFDerivAt_log_one :
    HasStrictFDerivAt (log : A → A) (ContinuousLinearMap.id ℝ A) 1 := by
  have hser := (log_hasFPowerSeriesOnBall ℝ A).hasFPowerSeriesAt.hasStrictFDerivAt
  convert hser using 1
  ext x
  change x = logSeries ℝ A 1 fun _ ↦ x
  simp [logSeries_apply]

/-- In a complete real normed algebra `A`, `NormedSpace.log` has Fréchet derivative
`ContinuousLinearMap.id ℝ A` at `1`. -/
theorem hasFDerivAt_log_one :
    HasFDerivAt (log : A → A) (ContinuousLinearMap.id ℝ A) 1 :=
  (hasStrictFDerivAt_log_one (A := A)).hasFDerivAt

private lemma hasDerivAt_log_comp_of_hasDerivAt_one {f : ℝ → A} {x : A}
    (hf0 : f 0 = 1) (hf' : HasDerivAt f x 0) :
    HasDerivAt (fun s : ℝ ↦ log (f s)) x 0 := by
  have hcomp := (hasFDerivAt_log_one (A := A)).comp_hasDerivAt_of_eq 0 hf' hf0.symm
  simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using hcomp

/-- **Tangent-to-identity power limit** in a complete real normed algebra `A`: if `f : ℝ → A`
satisfies `f 0 = 1` and `HasDerivAt f x 0`, then `(f (t / r)) ^ r → exp (t • x)` as
`r → ∞` along `ℕ`, with no `‖1‖ ≤ 1` or commutativity assumption on `A`. -/
theorem tendsto_pow_div_of_hasDerivAt_one {f : ℝ → A} {x : A} (hf0 : f 0 = 1)
    (hf' : HasDerivAt f x 0) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ (f (t / (r : ℝ))) ^ r) atTop (nhds (exp (t • x))) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  let g : ℝ → A := fun s ↦ log (f s)
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg' : HasDerivAt g x 0 := hasDerivAt_log_comp_of_hasDerivAt_one hf0 hf'
  have hseq : Tendsto (fun r : ℕ ↦ r • g (t / (r : ℝ))) atTop (nhds (t • x)) := by
    refine (hg'.tendsto_nsmul_sub_add_div t).congr fun r ↦ ?_
    simp [g, hg0]
  have hexp : Tendsto (fun r : ℕ ↦ exp (r • g (t / (r : ℝ)))) atTop (nhds (exp (t • x))) :=
    hseq.exp
  have hfseq : Tendsto (fun r : ℕ ↦ f (t / (r : ℝ))) atTop (nhds (1 : A)) := by
    have hfc : Tendsto f (nhds (0 : ℝ)) (nhds (1 : A)) := by
      simpa only [hf0] using hf'.continuousAt.tendsto
    exact hfc.comp (tendsto_const_div_atTop_nhds_zero_nat t)
  have hevent : ∀ᶠ r : ℕ in atTop, exp (g (t / (r : ℝ))) = f (t / (r : ℝ)) :=
    hfseq.eventually (eventually_exp_log A)
  refine hexp.congr' ?_
  filter_upwards [hevent] with r hr
  rw [exp_nsmul, hr]

end DerivativesAndLog

section LieTrotterFormulas

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **Multi-factor Banach-algebra Lie–Trotter product formula** for an arbitrary list
`L : List A` in a complete real normed algebra `A`. -/
theorem tendsto_list_prod_exp_div_pow (L : List A) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ ((L.map fun a ↦ exp ((t / (r : ℝ)) • a)).prod) ^ r)
      atTop (nhds (exp (t • L.sum))) := by
  let f : ℝ → A := fun s ↦ (L.map fun a ↦ exp (s • a)).prod
  have hf0 : f 0 = 1 := by
    simp only [f, zero_smul, exp_zero, List.map_const', List.prod_replicate, one_pow]
  exact tendsto_pow_div_of_hasDerivAt_one hf0 (hasDerivAt_list_prod_exp_smul_zero L) t

/-- **Two-factor Banach-algebra Lie–Trotter product formula**: for all `a, b : A` and `t : ℝ`,
`(exp ((t / r) • a) * exp ((t / r) • b)) ^ r → exp (t • (a + b))` as `r → ∞`. -/
theorem tendsto_exp_mul_exp_div_pow (a b : A) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ (exp ((t / (r : ℝ)) • a) * exp ((t / (r : ℝ)) • b)) ^ r)
      atTop (nhds (exp (t • (a + b)))) := by
  have h := tendsto_list_prod_exp_div_pow [a, b] t
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero] using h

/-- **Fin-indexed multi-factor Banach-algebra Lie–Trotter product formula**: for `F : Fin m → A`
and `t : ℝ`, `((List.ofFn fun j ↦ exp ((t / r) • F j)).prod) ^ r → exp (t • ∑ j, F j)`. -/
theorem tendsto_ofFn_prod_exp_div_pow {m : ℕ} (F : Fin m → A) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ ((List.ofFn fun j ↦ exp ((t / (r : ℝ)) • F j)).prod) ^ r)
      atTop (nhds (exp (t • ∑ j, F j))) := by
  have h := tendsto_list_prod_exp_div_pow (List.ofFn F) t
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn] using h

/-- **Symmetric three-factor Strang splitting formula** in a complete real normed algebra `A`:
`(exp ((t / (2 * r)) • a) * exp ((t / r) • b) * exp ((t / (2 * r)) • a)) ^ r → exp (t • (a + b))`.
-/
theorem tendsto_strang_exp_div_pow (a b : A) (t : ℝ) :
    Tendsto (fun r : ℕ ↦
        (exp ((t / (2 * (r : ℝ))) • a) * exp ((t / (r : ℝ)) • b) *
          exp ((t / (2 * (r : ℝ))) • a)) ^ r)
      atTop (nhds (exp (t • (a + b)))) := by
  let L : List A := [(2⁻¹ : ℝ) • a, b, (2⁻¹ : ℝ) • a]
  have hsum : L.sum = a + b := by
    simp only [L, List.sum_cons, List.sum_nil, add_zero]
    rw [add_left_comm, ← add_smul, show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, one_smul, add_comm]
  have hscale (r : ℕ) : (t / (r : ℝ)) • ((2⁻¹ : ℝ) • a) = (t / (2 * (r : ℝ))) • a := by
    rw [smul_smul]
    congr 1
    ring
  have h := tendsto_list_prod_exp_div_pow L t
  rw [hsum] at h
  refine h.congr fun r ↦ ?_
  simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    hscale r, mul_assoc]

/-- Recovery of exponential multiplicativity along a ray `t • (a + b)` from eventual commutation
of the Trotter factors `exp ((t / r) • a)` and `exp ((t / r) • b)`. -/
theorem exp_smul_add_of_eventually_commute_exp_div {a b : A} {t : ℝ}
    (hcomm : ∀ᶠ r : ℕ in atTop, Commute (exp ((t / (r : ℝ)) • a)) (exp ((t / (r : ℝ)) • b))) :
    exp (t • (a + b)) = exp (t • a) * exp (t • b) := by
  let +nondep : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  have htrotter := tendsto_exp_mul_exp_div_pow a b t
  refine tendsto_nhds_unique htrotter (tendsto_const_nhds.congr' ?_)
  filter_upwards [hcomm, eventually_ne_atTop 0] with r hr_comm hr0
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  have hpow (x : A) : exp ((t / (r : ℝ)) • x) ^ r = exp (t • x) := by
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hr_ne]
  rw [hr_comm.mul_pow, hpow a, hpow b]

/-- Recovery of `exp (a + b) = exp a * exp b` from eventual commutation of the Trotter step
exponentials `exp ((1 / r) • a)` and `exp ((1 / r) • b)`. -/
theorem exp_add_of_eventually_commute_exp_inv_nat_smul {a b : A}
    (hcomm : ∀ᶠ r : ℕ in atTop, Commute (exp ((1 / (r : ℝ)) • a)) (exp ((1 / (r : ℝ)) • b))) :
    exp (a + b) = exp a * exp b := by
  simpa only [one_smul] using exp_smul_add_of_eventually_commute_exp_div hcomm

end LieTrotterFormulas

end NormedSpace

namespace Matrix

section MatrixTrotter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Multi-factor matrix Lie–Trotter product formula** over `ℝ`, independent of any choice of
matrix norm (with respect to the canonical product topology on `Matrix ι ι ℝ`). -/
theorem tendsto_list_prod_exp_div_pow (L : List (Matrix ι ι ℝ)) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ ((L.map fun M ↦ NormedSpace.exp ((t / (r : ℝ)) • M)).prod) ^ r)
      atTop (nhds (NormedSpace.exp (t • L.sum))) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.tendsto_list_prod_exp_div_pow L t

/-- **Two-factor matrix Lie–Trotter product formula** over `ℝ`, independent of any choice of
matrix norm. -/
theorem tendsto_exp_mul_exp_div_pow (A B : Matrix ι ι ℝ) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ (NormedSpace.exp ((t / (r : ℝ)) • A) *
        NormedSpace.exp ((t / (r : ℝ)) • B)) ^ r)
      atTop (nhds (NormedSpace.exp (t • (A + B)))) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.tendsto_exp_mul_exp_div_pow A B t

/-- **`Fin`-indexed multi-factor matrix Lie–Trotter product formula** over `ℝ`, independent of
any choice of matrix norm. -/
theorem tendsto_ofFn_prod_exp_div_pow {m : ℕ} (F : Fin m → Matrix ι ι ℝ) (t : ℝ) :
    Tendsto (fun r : ℕ ↦ ((List.ofFn fun j ↦ NormedSpace.exp ((t / (r : ℝ)) • F j)).prod) ^ r)
      atTop (nhds (NormedSpace.exp (t • ∑ j, F j))) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.tendsto_ofFn_prod_exp_div_pow F t

/-- **Symmetric three-factor matrix Strang splitting formula** over `ℝ`, independent of any
choice of matrix norm. -/
theorem tendsto_strang_exp_div_pow (A B : Matrix ι ι ℝ) (t : ℝ) :
    Tendsto (fun r : ℕ ↦
        (NormedSpace.exp ((t / (2 * (r : ℝ))) • A) * NormedSpace.exp ((t / (r : ℝ)) • B) *
          NormedSpace.exp ((t / (2 * (r : ℝ))) • A)) ^ r)
      atTop (nhds (NormedSpace.exp (t • (A + B)))) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.tendsto_strang_exp_div_pow A B t

/-- Entrywise convergence in the multi-factor matrix Lie–Trotter product formula. -/
theorem tendsto_list_prod_exp_div_pow_apply (L : List (Matrix ι ι ℝ)) (t : ℝ) (i j : ι) :
    Tendsto (fun r : ℕ ↦ (((L.map fun M ↦ NormedSpace.exp ((t / (r : ℝ)) • M)).prod) ^ r) i j)
      atTop (nhds (NormedSpace.exp (t • L.sum) i j)) :=
  (continuous_id.matrix_elem i j).continuousAt.tendsto.comp
    (tendsto_list_prod_exp_div_pow L t)

/-- Entrywise convergence in the two-factor matrix Lie–Trotter product formula. -/
theorem tendsto_exp_mul_exp_div_pow_apply (A B : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    Tendsto (fun r : ℕ ↦ ((NormedSpace.exp ((t / (r : ℝ)) • A) *
        NormedSpace.exp ((t / (r : ℝ)) • B)) ^ r) i j)
      atTop (nhds (NormedSpace.exp (t • (A + B)) i j)) :=
  (continuous_id.matrix_elem i j).continuousAt.tendsto.comp
    (tendsto_exp_mul_exp_div_pow A B t)

/-- Matrix–vector action (`mulVec`) convergence in the multi-factor matrix Lie–Trotter product
formula. -/
theorem tendsto_list_prod_exp_div_pow_mulVec (L : List (Matrix ι ι ℝ)) (t : ℝ) (v : ι → ℝ) :
    Tendsto (fun r : ℕ ↦ (((L.map fun M ↦ NormedSpace.exp ((t / (r : ℝ)) • M)).prod) ^ r) *ᵥ v)
      atTop (nhds (NormedSpace.exp (t • L.sum) *ᵥ v)) :=
  (continuous_id.matrix_mulVec continuous_const).continuousAt.tendsto.comp
    (tendsto_list_prod_exp_div_pow L t)

/-- Matrix–vector action (`mulVec`) convergence in the two-factor matrix Lie–Trotter product
formula. -/
theorem tendsto_exp_mul_exp_div_pow_mulVec (A B : Matrix ι ι ℝ) (t : ℝ) (v : ι → ℝ) :
    Tendsto (fun r : ℕ ↦ ((NormedSpace.exp ((t / (r : ℝ)) • A) *
        NormedSpace.exp ((t / (r : ℝ)) • B)) ^ r) *ᵥ v)
      atTop (nhds (NormedSpace.exp (t • (A + B)) *ᵥ v)) :=
  (continuous_id.matrix_mulVec continuous_const).continuousAt.tendsto.comp
    (tendsto_exp_mul_exp_div_pow A B t)

/-- Matrix–vector action (`mulVec`) convergence in the `Fin`-indexed matrix Lie–Trotter product
formula. -/
theorem tendsto_ofFn_prod_exp_div_pow_mulVec {m : ℕ} (F : Fin m → Matrix ι ι ℝ) (t : ℝ)
    (v : ι → ℝ) :
    Tendsto (fun r : ℕ ↦
        (((List.ofFn fun j ↦ NormedSpace.exp ((t / (r : ℝ)) • F j)).prod) ^ r) *ᵥ v)
      atTop (nhds (NormedSpace.exp (t • ∑ j, F j) *ᵥ v)) :=
  (continuous_id.matrix_mulVec continuous_const).continuousAt.tendsto.comp
    (tendsto_ofFn_prod_exp_div_pow F t)

end MatrixTrotter

section BenchmarksAndSharpness

private lemma exp_eq_one_add_of_sq_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  have hpow (n : ℕ) (hn : 2 ≤ n) : M ^ n = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, hM, mul_zero]
  rw [NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  have hsum : (∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • M ^ n) =
      ∑ n ∈ Finset.range 2, ((Nat.factorial n : ℚ)⁻¹) • M ^ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [hpow n hn, smul_zero]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one]

private lemma pow_diag_eq_of_sq_eq_one {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : J 0 0 = J 1 1) (hJ2 : J ^ 2 = 1) :
    ∀ k : ℕ, (J ^ k) 0 0 = (J ^ k) 1 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simpa using hJ1
    · rw [show k + 1 + 1 = k + 2 from rfl, pow_add, hJ2, mul_one]
      exact ih k (by omega)

/-- **Concrete `2 × 2` noncommuting benchmark and single-step sharpness witness**:
for the elementary nilpotent matrices `A = Matrix.of ![![0, 1], ![0, 0]]` and
`B = Matrix.of ![![0, 0], ![1, 0]]`, we have `A * B ≠ B * A`, while
`exp A * exp B = Matrix.of ![![2, 1], ![1, 1]]` and
`exp B * exp A = Matrix.of ![![1, 1], ![1, 2]]` are distinct and neither equals `exp (A + B)`
(so the `r = 1` product fails), yet `Matrix.tendsto_exp_mul_exp_div_pow A B 1` converges to
`exp (A + B)` as `r → ∞`. -/
theorem matrix_fin_two_noncommuting_trotter_sharpness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    A * B ≠ B * A ∧
      NormedSpace.exp A * NormedSpace.exp B = Matrix.of ![![2, 1], ![1, 1]] ∧
      NormedSpace.exp B * NormedSpace.exp A = Matrix.of ![![1, 1], ![1, 2]] ∧
      NormedSpace.exp A * NormedSpace.exp B ≠ NormedSpace.exp B * NormedSpace.exp A ∧
      NormedSpace.exp A * NormedSpace.exp B ≠ NormedSpace.exp (A + B) ∧
      NormedSpace.exp B * NormedSpace.exp A ≠ NormedSpace.exp (A + B) ∧
      Tendsto (fun r : ℕ ↦ (NormedSpace.exp ((1 / (r : ℝ)) • A) *
          NormedSpace.exp ((1 / (r : ℝ)) • B)) ^ r)
        atTop (nhds (NormedSpace.exp (A + B))) := by
  intro A B
  have hAB_ne : A * B ≠ B * A := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hA2 : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hB2 : B ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hexpA : NormedSpace.exp A = 1 + A := exp_eq_one_add_of_sq_eq_zero hA2
  have hexpB : NormedSpace.exp B = 1 + B := exp_eq_one_add_of_sq_eq_zero hB2
  have hexpAB : NormedSpace.exp A * NormedSpace.exp B = Matrix.of ![![2, 1], ![1, 1]] := by
    rw [hexpA, hexpB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hexpBA : NormedSpace.exp B * NormedSpace.exp A = Matrix.of ![![1, 1], ![1, 2]] := by
    rw [hexpA, hexpB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hexpAB_ne_BA : NormedSpace.exp A * NormedSpace.exp B ≠
      NormedSpace.exp B * NormedSpace.exp A := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hexpAB, hexpBA] at h00
    norm_num at h00
  have hJ1 : (A + B) 0 0 = (A + B) 1 1 := by simp [A, B]
  have hJ2 : (A + B) ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : NormedSpace.exp (A + B) 0 0 = NormedSpace.exp (A + B) 1 1 :=
    exp_apply_eq_of_forall_pow_apply_eq (A + B) (A + B) 0 0 1 1
      (pow_diag_eq_of_sq_eq_one hJ1 hJ2)
  have hAB_ne_sum : NormedSpace.exp A * NormedSpace.exp B ≠ NormedSpace.exp (A + B) := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    rw [hexpAB] at h00 h11
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    linarith [h00, h11, hdiag]
  have hBA_ne_sum : NormedSpace.exp B * NormedSpace.exp A ≠ NormedSpace.exp (A + B) := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    rw [hexpBA] at h00 h11
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
    linarith [h00, h11, hdiag]
  have htrot : Tendsto (fun r : ℕ ↦ (NormedSpace.exp ((1 / (r : ℝ)) • A) *
      NormedSpace.exp ((1 / (r : ℝ)) • B)) ^ r)
      atTop (nhds (NormedSpace.exp (A + B))) := by
    simpa only [one_smul] using tendsto_exp_mul_exp_div_pow A B 1
  exact ⟨hAB_ne, hexpAB, hexpBA, hexpAB_ne_BA, hAB_ne_sum, hBA_ne_sum, htrot⟩

/-- Existential packaging of the `2 × 2` real noncommuting single-step sharpness witness:
there exist `A, B : Matrix (Fin 2) (Fin 2) ℝ` with `A * B ≠ B * A` and
`exp A * exp B ≠ exp (A + B)` whose Trotter products at `t = 1` converge to `exp (A + B)`. -/
theorem exists_fin_two_noncommute_exp_mul_ne_exp_add :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A * B ≠ B * A ∧
      NormedSpace.exp A * NormedSpace.exp B ≠ NormedSpace.exp (A + B) ∧
      Tendsto (fun r : ℕ ↦ (NormedSpace.exp ((1 / (r : ℝ)) • A) *
          NormedSpace.exp ((1 / (r : ℝ)) • B)) ^ r)
        atTop (nhds (NormedSpace.exp (A + B))) := by
  obtain ⟨h1, _, _, _, h5, _, h7⟩ := matrix_fin_two_noncommuting_trotter_sharpness
  exact ⟨Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]], h1, h5, h7⟩

/-- Witness that the Banach-algebra Lie–Trotter theorem requires no `‖1‖ ≤ 1` hypothesis:
under the Frobenius norm on `Matrix (Fin 2) (Fin 2) ℝ`, `1 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖`
(indeed `‖1‖ = Real.sqrt 2`), while `NormedSpace.tendsto_exp_mul_exp_div_pow` still holds
directly for any `A, B : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix_fin_two_frobenius_norm_one_gt_one_trotter
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
    let _ := Matrix.frobeniusNormedRing (m := Fin 2) (α := ℝ)
    let _ := Matrix.frobeniusNormedAlgebra (R := ℝ) (m := Fin 2) (α := ℝ)
    1 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ∧
      Tendsto (fun r : ℕ ↦ (NormedSpace.exp ((t / (r : ℝ)) • A) *
          NormedSpace.exp ((t / (r : ℝ)) • B)) ^ r)
        atTop (nhds (NormedSpace.exp (t • (A + B)))) := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  let _ := Matrix.frobeniusNormedRing (m := Fin 2) (α := ℝ)
  let _ := Matrix.frobeniusNormedAlgebra (R := ℝ) (m := Fin 2) (α := ℝ)
  refine ⟨?_, NormedSpace.tendsto_exp_mul_exp_div_pow A B t⟩
  have hnn : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖₊ = NNReal.sqrt 2 := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat, nnNorm_one, mul_one] using
      Matrix.frobenius_nnNorm_one (n := Fin 2) (α := ℝ)
  change (1 : ℝ) < (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖₊ : ℝ)
  rw [hnn]
  exact_mod_cast (by
    rw [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]
    norm_num : (1 : NNReal) < NNReal.sqrt 2)

end BenchmarksAndSharpness

end Matrix
