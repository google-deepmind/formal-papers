module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constant-Coefficient Differential Operators, Characteristic Polynomials, and `C^N(I)` Kernels

This module provides reusable infrastructure for constant-coefficient linear differential operators
of arbitrary order `n ≥ 0` over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), their characteristic
polynomials over arbitrary semirings, the canonical `C^N(I)` function space on subsets `I ⊆ ℝ`
(via zero-extension `extZero`), and homogeneous solution predicates and kernel submodules.

## Main declarations

* Constant-coefficient differential operator: `PaperLib.ODE.constCoeffDiffOp`,
  `PaperLib.ODE.constCoeffDiffOp_def`, `PaperLib.ODE.constCoeffDiffOp_apply`,
  `PaperLib.ODE.constCoeffDiffOp_zero_order`, `PaperLib.ODE.constCoeffDiffOp_one_order`,
  `PaperLib.ODE.constCoeffDiffOp_zero_fun`, `PaperLib.ODE.constCoeffDiffOp_add`,
  `PaperLib.ODE.constCoeffDiffOp_neg`, `PaperLib.ODE.constCoeffDiffOp_sub`,
  `PaperLib.ODE.constCoeffDiffOp_smul`, `PaperLib.ODE.constCoeffDiffOp_sum`,
  `PaperLib.ODE.constCoeffDiffOp_congr_nhds`, `PaperLib.ODE.constCoeffDiffOp_comp_add_const`,
  `PaperLib.ODE.contDiffAt_constCoeffDiffOp`, `PaperLib.ODE.contDiffOn_constCoeffDiffOp`,
  `PaperLib.ODE.iteratedDeriv_constCoeffDiffOp`, `PaperLib.ODE.deriv_constCoeffDiffOp`,
  `PaperLib.ODE.continuousOn_constCoeffDiffOp`, `PaperLib.ODE.constCoeffDiffOp_ofReal`.
* Characteristic polynomial: `PaperLib.ODE.constCoeffCharPoly`,
  `PaperLib.ODE.constCoeffCharPoly_def`, `PaperLib.ODE.coeff_constCoeffCharPoly`,
  `PaperLib.ODE.coeff_constCoeffCharPoly_of_le`, `PaperLib.ODE.coeff_constCoeffCharPoly_of_gt`,
  `PaperLib.ODE.coeff_constCoeffCharPoly_last`, `PaperLib.ODE.eval_constCoeffCharPoly`,
  `PaperLib.ODE.natDegree_constCoeffCharPoly_le`, `PaperLib.ODE.monic_constCoeffCharPoly`,
  `PaperLib.ODE.natDegree_constCoeffCharPoly_of_ne_zero`,
  `PaperLib.ODE.natDegree_constCoeffCharPoly`, `PaperLib.ODE.constCoeffCharPoly_map`.
* Canonical `C^N(I)` space on `I ⊆ ℝ`: `PaperLib.ODE.extZero`, `PaperLib.ODE.extZero_def`,
  `PaperLib.ODE.extZero_apply_mem`, `PaperLib.ODE.extZero_apply_notMem`,
  `PaperLib.ODE.extZero_restrict_eqOn`, `PaperLib.ODE.extZero_restrict_eventuallyEq`,
  `PaperLib.ODE.extZero_zero`, `PaperLib.ODE.extZero_add`, `PaperLib.ODE.extZero_neg`,
  `PaperLib.ODE.extZero_sub`, `PaperLib.ODE.extZero_smul`, `PaperLib.ODE.extZero_sum`,
  `PaperLib.ODE.iteratedDerivOn`, `PaperLib.ODE.iteratedDerivOn_def`,
  `PaperLib.ODE.iteratedDerivOn_restrict`, `PaperLib.ODE.iteratedDerivOn_zero`,
  `PaperLib.ODE.iteratedDerivOn_zero_mem`, `PaperLib.ODE.iteratedDerivOn_zero_fun`,
  `PaperLib.ODE.iteratedDerivOn_add`, `PaperLib.ODE.iteratedDerivOn_smul`,
  `PaperLib.ODE.iteratedDerivOn_neg`, `PaperLib.ODE.iteratedDerivOn_sub`,
  `PaperLib.ODE.iteratedDerivOn_sum`, `PaperLib.ODE.iteratedDerivOn_succ`,
  `PaperLib.ODE.constCoeffDiffOp_eq_sum_iteratedDerivOn`, `PaperLib.ODE.contDiffOnSpace`,
  `PaperLib.ODE.mem_contDiffOnSpace_iff`, `PaperLib.ODE.mem_contDiffOnSpace_restrict_iff`,
  `PaperLib.ODE.contDiffOnSpace_anti`, `PaperLib.ODE.contDiffAt_extZero_of_mem_contDiffOnSpace`.
* Homogeneous solutions and kernel submodules: `PaperLib.ODE.IsConstCoeffSolOn`,
  `PaperLib.ODE.isConstCoeffSolOn_def`, `PaperLib.ODE.isConstCoeffSolOn_iff`,
  `PaperLib.ODE.IsConstCoeffSol`, `PaperLib.ODE.isConstCoeffSol_def`,
  `PaperLib.ODE.isConstCoeffSol_iff`, `PaperLib.ODE.isConstCoeffSol_iff_on_univ`,
  `PaperLib.ODE.isConstCoeffSolOn_empty`, `PaperLib.ODE.isConstCoeffSolOn_zero`,
  `PaperLib.ODE.isConstCoeffSol_zero`, `PaperLib.ODE.isConstCoeffSolOn_iff_contDiffOn`,
  `PaperLib.ODE.IsConstCoeffSolOn.mono`, `PaperLib.ODE.IsConstCoeffSol.on`,
  `PaperLib.ODE.IsConstCoeffSolOn.add`, `PaperLib.ODE.IsConstCoeffSol.add`,
  `PaperLib.ODE.IsConstCoeffSolOn.neg`, `PaperLib.ODE.IsConstCoeffSol.neg`,
  `PaperLib.ODE.IsConstCoeffSolOn.sub`, `PaperLib.ODE.IsConstCoeffSol.sub`,
  `PaperLib.ODE.IsConstCoeffSolOn.smul`, `PaperLib.ODE.IsConstCoeffSol.smul`,
  `PaperLib.ODE.IsConstCoeffSolOn.sum`, `PaperLib.ODE.IsConstCoeffSol.sum`,
  `PaperLib.ODE.IsConstCoeffSolOn.comp_add_const`, `PaperLib.ODE.IsConstCoeffSol.comp_add_const`,
  `PaperLib.ODE.IsConstCoeffSolOn.iteratedDeriv`, `PaperLib.ODE.IsConstCoeffSolOn.deriv`,
  `PaperLib.ODE.IsConstCoeffSol.iteratedDeriv`, `PaperLib.ODE.IsConstCoeffSol.deriv`,
  `PaperLib.ODE.IsConstCoeffSolOn.congr_of_isOpen`, `PaperLib.ODE.isConstCoeffSolOn_ofReal_iff`,
  `PaperLib.ODE.IsConstCoeffSolOn.ofReal`, `PaperLib.ODE.isConstCoeffSol_ofReal_iff`,
  `PaperLib.ODE.IsConstCoeffSol.ofReal`, `PaperLib.ODE.constCoeffSolSpaceOn`,
  `PaperLib.ODE.mem_constCoeffSolSpaceOn_iff`,
  `PaperLib.ODE.constCoeffSolSpaceOn_le_contDiffOnSpace`,
  `PaperLib.ODE.mem_constCoeffSolSpaceOn_restrict_iff`, `PaperLib.ODE.constCoeffSolSpace`,
  `PaperLib.ODE.mem_constCoeffSolSpace_iff`.

## References

* V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, Springer,
  1988, `doi:10.1007/978-1-4612-1037-5`.
* M. F. Atiyah, R. Bott, and L. Gårding, *Lacunas for hyperbolic differential operators with
  constant coefficients I*, Acta Math. **124** (1970), 109–189, `doi:10.1007/bf02394570`.
* S. L. Campbell, C. D. Meyer Jr., and N. J. Rose, *Applications of the Drazin Inverse to Linear
  Systems of Differential Equations with Singular Constant Coefficients*, SIAM J. Appl. Math.
  **31** (1976), 411–425, `doi:10.1137/0131035`.
* Ali Hasan Ali, Zsolt Páles, *Hermite-type interpolation in terms of exponential polynomials*,
  arXiv:2412.07925 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace PaperLib.ODE

/-! ### Private Calculus and Real-to-Complex Helpers -/

private lemma contDiffAt_iteratedDeriv {𝕜 : Type*} [RCLike 𝕜] {k m : ℕ} {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (k + m) f t) : ContDiffAt ℝ m (iteratedDeriv k f) t := by
  have h1 : ContDiffAt ℝ m (iteratedFDeriv ℝ k f) t := by
    refine hf.iteratedFDeriv_right ?_
    exact_mod_cast (by omega : m + k ≤ k + m)
  rw [iteratedDeriv_eq_equiv_comp]
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) 𝕜).symm.toContinuousLinearEquiv
    ).toContinuousLinearMap.contDiff.contDiffAt.comp t h1

private lemma deriv_ofReal {f : ℝ → ℝ} {t : ℝ} :
    deriv (fun s : ℝ ↦ (f s : ℂ)) t = ((deriv f t : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hf.hasDerivAt.ofReal_comp).deriv
  · have hcf : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) t := by
      intro hc
      have hre : DifferentiableAt ℝ (fun s : ℝ ↦ ((f s : ℂ)).re) t :=
        Complex.reCLM.differentiableAt.comp t hc
      exact hf (by simpa using hre)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hcf,
      Complex.ofReal_zero]

private lemma iteratedDeriv_ofReal (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv k f t : ℝ) : ℂ) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ ↦ (f s : ℂ)) =
        fun s ↦ ((iteratedDeriv k f s : ℝ) : ℂ) :=
      funext ih
    rw [hfun, deriv_ofReal]

private lemma contDiffAt_ofReal_iff {n : ℕ∞ω} {f : ℝ → ℝ} {t : ℝ} :
    ContDiffAt ℝ n (fun s : ℝ ↦ (f s : ℂ)) t ↔ ContDiffAt ℝ n f t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      h.continuousLinearMap_comp Complex.reCLM
  · simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      h.continuousLinearMap_comp Complex.ofRealCLM

private lemma contDiff_ofReal_iff {n : ℕ∞ω} {f : ℝ → ℝ} :
    ContDiff ℝ n (fun s : ℝ ↦ (f s : ℂ)) ↔ ContDiff ℝ n f := by
  simp only [contDiff_iff_contDiffAt, contDiffAt_ofReal_iff]

/-! ### 1. Constant-Coefficient Linear Differential Operator -/

section DiffOp

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **order-`n` constant-coefficient linear differential operator** with coefficients
`c : Fin (n + 1) → 𝕜`, acting on `f : ℝ → 𝕜` at `t : ℝ` by
`∑ k : Fin (n + 1), c k * iteratedDeriv (k : ℕ) f t`. -/
noncomputable def constCoeffDiffOp (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  ∑ k : Fin (n + 1), c k * iteratedDeriv (k : ℕ) f t

/-- Explicit defining formula for `PaperLib.ODE.constCoeffDiffOp` as a function of `t`. -/
theorem constCoeffDiffOp_def (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) :
    constCoeffDiffOp n c f = fun t ↦ ∑ k : Fin (n + 1), c k * iteratedDeriv (k : ℕ) f t := by
  ext t
  rw [constCoeffDiffOp]

/-- Pointwise evaluation formula for `PaperLib.ODE.constCoeffDiffOp`. -/
@[simp, grind =]
theorem constCoeffDiffOp_apply (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffDiffOp n c f t = ∑ k : Fin (n + 1), c k * iteratedDeriv (k : ℕ) f t := by
  rw [constCoeffDiffOp]

/-- Order-zero specialization of `PaperLib.ODE.constCoeffDiffOp`. -/
theorem constCoeffDiffOp_zero_order (c : Fin 1 → 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffDiffOp 0 c f t = c 0 * f t := by
  simp [constCoeffDiffOp_apply]

/-- Order-one specialization of `PaperLib.ODE.constCoeffDiffOp`. -/
theorem constCoeffDiffOp_one_order (c : Fin 2 → 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffDiffOp 1 c f t = c 0 * f t + c 1 * deriv f t := by
  simp [constCoeffDiffOp_apply, Fin.sum_univ_two]

/-- `PaperLib.ODE.constCoeffDiffOp` maps the zero function to `0`. -/
theorem constCoeffDiffOp_zero_fun (n : ℕ) (c : Fin (n + 1) → 𝕜) (t : ℝ) :
    constCoeffDiffOp n c 0 t = 0 := by
  simp [constCoeffDiffOp_apply]

/-- Pointwise additivity of `PaperLib.ODE.constCoeffDiffOp` for functions `Cⁿ` at `t`. -/
theorem constCoeffDiffOp_add {n : ℕ} (c : Fin (n + 1) → 𝕜) {f g : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    constCoeffDiffOp n c (f + g) t = constCoeffDiffOp n c f t + constCoeffDiffOp n c g t := by
  simp only [constCoeffDiffOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [iteratedDeriv_add (hf.of_le hk) (hg.of_le hk), mul_add]

/-- Pointwise negation compatibility of `PaperLib.ODE.constCoeffDiffOp`. -/
theorem constCoeffDiffOp_neg (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffDiffOp n c (-f) t = -constCoeffDiffOp n c f t := by
  simp [constCoeffDiffOp_apply, Finset.sum_neg_distrib]

/-- Pointwise subtractivity of `PaperLib.ODE.constCoeffDiffOp` for functions `Cⁿ` at `t`. -/
theorem constCoeffDiffOp_sub {n : ℕ} (c : Fin (n + 1) → 𝕜) {f g : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    constCoeffDiffOp n c (f - g) t = constCoeffDiffOp n c f t - constCoeffDiffOp n c g t := by
  rw [sub_eq_add_neg, constCoeffDiffOp_add c hf (by simpa [Pi.neg_def] using hg.neg),
    constCoeffDiffOp_neg, sub_eq_add_neg]

/-- Pointwise `𝕜`-scalar homogeneity of `PaperLib.ODE.constCoeffDiffOp`. -/
theorem constCoeffDiffOp_smul (n : ℕ) (c : Fin (n + 1) → 𝕜) (a : 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    constCoeffDiffOp n c (a • f) t = a * constCoeffDiffOp n c f t := by
  simp only [constCoeffDiffOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_smul_field, smul_eq_mul]
  ring

/-- Pointwise finite-sum linearity of `PaperLib.ODE.constCoeffDiffOp` for functions `Cⁿ` at `t`. -/
theorem constCoeffDiffOp_sum {ι : Type*} {n : ℕ} (c : Fin (n + 1) → 𝕜) (s : Finset ι)
    {f : ι → ℝ → 𝕜} {t : ℝ} (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) t) :
    constCoeffDiffOp n c (∑ i ∈ s, f i) t = ∑ i ∈ s, constCoeffDiffOp n c (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, ContDiffAt ℝ n (f j) t := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiffAt ℝ n (∑ j ∈ s, f j) t := by
      rw [show (∑ j ∈ s, f j) = fun τ ↦ ∑ j ∈ s, f j τ from funext fun τ ↦ Finset.sum_apply τ s f]
      exact ContDiffAt.sum fun j hj ↦ hfs j hj
    rw [Finset.sum_insert hi, constCoeffDiffOp_add c (hf i (Finset.mem_insert_self i s)) hsum,
      ih hfs, Finset.sum_insert hi]

/-- Two functions agreeing on a neighborhood of `t` have the same
`PaperLib.ODE.constCoeffDiffOp` value at `t`. -/
theorem constCoeffDiffOp_congr_nhds (n : ℕ) (c : Fin (n + 1) → 𝕜) {f g : ℝ → 𝕜} {t : ℝ}
    (h : f =ᶠ[𝓝 t] g) : constCoeffDiffOp n c f t = constCoeffDiffOp n c g t := by
  simp only [constCoeffDiffOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h.iteratedDeriv_eq (k : ℕ)]

/-- Translation equivariance of `PaperLib.ODE.constCoeffDiffOp`. -/
theorem constCoeffDiffOp_comp_add_const (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) (a t : ℝ) :
    constCoeffDiffOp n c (fun s ↦ f (s + a)) t = constCoeffDiffOp n c f (t + a) := by
  simp only [constCoeffDiffOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_comp_add_const]

/-- `PaperLib.ODE.constCoeffDiffOp` applied to a `C^(n + m)` function at `t` is `C^m` at `t`. -/
theorem contDiffAt_constCoeffDiffOp {n m : ℕ} (c : Fin (n + 1) → 𝕜) {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (n + m) f t) : ContDiffAt ℝ m (constCoeffDiffOp n c f) t := by
  rw [constCoeffDiffOp_def]
  refine ContDiffAt.sum fun k _ ↦ ?_
  have hkm : ContDiffAt ℝ ((k : ℕ) + m) f t := hf.of_le <| by
    exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ k.isLt) m
  exact contDiffAt_const.mul (contDiffAt_iteratedDeriv hkm)

/-- Commutation of `iteratedDeriv m` with `PaperLib.ODE.constCoeffDiffOp` for functions
`C^(n + m)` at `t`. -/
theorem iteratedDeriv_constCoeffDiffOp {n m : ℕ} (c : Fin (n + 1) → 𝕜) {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (n + m) f t) :
    iteratedDeriv m (constCoeffDiffOp n c f) t = constCoeffDiffOp n c (iteratedDeriv m f) t := by
  have hfun : constCoeffDiffOp n c f =
      ∑ k : Fin (n + 1), fun s ↦ c k * iteratedDeriv (k : ℕ) f s := by
    ext s
    simp [constCoeffDiffOp_apply]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      ContDiffAt ℝ m (fun s ↦ c k * iteratedDeriv (k : ℕ) f s) t := by
    intro k _
    have hkm : ContDiffAt ℝ ((k : ℕ) + m) f t := hf.of_le <| by
      exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ k.isLt) m
    exact contDiffAt_const.mul (contDiffAt_iteratedDeriv hkm)
  rw [hfun, iteratedDeriv_sum hterm, constCoeffDiffOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  congr 1
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, Nat.add_comm m (k : ℕ)]

/-- Commutation of `deriv` with `PaperLib.ODE.constCoeffDiffOp` for functions `C^(n + 1)` at `t`. -/
theorem deriv_constCoeffDiffOp {n : ℕ} (c : Fin (n + 1) → 𝕜) {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f t) :
    deriv (constCoeffDiffOp n c f) t = constCoeffDiffOp n c (deriv f) t := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_constCoeffDiffOp (m := 1) c hf

/-- Continuity of `PaperLib.ODE.constCoeffDiffOp n c f` on an open set `I` where `f` is `C^n`. -/
theorem continuousOn_constCoeffDiffOp {n : ℕ} (c : Fin (n + 1) → 𝕜) {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → 𝕜} (hf : ContDiffOn ℝ n f I) : ContinuousOn (constCoeffDiffOp n c f) I := by
  intro t ht
  have h0 : ContDiffAt ℝ 0 (constCoeffDiffOp n c f) t :=
    contDiffAt_constCoeffDiffOp (m := 0) c (hf.contDiffAt (hI.mem_nhds ht))
  exact h0.continuousAt.continuousWithinAt

/-- Higher regularity of `PaperLib.ODE.constCoeffDiffOp n c f` on an open set `I` where `f` is
`C^(n + m)`. -/
theorem contDiffOn_constCoeffDiffOp {n m : ℕ} (c : Fin (n + 1) → 𝕜) {I : Set ℝ} (hI : IsOpen I)
    {f : ℝ → 𝕜} (hf : ContDiffOn ℝ (n + m) f I) :
    ContDiffOn ℝ m (constCoeffDiffOp n c f) I :=
  hI.contDiffOn_iff.mpr fun _ ht ↦ contDiffAt_constCoeffDiffOp c (hf.contDiffAt (hI.mem_nhds ht))

/-- Compatibility of `PaperLib.ODE.constCoeffDiffOp` with coercion from `ℝ` to `ℂ`. -/
theorem constCoeffDiffOp_ofReal (n : ℕ) (c : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    constCoeffDiffOp n (fun k ↦ (c k : ℂ)) (fun s ↦ (f s : ℂ)) t =
      ((constCoeffDiffOp n c f t : ℝ) : ℂ) := by
  simp only [constCoeffDiffOp_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_ofReal]

end DiffOp

/-! ### 2. Characteristic Polynomial -/

section CharPoly

/-- The **characteristic polynomial** associated with coefficients `c : Fin (n + 1) → 𝕜`:
`∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)`. -/
noncomputable def constCoeffCharPoly {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    Polynomial 𝕜 :=
  ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)

/-- Explicit defining formula for `PaperLib.ODE.constCoeffCharPoly`. -/
theorem constCoeffCharPoly_def {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    constCoeffCharPoly n c = ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) := by
  rw [constCoeffCharPoly]

/-- Coefficient formula for `PaperLib.ODE.constCoeffCharPoly`. -/
@[simp]
theorem coeff_constCoeffCharPoly {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    (m : ℕ) :
    (constCoeffCharPoly n c).coeff m =
      if h : m ≤ n then c ⟨m, Nat.lt_succ_of_le h⟩ else 0 := by
  classical
  rw [constCoeffCharPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ n
  · simp only [hm, ↓reduceDIte]
    have hmem : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single_of_mem ⟨m, Nat.lt_succ_of_le hm⟩ hmem]
    · simp
    · intro k _ hk
      have hne : m ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
  · simp only [hm, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : m ≠ (k : ℕ) := fun h ↦ hm (h ▸ Nat.le_of_lt_succ k.isLt)
    simp [hne]

/-- Coefficient of `PaperLib.ODE.constCoeffCharPoly` at index `m ≤ n`. -/
theorem coeff_constCoeffCharPoly_of_le {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    {m : ℕ} (hm : m ≤ n) :
    (constCoeffCharPoly n c).coeff m = c ⟨m, Nat.lt_succ_of_le hm⟩ := by
  simp [hm]

/-- Coefficient of `PaperLib.ODE.constCoeffCharPoly` at index `n < m` vanishes. -/
theorem coeff_constCoeffCharPoly_of_gt {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    {m : ℕ} (hm : n < m) : (constCoeffCharPoly n c).coeff m = 0 := by
  simp [not_le_of_gt hm]

/-- Leading-index coefficient of `PaperLib.ODE.constCoeffCharPoly` at degree `n`. -/
theorem coeff_constCoeffCharPoly_last {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    (constCoeffCharPoly n c).coeff n = c (Fin.last n) := by
  simp [Fin.last]

/-- Evaluation formula for `PaperLib.ODE.constCoeffCharPoly`. -/
@[simp, grind =]
theorem eval_constCoeffCharPoly {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    (z : 𝕜) :
    (constCoeffCharPoly n c).eval z = ∑ k : Fin (n + 1), c k * z ^ (k : ℕ) := by
  rw [constCoeffCharPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul_X_pow, Polynomial.eval_C]

/-- Degree upper bound `(constCoeffCharPoly n c).natDegree ≤ n`. -/
theorem natDegree_constCoeffCharPoly_le {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    (constCoeffCharPoly n c).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  exact coeff_constCoeffCharPoly_of_gt n c hm

/-- When `c (Fin.last n) = 1`, `PaperLib.ODE.constCoeffCharPoly n c` is monic. -/
theorem monic_constCoeffCharPoly {𝕜 : Type*} [Semiring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    (hc : c (Fin.last n) = 1) : (constCoeffCharPoly n c).Monic := by
  refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n (natDegree_constCoeffCharPoly_le n c) ?_
  rwa [coeff_constCoeffCharPoly_last]

/-- When `c (Fin.last n) ≠ 0`, `PaperLib.ODE.constCoeffCharPoly n c` has `natDegree = n`. -/
theorem natDegree_constCoeffCharPoly_of_ne_zero {𝕜 : Type*} [Semiring 𝕜] {n : ℕ}
    {c : Fin (n + 1) → 𝕜} (hc : c (Fin.last n) ≠ 0) :
    (constCoeffCharPoly n c).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_constCoeffCharPoly_le n c) ?_
  rwa [coeff_constCoeffCharPoly_last]

/-- Over a nontrivial semiring, if `c (Fin.last n) = 1`, then
`(constCoeffCharPoly n c).natDegree = n`. -/
theorem natDegree_constCoeffCharPoly {𝕜 : Type*} [Semiring 𝕜] [Nontrivial 𝕜] (n : ℕ)
    (c : Fin (n + 1) → 𝕜) (hc : c (Fin.last n) = 1) :
    (constCoeffCharPoly n c).natDegree = n :=
  natDegree_constCoeffCharPoly_of_ne_zero (c := c) (by rw [hc]; exact one_ne_zero)

/-- Ring-homomorphism compatibility of `PaperLib.ODE.constCoeffCharPoly`. -/
theorem constCoeffCharPoly_map {𝕜 𝕜' : Type*} [Semiring 𝕜] [Semiring 𝕜'] (φ : 𝕜 →+* 𝕜')
    (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    (constCoeffCharPoly n c).map φ = constCoeffCharPoly n (fun k ↦ φ (c k)) := by
  simp [constCoeffCharPoly_def, Polynomial.map_sum]

end CharPoly

/-! ### 3. Canonical `C^N(I)` Space via Zero-Extension -/

section ExtZero

/-- Extension by `0` outside `I ⊆ ℝ` of a function `g : I → 𝕜`. -/
noncomputable def extZero {𝕜 : Type*} [Zero 𝕜] (I : Set ℝ) (g : I → 𝕜) : ℝ → 𝕜 :=
  Function.extend Subtype.val g 0

/-- Explicit defining formula for `PaperLib.ODE.extZero`. -/
theorem extZero_def {𝕜 : Type*} [Zero 𝕜] (I : Set ℝ) (g : I → 𝕜) :
    extZero I g = Function.extend Subtype.val g 0 := by
  rw [extZero]

/-- Evaluation of `PaperLib.ODE.extZero` at a point `t ∈ I`. -/
@[simp]
theorem extZero_apply_mem {𝕜 : Type*} [Zero 𝕜] {I : Set ℝ} (g : I → 𝕜) {t : ℝ}
    (ht : t ∈ I) : extZero I g t = g ⟨t, ht⟩ :=
  Subtype.val_injective.extend_apply g 0 ⟨t, ht⟩

/-- Evaluation of `PaperLib.ODE.extZero` at a point `t ∉ I`. -/
@[simp]
theorem extZero_apply_notMem {𝕜 : Type*} [Zero 𝕜] {I : Set ℝ} (g : I → 𝕜) {t : ℝ}
    (ht : t ∉ I) : extZero I g t = 0 :=
  Function.extend_apply' g (0 : ℝ → 𝕜) t fun ⟨x, hx⟩ ↦ ht (hx ▸ x.prop)

/-- `extZero I (I.domRestrict f)` agrees with `f` on `I`. -/
theorem extZero_restrict_eqOn {𝕜 : Type*} [Zero 𝕜] (I : Set ℝ) (f : ℝ → 𝕜) :
    Set.EqOn (extZero I (I.domRestrict f)) f I :=
  fun _ ht ↦ extZero_apply_mem (I.domRestrict f) ht

/-- When `I` is open and `t ∈ I`, `extZero I (I.domRestrict f)` agrees with `f` in a neighborhood
of `t`. -/
theorem extZero_restrict_eventuallyEq {𝕜 : Type*} [Zero 𝕜] {I : Set ℝ} (hI : IsOpen I)
    (f : ℝ → 𝕜) {t : ℝ} (ht : t ∈ I) : extZero I (I.domRestrict f) =ᶠ[𝓝 t] f :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, extZero_restrict_eqOn I f⟩

/-- `PaperLib.ODE.extZero` maps `0` to `0`. -/
@[simp]
theorem extZero_zero {𝕜 : Type*} [Zero 𝕜] (I : Set ℝ) : extZero I (0 : I → 𝕜) = 0 := by
  ext t
  by_cases ht : t ∈ I <;> simp [ht]

/-- Additivity of `PaperLib.ODE.extZero`. -/
theorem extZero_add {𝕜 : Type*} [AddZeroClass 𝕜] (I : Set ℝ) (g₁ g₂ : I → 𝕜) :
    extZero I (g₁ + g₂) = extZero I g₁ + extZero I g₂ := by
  ext t
  by_cases ht : t ∈ I <;> simp [ht]

/-- Negation compatibility of `PaperLib.ODE.extZero`. -/
theorem extZero_neg {𝕜 : Type*} [AddGroup 𝕜] (I : Set ℝ) (g : I → 𝕜) :
    extZero I (-g) = -extZero I g := by
  ext t
  by_cases ht : t ∈ I <;> simp [ht]

/-- Subtractivity of `PaperLib.ODE.extZero`. -/
theorem extZero_sub {𝕜 : Type*} [AddGroup 𝕜] (I : Set ℝ) (g₁ g₂ : I → 𝕜) :
    extZero I (g₁ - g₂) = extZero I g₁ - extZero I g₂ := by
  ext t
  by_cases ht : t ∈ I <;> simp [ht]

/-- Scalar multiplication compatibility of `PaperLib.ODE.extZero`. -/
theorem extZero_smul {R 𝕜 : Type*} [Zero 𝕜] [SMulZeroClass R 𝕜] (I : Set ℝ) (a : R)
    (g : I → 𝕜) : extZero I (a • g) = a • extZero I g := by
  ext t
  by_cases ht : t ∈ I <;> simp [ht]

/-- Finite-sum additivity of `PaperLib.ODE.extZero`. -/
theorem extZero_sum {ι 𝕜 : Type*} [AddCommMonoid 𝕜] (I : Set ℝ) (s : Finset ι)
    (g : ι → I → 𝕜) : extZero I (∑ i ∈ s, g i) = ∑ i ∈ s, extZero I (g i) := by
  ext t
  by_cases ht : t ∈ I <;> simp [ht]

end ExtZero

section IteratedDerivOn

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `j`-th iterated derivative of `g : I → 𝕜` via zero-extension `PaperLib.ODE.extZero`. For
open subsets `I ⊆ ℝ`, this coincides at every `t ∈ I` with the genuine local `j`-th derivative of
any ambient extension of `g`. -/
noncomputable def iteratedDerivOn (I : Set ℝ) (j : ℕ) (g : I → 𝕜) (t : ℝ) : 𝕜 :=
  iteratedDeriv j (extZero I g) t

/-- Explicit defining formula for `PaperLib.ODE.iteratedDerivOn`. -/
theorem iteratedDerivOn_def (I : Set ℝ) (j : ℕ) (g : I → 𝕜) :
    iteratedDerivOn I j g = iteratedDeriv j (extZero I g) := by
  ext t
  rw [iteratedDerivOn]

/-- On an open set `I`, `PaperLib.ODE.iteratedDerivOn` of the restriction `I.domRestrict f` agrees
at every `t ∈ I` with `iteratedDeriv j f t`. -/
theorem iteratedDerivOn_restrict {I : Set ℝ} (hI : IsOpen I) (j : ℕ) (f : ℝ → 𝕜) {t : ℝ}
    (ht : t ∈ I) : iteratedDerivOn I j (I.domRestrict f) t = iteratedDeriv j f t :=
  (extZero_restrict_eventuallyEq hI f ht).iteratedDeriv_eq j

/-- Order-zero evaluation of `PaperLib.ODE.iteratedDerivOn`. -/
theorem iteratedDerivOn_zero (I : Set ℝ) (g : I → 𝕜) (t : ℝ) :
    iteratedDerivOn I 0 g t = extZero I g t := by
  simp [iteratedDerivOn_def]

/-- Order-zero evaluation of `PaperLib.ODE.iteratedDerivOn` at a point `t ∈ I`. -/
theorem iteratedDerivOn_zero_mem {I : Set ℝ} (g : I → 𝕜) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivOn I 0 g t = g ⟨t, ht⟩ := by
  rw [iteratedDerivOn_zero, extZero_apply_mem g ht]

/-- `PaperLib.ODE.iteratedDerivOn` maps the zero function to `0`. -/
@[simp]
theorem iteratedDerivOn_zero_fun (I : Set ℝ) (j : ℕ) (t : ℝ) :
    iteratedDerivOn I j (0 : I → 𝕜) t = 0 := by
  simp [iteratedDerivOn_def]

/-- Pointwise additivity of `PaperLib.ODE.iteratedDerivOn` when both zero-extensions are `C^j` at
`t`. -/
theorem iteratedDerivOn_add {I : Set ℝ} {j : ℕ} {g₁ g₂ : I → 𝕜} {t : ℝ}
    (hg₁ : ContDiffAt ℝ j (extZero I g₁) t) (hg₂ : ContDiffAt ℝ j (extZero I g₂) t) :
    iteratedDerivOn I j (g₁ + g₂) t =
      iteratedDerivOn I j g₁ t + iteratedDerivOn I j g₂ t := by
  rw [iteratedDerivOn_def, extZero_add, iteratedDerivOn_def, iteratedDerivOn_def]
  exact iteratedDeriv_add hg₁ hg₂

/-- Pointwise `𝕜`-scalar homogeneity of `PaperLib.ODE.iteratedDerivOn`. -/
theorem iteratedDerivOn_smul (I : Set ℝ) (j : ℕ) (a : 𝕜) (g : I → 𝕜) (t : ℝ) :
    iteratedDerivOn I j (a • g) t = a * iteratedDerivOn I j g t := by
  rw [iteratedDerivOn_def, extZero_smul, iteratedDeriv_const_smul_field, smul_eq_mul,
    iteratedDerivOn_def]

/-- Pointwise negation compatibility of `PaperLib.ODE.iteratedDerivOn`. -/
@[simp]
theorem iteratedDerivOn_neg (I : Set ℝ) (j : ℕ) (g : I → 𝕜) (t : ℝ) :
    iteratedDerivOn I j (-g) t = -iteratedDerivOn I j g t := by
  rw [iteratedDerivOn_def, extZero_neg, iteratedDeriv_neg, iteratedDerivOn_def]

/-- Pointwise subtractivity of `PaperLib.ODE.iteratedDerivOn` when both zero-extensions are `C^j`
at `t`. -/
theorem iteratedDerivOn_sub {I : Set ℝ} {j : ℕ} {g₁ g₂ : I → 𝕜} {t : ℝ}
    (hg₁ : ContDiffAt ℝ j (extZero I g₁) t) (hg₂ : ContDiffAt ℝ j (extZero I g₂) t) :
    iteratedDerivOn I j (g₁ - g₂) t =
      iteratedDerivOn I j g₁ t - iteratedDerivOn I j g₂ t := by
  rw [iteratedDerivOn_def, extZero_sub, iteratedDerivOn_def, iteratedDerivOn_def]
  exact iteratedDeriv_sub hg₁ hg₂

/-- Pointwise finite-sum additivity of `PaperLib.ODE.iteratedDerivOn` when all zero-extensions are
`C^j` at `t`. -/
theorem iteratedDerivOn_sum {ι : Type*} (I : Set ℝ) (j : ℕ) (s : Finset ι) {g : ι → I → 𝕜}
    {t : ℝ} (hg : ∀ i ∈ s, ContDiffAt ℝ j (extZero I (g i)) t) :
    iteratedDerivOn I j (∑ i ∈ s, g i) t = ∑ i ∈ s, iteratedDerivOn I j (g i) t := by
  rw [iteratedDerivOn_def, extZero_sum]
  exact iteratedDeriv_sum hg

/-- Successor derivative identity for `PaperLib.ODE.iteratedDerivOn`. -/
theorem iteratedDerivOn_succ (I : Set ℝ) (j : ℕ) (g : I → 𝕜) :
    iteratedDerivOn I (j + 1) g = deriv (iteratedDerivOn I j g) := by
  rw [iteratedDerivOn_def, iteratedDeriv_succ, iteratedDerivOn_def]

/-- Expression of `PaperLib.ODE.constCoeffDiffOp` on `PaperLib.ODE.extZero I g` via
`PaperLib.ODE.iteratedDerivOn`. -/
theorem constCoeffDiffOp_eq_sum_iteratedDerivOn (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ)
    (g : I → 𝕜) (t : ℝ) :
    constCoeffDiffOp n c (extZero I g) t = ∑ k : Fin (n + 1), c k * iteratedDerivOn I k g t := by
  rw [constCoeffDiffOp_apply]
  simp only [iteratedDerivOn_def]

end IteratedDerivOn

section ContDiffOnSpace

/-- The canonical `𝕜`-submodule of `C^N` functions on `I ⊆ ℝ`, represented inside `I → 𝕜` via
zero-extension `PaperLib.ODE.extZero`. -/
@[expose]
def contDiffOnSpace (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (I : Set ℝ) : Submodule 𝕜 (I → 𝕜) where
  carrier := {g | ContDiffOn ℝ N (extZero I g) I}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, extZero_zero]
    exact contDiffOn_const
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    rw [Set.mem_ofPred_eq, extZero_add]
    exact hg₁.add hg₂
  smul_mem' a {g} hg := by
    rw [Set.mem_ofPred_eq, extZero_smul]
    exact hg.const_smul a

/-- Membership characterization for `PaperLib.ODE.contDiffOnSpace`. -/
@[simp, grind =]
theorem mem_contDiffOnSpace_iff (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) (I : Set ℝ) (g : I → 𝕜) :
    g ∈ contDiffOnSpace 𝕜 N I ↔ ContDiffOn ℝ N (extZero I g) I :=
  Iff.rfl

/-- Restriction of `f : ℝ → 𝕜` lies in `PaperLib.ODE.contDiffOnSpace 𝕜 N I` iff `f` is `C^N` on
`I`. -/
theorem mem_contDiffOnSpace_restrict_iff {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (I : Set ℝ)
    (f : ℝ → 𝕜) :
    I.domRestrict f ∈ contDiffOnSpace 𝕜 N I ↔ ContDiffOn ℝ N f I := by
  rw [mem_contDiffOnSpace_iff]
  exact contDiffOn_congr (extZero_restrict_eqOn I f)

/-- Antitonicity of `PaperLib.ODE.contDiffOnSpace` in the regularity order `N`. -/
theorem contDiffOnSpace_anti (𝕜 : Type*) [RCLike 𝕜] {M N : ℕ} (I : Set ℝ) (hMN : M ≤ N) :
    contDiffOnSpace 𝕜 N I ≤ contDiffOnSpace 𝕜 M I :=
  fun _ hg ↦ hg.of_le (by exact_mod_cast hMN)

/-- On an open set `I`, membership in `PaperLib.ODE.contDiffOnSpace 𝕜 N I` yields pointwise
`ContDiffAt` regularity of `PaperLib.ODE.extZero I g` up to order `j ≤ N`. -/
theorem contDiffAt_extZero_of_mem_contDiffOnSpace {𝕜 : Type*} [RCLike 𝕜] {N j : ℕ} {I : Set ℝ}
    (hI : IsOpen I) {g : I → 𝕜} (hg : g ∈ contDiffOnSpace 𝕜 N I) {t : ℝ} (ht : t ∈ I)
    (hj : j ≤ N) : ContDiffAt ℝ j (extZero I g) t :=
  (hg.contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast hj)

end ContDiffOnSpace

/-! ### 4. Homogeneous Solution Predicates and Kernel Submodules -/

section SolPredicates

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A function `f : ℝ → 𝕜` is a **classical `Cⁿ` homogeneous solution on `I ⊆ ℝ`** of the
constant-coefficient ODE `constCoeffDiffOp n c f = 0` if `f` is `Cⁿ` at every `t ∈ I` and
`constCoeffDiffOp n c f t = 0` for all `t ∈ I`. -/
@[expose]
def IsConstCoeffSolOn (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ) (f : ℝ → 𝕜) : Prop :=
  (∀ t ∈ I, ContDiffAt ℝ n f t) ∧ ∀ t ∈ I, constCoeffDiffOp n c f t = 0

/-- Explicit defining formula for `PaperLib.ODE.IsConstCoeffSolOn`. -/
theorem isConstCoeffSolOn_def (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ) (f : ℝ → 𝕜) :
    IsConstCoeffSolOn n c I f =
      ((∀ t ∈ I, ContDiffAt ℝ n f t) ∧ ∀ t ∈ I, constCoeffDiffOp n c f t = 0) := rfl

/-- Characterization of `PaperLib.ODE.IsConstCoeffSolOn`. -/
@[grind =]
theorem isConstCoeffSolOn_iff (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ) (f : ℝ → 𝕜) :
    IsConstCoeffSolOn n c I f ↔
      (∀ t ∈ I, ContDiffAt ℝ n f t) ∧ ∀ t ∈ I, constCoeffDiffOp n c f t = 0 :=
  Iff.rfl

/-- A function `f : ℝ → 𝕜` is a **global `Cⁿ` homogeneous solution on `ℝ`** of the
constant-coefficient ODE `constCoeffDiffOp n c f = 0` if `ContDiff ℝ n f` and
`constCoeffDiffOp n c f t = 0` for all `t : ℝ`. -/
@[expose]
def IsConstCoeffSol (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) : Prop :=
  ContDiff ℝ n f ∧ ∀ t : ℝ, constCoeffDiffOp n c f t = 0

/-- Explicit defining formula for `PaperLib.ODE.IsConstCoeffSol`. -/
theorem isConstCoeffSol_def (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) :
    IsConstCoeffSol n c f = (ContDiff ℝ n f ∧ ∀ t : ℝ, constCoeffDiffOp n c f t = 0) := rfl

/-- Characterization of `PaperLib.ODE.IsConstCoeffSol`. -/
@[grind =]
theorem isConstCoeffSol_iff (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) :
    IsConstCoeffSol n c f ↔ ContDiff ℝ n f ∧ ∀ t : ℝ, constCoeffDiffOp n c f t = 0 :=
  Iff.rfl

/-- Global `Cⁿ` solutions coincide with solutions on `Set.univ`. -/
theorem isConstCoeffSol_iff_on_univ (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) :
    IsConstCoeffSol n c f ↔ IsConstCoeffSolOn n c Set.univ f := by
  simp [isConstCoeffSol_iff, isConstCoeffSolOn_iff, contDiff_iff_contDiffAt]

/-- Every function solves the homogeneous constant-coefficient ODE on the empty set. -/
theorem isConstCoeffSolOn_empty (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) :
    IsConstCoeffSolOn n c ∅ f :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- The zero function solves every homogeneous constant-coefficient ODE on any set `I`. -/
theorem isConstCoeffSolOn_zero (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ) :
    IsConstCoeffSolOn n c I 0 :=
  ⟨fun _ _ ↦ contDiffAt_const, fun t _ ↦ constCoeffDiffOp_zero_fun n c t⟩

/-- The zero function is a global solution of every homogeneous constant-coefficient ODE. -/
theorem isConstCoeffSol_zero (n : ℕ) (c : Fin (n + 1) → 𝕜) : IsConstCoeffSol n c 0 :=
  (isConstCoeffSol_iff_on_univ n c 0).mpr (isConstCoeffSolOn_zero n c Set.univ)

/-- On an open set `I`, `PaperLib.ODE.IsConstCoeffSolOn` is equivalent to `ContDiffOn ℝ n f I`
together with pointwise vanishing of `PaperLib.ODE.constCoeffDiffOp n c f` on `I`. -/
theorem isConstCoeffSolOn_iff_contDiffOn {n : ℕ} {c : Fin (n + 1) → 𝕜} {I : Set ℝ}
    (hI : IsOpen I) {f : ℝ → 𝕜} :
    IsConstCoeffSolOn n c I f ↔ ContDiffOn ℝ n f I ∧ ∀ t ∈ I, constCoeffDiffOp n c f t = 0 := by
  simp only [isConstCoeffSolOn_iff, hI.contDiffOn_iff]

end SolPredicates

section SolClosure

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {c : Fin (n + 1) → 𝕜} {I J : Set ℝ} {f g : ℝ → 𝕜}

/-- Restriction of a homogeneous solution from `J` to `I ⊆ J`. -/
theorem IsConstCoeffSolOn.mono (h : IsConstCoeffSolOn n c J f) (hIJ : I ⊆ J) :
    IsConstCoeffSolOn n c I f :=
  ⟨fun t ht ↦ h.1 t (hIJ ht), fun t ht ↦ h.2 t (hIJ ht)⟩

/-- Restriction of a global homogeneous solution to any subset `I ⊆ ℝ`. -/
theorem IsConstCoeffSol.on (h : IsConstCoeffSol n c f) (I : Set ℝ) :
    IsConstCoeffSolOn n c I f :=
  ((isConstCoeffSol_iff_on_univ n c f).mp h).mono (subset_univ I)

/-- Sum of two homogeneous solutions on `I`. -/
theorem IsConstCoeffSolOn.add (hf : IsConstCoeffSolOn n c I f) (hg : IsConstCoeffSolOn n c I g) :
    IsConstCoeffSolOn n c I (f + g) :=
  ⟨fun t ht ↦ (hf.1 t ht).add (hg.1 t ht), fun t ht ↦ by
    rw [constCoeffDiffOp_add c (hf.1 t ht) (hg.1 t ht), hf.2 t ht, hg.2 t ht, add_zero]⟩

/-- Sum of two global homogeneous solutions. -/
theorem IsConstCoeffSol.add (hf : IsConstCoeffSol n c f) (hg : IsConstCoeffSol n c g) :
    IsConstCoeffSol n c (f + g) :=
  (isConstCoeffSol_iff_on_univ n c (f + g)).mpr
    (((isConstCoeffSol_iff_on_univ n c f).mp hf).add
      ((isConstCoeffSol_iff_on_univ n c g).mp hg))

/-- Negation of a homogeneous solution on `I`. -/
theorem IsConstCoeffSolOn.neg (hf : IsConstCoeffSolOn n c I f) : IsConstCoeffSolOn n c I (-f) :=
  ⟨fun t ht ↦ (hf.1 t ht).neg, fun t ht ↦ by
    rw [constCoeffDiffOp_neg, hf.2 t ht, neg_zero]⟩

/-- Negation of a global homogeneous solution. -/
theorem IsConstCoeffSol.neg (hf : IsConstCoeffSol n c f) : IsConstCoeffSol n c (-f) :=
  (isConstCoeffSol_iff_on_univ n c (-f)).mpr ((isConstCoeffSol_iff_on_univ n c f).mp hf).neg

/-- Difference of two homogeneous solutions on `I`. -/
theorem IsConstCoeffSolOn.sub (hf : IsConstCoeffSolOn n c I f) (hg : IsConstCoeffSolOn n c I g) :
    IsConstCoeffSolOn n c I (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Difference of two global homogeneous solutions. -/
theorem IsConstCoeffSol.sub (hf : IsConstCoeffSol n c f) (hg : IsConstCoeffSol n c g) :
    IsConstCoeffSol n c (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiple of a homogeneous solution on `I`. -/
theorem IsConstCoeffSolOn.smul (hf : IsConstCoeffSolOn n c I f) (a : 𝕜) :
    IsConstCoeffSolOn n c I (a • f) :=
  ⟨fun t ht ↦ (hf.1 t ht).const_smul a, fun t ht ↦ by
    rw [constCoeffDiffOp_smul, hf.2 t ht, mul_zero]⟩

/-- Scalar multiple of a global homogeneous solution. -/
theorem IsConstCoeffSol.smul (hf : IsConstCoeffSol n c f) (a : 𝕜) :
    IsConstCoeffSol n c (a • f) :=
  (isConstCoeffSol_iff_on_univ n c (a • f)).mpr
    (((isConstCoeffSol_iff_on_univ n c f).mp hf).smul a)

/-- Finite sum of homogeneous solutions on `I`. -/
theorem IsConstCoeffSolOn.sum {ι : Type*} (s : Finset ι) {fs : ι → ℝ → 𝕜}
    (hf : ∀ i ∈ s, IsConstCoeffSolOn n c I (fs i)) :
    IsConstCoeffSolOn n c I (∑ i ∈ s, fs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isConstCoeffSolOn_zero n c I
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite sum of global homogeneous solutions. -/
theorem IsConstCoeffSol.sum {ι : Type*} (s : Finset ι) {fs : ι → ℝ → 𝕜}
    (hf : ∀ i ∈ s, IsConstCoeffSol n c (fs i)) :
    IsConstCoeffSol n c (∑ i ∈ s, fs i) :=
  (isConstCoeffSol_iff_on_univ n c _).mpr <|
    IsConstCoeffSolOn.sum s fun i hi ↦ (isConstCoeffSol_iff_on_univ n c (fs i)).mp (hf i hi)

/-- Translation invariance of homogeneous solutions on subsets mapped into the domain. -/
theorem IsConstCoeffSolOn.comp_add_const {a : ℝ} (hmap : Set.MapsTo (· + a) I J)
    (hf : IsConstCoeffSolOn n c J f) : IsConstCoeffSolOn n c I (fun s ↦ f (s + a)) :=
  ⟨fun t ht ↦ (hf.1 (t + a) (hmap ht)).comp t (contDiffAt_id.add contDiffAt_const),
    fun t ht ↦ by rw [constCoeffDiffOp_comp_add_const, hf.2 (t + a) (hmap ht)]⟩

/-- Translation invariance of global homogeneous solutions. -/
theorem IsConstCoeffSol.comp_add_const (a : ℝ) (hf : IsConstCoeffSol n c f) :
    IsConstCoeffSol n c (fun s ↦ f (s + a)) :=
  (isConstCoeffSol_iff_on_univ n c _).mpr <|
    ((isConstCoeffSol_iff_on_univ n c f).mp hf).comp_add_const (mapsTo_univ _ _)

/-- On an open set `I`, the `m`-th iterated derivative of a `C^(n + m)` homogeneous solution is
again a homogeneous solution on `I`. -/
theorem IsConstCoeffSolOn.iteratedDeriv {m : ℕ} (hI : IsOpen I) (hf : IsConstCoeffSolOn n c I f)
    (hreg : ∀ t ∈ I, ContDiffAt ℝ (n + m) f t) :
    IsConstCoeffSolOn n c I (iteratedDeriv m f) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hm : ContDiffAt ℝ (m + n) f t := by
      rw [add_comm]
      exact hreg t ht
    exact contDiffAt_iteratedDeriv hm
  · rw [← iteratedDeriv_constCoeffDiffOp c (hreg t ht)]
    have hev : constCoeffDiffOp n c f =ᶠ[𝓝 t] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, fun s hs ↦ hf.2 s hs⟩
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_zero]

/-- On an open set `I`, the first derivative of a `C^(n + 1)` homogeneous solution is again a
homogeneous solution on `I`. -/
theorem IsConstCoeffSolOn.deriv (hI : IsOpen I) (hf : IsConstCoeffSolOn n c I f)
    (hreg : ∀ t ∈ I, ContDiffAt ℝ (n + 1) f t) :
    IsConstCoeffSolOn n c I (deriv f) := by
  simpa only [iteratedDeriv_one] using hf.iteratedDeriv (m := 1) hI hreg

/-- The `m`-th iterated derivative of a global `C^(n + m)` homogeneous solution is again a global
homogeneous solution. -/
theorem IsConstCoeffSol.iteratedDeriv {m : ℕ} (hf : IsConstCoeffSol n c f)
    (hreg : ContDiff ℝ (n + m) f) : IsConstCoeffSol n c (iteratedDeriv m f) :=
  (isConstCoeffSol_iff_on_univ n c _).mpr <|
    ((isConstCoeffSol_iff_on_univ n c f).mp hf).iteratedDeriv isOpen_univ
      (fun _ _ ↦ hreg.contDiffAt)

/-- The first derivative of a global `C^(n + 1)` homogeneous solution is again a global homogeneous
solution. -/
theorem IsConstCoeffSol.deriv (hf : IsConstCoeffSol n c f) (hreg : ContDiff ℝ (n + 1) f) :
    IsConstCoeffSol n c (deriv f) := by
  simpa only [iteratedDeriv_one] using hf.iteratedDeriv (m := 1) hreg

/-- Two functions agreeing on an open set `I` simultaneously solve the homogeneous
constant-coefficient ODE on `I`. -/
theorem IsConstCoeffSolOn.congr_of_isOpen (hI : IsOpen I) (hfg : Set.EqOn f g I)
    (hf : IsConstCoeffSolOn n c I f) : IsConstCoeffSolOn n c I g := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hev : g =ᶠ[𝓝 t] f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hfg.symm⟩
    exact (hf.1 t ht).congr_of_eventuallyEq hev
  · have hev : g =ᶠ[𝓝 t] f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, hfg.symm⟩
    rw [constCoeffDiffOp_congr_nhds n c hev, hf.2 t ht]

/-- Equivalence between real homogeneous solutions on `I` and their complexified embeddings. -/
theorem isConstCoeffSolOn_ofReal_iff (n : ℕ) (c : Fin (n + 1) → ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsConstCoeffSolOn n (fun k ↦ (c k : ℂ)) I (fun t ↦ (f t : ℂ)) ↔
      IsConstCoeffSolOn n c I f := by
  simp only [isConstCoeffSolOn_iff, contDiffAt_ofReal_iff, constCoeffDiffOp_ofReal,
    Complex.ofReal_eq_zero]

/-- Embedding a real homogeneous solution on `I` into `ℂ` yields a complex homogeneous solution on
`I`. -/
theorem IsConstCoeffSolOn.ofReal {n : ℕ} {c : Fin (n + 1) → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsConstCoeffSolOn n c I f) :
    IsConstCoeffSolOn n (fun k ↦ (c k : ℂ)) I (fun t ↦ (f t : ℂ)) :=
  (isConstCoeffSolOn_ofReal_iff n c I f).mpr hf

/-- Equivalence between global real homogeneous solutions and their complexified embeddings. -/
theorem isConstCoeffSol_ofReal_iff (n : ℕ) (c : Fin (n + 1) → ℝ) (f : ℝ → ℝ) :
    IsConstCoeffSol n (fun k ↦ (c k : ℂ)) (fun t ↦ (f t : ℂ)) ↔ IsConstCoeffSol n c f := by
  simp only [isConstCoeffSol_iff, contDiff_ofReal_iff, constCoeffDiffOp_ofReal,
    Complex.ofReal_eq_zero]

/-- Embedding a global real homogeneous solution into `ℂ` yields a global complex homogeneous
solution. -/
theorem IsConstCoeffSol.ofReal {n : ℕ} {c : Fin (n + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsConstCoeffSol n c f) :
    IsConstCoeffSol n (fun k ↦ (c k : ℂ)) (fun t ↦ (f t : ℂ)) :=
  (isConstCoeffSol_ofReal_iff n c f).mpr hf

end SolClosure

section SolSubmodules

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `𝕜`-submodule of homogeneous `Cⁿ` solutions of `PaperLib.ODE.constCoeffDiffOp n c = 0` on
`I ⊆ ℝ`, embedded in `I → 𝕜` via zero-extension `PaperLib.ODE.extZero`. -/
@[expose]
def constCoeffSolSpaceOn (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ) : Submodule 𝕜 (I → 𝕜) where
  carrier := {g | IsConstCoeffSolOn n c I (extZero I g)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, extZero_zero]
    exact isConstCoeffSolOn_zero n c I
  add_mem' {g₁ g₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, extZero_add]
    exact h₁.add h₂
  smul_mem' a {g} h := by
    rw [Set.mem_ofPred_eq, extZero_smul]
    exact h.smul a

/-- Membership characterization for `PaperLib.ODE.constCoeffSolSpaceOn`. -/
@[simp, grind =]
theorem mem_constCoeffSolSpaceOn_iff (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ) (g : I → 𝕜) :
    g ∈ constCoeffSolSpaceOn n c I ↔ IsConstCoeffSolOn n c I (extZero I g) :=
  Iff.rfl

/-- Every homogeneous solution on `I` belongs to the canonical `Cⁿ(I)` space. -/
theorem constCoeffSolSpaceOn_le_contDiffOnSpace (n : ℕ) (c : Fin (n + 1) → 𝕜) (I : Set ℝ) :
    constCoeffSolSpaceOn n c I ≤ contDiffOnSpace 𝕜 n I :=
  fun _ hg t ht ↦ (hg.1 t ht).contDiffWithinAt

/-- When `I` is open, restriction `I.domRestrict f` belongs to
`PaperLib.ODE.constCoeffSolSpaceOn n c I` iff `f` satisfies
`PaperLib.ODE.IsConstCoeffSolOn n c I f`. -/
theorem mem_constCoeffSolSpaceOn_restrict_iff (n : ℕ) (c : Fin (n + 1) → 𝕜) {I : Set ℝ}
    (hI : IsOpen I) (f : ℝ → 𝕜) :
    I.domRestrict f ∈ constCoeffSolSpaceOn n c I ↔ IsConstCoeffSolOn n c I f := by
  rw [mem_constCoeffSolSpaceOn_iff]
  exact ⟨fun h ↦ h.congr_of_isOpen hI (extZero_restrict_eqOn I f),
    fun h ↦ h.congr_of_isOpen hI (extZero_restrict_eqOn I f).symm⟩

/-- The `𝕜`-submodule of global `Cⁿ` homogeneous solutions of
`PaperLib.ODE.constCoeffDiffOp n c = 0` on `ℝ`. -/
@[expose]
def constCoeffSolSpace (n : ℕ) (c : Fin (n + 1) → 𝕜) : Submodule 𝕜 (ℝ → 𝕜) where
  carrier := {f | IsConstCoeffSol n c f}
  zero_mem' := isConstCoeffSol_zero n c
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ h := h.smul a

/-- Membership characterization for `PaperLib.ODE.constCoeffSolSpace`. -/
@[simp, grind =]
theorem mem_constCoeffSolSpace_iff (n : ℕ) (c : Fin (n + 1) → 𝕜) (f : ℝ → 𝕜) :
    f ∈ constCoeffSolSpace n c ↔ IsConstCoeffSol n c f :=
  Iff.rfl

end SolSubmodules

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma iteratedDeriv_ofReal_exp {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ ((Real.exp s : ℝ) : 𝕜)) t = ((Real.exp t : ℝ) : 𝕜) := by
  have hfn : (fun s : ℝ ↦ ((Real.exp s : ℝ) : 𝕜)) = RCLike.ofRealCLM ∘ Real.exp := rfl
  rw [hfn]
  have hcd : ContDiffAt ℝ k Real.exp t := Real.contDiff_exp.contDiffAt
  have hlin := (RCLike.ofRealCLM (K := 𝕜)).iteratedFDeriv_comp_left hcd le_rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, hlin]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    RCLike.ofRealCLM_apply]
  rw [← iteratedDeriv_eq_iteratedFDeriv]
  have hexp : iteratedDeriv k Real.exp t = Real.exp t := by
    simpa using congrFun (iteratedDeriv_exp_const_mul k 1) t
  rw [hexp]

/-- Non-vacuity and negative witnesses for arbitrary order `n ≥ 1` and `[RCLike 𝕜]`: the monic
operator `y^{(n)} - y = 0` has a monic characteristic polynomial of degree `n`, admits the nonzero
global exponential solution `t ↦ (Real.exp t : 𝕜)`, and rejects the smooth constant function
`t ↦ 1`. -/
private theorem exists_isConstCoeffSol_witnesses (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : Fin (n + 1) → 𝕜, c (Fin.last n) = 1 ∧ (constCoeffCharPoly n c).Monic ∧
      (constCoeffCharPoly n c).natDegree = n ∧
      (∃ f : ℝ → 𝕜, f ≠ 0 ∧ IsConstCoeffSol n c f) ∧
      (∃ g : ℝ → 𝕜, ContDiff ℝ n g ∧ ¬ IsConstCoeffSol n c g) := by
  let c : Fin (n + 1) → 𝕜 :=
    fun k ↦ if k = Fin.last n then 1 else if k = 0 then -1 else 0
  have hlast : c (Fin.last n) = 1 := by simp [c]
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hval
    omega
  have hc0 : c 0 = -1 := by simp [c, hne]
  let f : ℝ → 𝕜 := fun t ↦ ((Real.exp t : ℝ) : 𝕜)
  have hf_cd : ContDiff ℝ n f :=
    (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp Real.contDiff_exp
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [f] at hval
  have hf_sol : IsConstCoeffSol n c f := by
    refine ⟨hf_cd, fun t ↦ ?_⟩
    have hsum_c : ∑ k : Fin (n + 1), c k = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ 0⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase (Fin.last n)).erase 0, c k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          simp [c, hk.2.1, hk.1]
      rw [hrest, hlast, hc0]
      ring
    rw [constCoeffDiffOp_apply]
    simp_rw [show ∀ k : Fin (n + 1), iteratedDeriv (k : ℕ) f t = ((Real.exp t : ℝ) : 𝕜) from
      fun k ↦ iteratedDeriv_ofReal_exp (k : ℕ) t]
    rw [← Finset.sum_mul, hsum_c, zero_mul]
  have hg_not : ¬ IsConstCoeffSol n c (fun _ ↦ (1 : 𝕜)) := by
    intro hsol
    have h0 := hsol.2 0
    rw [constCoeffDiffOp_apply] at h0
    have hsum1 : ∑ k : Fin (n + 1), c k * iteratedDeriv (k : ℕ) (fun _ : ℝ ↦ (1 : 𝕜)) 0 =
        c 0 * 1 := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
      · simp
      · intro k _ hk
        have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        simp [iteratedDeriv_const, hk0]
    rw [hsum1, hc0, neg_one_mul] at h0
    exact neg_ne_zero.mpr (one_ne_zero (α := 𝕜)) h0
  exact ⟨c, hlast, monic_constCoeffCharPoly n c hlast,
    natDegree_constCoeffCharPoly n c hlast, ⟨f, hf_ne, hf_sol⟩,
    ⟨fun _ ↦ 1, contDiff_const, hg_not⟩⟩

private lemma not_continuousAt_spike_zero {𝕜 : Type*} [RCLike 𝕜] {g : ℝ → 𝕜}
    (hg0 : g 0 = 1) (hgne : ∀ t : ℝ, t ≠ 0 → g t = 0) : ¬ ContinuousAt g 0 := by
  intro hcont
  have htend1 : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    rw [← hg0]
    exact hcont.continuousWithinAt
  have htend0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hgne t ht).symm
  exact one_ne_zero (tendsto_nhds_unique htend1 htend0)

/-- Sharpness witness for regularity and open-domain hypotheses:
1. For `n = 1` and `y' = 0`, the spike function `t ↦ (if t = 0 then 1 else 0)` has totalized
   operator value `0` at `t = 0` yet is not `C^1` at `0` (hence not a solution).
2. On the non-open singleton `I = {0}`, the constant function `1` solves `0 * y = 0` and its
   restriction lies in `contDiffOnSpace 𝕜 0 {0}`, yet
   `I.domRestrict 1 ∉ constCoeffSolSpaceOn 0 0 {0}` because its zero-extension is discontinuous at
   `0`. -/
private theorem exists_isConstCoeffSolOn_sharpness_witnesses (𝕜 : Type*) [RCLike 𝕜] :
    (let c₁ : Fin 2 → 𝕜 := fun k ↦ if k = 0 then 0 else 1
     let h : ℝ → 𝕜 := fun t ↦ if t = 0 then 1 else 0
     constCoeffDiffOp 1 c₁ h 0 = 0 ∧ ¬ IsConstCoeffSolOn 1 c₁ Set.univ h) ∧
    (let I : Set ℝ := {0}
     let c₀ : Fin 1 → 𝕜 := 0
     let u : ℝ → 𝕜 := fun _ ↦ 1
     IsConstCoeffSolOn 0 c₀ I u ∧ I.domRestrict u ∈ contDiffOnSpace 𝕜 0 I ∧
       I.domRestrict u ∉ constCoeffSolSpaceOn 0 c₀ I) := by
  refine ⟨?_, ?_⟩
  · let c₁ : Fin 2 → 𝕜 := fun k ↦ if k = 0 then 0 else 1
    let h : ℝ → 𝕜 := fun t ↦ if t = 0 then 1 else 0
    have hnc : ¬ ContinuousAt h 0 :=
      not_continuousAt_spike_zero (by simp [h]) (fun t ht ↦ by simp [h, ht])
    have hderiv : deriv h 0 = 0 :=
      deriv_zero_of_not_differentiableAt fun hd ↦ hnc hd.continuousAt
    have hop : constCoeffDiffOp 1 c₁ h 0 = 0 := by
      rw [constCoeffDiffOp_apply, Fin.sum_univ_two]
      simp [c₁, hderiv]
    have hnsol : ¬ IsConstCoeffSolOn 1 c₁ Set.univ h := by
      intro hsol
      exact hnc (hsol.1 0 (Set.mem_univ 0)).continuousAt
    exact ⟨hop, hnsol⟩
  · let I : Set ℝ := {0}
    let c₀ : Fin 1 → 𝕜 := 0
    let u : ℝ → 𝕜 := fun _ ↦ 1
    have hsol : IsConstCoeffSolOn 0 c₀ I u :=
      ⟨fun _ _ ↦ contDiffAt_const, fun t _ ↦ by simp [c₀, constCoeffDiffOp_apply]⟩
    have hcd : I.domRestrict u ∈ contDiffOnSpace 𝕜 0 I := by
      rw [mem_contDiffOnSpace_restrict_iff]
      exact contDiffOn_const
    have hnot : I.domRestrict u ∉ constCoeffSolSpaceOn 0 c₀ I := by
      intro hmem
      rw [mem_constCoeffSolSpaceOn_iff] at hmem
      have hnc : ¬ ContinuousAt (extZero I (I.domRestrict u)) 0 :=
        not_continuousAt_spike_zero
          (by rw [extZero_apply_mem _ (rfl : (0 : ℝ) ∈ I)]; rfl)
          (fun t ht ↦ extZero_apply_notMem _ ht)
      exact hnc (hmem.1 0 rfl).continuousAt
    exact ⟨hsol, hcd, hnot⟩

end Witnesses

end PaperLib.ODE
