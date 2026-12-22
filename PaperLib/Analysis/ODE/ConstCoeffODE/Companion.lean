module

public import PaperLib.Analysis.ODE.ConstCoeffODE.Operator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Companion Matrix Flows, Initial-Value Uniqueness, and Characteristic Solutions

This module develops the first-order companion matrix formulation of monic constant-coefficient
linear ordinary differential equations of order `n ≥ 1` over `[RCLike 𝕜]`, exponential flows of
continuous linear endomorphisms, initial-value existence and uniqueness on open convex subsets
`I ⊆ ℝ` and globally on `ℝ`, the `C^∞` smoothness bootstrap, the dimension formula
`Module.finrank 𝕜 (constCoeffSolSpaceOn n c I) = n`, and `PaperLib.ODE.characteristicSol`.

## Main declarations

* Companion state matrix, CLM, and jet vector: `PaperLib.ODE.companionStateMatrix`,
  `PaperLib.ODE.companionStateMatrix_def`, `PaperLib.ODE.companionStateMatrix_apply`,
  `PaperLib.ODE.companionStateMatrix_mulVec_of_lt`,
  `PaperLib.ODE.companionStateMatrix_mulVec_of_eq`,
  `PaperLib.ODE.companionStateMatrix_mulVec_last`, `PaperLib.ODE.companionStateMatrix_map`,
  `PaperLib.ODE.companionStateMatrix_map_ofReal`, `PaperLib.ODE.companionCLM`,
  `PaperLib.ODE.companionCLM_def`, `PaperLib.ODE.companionCLM_apply`,
  `PaperLib.ODE.companionCLM_ofReal`, `PaperLib.ODE.jetVec`, `PaperLib.ODE.jetVec_def`,
  `PaperLib.ODE.jetVec_apply`, `PaperLib.ODE.jetVec_zero`, `PaperLib.ODE.jetVec_neg`,
  `PaperLib.ODE.jetVec_add`, `PaperLib.ODE.jetVec_sub`, `PaperLib.ODE.jetVec_smul`,
  `PaperLib.ODE.jetVec_congr_nhds`.
* Matrix exponential flow and first-order uniqueness: `PaperLib.ODE.exp_smul_clm_zero`,
  `PaperLib.ODE.exp_smul_clm_add`, `PaperLib.ODE.exp_smul_clm_add_apply`,
  `PaperLib.ODE.hasDerivAt_exp_smul_clm`, `PaperLib.ODE.hasDerivAt_exp_smul_clm_op`,
  `PaperLib.ODE.hasDerivAt_exp_smul_clm_op_right`, `PaperLib.ODE.contDiff_exp_smul_clm`,
  `PaperLib.ODE.contDiff_exp_smul_clm_apply`, `PaperLib.ODE.eq_exp_smul_of_hasDerivAt_on_convex`,
  `PaperLib.ODE.eq_exp_smul_of_hasDerivAt`.
* Companion equivalence, smoothness bootstrap, IVP uniqueness, and dimension:
  `PaperLib.ODE.hasDerivAt_jetVec_of_isConstCoeffSolOn`,
  `PaperLib.ODE.isConstCoeffSolOn_of_hasDerivAt_companionCLM`,
  `PaperLib.ODE.isConstCoeffSol_of_hasDerivAt_companionCLM`,
  `PaperLib.ODE.isConstCoeffSol_exp_companionCLM`,
  `PaperLib.ODE.contDiffOn_of_isConstCoeffSolOn`, `PaperLib.ODE.contDiff_of_isConstCoeffSol`,
  `PaperLib.ODE.eqOn_of_isConstCoeffSolOn_of_jetVec_eq`,
  `PaperLib.ODE.existsUnique_isConstCoeffSolOn`, `PaperLib.ODE.existsUnique_isConstCoeffSol`,
  `PaperLib.ODE.constCoeffSolJetEquiv`, `PaperLib.ODE.constCoeffSolJetEquiv_apply`,
  `PaperLib.ODE.constCoeffSolJetEquiv_apply_coord`,
  `PaperLib.ODE.constCoeffSolJetEquiv_symm_apply`, `PaperLib.ODE.constCoeffSolJetEquivUniv`,
  `PaperLib.ODE.constCoeffSolJetEquivUniv_apply`,
  `PaperLib.ODE.constCoeffSolJetEquivUniv_apply_coord`,
  `PaperLib.ODE.constCoeffSolJetEquivUniv_symm_apply`,
  `PaperLib.ODE.finrank_constCoeffSolSpaceOn`, `PaperLib.ODE.finrank_constCoeffSolSpace`,
  `PaperLib.ODE.finiteDimensional_constCoeffSolSpaceOn`,
  `PaperLib.ODE.finiteDimensional_constCoeffSolSpace`,
  `PaperLib.ODE.constCoeffSolRestrictEquiv`, `PaperLib.ODE.constCoeffSolRestrictEquiv_apply`,
  `PaperLib.ODE.constCoeffSolRestrictEquiv_symm_apply_mem`.
* Characteristic solutions and canonical witnesses: `PaperLib.ODE.characteristicSol`,
  `PaperLib.ODE.characteristicSol_def`, `PaperLib.ODE.characteristicSol_apply`,
  `PaperLib.ODE.characteristicSol_zero_order`, `PaperLib.ODE.contDiff_characteristicSol`,
  `PaperLib.ODE.isConstCoeffSol_characteristicSol`,
  `PaperLib.ODE.isConstCoeffSolOn_characteristicSol`,
  `PaperLib.ODE.iteratedDeriv_characteristicSol_zero`, `PaperLib.ODE.characteristicSol_unique`,
  `PaperLib.ODE.characteristicSol_eqOn_of_isConstCoeffSolOn`,
  `PaperLib.ODE.characteristicSol_map_ofReal`, `PaperLib.ODE.characteristicSol_ofReal`,
  `PaperLib.ODE.characteristicSol_re_ofReal`, `PaperLib.ODE.characteristicSol_im_ofReal`,
  `PaperLib.ODE.characteristicSol_hyperbolic`,
  `PaperLib.ODE.characteristicSol_hyperbolic_complex`, `PaperLib.ODE.characteristicSol_trig`,
  `PaperLib.ODE.characteristicSol_trig_complex`, `PaperLib.ODE.characteristicSol_pureDeriv`,
  `PaperLib.ODE.characteristicSol_pureDeriv_complex`,
  `PaperLib.ODE.characteristicSol_three_hyperbolic`,
  `PaperLib.ODE.characteristicSol_three_hyperbolic_complex`,
  `PaperLib.ODE.characteristicSol_three_trig`, `PaperLib.ODE.characteristicSol_three_trig_complex`,
  `PaperLib.ODE.characteristicSol_four_hyperbolicTrig`,
  `PaperLib.ODE.characteristicSol_four_hyperbolicTrig_complex`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, 2012,
  `doi:10.1090/gsm/140`.
* L. Brand, *The Companion Matrix and Its Properties*, Amer. Math. Monthly **71** (1964),
  629–634, `doi:10.1080/00029890.1964.11992294`.
* E. J. Putzer, *Avoiding the Jordan Canonical Form in the Discussion of Linear Systems with
  Constant Coefficients*, Amer. Math. Monthly **73** (1966), 2–7,
  `doi:10.1080/00029890.1966.11970714`.
* A. S. Edelman and H. Murakami, *Polynomial Roots from Companion Matrix Eigenvalues*, Math. Comp.
  **64** (1995), 763–776, `doi:10.1090/s0025-5718-1995-1262279-2`.
* Ali Hasan Ali, Zsolt Páles, *Hermite-type interpolation in terms of exponential polynomials*,
  arXiv:2412.07925 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace PaperLib.ODE

/-! ### 1. Companion State Matrix, CLM, and Jet Vector -/

section CompanionMatrix

/-- The **companion state matrix** `A_c ∈ M_n(𝕜)` associated with `c : Fin (n + 1) → 𝕜`. -/
def companionStateMatrix {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -c j.castSucc

/-- Explicit defining formula for `PaperLib.ODE.companionStateMatrix`. -/
theorem companionStateMatrix_def {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    companionStateMatrix n c = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -c j.castSucc := by
  rfl

/-- Entrywise evaluation formula for `PaperLib.ODE.companionStateMatrix`. -/
@[simp, grind =]
theorem companionStateMatrix_apply {𝕜 : Type*} [Ring 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    (i j : Fin n) :
    companionStateMatrix n c i j =
      if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -c j.castSucc := by
  rfl

/-- Action of `PaperLib.ODE.companionStateMatrix n c` at row `i` with `(i : ℕ) + 1 < n`. -/
theorem companionStateMatrix_mulVec_of_lt {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (c : Fin (n + 1) → 𝕜)
    (v : Fin n → 𝕜) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    (companionStateMatrix n c *ᵥ v) i = v ⟨(i : ℕ) + 1, hi⟩ := by
  rw [Matrix.mulVec_apply_eq_sum,
    Finset.sum_eq_single_of_mem ⟨(i : ℕ) + 1, hi⟩ (Finset.mem_univ _)]
  · simp [companionStateMatrix_apply, hi]
  · intro j _ hj
    have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj (Fin.ext h)
    simp [companionStateMatrix_apply, hi, hne]

/-- Action of `PaperLib.ODE.companionStateMatrix n c` at a row `i` with `(i : ℕ) + 1 = n`. -/
theorem companionStateMatrix_mulVec_of_eq {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (c : Fin (n + 1) → 𝕜)
    (v : Fin n → 𝕜) {i : Fin n} (hi : (i : ℕ) + 1 = n) :
    (companionStateMatrix n c *ᵥ v) i = -∑ j : Fin n, c j.castSucc * v j := by
  rw [Matrix.mulVec_apply_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [companionStateMatrix_apply, show ¬ (i : ℕ) + 1 < n by omega]

/-- Action of `PaperLib.ODE.companionStateMatrix n c` at the last row `n - 1` (`1 ≤ n`). -/
theorem companionStateMatrix_mulVec_last {𝕜 : Type*} [Ring 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → 𝕜) (v : Fin n → 𝕜) :
    (companionStateMatrix n c *ᵥ v) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      -∑ j : Fin n, c j.castSucc * v j := companionStateMatrix_mulVec_of_eq c v (by simp; omega)

/-- Functoriality of `PaperLib.ODE.companionStateMatrix` under ring homomorphisms. -/
theorem companionStateMatrix_map {𝕜 𝕜' : Type*} [Ring 𝕜] [Ring 𝕜'] (φ : 𝕜 →+* 𝕜')
    (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    (companionStateMatrix n c).map φ = companionStateMatrix n (fun k ↦ φ (c k)) := by
  ext i j; simp only [Matrix.map_apply, companionStateMatrix_apply]; split_ifs <;> simp

/-- Compatibility of `PaperLib.ODE.companionStateMatrix` with `RCLike.ofReal`. -/
theorem companionStateMatrix_map_ofReal {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (companionStateMatrix n c).map (RCLike.ofReal : ℝ → 𝕜) =
      companionStateMatrix n (fun k ↦ (c k : 𝕜)) := by
  simpa only [RCLike.ofReal_real_eq_id] using companionStateMatrix_map (algebraMap ℝ 𝕜) n c

/-- `PaperLib.ODE.companionStateMatrix n c` as a continuous `𝕜`-linear endomorphism of
`Fin n → 𝕜`. -/
noncomputable def companionCLM {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  LinearMap.toContinuousLinearMap (companionStateMatrix n c).mulVecLin

/-- Explicit defining formula for `PaperLib.ODE.companionCLM`. -/
theorem companionCLM_def {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    companionCLM n c = LinearMap.toContinuousLinearMap (companionStateMatrix n c).mulVecLin := by
  rfl

/-- Evaluation formula for `PaperLib.ODE.companionCLM`. -/
@[simp, grind =]
theorem companionCLM_apply {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    (v : Fin n → 𝕜) : companionCLM n c v = companionStateMatrix n c *ᵥ v := by rfl

/-- Compatibility of `PaperLib.ODE.companionCLM` with `RCLike.ofReal`. -/
theorem companionCLM_ofReal {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → ℝ)
    (v : Fin n → ℝ) :
    companionCLM n (fun k ↦ (c k : 𝕜)) (fun i ↦ (v i : 𝕜)) =
      fun i ↦ (companionCLM n c v i : 𝕜) := by
  ext i
  simp only [companionCLM_apply, Matrix.mulVec_apply_eq_sum, companionStateMatrix_apply,
    RCLike.ofReal_sum, RCLike.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

end CompanionMatrix

section JetVec

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **jet vector** of order `n` of `f : ℝ → 𝕜` at `t : ℝ`, `i ↦ iteratedDeriv (i : ℕ) f t`. -/
noncomputable def jetVec (n : ℕ) (f : ℝ → 𝕜) (t : ℝ) : Fin n → 𝕜 :=
  fun i ↦ iteratedDeriv (i : ℕ) f t

/-- Explicit defining formula for `PaperLib.ODE.jetVec`. -/
theorem jetVec_def (n : ℕ) (f : ℝ → 𝕜) (t : ℝ) :
    jetVec n f t = fun (i : Fin n) ↦ iteratedDeriv (i : ℕ) f t := by rfl

/-- Coordinatewise evaluation formula for `PaperLib.ODE.jetVec`. -/
@[simp, grind =]
theorem jetVec_apply (n : ℕ) (f : ℝ → 𝕜) (t : ℝ) (i : Fin n) :
    jetVec n f t i = iteratedDeriv (i : ℕ) f t := by rfl

/-- The jet vector of the zero function vanishes identically. -/
@[simp]
theorem jetVec_zero (n : ℕ) (t : ℝ) : jetVec n (0 : ℝ → 𝕜) t = 0 := by ext i; simp [jetVec_apply]

/-- Negation compatibility of `PaperLib.ODE.jetVec`. -/
@[simp]
theorem jetVec_neg (n : ℕ) (f : ℝ → 𝕜) (t : ℝ) : jetVec n (-f) t = -jetVec n f t := by
  ext i; simp [jetVec_apply]

/-- Additivity of `PaperLib.ODE.jetVec` for functions `C^(n - 1)` at `t`. -/
theorem jetVec_add {n : ℕ} {f g : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ ((n - 1 : ℕ)) f t) (hg : ContDiffAt ℝ ((n - 1 : ℕ)) g t) :
    jetVec n (f + g) t = jetVec n f t + jetVec n g t := by
  ext i
  have hi : ((i : ℕ) : WithTop ℕ∞) ≤ ((n - 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_pred_of_lt i.isLt
  exact iteratedDeriv_add (hf.of_le hi) (hg.of_le hi)

/-- Subtractivity of `PaperLib.ODE.jetVec` for functions `C^(n - 1)` at `t`. -/
theorem jetVec_sub {n : ℕ} {f g : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ ((n - 1 : ℕ)) f t) (hg : ContDiffAt ℝ ((n - 1 : ℕ)) g t) :
    jetVec n (f - g) t = jetVec n f t - jetVec n g t := by
  ext i
  have hi : ((i : ℕ) : WithTop ℕ∞) ≤ ((n - 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_pred_of_lt i.isLt
  exact iteratedDeriv_sub (hf.of_le hi) (hg.of_le hi)

/-- Scalar homogeneity of `PaperLib.ODE.jetVec`. -/
theorem jetVec_smul (n : ℕ) (a : 𝕜) (f : ℝ → 𝕜) (t : ℝ) :
    jetVec n (a • f) t = a • jetVec n f t := by
  ext i; simp [jetVec_apply, iteratedDeriv_const_smul_field]

/-- Functions agreeing in a neighborhood of `t` share the same jet vector at `t`. -/
theorem jetVec_congr_nhds (n : ℕ) {f g : ℝ → 𝕜} {t : ℝ} (hfg : f =ᶠ[𝓝 t] g) :
    jetVec n f t = jetVec n g t := by ext i; exact hfg.iteratedDeriv_eq (i : ℕ)

end JetVec

/-! ### 2. Matrix Exponential Flow and First-Order Uniqueness -/

section ExpFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Value at time `0` of `t ↦ NormedSpace.exp (t • L)`. -/
theorem exp_smul_clm_zero (L : E →L[ℝ] E) :
    NormedSpace.exp ((0 : ℝ) • L) = ContinuousLinearMap.id ℝ E := by
  rw [zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- Semigroup law for `t ↦ NormedSpace.exp (t • L)`. -/
theorem exp_smul_clm_add (L : E →L[ℝ] E) (t s : ℝ) :
    NormedSpace.exp ((t + s) • L) =
      (NormedSpace.exp (t • L)).comp (NormedSpace.exp (s • L)) :=
  (NormedSpace.exp_add_smul L t s).trans (ContinuousLinearMap.mul_def _ _)

/-- Pointwise semigroup law for `t ↦ NormedSpace.exp (t • L) v`. -/
theorem exp_smul_clm_add_apply (L : E →L[ℝ] E) (t s : ℝ) (v : E) :
    NormedSpace.exp ((t + s) • L) v = NormedSpace.exp (t • L) (NormedSpace.exp (s • L) v) := by
  rw [exp_smul_clm_add, ContinuousLinearMap.comp_apply]

/-- Derivative of the orbit `s ↦ NormedSpace.exp (s • L) v`. -/
theorem hasDerivAt_exp_smul_clm (L : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) v) (L (NormedSpace.exp (t • L) v)) t := by
  simpa [mul_apply_eq_comp] using (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t v)

/-- Left-composition derivative of `s ↦ NormedSpace.exp (s • L)`. -/
theorem hasDerivAt_exp_smul_clm_op (L : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L)) (L.comp (NormedSpace.exp (t • L))) t := by
  simpa [ContinuousLinearMap.mul_def] using hasDerivAt_exp_smul_const' L t

/-- Right-composition derivative of `s ↦ NormedSpace.exp (s • L)`. -/
theorem hasDerivAt_exp_smul_clm_op_right (L : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L)) ((NormedSpace.exp (t • L)).comp L) t := by
  simpa [ContinuousLinearMap.mul_def] using hasDerivAt_exp_smul_const L t

/-- Infinite smoothness of `t ↦ NormedSpace.exp (t • L)`. -/
theorem contDiff_exp_smul_clm (L : E →L[ℝ] E) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp (t • L)) :=
  (NormedSpace.contDiff_exp ℝ).comp (contDiff_id.smul contDiff_const)

/-- Infinite smoothness of `t ↦ NormedSpace.exp (t • L) v`. -/
theorem contDiff_exp_smul_clm_apply (L : E →L[ℝ] E) (v : E) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ NormedSpace.exp (t • L) v) :=
  (contDiff_exp_smul_clm L).clm_apply contDiff_const

/-- Uniqueness of first-order linear ODE solutions on a convex set `I ⊆ ℝ`. -/
theorem eq_exp_smul_of_hasDerivAt_on_convex (L : E →L[ℝ] E) {I : Set ℝ} (hI : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {Y : ℝ → E} (hY : ∀ t ∈ I, HasDerivAt Y (L (Y t)) t) :
    ∀ t ∈ I, Y t = NormedSpace.exp ((t - t₀) • L) (Y t₀) := by
  let W : ℝ → E := fun t ↦ NormedSpace.exp ((t₀ - t) • L) (Y t)
  have hW : ∀ t ∈ I, HasDerivAt W 0 t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t₀ - s) • L))
        (-(NormedSpace.exp ((t₀ - t) • L) * L)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_exp_smul_const L (t₀ - t)).scomp t ((hasDerivAt_id t).const_sub t₀)
    refine (hexp.clm_apply (hY t ht)).congr_deriv ?_
    simp only [neg_apply, mul_apply_eq_comp, sub_eq_add_neg]; abel
  intro t ht
  have h0 : ‖W t - W t₀‖ ≤ 0 * ‖t - t₀‖ := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hW s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h0
  have hWt : W t = Y t₀ := by simpa [W] using h0
  calc
    Y t = NormedSpace.exp (((t - t₀) + (t₀ - t)) • L) (Y t) := by
      rw [show (t - t₀) + (t₀ - t) = 0 by ring, exp_smul_clm_zero, ContinuousLinearMap.id_apply]
    _ = NormedSpace.exp ((t - t₀) • L) (W t) := exp_smul_clm_add_apply L (t - t₀) (t₀ - t) (Y t)
    _ = NormedSpace.exp ((t - t₀) • L) (Y t₀) := by rw [hWt]

/-- Global uniqueness of first-order linear ODE solutions on `ℝ`. -/
theorem eq_exp_smul_of_hasDerivAt (L : E →L[ℝ] E) (t₀ : ℝ) {Y : ℝ → E}
    (hY : ∀ t : ℝ, HasDerivAt Y (L (Y t)) t) (t : ℝ) :
    Y t = NormedSpace.exp ((t - t₀) • L) (Y t₀) :=
  eq_exp_smul_of_hasDerivAt_on_convex L convex_univ (Set.mem_univ t₀)
    (fun s _ ↦ hY s) t (Set.mem_univ t)

end ExpFlow

/-! ### 3. Companion Equivalence, Smoothness Bootstrap, IVP Uniqueness, and Dimension -/

section CompanionEquiv

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma deriv_iteratedDeriv_of_contDiffAt {k : ℕ} {f : ℝ → 𝕜} {t : ℝ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f t) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have hf1 : ContDiffAt ℝ 1 (iteratedDeriv k f) t := by
    rw [iteratedDeriv_eq_equiv_comp]
    have hiter : ContDiffAt ℝ 1 (iteratedFDeriv ℝ k f) t :=
      hf.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + k ≤ k + 1))
    exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) 𝕜).symm.toContinuousLinearEquiv
      ).toContinuousLinearMap.contDiff.contDiffAt.comp t hiter
  rw [iteratedDeriv_succ]
  exact (hf1.differentiableAt one_ne_zero).hasDerivAt

/-- If `f` is a monic homogeneous solution on `I`, then `PaperLib.ODE.jetVec n f` solves
`Y'(t) = companionCLM n c (Y t)` at every `t ∈ I`. -/
theorem hasDerivAt_jetVec_of_isConstCoeffSolOn {n : ℕ} {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} {f : ℝ → 𝕜} (hf : IsConstCoeffSolOn n c I f) :
    ∀ t ∈ I, HasDerivAt (jetVec n f) (companionCLM n c (jetVec n f t)) t := by
  intro t ht
  rw [hasDerivAt_pi]
  intro i
  have hle : ((i : ℕ) + 1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  refine (deriv_iteratedDeriv_of_contDiffAt ((hf.1 t ht).of_le hle)).congr_deriv ?_
  by_cases hi : (i : ℕ) + 1 < n
  · rw [companionCLM_apply, companionStateMatrix_mulVec_of_lt c (jetVec n f t) hi, jetVec_apply]
  · have hieq : (i : ℕ) + 1 = n := by omega
    rw [companionCLM_apply, companionStateMatrix_mulVec_of_eq c (jetVec n f t) hieq, hieq]
    have hop := hf.2 t ht
    rw [constCoeffDiffOp_apply, Fin.sum_univ_castSucc, hlast, one_mul] at hop
    simp only [Fin.val_last, Fin.val_castSucc] at hop
    simp only [jetVec_apply]
    exact eq_neg_of_add_eq_zero_right hop

/-- Converse companion correspondence on a convex open set `I`: any curve solving
`Y'(t) = companionCLM n c (Y t)` on `I` yields a `C^∞` solution `y t = Y t ⟨0, hn⟩` on `I` with
`jetVec n y t = Y t`. -/
theorem isConstCoeffSolOn_of_hasDerivAt_companionCLM {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {Y : ℝ → Fin n → 𝕜}
    (hY : ∀ t ∈ I, HasDerivAt Y (companionCLM n c (Y t)) t) :
    let y : ℝ → 𝕜 := fun t ↦ Y t ⟨0, hn⟩
    ContDiffOn ℝ ⊤ y I ∧ IsConstCoeffSolOn n c I y ∧ ∀ t ∈ I, jetVec n y t = Y t := by
  intro y
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨fun _ h ↦ h.elim, isConstCoeffSolOn_empty n c y, fun _ h ↦ h.elim⟩
  let L : (Fin n → 𝕜) →L[ℝ] (Fin n → 𝕜) := (companionCLM n c).restrictScalars ℝ
  have hYexp := eq_exp_smul_of_hasDerivAt_on_convex L hI_conv ht₀ hY
  let Ytilde : ℝ → Fin n → 𝕜 := fun t ↦ NormedSpace.exp ((t - t₀) • L) (Y t₀)
  have hYtilde_cd : ContDiff ℝ ⊤ Ytilde :=
    (contDiff_exp_smul_clm_apply L (Y t₀)).comp (contDiff_id.sub contDiff_const)
  have hy_cd : ContDiffOn ℝ ⊤ y I :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ 𝕜) ⟨0, hn⟩).contDiff.comp
      hYtilde_cd).contDiffOn.congr fun t ht ↦ by simp [y, Ytilde, hYexp t ht]
  have hcoord : ∀ k : ℕ, ∀ hk : k < n, ∀ t ∈ I, iteratedDeriv k y t = Y t ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk t _; simp [y]
    | succ k ih =>
      intro hk t ht
      have hkeq : iteratedDeriv k y =ᶠ[𝓝 t] fun s ↦ Y s ⟨k, Nat.lt_of_succ_lt hk⟩ :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨I, hI_open.mem_nhds ht, fun s hs ↦ ih (Nat.lt_of_succ_lt hk) s hs⟩
      rw [iteratedDeriv_succ, hkeq.deriv_eq,
        ((hasDerivAt_pi.mp (hY t ht)) ⟨k, Nat.lt_of_succ_lt hk⟩).deriv, companionCLM_apply,
        companionStateMatrix_mulVec_of_lt c (Y t) hk]
  have hsol : IsConstCoeffSolOn n c I y := by
    refine ⟨fun t ht ↦ (hy_cd.contDiffAt (hI_open.mem_nhds ht)).of_le le_top, fun t ht ↦ ?_⟩
    have hn_succ : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have hpred : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have hkeq : iteratedDeriv (n - 1) y =ᶠ[𝓝 t] fun s ↦ Y s ⟨n - 1, hpred⟩ :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I, hI_open.mem_nhds ht, fun s hs ↦ hcoord (n - 1) hpred s hs⟩
    have hdn : iteratedDeriv n y t = companionCLM n c (Y t) ⟨n - 1, hpred⟩ := by
      have hsucc : iteratedDeriv ((n - 1) + 1) y t = companionCLM n c (Y t) ⟨n - 1, hpred⟩ := by
        rw [iteratedDeriv_succ, hkeq.deriv_eq]
        exact ((hasDerivAt_pi.mp (hY t ht)) ⟨n - 1, hpred⟩).deriv
      simpa only [hn_succ] using hsucc
    rw [constCoeffDiffOp_apply, Fin.sum_univ_castSucc, hlast, one_mul]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [hdn, companionCLM_apply, companionStateMatrix_mulVec_last hn]
    have hsum : ∑ j : Fin n, c j.castSucc * iteratedDeriv (j : ℕ) y t =
        ∑ j : Fin n, c j.castSucc * Y t j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hcoord (j : ℕ) j.isLt t ht]
    rw [hsum, add_neg_cancel]
  exact ⟨hy_cd, hsol, fun t ht ↦ by ext i; exact hcoord (i : ℕ) i.isLt t ht⟩

/-- Global companion correspondence on `ℝ`. -/
theorem isConstCoeffSol_of_hasDerivAt_companionCLM {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) {Y : ℝ → Fin n → 𝕜}
    (hY : ∀ t : ℝ, HasDerivAt Y (companionCLM n c (Y t)) t) :
    let y : ℝ → 𝕜 := fun t ↦ Y t ⟨0, hn⟩
    ContDiff ℝ ⊤ y ∧ IsConstCoeffSol n c y ∧ ∀ t : ℝ, jetVec n y t = Y t := by
  have h := isConstCoeffSolOn_of_hasDerivAt_companionCLM hn hlast isOpen_univ convex_univ
    (fun t _ ↦ hY t)
  exact ⟨contDiffOn_univ.mp h.1, (isConstCoeffSol_iff_on_univ n c _).mpr h.2.1,
    fun t ↦ h.2.2 t (Set.mem_univ t)⟩

/-- For `n ≥ 1` and monic `c`, the `0`-th coordinate of `exp ((t - t₀) • companionCLM n c) v`
is a global `C^∞` solution with jet vector `v` at `t₀`. -/
theorem isConstCoeffSol_exp_companionCLM {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) (t₀ : ℝ) (v : Fin n → 𝕜) :
    ContDiff ℝ ⊤ (fun t ↦
      NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩) ∧
    IsConstCoeffSol n c (fun t ↦
      NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩) ∧
    jetVec n (fun t ↦
      NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩) t₀ = v := by
  let L : (Fin n → 𝕜) →L[ℝ] (Fin n → 𝕜) := (companionCLM n c).restrictScalars ℝ
  let Y : ℝ → Fin n → 𝕜 := fun t ↦ NormedSpace.exp ((t - t₀) • L) v
  have hY : ∀ t : ℝ, HasDerivAt Y (companionCLM n c (Y t)) t := fun t ↦ by
    simpa [Y, L, Function.comp_def] using
      (hasDerivAt_exp_smul_clm L v (t - t₀)).scomp t ((hasDerivAt_id t).sub_const t₀)
  have hsol := isConstCoeffSol_of_hasDerivAt_companionCLM hn hlast hY
  exact ⟨hsol.1, hsol.2.1, by rw [hsol.2.2 t₀]; simp [Y]⟩

/-- `C^∞` smoothness bootstrap on a convex set `I ⊆ ℝ`. -/
theorem contDiffOn_of_isConstCoeffSolOn {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_conv : Convex ℝ I)
    {f : ℝ → 𝕜} (hf : IsConstCoeffSolOn n c I f) : ContDiffOn ℝ ⊤ f I := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact fun _ h ↦ h.elim
  have hflow := eq_exp_smul_of_hasDerivAt_on_convex ((companionCLM n c).restrictScalars ℝ)
    hI_conv ht₀ (hasDerivAt_jetVec_of_isConstCoeffSolOn hlast hf)
  refine (isConstCoeffSol_exp_companionCLM hn hlast t₀ (jetVec n f t₀)).1.contDiffOn.congr
    fun t ht ↦ by simpa [jetVec_apply] using congrFun (hflow t ht) ⟨0, hn⟩

/-- Global `C^∞` smoothness bootstrap on `ℝ`. -/
theorem contDiff_of_isConstCoeffSol {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {f : ℝ → 𝕜} (hf : IsConstCoeffSol n c f) : ContDiff ℝ ⊤ f :=
  contDiffOn_univ.mp <|
    contDiffOn_of_isConstCoeffSolOn hn hlast convex_univ (hf.on Set.univ)

/-- Initial-value uniqueness on a convex set `I ⊆ ℝ`. -/
theorem eqOn_of_isConstCoeffSolOn_of_jetVec_eq {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_conv : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    {f g : ℝ → 𝕜} (hf : IsConstCoeffSolOn n c I f) (hg : IsConstCoeffSolOn n c I g)
    (hinit : jetVec n f t₀ = jetVec n g t₀) : Set.EqOn f g I := by
  let L : (Fin n → 𝕜) →L[ℝ] (Fin n → 𝕜) := (companionCLM n c).restrictScalars ℝ
  have hf_flow := eq_exp_smul_of_hasDerivAt_on_convex L hI_conv ht₀
    (hasDerivAt_jetVec_of_isConstCoeffSolOn hlast hf)
  have hg_flow := eq_exp_smul_of_hasDerivAt_on_convex L hI_conv ht₀
    (hasDerivAt_jetVec_of_isConstCoeffSolOn hlast hg)
  intro t ht
  have hjet : jetVec n f t = jetVec n g t := by rw [hf_flow t ht, hg_flow t ht, hinit]
  simpa [jetVec_apply] using congrFun hjet ⟨0, hn⟩

/-- Existence and uniqueness of initial-value problems on a nonempty open convex set `I ⊆ ℝ`. -/
theorem existsUnique_isConstCoeffSolOn {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (v : Fin n → 𝕜) :
    ∃! y : I → 𝕜, y ∈ constCoeffSolSpaceOn n c I ∧
      ∀ i : Fin n, iteratedDerivOn I (i : ℕ) y t₀ = v i := by
  let f : ℝ → 𝕜 := fun t ↦
    NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩
  have hf := isConstCoeffSol_exp_companionCLM hn hlast t₀ v
  refine ⟨I.domRestrict f,
    ⟨(mem_constCoeffSolSpaceOn_restrict_iff n c hI_open f).mpr (hf.2.1.on I),
      fun i ↦ by rw [iteratedDerivOn_restrict hI_open (i : ℕ) f ht₀]; exact congrFun hf.2.2 i⟩, ?_⟩
  rintro y ⟨hy_mem, hy_init⟩
  have hjet : jetVec n (extZero I y) t₀ = jetVec n (extZero I (I.domRestrict f)) t₀ := by
    ext i; rw [jetVec_apply, ← iteratedDerivOn_def, hy_init i, jetVec_apply, ← iteratedDerivOn_def,
      iteratedDerivOn_restrict hI_open (i : ℕ) f ht₀]; exact (congrFun hf.2.2 i).symm
  have heq := eqOn_of_isConstCoeffSolOn_of_jetVec_eq hn hlast hI_conv ht₀
    ((mem_constCoeffSolSpaceOn_iff n c I y).mp hy_mem)
    ((mem_constCoeffSolSpaceOn_iff n c I (I.domRestrict f)).mp
      ((mem_constCoeffSolSpaceOn_restrict_iff n c hI_open f).mpr (hf.2.1.on I))) hjet
  ext ⟨t, ht⟩; simpa [extZero_apply_mem _ ht] using heq ht

/-- Existence and uniqueness of global initial-value problems on `ℝ`. -/
theorem existsUnique_isConstCoeffSol {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) (t₀ : ℝ) (v : Fin n → 𝕜) :
    ∃! g : ℝ → 𝕜, g ∈ constCoeffSolSpace n c ∧
      ∀ i : Fin n, iteratedDeriv (i : ℕ) g t₀ = v i := by
  let f : ℝ → 𝕜 := fun t ↦
    NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩
  have hf := isConstCoeffSol_exp_companionCLM hn hlast t₀ v
  refine ⟨f, ⟨hf.2.1, fun i ↦ congrFun hf.2.2 i⟩, ?_⟩
  rintro g ⟨hg_mem, hg_init⟩
  have heq := eqOn_of_isConstCoeffSolOn_of_jetVec_eq hn hlast convex_univ (Set.mem_univ t₀)
    (hg_mem.on Set.univ) (hf.2.1.on Set.univ) (by
      ext i; simp only [jetVec_apply, hg_init i]; exact (congrFun hf.2.2 i).symm)
  ext t; exact heq (Set.mem_univ t)

/-- Jet evaluation isomorphism `constCoeffSolSpaceOn n c I ≃ₗ[𝕜] (Fin n → 𝕜)` at `t₀ ∈ I`. -/
noncomputable def constCoeffSolJetEquiv {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) : constCoeffSolSpaceOn n c I ≃ₗ[𝕜] (Fin n → 𝕜) where
  toFun y := jetVec n (extZero I (y : I → 𝕜)) t₀
  invFun v := ⟨I.domRestrict (fun t ↦
      NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩),
    (mem_constCoeffSolSpaceOn_restrict_iff n c hI_open _).mpr
      ((isConstCoeffSol_exp_companionCLM hn hlast t₀ v).2.1.on I)⟩
  map_add' y₁ y₂ := by
    simp only [Submodule.coe_add, extZero_add]
    exact jetVec_add ((y₁.property.1 t₀ ht₀).of_le (by exact_mod_cast Nat.sub_le n 1))
      ((y₂.property.1 t₀ ht₀).of_le (by exact_mod_cast Nat.sub_le n 1))
  map_smul' a y := by
    simp only [SetLike.val_smul, extZero_smul, RingHom.id_apply]
    exact jetVec_smul n a (extZero I (y : I → 𝕜)) t₀
  left_inv y := by
    ext ⟨t, ht⟩
    let f : ℝ → 𝕜 := fun s ↦ NormedSpace.exp ((s - t₀) • (companionCLM n c).restrictScalars ℝ)
      (jetVec n (extZero I (y : I → 𝕜)) t₀) ⟨0, hn⟩
    have hf := isConstCoeffSol_exp_companionCLM hn hlast t₀ (jetVec n (extZero I (y : I → 𝕜)) t₀)
    have hjet :
        jetVec n (extZero I (I.domRestrict f)) t₀ = jetVec n (extZero I (y : I → 𝕜)) t₀ := by
      rw [jetVec_congr_nhds n (extZero_restrict_eventuallyEq hI_open f ht₀)]; exact hf.2.2
    have heq := eqOn_of_isConstCoeffSolOn_of_jetVec_eq hn hlast hI_conv ht₀
      ((mem_constCoeffSolSpaceOn_iff n c I _).mp
        ((mem_constCoeffSolSpaceOn_restrict_iff n c hI_open f).mpr (hf.2.1.on I))) y.property hjet
    simpa [f, extZero_apply_mem _ ht] using heq ht
  right_inv v := by
    dsimp only; let f : ℝ → 𝕜 := fun s ↦
      NormedSpace.exp ((s - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩
    rw [jetVec_congr_nhds n (extZero_restrict_eventuallyEq hI_open f ht₀)]
    exact (isConstCoeffSol_exp_companionCLM hn hlast t₀ v).2.2

/-- Forward evaluation formula for `PaperLib.ODE.constCoeffSolJetEquiv`. -/
@[simp, grind =]
theorem constCoeffSolJetEquiv_apply {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (y : constCoeffSolSpaceOn n c I) :
    constCoeffSolJetEquiv hn hlast hI_open hI_conv t₀ ht₀ y =
      jetVec n (extZero I (y : I → 𝕜)) t₀ := by rfl

/-- Coordinate evaluation of `PaperLib.ODE.constCoeffSolJetEquiv` via
`PaperLib.ODE.iteratedDerivOn`. -/
theorem constCoeffSolJetEquiv_apply_coord {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (y : constCoeffSolSpaceOn n c I) (i : Fin n) :
    constCoeffSolJetEquiv hn hlast hI_open hI_conv t₀ ht₀ y i =
      iteratedDerivOn I (i : ℕ) (y : I → 𝕜) t₀ := by
  rw [constCoeffSolJetEquiv_apply, jetVec_apply, ← iteratedDerivOn_def]

/-- Inverse evaluation formula for `PaperLib.ODE.constCoeffSolJetEquiv`. -/
@[simp]
theorem constCoeffSolJetEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (v : Fin n → 𝕜) :
    ((constCoeffSolJetEquiv hn hlast hI_open hI_conv t₀ ht₀).symm v : I → 𝕜) = I.domRestrict
      (fun t ↦ NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩) := by
  rfl

/-- Global jet evaluation isomorphism `constCoeffSolSpace n c ≃ₗ[𝕜] (Fin n → 𝕜)` at `t₀ : ℝ`. -/
noncomputable def constCoeffSolJetEquivUniv {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) (t₀ : ℝ) : constCoeffSolSpace n c ≃ₗ[𝕜] (Fin n → 𝕜) where
  toFun f := jetVec n (f : ℝ → 𝕜) t₀
  invFun v := ⟨fun t ↦ NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩,
    (isConstCoeffSol_exp_companionCLM hn hlast t₀ v).2.1⟩
  map_add' f₁ f₂ := by
    simp only [Submodule.coe_add]
    exact jetVec_add ((f₁.property.1.contDiffAt).of_le (by exact_mod_cast Nat.sub_le n 1))
      ((f₂.property.1.contDiffAt).of_le (by exact_mod_cast Nat.sub_le n 1))
  map_smul' a f := by
    simp only [SetLike.val_smul, RingHom.id_apply]; exact jetVec_smul n a (f : ℝ → 𝕜) t₀
  left_inv f := by
    ext t; have hg := isConstCoeffSol_exp_companionCLM hn hlast t₀ (jetVec n (f : ℝ → 𝕜) t₀)
    exact eqOn_of_isConstCoeffSolOn_of_jetVec_eq hn hlast convex_univ (Set.mem_univ t₀)
      (hg.2.1.on Set.univ) (f.property.on Set.univ) hg.2.2 (Set.mem_univ t)
  right_inv v := (isConstCoeffSol_exp_companionCLM hn hlast t₀ v).2.2

/-- Forward evaluation formula for `PaperLib.ODE.constCoeffSolJetEquivUniv`. -/
@[simp, grind =]
theorem constCoeffSolJetEquivUniv_apply {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) (t₀ : ℝ) (f : constCoeffSolSpace n c) :
    constCoeffSolJetEquivUniv hn hlast t₀ f = jetVec n (f : ℝ → 𝕜) t₀ := by rfl

/-- Coordinate evaluation of `PaperLib.ODE.constCoeffSolJetEquivUniv`. -/
theorem constCoeffSolJetEquivUniv_apply_coord {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) (t₀ : ℝ) (f : constCoeffSolSpace n c) (i : Fin n) :
    constCoeffSolJetEquivUniv hn hlast t₀ f i = iteratedDeriv (i : ℕ) (f : ℝ → 𝕜) t₀ := by rfl

/-- Inverse evaluation formula for `PaperLib.ODE.constCoeffSolJetEquivUniv`. -/
@[simp]
theorem constCoeffSolJetEquivUniv_symm_apply {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) (t₀ : ℝ) (v : Fin n → 𝕜) :
    ((constCoeffSolJetEquivUniv hn hlast t₀).symm v : ℝ → 𝕜) = fun t ↦
      NormedSpace.exp ((t - t₀) • (companionCLM n c).restrictScalars ℝ) v ⟨0, hn⟩ := by rfl

/-- Dimension formula on any nonempty open convex set `I ⊆ ℝ`. -/
theorem finrank_constCoeffSolSpaceOn {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : Module.finrank 𝕜 (constCoeffSolSpaceOn n c I) = n := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  rw [(constCoeffSolJetEquiv hn hlast hI_open hI_conv t₀ ht₀).finrank_eq, Module.finrank_fin_fun]

/-- Dimension formula for the global homogeneous solution space on `ℝ`. -/
theorem finrank_constCoeffSolSpace {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) : Module.finrank 𝕜 (constCoeffSolSpace n c) = n := by
  rw [(constCoeffSolJetEquivUniv hn hlast 0).finrank_eq, Module.finrank_fin_fun]

/-- Finite-dimensionality of `PaperLib.ODE.constCoeffSolSpaceOn n c I` on a nonempty open convex
set. -/
theorem finiteDimensional_constCoeffSolSpaceOn {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : FiniteDimensional 𝕜 (constCoeffSolSpaceOn n c I) := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  exact (constCoeffSolJetEquiv hn hlast hI_open hI_conv t₀ ht₀).symm.finiteDimensional

/-- Finite-dimensionality of `PaperLib.ODE.constCoeffSolSpace n c`. -/
theorem finiteDimensional_constCoeffSolSpace {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) : FiniteDimensional 𝕜 (constCoeffSolSpace n c) :=
  (constCoeffSolJetEquivUniv hn hlast 0).symm.finiteDimensional

/-- The canonical restriction isomorphism `constCoeffSolSpace n c ≃ₗ[𝕜] constCoeffSolSpaceOn n c I`
for a nonempty open convex subset `I ⊆ ℝ`. -/
noncomputable def constCoeffSolRestrictEquiv {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : constCoeffSolSpace n c ≃ₗ[𝕜] constCoeffSolSpaceOn n c I :=
  LinearEquiv.ofBijective
    { toFun := fun f ↦ ⟨I.domRestrict (f : ℝ → 𝕜),
        (mem_constCoeffSolSpaceOn_restrict_iff n c hI_open (f : ℝ → 𝕜)).mpr (f.property.on I)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by
      obtain ⟨t₀, ht₀⟩ := hI_ne
      let res : constCoeffSolSpace n c →ₗ[𝕜] constCoeffSolSpaceOn n c I :=
        { toFun := fun f ↦ ⟨I.domRestrict (f : ℝ → 𝕜),
            (mem_constCoeffSolSpaceOn_restrict_iff n c hI_open (f : ℝ → 𝕜)).mpr (f.property.on I)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hcomp : (⇑(constCoeffSolJetEquiv hn hlast hI_open hI_conv t₀ ht₀) ∘ ⇑res) =
          ⇑(constCoeffSolJetEquivUniv hn hlast t₀) := by
        ext f i
        simp only [Function.comp_apply, constCoeffSolJetEquiv_apply,
          constCoeffSolJetEquivUniv_apply]
        change jetVec n (extZero I (I.domRestrict (f : ℝ → 𝕜))) t₀ i = jetVec n (f : ℝ → 𝕜) t₀ i
        rw [jetVec_congr_nhds n (extZero_restrict_eventuallyEq hI_open (f : ℝ → 𝕜) ht₀)]
      exact (Function.Bijective.of_comp_iff'
        (constCoeffSolJetEquiv hn hlast hI_open hI_conv t₀ ht₀).bijective res).mp
        (hcomp ▸ (constCoeffSolJetEquivUniv hn hlast t₀).bijective))

/-- Forward evaluation formula for `PaperLib.ODE.constCoeffSolRestrictEquiv`. -/
@[simp]
theorem constCoeffSolRestrictEquiv_apply {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (f : constCoeffSolSpace n c) :
    (constCoeffSolRestrictEquiv hn hlast hI_open hI_conv hI_ne f : I → 𝕜) =
      I.domRestrict (f : ℝ → 𝕜) := by rfl

/-- Inverse evaluation on `I` for `PaperLib.ODE.constCoeffSolRestrictEquiv`. -/
theorem constCoeffSolRestrictEquiv_symm_apply_mem {n : ℕ} (hn : 1 ≤ n) {c : Fin (n + 1) → 𝕜}
    (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (y : constCoeffSolSpaceOn n c I) {t : ℝ} (ht : t ∈ I) :
    ((constCoeffSolRestrictEquiv hn hlast hI_open hI_conv hI_ne).symm y : ℝ → 𝕜) t =
      (y : I → 𝕜) ⟨t, ht⟩ := by
  have h := congrFun (congrArg Subtype.val
    ((constCoeffSolRestrictEquiv hn hlast hI_open hI_conv hI_ne).apply_symm_apply y)) ⟨t, ht⟩
  simpa only [constCoeffSolRestrictEquiv_apply, Set.domRestrict_apply] using h

end CompanionEquiv

/-! ### 4. Characteristic Solutions and Canonical Witnesses -/

section CharacteristicSolution

/-- The **characteristic solution** `ω_c : ℝ → 𝕜`, defined for `n ≥ 1` as the `0`-th coordinate of
`NormedSpace.exp (t • (companionCLM n c).restrictScalars ℝ) (Pi.single ⟨n - 1, _⟩ 1)` and `0` when
`n = 0`. -/
noncomputable def characteristicSol {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜)
    (t : ℝ) : 𝕜 :=
  if h : 0 < n then
    (NormedSpace.exp (t • (companionCLM n c).restrictScalars ℝ)
      (Pi.single ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ (1 : 𝕜))) ⟨0, h⟩
  else 0

/-- Explicit defining formula for `PaperLib.ODE.characteristicSol`. -/
theorem characteristicSol_def {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    characteristicSol n c = fun t ↦
      if h : 0 < n then
        (NormedSpace.exp (t • (companionCLM n c).restrictScalars ℝ)
          (Pi.single ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ (1 : 𝕜))) ⟨0, h⟩
      else 0 := by rfl

/-- Evaluation formula for `PaperLib.ODE.characteristicSol` when `1 ≤ n`. -/
theorem characteristicSol_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n + 1) → 𝕜) (t : ℝ) :
    characteristicSol n c t =
      (NormedSpace.exp (t • (companionCLM n c).restrictScalars ℝ)
        (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : 𝕜))) ⟨0, hn⟩ := by
  rw [characteristicSol_def]; dsimp only; exact dite_eq_left (show 0 < n from hn)

/-- Order-zero specialization of `PaperLib.ODE.characteristicSol`. -/
@[simp]
theorem characteristicSol_zero_order {𝕜 : Type*} [RCLike 𝕜] (c : Fin 1 → 𝕜) (t : ℝ) :
    characteristicSol 0 c t = 0 := by simp [characteristicSol_def]

/-- Infinite smoothness of `PaperLib.ODE.characteristicSol`. -/
theorem contDiff_characteristicSol {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → 𝕜) :
    ContDiff ℝ ⊤ (characteristicSol n c) := by
  by_cases hn : 0 < n
  · rw [show characteristicSol n c = fun t ↦
        (NormedSpace.exp (t • (companionCLM n c).restrictScalars ℝ)
          (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : 𝕜))) ⟨0, hn⟩ from
        funext (characteristicSol_apply hn c)]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ 𝕜) ⟨0, hn⟩).contDiff.comp
      (contDiff_exp_smul_clm_apply _ _)
  · have h0 : n = 0 := by omega
    subst h0; rw [show characteristicSol 0 c = 0 from funext (characteristicSol_zero_order c)]
    exact contDiff_const

/-- For `1 ≤ n` and monic `c`, `PaperLib.ODE.characteristicSol n c` is a global homogeneous
solution. -/
theorem isConstCoeffSol_characteristicSol {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) :
    IsConstCoeffSol n c (characteristicSol n c) := by
  rw [show characteristicSol n c = fun t ↦ NormedSpace.exp ((t - 0) • (companionCLM n
      c).restrictScalars ℝ) (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : 𝕜)) ⟨0, hn⟩ from
    funext fun t ↦ by rw [characteristicSol_apply hn, sub_zero]]
  exact (isConstCoeffSol_exp_companionCLM hn hlast 0 _).2.1

/-- For `1 ≤ n` and monic `c`, `PaperLib.ODE.characteristicSol n c` solves `D_c = 0` on any
`I ⊆ ℝ`. -/
theorem isConstCoeffSolOn_characteristicSol {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) (I : Set ℝ) :
    IsConstCoeffSolOn n c I (characteristicSol n c) :=
  (isConstCoeffSol_characteristicSol hn hlast).on I

/-- Initial derivatives of `PaperLib.ODE.characteristicSol n c` at `0`:
`ω_c^{(ℓ)}(0) = δ_{ℓ, n - 1}` for `0 ≤ ℓ < n`. -/
theorem iteratedDeriv_characteristicSol_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) {ℓ : ℕ} (hℓ : ℓ < n) :
    iteratedDeriv ℓ (characteristicSol n c) 0 = if ℓ = n - 1 then 1 else 0 := by
  have hfn : characteristicSol n c = fun t ↦ NormedSpace.exp ((t - 0) • (companionCLM n
      c).restrictScalars ℝ) (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : 𝕜)) ⟨0, hn⟩ :=
    funext fun t ↦ by rw [characteristicSol_apply hn, sub_zero]
  have hjet := (isConstCoeffSol_exp_companionCLM hn hlast 0
    (Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : 𝕜))).2.2
  rw [← hfn] at hjet
  have hcoord := congrFun hjet ⟨ℓ, hℓ⟩
  rw [jetVec_apply] at hcoord; rw [hcoord, Pi.single_apply]
  by_cases h : ℓ = n - 1 <;> simp [h]

/-- Global uniqueness characterization of `PaperLib.ODE.characteristicSol`. -/
theorem characteristicSol_unique {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) {f : ℝ → 𝕜} (hf : IsConstCoeffSol n c f)
    (hinit : ∀ ℓ : ℕ, ℓ < n → iteratedDeriv ℓ f 0 = if ℓ = n - 1 then 1 else 0) :
    f = characteristicSol n c :=
  funext fun t ↦ eqOn_of_isConstCoeffSolOn_of_jetVec_eq hn hlast convex_univ (Set.mem_univ (0 : ℝ))
    (hf.on Set.univ) (isConstCoeffSolOn_characteristicSol hn hlast Set.univ) (by
      ext i; rw [jetVec_apply, jetVec_apply, hinit (i : ℕ) i.isLt,
        iteratedDeriv_characteristicSol_zero hn hlast i.isLt]) (Set.mem_univ t)

/-- Local uniqueness characterization of `PaperLib.ODE.characteristicSol` on convex `I ⊆ ℝ` with
`0 ∈ I`. -/
theorem characteristicSol_eqOn_of_isConstCoeffSolOn {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (n + 1) → 𝕜} (hlast : c (Fin.last n) = 1) {I : Set ℝ} (hI_conv : Convex ℝ I)
    (h0 : (0 : ℝ) ∈ I) {f : ℝ → 𝕜} (hf : IsConstCoeffSolOn n c I f)
    (hinit : ∀ ℓ : ℕ, ℓ < n → iteratedDeriv ℓ f 0 = if ℓ = n - 1 then 1 else 0) :
    Set.EqOn f (characteristicSol n c) I :=
  eqOn_of_isConstCoeffSolOn_of_jetVec_eq hn hlast hI_conv h0 hf
    (isConstCoeffSolOn_characteristicSol hn hlast I) (by
      ext i; rw [jetVec_apply, jetVec_apply, hinit (i : ℕ) i.isLt,
        iteratedDeriv_characteristicSol_zero hn hlast i.isLt])

/-- Compatibility of `PaperLib.ODE.characteristicSol` with `RCLike.ofReal`. -/
theorem characteristicSol_map_ofReal {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (c : Fin (n + 1) → ℝ)
    (t : ℝ) : (RCLike.ofReal (characteristicSol n c t) : 𝕜) =
      characteristicSol n (fun k ↦ (c k : 𝕜)) t := by
  by_cases hn : 0 < n
  · let Lℝ := (companionCLM n c).restrictScalars ℝ
    let L𝕜 := (companionCLM n (fun k ↦ (c k : 𝕜))).restrictScalars ℝ
    let ι : (Fin n → ℝ) →L[ℝ] (Fin n → 𝕜) := ContinuousLinearMap.pi fun i ↦
      RCLike.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
    let vℝ : Fin n → ℝ := Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1
    let v𝕜 : Fin n → 𝕜 := Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1
    let Yℝ : ℝ → Fin n → ℝ := fun s ↦ NormedSpace.exp (s • Lℝ) vℝ
    have hY𝕜 : ∀ s : ℝ, HasDerivAt (fun r ↦ ι (Yℝ r)) (L𝕜 (ι (Yℝ s))) s := fun s ↦ by
      refine (ι.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_clm Lℝ vℝ s)).congr_deriv ?_
      ext i; dsimp only [L𝕜, Lℝ]
      simp only [ContinuousLinearMap.coe_restrictScalars', ι, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, RCLike.ofRealCLM_apply, ContinuousLinearMap.proj_apply]
      exact (congrFun (companionCLM_ofReal (𝕜 := 𝕜) n c (Yℝ s)) i).symm
    have huniq := eq_exp_smul_of_hasDerivAt L𝕜 0 hY𝕜 t
    have hinit : ι (Yℝ 0) = v𝕜 := by
      ext i; simp only [Yℝ, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, ι,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, RCLike.ofRealCLM_apply,
        ContinuousLinearMap.proj_apply, vℝ, v𝕜, Pi.single_apply]; split_ifs <;> simp
    rw [hinit, sub_zero] at huniq
    have h0 := congrFun huniq ⟨0, hn⟩
    simp only [ι, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      RCLike.ofRealCLM_apply, ContinuousLinearMap.proj_apply, Yℝ] at h0
    rw [characteristicSol_apply hn c t, characteristicSol_apply hn _ t]; exact h0
  · have h0 : n = 0 := by omega
    subst h0; simp

/-- Reality preservation for `PaperLib.ODE.characteristicSol` from `ℝ` to `ℂ`. -/
theorem characteristicSol_ofReal (n : ℕ) (c : Fin (n + 1) → ℝ) (t : ℝ) :
    ((characteristicSol n c t : ℝ) : ℂ) = characteristicSol n (fun k ↦ (c k : ℂ)) t :=
  characteristicSol_map_ofReal n c t

/-- Real part of the complexified characteristic solution of a real coefficient tuple. -/
theorem characteristicSol_re_ofReal (n : ℕ) (c : Fin (n + 1) → ℝ) (t : ℝ) :
    (characteristicSol n (fun k ↦ (c k : ℂ)) t).re = characteristicSol n c t := by
  rw [← characteristicSol_ofReal]; simp

/-- Imaginary part of the complexified characteristic solution of a real coefficient tuple. -/
theorem characteristicSol_im_ofReal (n : ℕ) (c : Fin (n + 1) → ℝ) (t : ℝ) :
    (characteristicSol n (fun k ↦ (c k : ℂ)) t).im = 0 := by rw [← characteristicSol_ofReal]; simp

/-! #### Canonical Low-Order Characteristic Solution Witnesses -/

private lemma isConstCoeffSol_real_of_contDiff {n : ℕ} (c : Fin (n + 1) → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hop : ∀ t : ℝ, constCoeffDiffOp n c f t = 0) :
    IsConstCoeffSol n c f := ⟨hf.of_le le_top, hop⟩

private lemma iteratedDeriv_real_three_hyperbolic (t : ℝ) :
    iteratedDeriv 0 (fun s : ℝ ↦ Real.cosh s - 1) t = Real.cosh t - 1 ∧
    iteratedDeriv 1 (fun s : ℝ ↦ Real.cosh s - 1) t = Real.sinh t ∧
    iteratedDeriv 2 (fun s : ℝ ↦ Real.cosh s - 1) t = Real.cosh t ∧
    iteratedDeriv 3 (fun s : ℝ ↦ Real.cosh s - 1) t = Real.sinh t := by
  have h1 : deriv (fun s : ℝ ↦ Real.cosh s - 1) = Real.sinh :=
    funext fun s ↦ ((Real.hasDerivAt_cosh s).sub_const 1).deriv
  refine ⟨rfl, by rw [iteratedDeriv_one, h1],
    by rw [iteratedDeriv_succ, iteratedDeriv_one, h1, Real.deriv_sinh],
    by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, Real.deriv_sinh,
      Real.deriv_cosh]⟩

private lemma iteratedDeriv_real_three_trig (t : ℝ) :
    iteratedDeriv 0 (fun s : ℝ ↦ 1 - Real.cos s) t = 1 - Real.cos t ∧
    iteratedDeriv 1 (fun s : ℝ ↦ 1 - Real.cos s) t = Real.sin t ∧
    iteratedDeriv 2 (fun s : ℝ ↦ 1 - Real.cos s) t = Real.cos t ∧
    iteratedDeriv 3 (fun s : ℝ ↦ 1 - Real.cos s) t = -Real.sin t := by
  have h1 : deriv (fun s : ℝ ↦ 1 - Real.cos s) = Real.sin := funext fun s ↦ by simp
  have h3 : deriv Real.cos = -Real.sin := funext fun s ↦ (Real.hasDerivAt_cos s).deriv
  refine ⟨rfl, by rw [iteratedDeriv_one, h1],
    by rw [iteratedDeriv_succ, iteratedDeriv_one, h1, Real.deriv_sin],
    by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, Real.deriv_sin, h3,
      Pi.neg_apply]⟩

private lemma iteratedDeriv_real_four_hyperbolicTrig (t : ℝ) :
    iteratedDeriv 0 (fun s : ℝ ↦ (Real.sinh s - Real.sin s) / 2) t =
      (Real.sinh t - Real.sin t) / 2 ∧
    iteratedDeriv 1 (fun s : ℝ ↦ (Real.sinh s - Real.sin s) / 2) t =
      (Real.cosh t - Real.cos t) / 2 ∧
    iteratedDeriv 2 (fun s : ℝ ↦ (Real.sinh s - Real.sin s) / 2) t =
      (Real.sinh t + Real.sin t) / 2 ∧
    iteratedDeriv 3 (fun s : ℝ ↦ (Real.sinh s - Real.sin s) / 2) t =
      (Real.cosh t + Real.cos t) / 2 ∧
    iteratedDeriv 4 (fun s : ℝ ↦ (Real.sinh s - Real.sin s) / 2) t =
      (Real.sinh t - Real.sin t) / 2 := by
  have hfun : (fun s : ℝ ↦ (Real.sinh s - Real.sin s) / 2) = (2⁻¹ : ℝ) • (Real.sinh - Real.sin) :=
    funext fun s ↦ by simp [div_eq_inv_mul]
  have hid (k : ℕ) : iteratedDeriv k (fun s : ℝ ↦ (Real.sinh s - Real.sin s) / 2) t =
      (iteratedDeriv k Real.sinh t - iteratedDeriv k Real.sin t) / 2 := by
    rw [hfun, iteratedDeriv_const_smul_field,
      iteratedDeriv_sub Real.contDiff_sinh.contDiffAt Real.contDiff_sin.contDiffAt,
      smul_eq_mul, div_eq_inv_mul]
  refine ⟨rfl, by rw [hid 1, iteratedDeriv_one, iteratedDeriv_one, Real.deriv_sinh, Real.deriv_sin],
    ?_, ?_, ?_⟩
  · rw [hid 2, show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sinh 1,
      Real.iteratedDeriv_even_sin 1]; simp [sub_neg_eq_add]
  · rw [hid 3, show (3 : ℕ) = 2 * 1 + 1 by rfl, Real.iteratedDeriv_odd_sinh 1,
      Real.iteratedDeriv_odd_sin 1]; simp [sub_neg_eq_add]
  · rw [hid 4, show (4 : ℕ) = 2 * 2 by rfl, Real.iteratedDeriv_even_sinh 2,
      Real.iteratedDeriv_even_sin 2]; simp

/-- Canonical order-2 hyperbolic characteristic solution over `ℝ` (`y'' - y = 0`). -/
theorem characteristicSol_hyperbolic (t : ℝ) : characteristicSol 2 ![-1, 0, 1] t = Real.sinh t := by
  have heq : Real.sinh = characteristicSol 2 ![-1, 0, 1] := by
    refine characteristicSol_unique (by decide) rfl
      (isConstCoeffSol_real_of_contDiff _ Real.contDiff_sinh fun s ↦ ?_) fun ℓ hℓ ↦ ?_
    · rw [constCoeffDiffOp_apply, Fin.sum_univ_three]
      simp [show iteratedDeriv 2 Real.sinh s = Real.sinh s by
        rw [show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sinh 1]]
    · interval_cases ℓ <;> simp [iteratedDeriv_one, Real.deriv_sinh]
  exact (congrFun heq t).symm

/-- Canonical order-2 hyperbolic characteristic solution over `ℂ`. -/
theorem characteristicSol_hyperbolic_complex (t : ℝ) :
    characteristicSol 2 ![-1, 0, (1 : ℂ)] t = Complex.sinh t := by
  rw [show (![-1, 0, (1 : ℂ)] : Fin 3 → ℂ) = fun k ↦ ((![-1, 0, (1 : ℝ)] k : ℝ) : ℂ) by
    ext k; fin_cases k <;> simp, ← characteristicSol_ofReal, characteristicSol_hyperbolic,
    Complex.ofReal_sinh]

/-- Canonical order-2 trigonometric characteristic solution over `ℝ` (`y'' + y = 0`). -/
theorem characteristicSol_trig (t : ℝ) : characteristicSol 2 ![1, 0, 1] t = Real.sin t := by
  have heq : Real.sin = characteristicSol 2 ![1, 0, 1] := by
    refine characteristicSol_unique (by decide) rfl
      (isConstCoeffSol_real_of_contDiff _ Real.contDiff_sin fun s ↦ ?_) fun ℓ hℓ ↦ ?_
    · rw [constCoeffDiffOp_apply, Fin.sum_univ_three]
      simp [show iteratedDeriv 2 Real.sin s = -Real.sin s by
        rw [show (2 : ℕ) = 2 * 1 by rfl, Real.iteratedDeriv_even_sin 1]; simp]
    · interval_cases ℓ <;> simp [iteratedDeriv_one, Real.deriv_sin]
  exact (congrFun heq t).symm

/-- Canonical order-2 trigonometric characteristic solution over `ℂ`. -/
theorem characteristicSol_trig_complex (t : ℝ) :
    characteristicSol 2 ![1, 0, (1 : ℂ)] t = Complex.sin t := by
  rw [show (![1, 0, (1 : ℂ)] : Fin 3 → ℂ) = fun k ↦ ((![1, 0, (1 : ℝ)] k : ℝ) : ℂ) by
    ext k; fin_cases k <;> simp, ← characteristicSol_ofReal, characteristicSol_trig,
    Complex.ofReal_sin]

/-- Canonical order-`n` pure-derivative characteristic solution over `ℝ` (`y^{(n)} = 0`). -/
theorem characteristicSol_pureDeriv {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    characteristicSol n (fun k ↦ if k = Fin.last n then (1 : ℝ) else 0) t =
      t ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  let c : Fin (n + 1) → ℝ := fun k ↦ if k = Fin.last n then 1 else 0
  let f : ℝ → ℝ := fun s ↦ s ^ (n - 1) / ((n - 1).factorial : ℝ)
  have hlast : c (Fin.last n) = 1 := by simp [c]
  have hsmul : f = (((n - 1).factorial : ℝ)⁻¹) • (fun s : ℝ ↦ s ^ (n - 1)) :=
    funext fun s ↦ by simp [f, div_eq_inv_mul]
  have heq : f = characteristicSol n c := by
    refine characteristicSol_unique hn hlast
      (isConstCoeffSol_real_of_contDiff c ((contDiff_id.pow (n - 1)).div_const _) fun s ↦ ?_)
      fun ℓ hℓ ↦ ?_
    · rw [constCoeffDiffOp_apply, Fin.sum_univ_castSucc]; simp only [Fin.val_last, Fin.val_castSucc]
      have h0 : ∑ j : Fin n, c j.castSucc * iteratedDeriv (j : ℕ) f s = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [c, Fin.castSucc_ne_last]
      rw [h0, zero_add, hlast, one_mul, hsmul, iteratedDeriv_const_smul_field, iteratedDeriv_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.sub_lt hn Nat.one_pos)]; simp
    · rw [hsmul, iteratedDeriv_const_smul_field, iteratedDeriv_fun_pow_zero, smul_eq_mul]
      have hfac : ((n - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
      split_ifs with h <;> simp [inv_mul_cancel₀ hfac]
  exact (congrFun heq t).symm

/-- Canonical order-`n` pure-derivative characteristic solution over `ℂ`. -/
theorem characteristicSol_pureDeriv_complex {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    characteristicSol n (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) t =
      (t : ℂ) ^ (n - 1) / ((n - 1).factorial : ℂ) := by
  have hc : (fun k ↦ if k = Fin.last n then (1 : ℂ) else 0) =
      fun k ↦ ((if k = Fin.last n then (1 : ℝ) else 0 : ℝ) : ℂ) := by ext k; split_ifs <;> simp
  rw [hc, ← characteristicSol_ofReal, characteristicSol_pureDeriv hn]; push_cast; rfl

/-- Canonical order-3 hyperbolic characteristic solution over `ℝ` (`y''' - y' = 0`). -/
theorem characteristicSol_three_hyperbolic (t : ℝ) :
    characteristicSol 3 ![0, -1, 0, 1] t = Real.cosh t - 1 := by
  have heq : (fun s : ℝ ↦ Real.cosh s - 1) = characteristicSol 3 ![0, -1, 0, 1] := by
    refine characteristicSol_unique (by decide) rfl
      (isConstCoeffSol_real_of_contDiff _ (Real.contDiff_cosh.sub contDiff_const) fun s ↦ ?_)
      fun ℓ hℓ ↦ ?_
    · obtain ⟨_, h1, _, h3⟩ := iteratedDeriv_real_three_hyperbolic s
      rw [constCoeffDiffOp_apply, Fin.sum_univ_four]; simp [h1, h3]
    · obtain ⟨h0, h1, h2, _⟩ := iteratedDeriv_real_three_hyperbolic 0
      interval_cases ℓ <;> simp [h0, h1, h2]
  exact (congrFun heq t).symm

/-- Canonical order-3 hyperbolic characteristic solution over `ℂ`. -/
theorem characteristicSol_three_hyperbolic_complex (t : ℝ) :
    characteristicSol 3 ![0, -1, 0, (1 : ℂ)] t = Complex.cosh t - 1 := by
  rw [show (![0, -1, 0, (1 : ℂ)] : Fin 4 → ℂ) = fun k ↦ ((![0, -1, 0, (1 : ℝ)] k : ℝ) : ℂ) by
    ext k; fin_cases k <;> simp, ← characteristicSol_ofReal, characteristicSol_three_hyperbolic]
  simp [Complex.ofReal_cosh]

/-- Canonical order-3 trigonometric characteristic solution over `ℝ` (`y''' + y' = 0`). -/
theorem characteristicSol_three_trig (t : ℝ) :
    characteristicSol 3 ![0, 1, 0, 1] t = 1 - Real.cos t := by
  have heq : (fun s : ℝ ↦ 1 - Real.cos s) = characteristicSol 3 ![0, 1, 0, 1] := by
    refine characteristicSol_unique (by decide) rfl
      (isConstCoeffSol_real_of_contDiff _ (contDiff_const.sub Real.contDiff_cos) fun s ↦ ?_)
      fun ℓ hℓ ↦ ?_
    · obtain ⟨_, h1, _, h3⟩ := iteratedDeriv_real_three_trig s
      rw [constCoeffDiffOp_apply, Fin.sum_univ_four]; simp [h1, h3]
    · obtain ⟨h0, h1, h2, _⟩ := iteratedDeriv_real_three_trig 0
      interval_cases ℓ <;> simp [h0, h1, h2]
  exact (congrFun heq t).symm

/-- Canonical order-3 trigonometric characteristic solution over `ℂ`. -/
theorem characteristicSol_three_trig_complex (t : ℝ) :
    characteristicSol 3 ![0, 1, 0, (1 : ℂ)] t = 1 - Complex.cos t := by
  rw [show (![0, 1, 0, (1 : ℂ)] : Fin 4 → ℂ) = fun k ↦ ((![0, 1, 0, (1 : ℝ)] k : ℝ) : ℂ) by
    ext k; fin_cases k <;> simp, ← characteristicSol_ofReal, characteristicSol_three_trig]
  simp [Complex.ofReal_cos]

/-- Canonical order-4 hyperbolic-trigonometric characteristic solution (`y^{(4)} - y = 0`). -/
theorem characteristicSol_four_hyperbolicTrig (t : ℝ) :
    characteristicSol 4 ![-1, 0, 0, 0, 1] t = (Real.sinh t - Real.sin t) / 2 := by
  let f : ℝ → ℝ := fun s ↦ (Real.sinh s - Real.sin s) / 2
  have heq : f = characteristicSol 4 ![-1, 0, 0, 0, 1] := by
    refine characteristicSol_unique (by decide) rfl
      (isConstCoeffSol_real_of_contDiff _ ((Real.contDiff_sinh.sub Real.contDiff_sin).div_const 2)
        fun s ↦ ?_) fun ℓ hℓ ↦ ?_
    · obtain ⟨h0, _, _, _, h4⟩ := iteratedDeriv_real_four_hyperbolicTrig s
      rw [constCoeffDiffOp_apply, Fin.sum_univ_five]; simp [f, h0, h4]
    · obtain ⟨h0, h1, h2, h3, _⟩ := iteratedDeriv_real_four_hyperbolicTrig 0
      interval_cases ℓ <;> simp [f, h0, h1, h2, h3]
  exact (congrFun heq t).symm

/-- Canonical order-4 hyperbolic-trigonometric characteristic solution over `ℂ`. -/
theorem characteristicSol_four_hyperbolicTrig_complex (t : ℝ) :
    characteristicSol 4 ![-1, 0, 0, 0, (1 : ℂ)] t = (Complex.sinh t - Complex.sin t) / 2 := by
  rw [show (![-1, 0, 0, 0, (1 : ℂ)] : Fin 5 → ℂ) =
        fun k ↦ ((![-1, 0, 0, 0, (1 : ℝ)] k : ℝ) : ℂ) by ext k; fin_cases k <;> simp,
    ← characteristicSol_ofReal, characteristicSol_four_hyperbolicTrig]; push_cast; simp

end CharacteristicSolution

end PaperLib.ODE
