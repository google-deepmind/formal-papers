module

public import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Faddeev–Jackiw Constraint Extraction, Symplectic Extension, and Block Reduction

Constraint-reduction theory under standard Lean axioms for singular first-order Faddeev–Jackiw
dynamical systems on `Fin n → ℝ`: zero-mode algebraic constraint extraction, the Liao–Huang
stacked consistency system, the Barcelos-Neto–Wotzasek Lagrange-multiplier symplectic extension
(exact four-block symplectic matrix, Dirac-type constraint commutation, and potential-reduction
invariance on the constraint locus), anti-diagonal $2k \times 2k$ skew-symmetric block inversion,
and explicit three-dimensional witnesses of second-class constraint resolution.

## Main declarations

- **Zero-mode extraction & Liao–Huang consistency**:
  `Dynamics.faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff`,
  `Dynamics.zeroModeConstraint_eq_zero_of_mulVec_eq_grad`,
  `Dynamics.zeroModeConstraint_eq_zero_of_transpose_mulVec_eq_zero`,
  `Dynamics.liaoHuangMatrix_mulVec_eq_liaoHuangVec`,
  `Dynamics.liaoHuangMatrix_mulVec_eq_liaoHuangVec_of_forall_eq_zero`,
  `Dynamics.dotProduct_liaoHuangVec`,
  `Dynamics.dotProduct_liaoHuangVec_eq_zero_of_transpose_mulVec_eq_zero`,
  `Dynamics.sum_castAdd_mul_partialDeriv_eq_zero_of_transpose_mulVec_eq_zero`.
- **Barcelos-Neto–Wotzasek symplectic extension & potential reduction**:
  `Dynamics.partialDeriv_bnwLift_castAdd`, `Dynamics.partialDeriv_bnwLift_natAdd`,
  `Dynamics.grad_bnwLift`,
  `Dynamics.faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd`,
  `Dynamics.faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd`,
  `Dynamics.faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd`,
  `Dynamics.faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd`,
  `Dynamics.faddeevJackiwMatrix_bnwExtendedOneForm_mulVec_single_natAdd`,
  `Dynamics.faddeevJackiwBracketMatrix_bnwExtendedOneForm_mulVec_grad_constraint`,
  `Dynamics.noncanonicalBracket_bnwExtendedOneForm_constraint_right`,
  `Dynamics.noncanonicalBracket_bnwExtendedOneForm_constraint_left`,
  `Dynamics.hamiltonianLieDeriv_bnwExtendedOneForm_constraint`,
  `Dynamics.noncanonicalHamiltonianVec_bnwExtendedOneForm_phys_eq`.
- **Anti-diagonal $2k \times 2k$ skew-block inversion**:
  `Dynamics.antiDiagSkewMatrix_transpose`, `Dynamics.antiDiagSkewMatrix_mul_eq_one`,
  `Dynamics.mul_antiDiagSkewMatrix_eq_one`, `Dynamics.antiDiagSkewMatrix_det_ne_zero`,
  `Dynamics.antiDiagSkewMatrix_inv`.
- **Second-class constraint-extension witnesses**:
  `Dynamics.faddeevJackiwMatrix_coupledThree_det_eq_zero`,
  `Dynamics.isKernelField_faddeevJackiwMatrix_coupledThree`,
  `Dynamics.not_isGaugeZeroMode_secondClassThree`,
  `Dynamics.faddeevJackiwMatrix_bnwExtendedOneForm_secondClassThree_det`,
  `Dynamics.faddeevJackiwMatrix_bnwExtendedOneForm_secondClassThree_det_ne_zero`,
  `Dynamics.exists_isKernelField_not_isGaugeZeroMode_bnw_det_ne_zero`.

## References

* Jorge Mauricio Paulin Fuentes, Carlos Manuel López Arellano, Jaime Manuel Cabrera, *Singular
  Lagrangians and the Faddeev-Jackiw Formalism in Classical Mechanics*, arXiv:2311.09407 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Dynamics

namespace Dynamics

open scoped Matrix

/-! ### 1. Zero-mode constraint extraction and Liao–Huang consistency -/

section ZeroModesAndLiaoHuang

variable {n m : ℕ}

private lemma mulVec_finset_sum_smul {κ α : Type*} [Fintype κ]
    (M : Matrix κ κ ℝ) (s : Finset α) (c : α → ℝ) (u : α → κ → ℝ) :
    M.mulVec (∑ r ∈ s, c r • u r) = ∑ r ∈ s, c r • M.mulVec (u r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Matrix.mulVec_add, Matrix.mulVec_smul, ih,
      Finset.sum_insert hr]

private lemma faddeevJackiwMatrix_transpose_eq_neg
    (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    (faddeevJackiwMatrix a ξ).transpose = -faddeevJackiwMatrix a ξ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, faddeevJackiwMatrix_apply]
  ring

private lemma isSkewSymmetricOperatorField_faddeevJackiwBracketMatrix
    (a : (Fin n → ℝ) → Fin n → ℝ) :
    IsSkewSymmetricOperatorField (faddeevJackiwBracketMatrix a) := by
  rw [isSkewSymmetricOperatorField_iff]
  intro ξ
  rw [faddeevJackiwBracketMatrix_def]
  set A := faddeevJackiwMatrix a ξ
  have hA : A.transpose = -A := faddeevJackiwMatrix_transpose_eq_neg a ξ
  classical
  by_cases hdet : IsUnit A.det
  · have ht := congrArg Matrix.transpose (Matrix.nonsing_inv_mul A hdet)
    rw [Matrix.transpose_mul, Matrix.transpose_one, hA, Matrix.neg_mul,
      ← Matrix.mul_neg] at ht
    have hinv := Matrix.inv_eq_right_inv ht
    have htr := congrArg Matrix.transpose hinv
    rwa [Matrix.transpose_neg, Matrix.transpose_transpose] at htr
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hdet, Matrix.transpose_zero, neg_zero]

/-- Left and right zero modes of `PaperLib.Dynamics.faddeevJackiwMatrix` coincide:
`(f_a ξ)ᵀ *ᵥ v = 0 ↔ f_a ξ *ᵥ v = 0`. -/
theorem faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff
    (a : (Fin n → ℝ) → Fin n → ℝ) (ξ v : Fin n → ℝ) :
    (faddeevJackiwMatrix a ξ).transpose.mulVec v = 0 ↔
      (faddeevJackiwMatrix a ξ).mulVec v = 0 := by
  rw [faddeevJackiwMatrix_transpose_eq_neg, Matrix.neg_mulVec, neg_eq_zero]

/-- Any right zero mode `v` of `PaperLib.Dynamics.faddeevJackiwMatrix a ξ` extracts an algebraic
constraint `zeroModeConstraint v V ξ = 0` at every state `ξ` admitting a velocity `w` with
`f_a(ξ) w = ∇V(ξ)`. -/
theorem zeroModeConstraint_eq_zero_of_mulVec_eq_grad
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {ξ v w : Fin n → ℝ}
    (hv : (faddeevJackiwMatrix a ξ).mulVec v = 0)
    (hw : (faddeevJackiwMatrix a ξ).mulVec w = grad V ξ) :
    zeroModeConstraint v V ξ = 0 := by
  rw [zeroModeConstraint_apply, ← hw]
  exact dotProduct_mulVec_eq_zero_of_mulVec_eq_zero
    (faddeevJackiwMatrix_transpose_eq_neg a ξ) hv w

/-- Any left zero mode `v` of `PaperLib.Dynamics.faddeevJackiwMatrix a ξ` (`(f_a ξ)ᵀ v = 0`)
extracts an algebraic constraint `zeroModeConstraint v V ξ = 0` whenever `f_a(ξ) w = ∇V(ξ)`. -/
theorem zeroModeConstraint_eq_zero_of_transpose_mulVec_eq_zero
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {ξ v w : Fin n → ℝ}
    (hv : (faddeevJackiwMatrix a ξ).transpose.mulVec v = 0)
    (hw : (faddeevJackiwMatrix a ξ).mulVec w = grad V ξ) :
    zeroModeConstraint v V ξ = 0 :=
  zeroModeConstraint_eq_zero_of_mulVec_eq_grad
    ((faddeevJackiwMatrix_transpose_mulVec_eq_zero_iff a ξ v).mp hv) hw

/-- Liao–Huang stacked consistency equation: if a curve `ξ` has derivative `dξ` at `t`,
satisfies `f_a(ξ t) dξ = ∇V(ξ t)`, and each constraint component `Ω · α` is differentiable
at `ξ t` with time derivative `0` along `ξ` at `t`, then
`(liaoHuangMatrix a Ω (ξ t)) *ᵥ dξ = liaoHuangVec m V (ξ t)`. -/
theorem liaoHuangMatrix_mulVec_eq_liaoHuangVec
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {Ω : (Fin n → ℝ) → Fin m → ℝ} {ξ : ℝ → Fin n → ℝ} {dξ : Fin n → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ dξ t)
    (heom : (faddeevJackiwMatrix a (ξ t)).mulVec dξ = grad V (ξ t))
    (hΩ : ∀ α : Fin m, DifferentiableAt ℝ (fun y ↦ Ω y α) (ξ t))
    (hΩ_deriv : ∀ α : Fin m, HasDerivAt (fun s ↦ Ω (ξ s) α) 0 t) :
    (liaoHuangMatrix a Ω (ξ t)).mulVec dξ = liaoHuangVec m V (ξ t) := by
  ext K
  rcases finSumFinEquiv.surjective K with ⟨i | α, rfl⟩
  · simp only [finSumFinEquiv_apply_left, liaoHuangVec_castAdd]
    have hrow :
        liaoHuangMatrix a Ω (ξ t) (Fin.castAdd m i) = faddeevJackiwMatrix a (ξ t) i := by
      ext j
      exact liaoHuangMatrix_castAdd a Ω (ξ t) i j
    have hi := congrFun heom i
    rw [grad_apply] at hi
    simpa only [Matrix.mulVec, hrow] using hi
  · simp only [finSumFinEquiv_apply_right, liaoHuangVec_natAdd]
    have hchain : HasDerivAt (fun s ↦ Ω (ξ s) α)
        (fderiv ℝ (fun y ↦ Ω y α) (ξ t) dξ) t :=
      (hΩ α).hasFDerivAt.comp_hasDerivAt t hξ
    have hzero : fderiv ℝ (fun y ↦ Ω y α) (ξ t) dξ = 0 :=
      hchain.unique (hΩ_deriv α)
    rw [fderiv_apply_eq_dotProduct_grad] at hzero
    have hrow : liaoHuangMatrix a Ω (ξ t) (Fin.natAdd n α) =
        grad (fun y ↦ Ω y α) (ξ t) := by
      ext j
      rw [liaoHuangMatrix_natAdd, grad_apply]
    simpa only [Matrix.mulVec, hrow] using hzero

/-- Corollary of `Dynamics.liaoHuangMatrix_mulVec_eq_liaoHuangVec` when `ξ` stays identically
on the constraint locus `Ω (ξ s) = 0` for all `s`. -/
theorem liaoHuangMatrix_mulVec_eq_liaoHuangVec_of_forall_eq_zero
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {Ω : (Fin n → ℝ) → Fin m → ℝ} {ξ : ℝ → Fin n → ℝ} {dξ : Fin n → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ dξ t)
    (heom : (faddeevJackiwMatrix a (ξ t)).mulVec dξ = grad V (ξ t))
    (hΩ : ∀ α : Fin m, DifferentiableAt ℝ (fun y ↦ Ω y α) (ξ t))
    (hΩ_zero : ∀ s : ℝ, Ω (ξ s) = 0) :
    (liaoHuangMatrix a Ω (ξ t)).mulVec dξ = liaoHuangVec m V (ξ t) := by
  refine liaoHuangMatrix_mulVec_eq_liaoHuangVec hξ heom hΩ fun α ↦ ?_
  have hfun : (fun s ↦ Ω (ξ s) α) = fun _ ↦ 0 := by
    ext s
    exact congrFun (hΩ_zero s) α
  rw [hfun]
  exact hasDerivAt_const t (0 : ℝ)

/-- Pairing any vector `w : Fin (n + m) → ℝ` with `PaperLib.Dynamics.liaoHuangVec m V ξ` projects
onto the first `n` coordinates paired with `∇V(ξ)`. -/
theorem dotProduct_liaoHuangVec (m : ℕ) (V : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ)
    (w : Fin (n + m) → ℝ) :
    dotProduct w (liaoHuangVec m V ξ) =
      ∑ i : Fin n, w (Fin.castAdd m i) * partialDeriv i V ξ := by
  simp only [dotProduct, Fin.sum_univ_add, liaoHuangVec_castAdd, liaoHuangVec_natAdd,
    mul_zero, Finset.sum_const_zero, add_zero]

/-- Liao–Huang zero-mode constraint extraction: if `w` is a left zero mode of
`liaoHuangMatrix a Ω ξ` and `(liaoHuangMatrix a Ω ξ) *ᵥ dξ = liaoHuangVec m V ξ`, then
`w ⬝ᵥ liaoHuangVec m V ξ = 0`. -/
theorem dotProduct_liaoHuangVec_eq_zero_of_transpose_mulVec_eq_zero
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {Ω : (Fin n → ℝ) → Fin m → ℝ} {ξ dξ : Fin n → ℝ} {w : Fin (n + m) → ℝ}
    (hw : (liaoHuangMatrix a Ω ξ).transpose.mulVec w = 0)
    (hdξ : (liaoHuangMatrix a Ω ξ).mulVec dξ = liaoHuangVec m V ξ) :
    dotProduct w (liaoHuangVec m V ξ) = 0 := by
  rw [← hdξ, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw, zero_dotProduct]

/-- Coordinate form of Liao–Huang constraint extraction: under the hypotheses of
`Dynamics.dotProduct_liaoHuangVec_eq_zero_of_transpose_mulVec_eq_zero`,
`∑ i : Fin n, w (Fin.castAdd m i) * partialDeriv i V ξ = 0`. -/
theorem sum_castAdd_mul_partialDeriv_eq_zero_of_transpose_mulVec_eq_zero
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {Ω : (Fin n → ℝ) → Fin m → ℝ} {ξ dξ : Fin n → ℝ} {w : Fin (n + m) → ℝ}
    (hw : (liaoHuangMatrix a Ω ξ).transpose.mulVec w = 0)
    (hdξ : (liaoHuangMatrix a Ω ξ).mulVec dξ = liaoHuangVec m V ξ) :
    ∑ i : Fin n, w (Fin.castAdd m i) * partialDeriv i V ξ = 0 := by
  rw [← dotProduct_liaoHuangVec,
    dotProduct_liaoHuangVec_eq_zero_of_transpose_mulVec_eq_zero hw hdξ]

end ZeroModesAndLiaoHuang

/-! ### 2. Barcelos-Neto–Wotzasek symplectic extension and potential reduction -/

section BnwExtension

variable {n m : ℕ}

private lemma castAdd_ne_natAdd (j : Fin n) (α : Fin m) :
    Fin.castAdd m j ≠ Fin.natAdd n α := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private def bnwPhysCLM (n m : ℕ) : (Fin (n + m) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd m i)

private lemma bnwPhysCLM_apply (z : Fin (n + m) → ℝ) :
    bnwPhysCLM n m z = bnwPhys z := by
  ext i
  rw [bnwPhysCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    bnwPhys_apply]

private lemma fderiv_bnwLift (m : ℕ) (H : (Fin n → ℝ) → ℝ) (z : Fin (n + m) → ℝ) :
    fderiv ℝ (bnwLift m H) z = (fderiv ℝ H (bnwPhys z)).comp (bnwPhysCLM n m) := by
  have hcomp : bnwLift m H = H ∘ ⇑(bnwPhysCLM n m) := by
    ext w
    rw [bnwLift_apply, Function.comp_apply, bnwPhysCLM_apply]
  classical
  by_cases hH : DifferentiableAt ℝ H (bnwPhys z)
  · have hH' : DifferentiableAt ℝ H (bnwPhysCLM n m z) := by
      rwa [bnwPhysCLM_apply]
    rw [hcomp, fderiv_comp z hH' (bnwPhysCLM n m).differentiableAt,
      (bnwPhysCLM n m).fderiv, bnwPhysCLM_apply]
  · have hnotLift : ¬ DifferentiableAt ℝ (bnwLift m H) z := by
      intro hLift
      let sec : (Fin n → ℝ) → (Fin (n + m) → ℝ) := fun y ↦ Fin.addCases y (bnwMult z)
      have hsec_diff : DifferentiableAt ℝ sec (bnwPhys z) := by
        rw [differentiableAt_pi]
        intro K
        rcases finSumFinEquiv.surjective K with ⟨i | α, rfl⟩
        · simp only [finSumFinEquiv_apply_left, sec, Fin.addCases_left]
          exact differentiableAt_apply i (bnwPhys z)
        · simp only [finSumFinEquiv_apply_right, sec, Fin.addCases_right]
          exact differentiableAt_const (bnwMult z α)
      have hsec_z : sec (bnwPhys z) = z := by
        ext K
        rcases finSumFinEquiv.surjective K with ⟨i | α, rfl⟩
        · simp [sec, bnwPhys_apply]
        · simp [sec, bnwMult_apply]
      have hLift_z : DifferentiableAt ℝ (bnwLift m H) (sec (bnwPhys z)) := by
        rwa [hsec_z]
      have hsec_comp : (bnwLift m H) ∘ sec = H := by
        ext y
        simp only [Function.comp_apply, bnwLift_apply]
        congr 1
        ext i
        simp [sec, bnwPhys_apply]
      have hH_diff := hLift_z.comp (bnwPhys z) hsec_diff
      rw [hsec_comp] at hH_diff
      exact hH hH_diff
    rw [fderiv_zero_of_not_differentiableAt hnotLift, fderiv_zero_of_not_differentiableAt hH,
      ContinuousLinearMap.zero_comp]

/-- Unconditional physical partial derivative of `PaperLib.Dynamics.bnwLift`: differentiating `Ĥ`
along a physical coordinate `Fin.castAdd m i` agrees with `partialDeriv i H` at `bnwPhys z`. -/
@[simp high, grind =]
theorem partialDeriv_bnwLift_castAdd (m : ℕ) (H : (Fin n → ℝ) → ℝ)
    (z : Fin (n + m) → ℝ) (i : Fin n) :
    partialDeriv (Fin.castAdd m i) (bnwLift m H) z = partialDeriv i H (bnwPhys z) := by
  rw [partialDeriv_apply, partialDeriv_apply, fderiv_bnwLift,
    ContinuousLinearMap.comp_apply, bnwPhysCLM_apply]
  congr 1
  ext j
  rw [bnwPhys_apply]
  by_cases hji : j = i
  · subst hji
    simp
  · rw [Pi.single_eq_of_ne (by simpa [Fin.castAdd_inj] using hji), Pi.single_eq_of_ne hji]

/-- Unconditional multiplier partial derivative of `PaperLib.Dynamics.bnwLift`: `Ĥ` has zero
partial derivative along every Lagrange-multiplier coordinate `Fin.natAdd n α`. -/
@[simp high, grind =]
theorem partialDeriv_bnwLift_natAdd (m : ℕ) (H : (Fin n → ℝ) → ℝ)
    (z : Fin (n + m) → ℝ) (α : Fin m) :
    partialDeriv (Fin.natAdd n α) (bnwLift m H) z = 0 := by
  rw [partialDeriv_apply, fderiv_bnwLift, ContinuousLinearMap.comp_apply, bnwPhysCLM_apply]
  have hzero : bnwPhys (Pi.single (Fin.natAdd n α) (1 : ℝ) : Fin (n + m) → ℝ) = 0 := by
    ext j
    rw [bnwPhys_apply, Pi.zero_apply]
    exact Pi.single_eq_of_ne (castAdd_ne_natAdd j α) 1
  rw [hzero, map_zero]

/-- The extended gradient of `PaperLib.Dynamics.bnwLift m H` at `z` equals
`liaoHuangVec m H (bnwPhys z)`. -/
theorem grad_bnwLift (m : ℕ) (H : (Fin n → ℝ) → ℝ) (z : Fin (n + m) → ℝ) :
    grad (bnwLift m H) z = liaoHuangVec m H (bnwPhys z) := by
  ext K
  rcases finSumFinEquiv.surjective K with ⟨i | α, rfl⟩
  · rw [finSumFinEquiv_apply_left, grad_apply, partialDeriv_bnwLift_castAdd,
      liaoHuangVec_castAdd]
  · rw [finSumFinEquiv_apply_right, grad_apply, partialDeriv_bnwLift_natAdd,
      liaoHuangVec_natAdd]

/-- Top-left physical `n × n` block of the Barcelos-Neto–Wotzasek extended symplectic matrix:
`f_{a^(1)}(z)_{i, j} = f_a(π_phys z)_{i, j}` unconditionally. -/
@[simp high, grind =]
theorem faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd
    (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) (i j : Fin n) :
    faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z (Fin.castAdd m i) (Fin.castAdd m j) =
      faddeevJackiwMatrix a (bnwPhys z) i j := by
  have hc : ∀ k : Fin n, (fun w ↦ bnwExtendedOneForm a Ω w (Fin.castAdd m k)) =
      bnwLift m (fun y ↦ a y k) := fun k ↦ funext fun w ↦ by
    rw [bnwExtendedOneForm_castAdd, bnwLift_apply]
  rw [faddeevJackiwMatrix_apply, faddeevJackiwMatrix_apply, hc j, hc i,
    partialDeriv_bnwLift_castAdd, partialDeriv_bnwLift_castAdd]

/-- Top-right `n × m` constraint-transpose block of the Barcelos-Neto–Wotzasek extended
symplectic matrix: `f_{a^(1)}(z)_{i, n + α} = ∂_i Ω_α(π_phys z)` unconditionally. -/
@[simp high, grind =]
theorem faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd
    (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) (i : Fin n) (α : Fin m) :
    faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z (Fin.castAdd m i) (Fin.natAdd n α) =
      partialDeriv i (fun x ↦ Ω x α) (bnwPhys z) := by
  have hα :
      (fun w ↦ bnwExtendedOneForm a Ω w (Fin.natAdd n α)) = bnwLift m (fun x ↦ Ω x α) :=
    funext fun w ↦ by rw [bnwExtendedOneForm_natAdd, bnwLift_apply]
  have hi :
      (fun w ↦ bnwExtendedOneForm a Ω w (Fin.castAdd m i)) = bnwLift m (fun x ↦ a x i) :=
    funext fun w ↦ by rw [bnwExtendedOneForm_castAdd, bnwLift_apply]
  rw [faddeevJackiwMatrix_apply, hα, hi, partialDeriv_bnwLift_castAdd,
    partialDeriv_bnwLift_natAdd, sub_zero]

/-- Bottom-left `m × n` negative-Jacobian block of the Barcelos-Neto–Wotzasek extended
symplectic matrix: `f_{a^(1)}(z)_{n + α, i} = -∂_i Ω_α(π_phys z)` unconditionally. -/
@[simp high, grind =]
theorem faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd
    (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) (α : Fin m) (i : Fin n) :
    faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z (Fin.natAdd n α) (Fin.castAdd m i) =
      -partialDeriv i (fun x ↦ Ω x α) (bnwPhys z) := by
  have hi :
      (fun w ↦ bnwExtendedOneForm a Ω w (Fin.castAdd m i)) = bnwLift m (fun x ↦ a x i) :=
    funext fun w ↦ by rw [bnwExtendedOneForm_castAdd, bnwLift_apply]
  have hα :
      (fun w ↦ bnwExtendedOneForm a Ω w (Fin.natAdd n α)) = bnwLift m (fun x ↦ Ω x α) :=
    funext fun w ↦ by rw [bnwExtendedOneForm_natAdd, bnwLift_apply]
  rw [faddeevJackiwMatrix_apply, hi, hα, partialDeriv_bnwLift_natAdd,
    partialDeriv_bnwLift_castAdd, zero_sub]

/-- Bottom-right `m × m` multiplier block of the Barcelos-Neto–Wotzasek extended symplectic
matrix: `f_{a^(1)}(z)_{n + α, n + β} = 0` unconditionally. -/
@[simp high, grind =]
theorem faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd
    (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) (α β : Fin m) :
    faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z (Fin.natAdd n α) (Fin.natAdd n β) = 0 := by
  have hn : ∀ γ : Fin m, (fun w ↦ bnwExtendedOneForm a Ω w (Fin.natAdd n γ)) =
      bnwLift m (fun x ↦ Ω x γ) := fun γ ↦ funext fun w ↦ by
    rw [bnwExtendedOneForm_natAdd, bnwLift_apply]
  rw [faddeevJackiwMatrix_apply, hn β, hn α, partialDeriv_bnwLift_natAdd,
    partialDeriv_bnwLift_natAdd, sub_zero]

/-- The `(n + α)`-th column of `faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z` equals the
extended gradient of the lifted constraint `bnwLift m (fun x ↦ Ω x α)`. -/
theorem faddeevJackiwMatrix_bnwExtendedOneForm_mulVec_single_natAdd
    (a : (Fin n → ℝ) → Fin n → ℝ) (Ω : (Fin n → ℝ) → Fin m → ℝ)
    (z : Fin (n + m) → ℝ) (α : Fin m) :
    (faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z).mulVec (Pi.single (Fin.natAdd n α) 1) =
      grad (bnwLift m (fun x ↦ Ω x α)) z := by
  rw [Matrix.mulVec_single_one, grad_bnwLift]
  ext K
  rcases finSumFinEquiv.surjective K with ⟨i | β, rfl⟩
  · rw [finSumFinEquiv_apply_left, Matrix.col_apply, liaoHuangVec_castAdd,
      faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd]
  · rw [finSumFinEquiv_apply_right, Matrix.col_apply, liaoHuangVec_natAdd,
      faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd]

/-- Inverse multiplier-column identity: when `faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z`
is nonsingular, `J^(1)(z)` maps `∇(Ω̂_α)(z)` to the multiplier basis vector `e_{n + α}`. -/
theorem faddeevJackiwBracketMatrix_bnwExtendedOneForm_mulVec_grad_constraint
    {a : (Fin n → ℝ) → Fin n → ℝ} {Ω : (Fin n → ℝ) → Fin m → ℝ} {z : Fin (n + m) → ℝ}
    (hdet : (faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z).det ≠ 0) (α : Fin m) :
    (faddeevJackiwBracketMatrix (bnwExtendedOneForm a Ω) z).mulVec
        (grad (bnwLift m (fun x ↦ Ω x α)) z) =
      Pi.single (Fin.natAdd n α) 1 := by
  rw [faddeevJackiwBracketMatrix_def,
    ← faddeevJackiwMatrix_bnwExtendedOneForm_mulVec_single_natAdd,
    Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- Dirac-type right constraint commutation: when the extended symplectic matrix is
nonsingular at `z`, every lifted physical observable `bnwLift m H` has vanishing extended
Faddeev–Jackiw bracket with every incorporated constraint `bnwLift m (fun x ↦ Ω x α)` on the
right. -/
theorem noncanonicalBracket_bnwExtendedOneForm_constraint_right
    {a : (Fin n → ℝ) → Fin n → ℝ} {Ω : (Fin n → ℝ) → Fin m → ℝ} {z : Fin (n + m) → ℝ}
    (hdet : (faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z).det ≠ 0)
    (H : (Fin n → ℝ) → ℝ) (α : Fin m) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (bnwExtendedOneForm a Ω))
        (bnwLift m H) (bnwLift m (fun x ↦ Ω x α)) z = 0 := by
  rw [noncanonicalBracket_apply,
    faddeevJackiwBracketMatrix_bnwExtendedOneForm_mulVec_grad_constraint hdet α,
    dotProduct_single_one, grad_apply, partialDeriv_bnwLift_natAdd]

/-- Dirac-type left constraint commutation: when the extended symplectic matrix is nonsingular
at `z`, every incorporated constraint `bnwLift m (fun x ↦ Ω x α)` has vanishing extended
Faddeev–Jackiw bracket with every lifted physical observable `bnwLift m H` on the left. -/
theorem noncanonicalBracket_bnwExtendedOneForm_constraint_left
    {a : (Fin n → ℝ) → Fin n → ℝ} {Ω : (Fin n → ℝ) → Fin m → ℝ} {z : Fin (n + m) → ℝ}
    (hdet : (faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z).det ≠ 0)
    (H : (Fin n → ℝ) → ℝ) (α : Fin m) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (bnwExtendedOneForm a Ω))
        (bnwLift m (fun x ↦ Ω x α)) (bnwLift m H) z = 0 := by
  rw [(isSkewSymmetricOperatorField_faddeevJackiwBracketMatrix _).noncanonicalBracket_swap,
    noncanonicalBracket_bnwExtendedOneForm_constraint_right hdet H α, neg_zero]

/-- Conservation of incorporated constraints along extended Faddeev–Jackiw flows: when the
extended symplectic matrix is nonsingular at `z`, every lifted constraint has zero Hamiltonian
Lie derivative along `X_{bnwLift m V}` at `z`. -/
theorem hamiltonianLieDeriv_bnwExtendedOneForm_constraint
    {a : (Fin n → ℝ) → Fin n → ℝ} {Ω : (Fin n → ℝ) → Fin m → ℝ} {z : Fin (n + m) → ℝ}
    (hdet : (faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z).det ≠ 0)
    (V : (Fin n → ℝ) → ℝ) (α : Fin m) :
    hamiltonianLieDeriv (faddeevJackiwBracketMatrix (bnwExtendedOneForm a Ω))
        (bnwLift m V) (bnwLift m (fun x ↦ Ω x α)) z = 0 := by
  rw [hamiltonianLieDeriv_eq_noncanonicalBracket]
  exact noncanonicalBracket_bnwExtendedOneForm_constraint_left hdet V α

/-- Potential-reduction invariance on the constraint locus `Ω(π_phys z) = 0`: modifying a
potential `V₀` by any differentiable linear combination `∑ α, c α y * Ω y α` of the
incorporated constraints leaves all physical components `Fin.castAdd m i` of the extended
Faddeev–Jackiw Hamiltonian vector field unchanged at `z`. -/
theorem noncanonicalHamiltonianVec_bnwExtendedOneForm_phys_eq
    {a : (Fin n → ℝ) → Fin n → ℝ} {Ω : (Fin n → ℝ) → Fin m → ℝ}
    {V₀ V₁ : (Fin n → ℝ) → ℝ} {c : Fin m → (Fin n → ℝ) → ℝ} {z : Fin (n + m) → ℝ}
    (hdet : (faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z).det ≠ 0)
    (hΩ₀ : Ω (bnwPhys z) = 0)
    (hV₀ : DifferentiableAt ℝ V₀ (bnwPhys z))
    (hc : ∀ α : Fin m, DifferentiableAt ℝ (c α) (bnwPhys z))
    (hΩ : ∀ α : Fin m, DifferentiableAt ℝ (fun y ↦ Ω y α) (bnwPhys z))
    (hV₁ : V₁ = fun y ↦ V₀ y + ∑ α : Fin m, c α y * Ω y α)
    (i : Fin n) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (bnwExtendedOneForm a Ω))
        (bnwLift m V₁) z (Fin.castAdd m i) =
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (bnwExtendedOneForm a Ω))
        (bnwLift m V₀) z (Fin.castAdd m i) := by
  set ξ := bnwPhys z
  have hgrad_phys : grad V₁ ξ =
      grad V₀ ξ + ∑ α : Fin m, c α ξ • grad (fun y ↦ Ω y α) ξ := by
    subst hV₁
    ext j
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ α : Fin m, c α y * Ω y α) ξ :=
      DifferentiableAt.fun_sum fun α _ ↦ (hc α).fun_mul (hΩ α)
    rw [grad_apply, partialDeriv_add j hV₀ hsum_diff,
      partialDeriv_finset_sum Finset.univ j fun α _ ↦ (hc α).fun_mul (hΩ α),
      Pi.add_apply, Finset.sum_apply, grad_apply]
    refine congrArg (partialDeriv j V₀ ξ + ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    have hΩα : Ω ξ α = 0 := congrFun hΩ₀ α
    rw [partialDeriv_mul j (hc α) (hΩ α), hΩα, mul_zero, zero_add, Pi.smul_apply,
      smul_eq_mul, grad_apply]
  have hgrad_lift : grad (bnwLift m V₁) z =
      grad (bnwLift m V₀) z +
        ∑ α : Fin m, c α ξ • grad (bnwLift m (fun y ↦ Ω y α)) z := by
    ext K
    rcases finSumFinEquiv.surjective K with ⟨j | β, rfl⟩
    · simp only [finSumFinEquiv_apply_left, grad_bnwLift, liaoHuangVec_castAdd, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simpa only [grad_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using congrFun hgrad_phys j
    · simp only [finSumFinEquiv_apply_right, grad_bnwLift, liaoHuangVec_natAdd, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_zero, Finset.sum_const_zero, add_zero]
  rw [noncanonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply, hgrad_lift,
    Matrix.mulVec_add, mulVec_finset_sum_smul, Pi.add_apply, Finset.sum_apply]
  have htail : (∑ α : Fin m,
      (c α ξ • (faddeevJackiwBracketMatrix (bnwExtendedOneForm a Ω) z).mulVec
        (grad (bnwLift m (fun y ↦ Ω y α)) z)) (Fin.castAdd m i)) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [faddeevJackiwBracketMatrix_bnwExtendedOneForm_mulVec_grad_constraint hdet α,
      Pi.smul_apply, Pi.single_eq_of_ne (castAdd_ne_natAdd i α), smul_zero]
  rw [htail, add_zero]

end BnwExtension

/-! ### 3. Anti-diagonal $2k \times 2k$ skew-block inversion -/

section AntiDiagBlockInversion

variable {k : ℕ}

/-- Every `PaperLib.Dynamics.antiDiagSkewMatrix A` is skew-symmetric: `Mᵀ = -M`. -/
theorem antiDiagSkewMatrix_transpose (A : Matrix (Fin k) (Fin k) ℝ) :
    (antiDiagSkewMatrix A).transpose = -antiDiagSkewMatrix A := by
  ext I J
  simp only [antiDiagSkewMatrix_def, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm I <;> cases finSumFinEquiv.symm J <;> simp

/-- Right block-inverse identity: if `A * Fᵀ = -1` on `Fin k`, then
`antiDiagSkewMatrix A * antiDiagSkewMatrix F = 1` on `Fin (k + k)`. -/
theorem antiDiagSkewMatrix_mul_eq_one {A F : Matrix (Fin k) (Fin k) ℝ}
    (hAF : A * F.transpose = -1) :
    antiDiagSkewMatrix A * antiDiagSkewMatrix F = 1 := by
  have hAF' : A * (-F.transpose) = 1 := by
    rw [Matrix.mul_neg, hAF, neg_neg]
  have hFA' : (-F.transpose) * A = 1 := mul_eq_one_comm.mp hAF'
  have hAtF : A.transpose * F = -1 := by
    have ht := congrArg Matrix.transpose hFA'
    rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.mul_neg] at ht
    exact neg_eq_iff_eq_neg.mp ht
  rw [antiDiagSkewMatrix_def, antiDiagSkewMatrix_def]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul,
    hAF, hAtF, neg_neg, neg_zero, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

/-- Left block-inverse identity: if `A * Fᵀ = -1` on `Fin k`, then
`antiDiagSkewMatrix F * antiDiagSkewMatrix A = 1` on `Fin (k + k)`. -/
theorem mul_antiDiagSkewMatrix_eq_one {A F : Matrix (Fin k) (Fin k) ℝ}
    (hAF : A * F.transpose = -1) :
    antiDiagSkewMatrix F * antiDiagSkewMatrix A = 1 := by
  have hFA : F * A.transpose = -1 := by
    have ht := congrArg Matrix.transpose hAF
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg,
      Matrix.transpose_one] at ht
  exact antiDiagSkewMatrix_mul_eq_one hFA

/-- Nonsingularity of `PaperLib.Dynamics.antiDiagSkewMatrix A` whenever `A * Fᵀ = -1`. -/
theorem antiDiagSkewMatrix_det_ne_zero {A F : Matrix (Fin k) (Fin k) ℝ}
    (hAF : A * F.transpose = -1) :
    (antiDiagSkewMatrix A).det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det (antiDiagSkewMatrix_mul_eq_one hAF)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Explicit inverse formula `(antiDiagSkewMatrix A)⁻¹ = antiDiagSkewMatrix F` whenever
`A * Fᵀ = -1`. -/
theorem antiDiagSkewMatrix_inv {A F : Matrix (Fin k) (Fin k) ℝ}
    (hAF : A * F.transpose = -1) :
    (antiDiagSkewMatrix A)⁻¹ = antiDiagSkewMatrix F :=
  Matrix.inv_eq_right_inv (antiDiagSkewMatrix_mul_eq_one hAF)

end AntiDiagBlockInversion

/-! ### 4. Second-class constraint-extension witnesses on `Fin 3 → ℝ` -/

section ReductionWitnesses

private lemma coupledThree_faddeevJackiwMatrix (ξ : Fin 3 → ℝ) :
    faddeevJackiwMatrix (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0]) ξ =
      Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∨ i = 1) ∧ j = 2 then -1
        else if i = 2 ∧ (j = 0 ∨ j = 1) then 1
        else 0 := by
  have hc0 : (fun y : Fin 3 → ℝ ↦ (![y 2, y 2, 0] : Fin 3 → ℝ) 0) = fun y ↦ y 2 := rfl
  have hc1 : (fun y : Fin 3 → ℝ ↦ (![y 2, y 2, 0] : Fin 3 → ℝ) 1) = fun y ↦ y 2 := rfl
  have hc2 : (fun y : Fin 3 → ℝ ↦ (![y 2, y 2, 0] : Fin 3 → ℝ) 2) = fun _ ↦ (0 : ℝ) := rfl
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by
    intro k; fin_cases k <;> decide
  ext i j
  rw [faddeevJackiwMatrix_apply, Matrix.of_apply]
  rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl
  · rw [hc0, sub_self]; norm_num
  · rw [hc0, hc1, partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 2),
      partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 2)]; norm_num
  · rw [hc0, hc2, partialDeriv_const, partialDeriv_coord_self]; norm_num
  · rw [hc0, hc1, partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 2),
      partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 2)]; norm_num
  · rw [hc1, sub_self]; norm_num
  · rw [hc1, hc2, partialDeriv_const, partialDeriv_coord_self]; norm_num
  · rw [hc0, hc2, partialDeriv_coord_self, partialDeriv_const]; norm_num
  · rw [hc1, hc2, partialDeriv_coord_self, partialDeriv_const]; norm_num
  · rw [hc2, sub_self]; norm_num

/-- On `Fin 3 → ℝ`, the canonical one-form `a(ξ) = (ξ₂, ξ₂, 0)` has singular Faddeev–Jackiw
matrix (`det f_a(ξ) = 0`) everywhere. -/
theorem faddeevJackiwMatrix_coupledThree_det_eq_zero (ξ : Fin 3 → ℝ) :
    (faddeevJackiwMatrix (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0]) ξ).det = 0 := by
  rw [coupledThree_faddeevJackiwMatrix, Matrix.det_fin_three]
  norm_num [Matrix.of_apply]

/-- The constant nonzero vector field `ξ ↦ (-1, 1, 0)` lies everywhere in the kernel of
`faddeevJackiwMatrix (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0])`. -/
theorem isKernelField_faddeevJackiwMatrix_coupledThree :
    IsKernelField (faddeevJackiwMatrix (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0]))
      (fun _ ↦ ![-1, 1, 0]) := by
  rw [isKernelField_iff]
  intro ξ
  rw [coupledThree_faddeevJackiwMatrix]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]

/-- For the harmonic potential `V(ξ) = ξ₂² / 2 + (ξ₀² + ξ₁²) / 2` on `Fin 3 → ℝ`, the kernel
vector `(-1, 1, 0)` of `a(ξ) = (ξ₂, ξ₂, 0)` is **not** a Montani–Wotzasek gauge zero mode
(it extracts the nontrivial algebraic constraint `-ξ₀ + ξ₁ = 0`). -/
theorem not_isGaugeZeroMode_secondClassThree :
    ¬ IsGaugeZeroMode (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0])
        (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 / 2 + (y 0 ^ 2 + y 1 ^ 2) / 2)
        (fun _ ↦ ![-1, 1, 0]) := by
  rw [isGaugeZeroMode_iff]
  rintro ⟨_, hdot⟩
  let x0 : Fin 3 → ℝ := ![1, 0, 0]
  have hd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y j * y j) x0 :=
    fun j ↦ (differentiableAt_apply j x0).fun_mul (differentiableAt_apply j x0)
  have hsq : ∀ i j : Fin 3,
      partialDeriv i (fun y : Fin 3 → ℝ ↦ y j * y j) x0 =
        2 * x0 j * partialDeriv i (fun y : Fin 3 → ℝ ↦ y j) x0 := fun i j ↦ by
    rw [partialDeriv_mul i (differentiableAt_apply j x0) (differentiableAt_apply j x0)]
    ring
  have hrew : (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 / 2 + (y 0 ^ 2 + y 1 ^ 2) / 2) =
      fun y ↦ (1 / 2 : ℝ) * (y 2 * y 2) + (1 / 2 : ℝ) * (y 0 * y 0 + y 1 * y 1) := by
    ext y; ring
  have hgrad0 : partialDeriv 0
      (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 / 2 + (y 0 ^ 2 + y 1 ^ 2) / 2) x0 = 1 := by
    rw [hrew, partialDeriv_add 0 ((hd 2).const_mul _) (((hd 0).fun_add (hd 1)).const_mul _),
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_add 0 (hd 0) (hd 1),
      hsq 0 2, hsq 0 0, hsq 0 1, partialDeriv_coord_self,
      partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1),
      partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [x0]
  have hgrad1 : partialDeriv 1
      (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 / 2 + (y 0 ^ 2 + y 1 ^ 2) / 2) x0 = 0 := by
    rw [hrew, partialDeriv_add 1 ((hd 2).const_mul _) (((hd 0).fun_add (hd 1)).const_mul _),
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_add 1 (hd 0) (hd 1),
      hsq 1 2, hsq 1 0, hsq 1 1, partialDeriv_coord_self,
      partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0),
      partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [x0]
  have hval := hdot x0
  rw [dotProduct, Fin.sum_univ_three] at hval
  change (-1 : ℝ) * grad _ x0 0 + 1 * grad _ x0 1 + 0 * grad _ x0 2 = 0 at hval
  rw [grad_apply, grad_apply, hgrad0, hgrad1] at hval
  norm_num at hval

/-- Extending `a(ξ) = (ξ₂, ξ₂, 0)` on `Fin 3 → ℝ` via the Barcelos-Neto–Wotzasek multiplier
construction with extracted constraint `Ω(ξ) = (ξ₀ - ξ₁)` produces a nonsingular `4 × 4`
symplectic matrix of constant determinant `4`. -/
theorem faddeevJackiwMatrix_bnwExtendedOneForm_secondClassThree_det (z : Fin (3 + 1) → ℝ) :
    (faddeevJackiwMatrix
      (bnwExtendedOneForm
        (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0])
        (fun y : Fin 3 → ℝ ↦ ![y 0 - y 1])) z).det = 4 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun I J ↦
      if (I = 0 ∨ I = 1) ∧ J = 2 then -1
      else if I = 2 ∧ (J = 0 ∨ J = 1) then 1
      else if I = 0 ∧ J = 3 then 1
      else if I = 1 ∧ J = 3 then -1
      else if I = 3 ∧ J = 0 then -1
      else if I = 3 ∧ J = 1 then 1
      else 0
  have hM : faddeevJackiwMatrix
      (bnwExtendedOneForm
        (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0])
        (fun y : Fin 3 → ℝ ↦ ![y 0 - y 1])) z = M := by
    have hΩ0 :
        (fun x : Fin 3 → ℝ ↦ (![x 0 - x 1] : Fin 1 → ℝ) 0) = fun x ↦ x 0 - x 1 := rfl
    have hp0 : ∀ x : Fin 3 → ℝ, partialDeriv 0 (fun y : Fin 3 → ℝ ↦ y 0 - y 1) x = 1 :=
      fun x ↦ by
        rw [partialDeriv_sub 0 (differentiableAt_apply 0 x) (differentiableAt_apply 1 x),
          partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1),
          sub_zero]
    have hp1 : ∀ x : Fin 3 → ℝ, partialDeriv 1 (fun y : Fin 3 → ℝ ↦ y 0 - y 1) x = -1 :=
      fun x ↦ by
        rw [partialDeriv_sub 1 (differentiableAt_apply 0 x) (differentiableAt_apply 1 x),
          partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0), partialDeriv_coord_self,
          zero_sub]
    have hp2 : ∀ x : Fin 3 → ℝ, partialDeriv 2 (fun y : Fin 3 → ℝ ↦ y 0 - y 1) x = 0 :=
      fun x ↦ by
        rw [partialDeriv_sub 2 (differentiableAt_apply 0 x) (differentiableAt_apply 1 x),
          partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0),
          partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1), sub_zero]
    have hsplit : ∀ K : Fin (3 + 1),
        K = Fin.castAdd 1 0 ∨ K = Fin.castAdd 1 1 ∨ K = Fin.castAdd 1 2 ∨
          K = Fin.natAdd 3 0 := by
      intro K; fin_cases K <;> decide
    ext I J
    rcases hsplit I with rfl | rfl | rfl | rfl <;>
      rcases hsplit J with rfl | rfl | rfl | rfl
    all_goals
      simp only [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd,
        faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd,
        faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd,
        faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd,
        coupledThree_faddeevJackiwMatrix, hΩ0, hp0, hp1, hp2, M, Matrix.of_apply]
      norm_num [Fin.ext_iff]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, M, Matrix.of_apply]
  norm_num [Fin.succAbove]

/-- Nonsingularity corollary for the Barcelos-Neto–Wotzasek extended witness on
`Fin (3 + 1) → ℝ`: its extended symplectic determinant equals `4 ≠ 0` everywhere. -/
theorem faddeevJackiwMatrix_bnwExtendedOneForm_secondClassThree_det_ne_zero
    (z : Fin (3 + 1) → ℝ) :
    (faddeevJackiwMatrix
      (bnwExtendedOneForm
        (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0])
        (fun y : Fin 3 → ℝ ↦ ![y 0 - y 1])) z).det ≠ 0 := by
  rw [faddeevJackiwMatrix_bnwExtendedOneForm_secondClassThree_det]
  norm_num

/-- Non-vacuity and sharpness witness on `Fin 3 → ℝ`: there exist a singular Faddeev–Jackiw
system `(a, V)` with a nonzero kernel vector field `v` that is **not** a Montani–Wotzasek
gauge zero mode and whose extracted algebraic constraint `Ω` renders the
Barcelos-Neto–Wotzasek extended symplectic matrix everywhere nonsingular. -/
theorem exists_isKernelField_not_isGaugeZeroMode_bnw_det_ne_zero :
    ∃ (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (V : (Fin 3 → ℝ) → ℝ)
      (v : (Fin 3 → ℝ) → Fin 3 → ℝ) (Ω : (Fin 3 → ℝ) → Fin 1 → ℝ),
      (∀ ξ, (faddeevJackiwMatrix a ξ).det = 0) ∧
      IsKernelField (faddeevJackiwMatrix a) v ∧
      (∀ ξ, v ξ ≠ 0) ∧
      ¬ IsGaugeZeroMode a V v ∧
      ∀ z : Fin (3 + 1) → ℝ,
        (faddeevJackiwMatrix (bnwExtendedOneForm a Ω) z).det ≠ 0 := by
  refine ⟨fun y ↦ ![y 2, y 2, 0], fun y ↦ y 2 ^ 2 / 2 + (y 0 ^ 2 + y 1 ^ 2) / 2,
    fun _ ↦ ![-1, 1, 0], fun y ↦ ![y 0 - y 1],
    faddeevJackiwMatrix_coupledThree_det_eq_zero,
    isKernelField_faddeevJackiwMatrix_coupledThree,
    fun _ h ↦ ?_,
    not_isGaugeZeroMode_secondClassThree,
    faddeevJackiwMatrix_bnwExtendedOneForm_secondClassThree_det_ne_zero⟩
  have h0 := congrFun h 0
  norm_num at h0

end ReductionWitnesses

end Dynamics
