module

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.Basic
public import PaperLib.LinearAlgebra.Alternating.DoubleForm.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

import TauCeti.GroupTheory.Perm.Basic

/-!
# Inner-Product Evaluation and Alternating Representation of Bi-Forms and Double Forms

On finite-dimensional real inner product spaces `V` and `W`, the exterior powers `⋀[ℝ]^r V` and
`⋀[ℝ]^s W` and their tensor product `BiForm ℝ V W r s = (⋀[ℝ]^r V) ⊗[ℝ] (⋀[ℝ]^s W)` carry
canonical Hilbert-space structures. This module develops inner-product evaluation (`BiForm.eval`,
`BiForm.evalRight`, `BiForm.evalRightForm`), the Parseval identity over any orthonormal basis of
`W` (`BiForm.inner_eq_sum_inner_evalRight`), explicit permutation expansions for iterated wedge
powers of `(2, 2)`-bi-forms (`BiForm.evalRight_wedgePow_two_two`, `BiForm.eval_wedgePow_two_two`),
and the canonical linear equivalences identifying `BiForm ℝ V W r s` with alternating `r`-forms
valued in alternating `s`-forms (`BiForm.equivAlternating`) and `curvatureStructures ℝ V 2` with
`PaperLib.SymDoubleTwoForm ℝ V` (`DoubleForm.equivSymDoubleTwoForm`).

## Main declarations

* `exteriorPower.wedgePowTwo`: iterated exterior product of a `Fin k`-indexed family of
  `2`-vectors in `⋀[R]^2 M`.
* `ContinuousAlternatingMap.wedgePowTwo`: iterated exterior product of a `Fin k`-indexed family of
  continuous alternating `2`-forms, with permutation expansion `wedgePowTwo_apply`.
* `DifferentialGeometry.BiForm.eval`, `DifferentialGeometry.BiForm.evalRight`,
  `DifferentialGeometry.BiForm.evalRightForm`: evaluation against pure wedge tensors.
* `DifferentialGeometry.BiForm.inner_eq_sum_inner_evalRight`: Parseval identity for the bi-form
  inner product over an orthonormal basis.
* `DifferentialGeometry.BiForm.evalRight_wedgePow_two_two`,
  `DifferentialGeometry.BiForm.evalRight_wedgePow_two_two_eq_wedgePowTwo`,
  `DifferentialGeometry.BiForm.evalRightForm_wedgePow_two_two`,
  `DifferentialGeometry.BiForm.eval_wedgePow_two_two`: evaluation of iterated wedge powers of
  `(2, 2)`-bi-forms.
* `DifferentialGeometry.BiForm.equivAlternating`,
  `DifferentialGeometry.DoubleForm.equivAlternatingDoubleForm`,
  `DifferentialGeometry.DoubleForm.equivSymDoubleTwoForm`: canonical identifications with
  alternating double forms and symmetric double `2`-forms.

## References

* Brian Klatt, *A Generalization of Thorpe's Inequality*, arXiv:2106.13848 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped RealInnerProductSpace TensorProduct

/-! ### 1. Iterated Exterior Products of Families of 2-Vectors -/

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Iterated exterior product of a `Fin k`-indexed family of `2`-vectors `x : Fin k → ⋀[R]^2 M`,
lying in `⋀[R]^(2 * k) M`. -/
def wedgePowTwo : {k : ℕ} → (Fin k → ⋀[R]^2 M) → ⋀[R]^(2 * k) M
  | 0, _ => (zeroEquiv R M).symm 1
  | k + 1, x =>
    exteriorPower.wedge R M (2 * k) 2 (wedgePowTwo fun i ↦ x i.castSucc) (x (Fin.last k))

/-- Degree-zero case of `exteriorPower.wedgePowTwo`. -/
theorem wedgePowTwo_zero (x : Fin 0 → ⋀[R]^2 M) :
    wedgePowTwo x = (zeroEquiv R M).symm 1 := by rfl

/-- Recursive step unfolding `exteriorPower.wedgePowTwo` at `k + 1`. -/
theorem wedgePowTwo_succ {k : ℕ} (x : Fin (k + 1) → ⋀[R]^2 M) :
    wedgePowTwo x =
      exteriorPower.wedge R M (2 * k) 2 (wedgePowTwo fun i ↦ x i.castSucc) (x (Fin.last k)) := by
  rfl

/-- Inside `ExteriorAlgebra R M`, `exteriorPower.wedgePowTwo x` is the ordered product of the
factors `x i`. -/
@[simp]
theorem coe_wedgePowTwo {k : ℕ} (x : Fin k → ⋀[R]^2 M) :
    (wedgePowTwo x : ExteriorAlgebra R M) =
      (List.ofFn fun i : Fin k ↦ (x i : ExteriorAlgebra R M)).prod := by
  induction k with
  | zero =>
    rw [wedgePowTwo_zero, zeroEquiv_symm_apply, one_smul]
    simp
  | succ k ih =>
    rw [wedgePowTwo_succ, coe_wedge, ih, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_singleton]

end exteriorPower

/-! ### 2. Iterated Wedge Products of Families of Continuous Alternating 2-Forms -/

namespace ContinuousAlternatingMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated wedge product of a `Fin k`-indexed family of continuous alternating `2`-forms on `E`,
producing a continuous alternating `(2 * k)`-form. -/
def wedgePowTwo : {k : ℕ} → (Fin k → E [⋀^Fin 2]→L[ℝ] ℝ) → E [⋀^Fin (2 * k)]→L[ℝ] ℝ
  | 0, _ => constOfIsEmpty ℝ E (Fin 0) 1
  | k + 1, α => (wedgePowTwo fun i ↦ α i.castSucc).wedge (α (Fin.last k))

/-- Degree-zero case of `ContinuousAlternatingMap.wedgePowTwo`. -/
theorem wedgePowTwo_zero (α : Fin 0 → E [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgePowTwo α = constOfIsEmpty ℝ E (Fin 0) 1 := by rfl

/-- Recursive step unfolding `ContinuousAlternatingMap.wedgePowTwo` at `k + 1`. -/
theorem wedgePowTwo_succ {k : ℕ} (α : Fin (k + 1) → E [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgePowTwo α = (wedgePowTwo fun i ↦ α i.castSucc).wedge (α (Fin.last k)) := by rfl

/-- Explicit permutation formula evaluating `ContinuousAlternatingMap.wedgePowTwo α` on a tuple
`v : Fin (2 * k) → E`. -/
theorem wedgePowTwo_apply {k : ℕ} (α : Fin k → E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin (2 * k) → E) :
    wedgePowTwo α v =
      ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ •
        ∏ j : Fin k, α j ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)] := by
  induction k with
  | zero =>
    rw [wedgePowTwo_zero]
    simp
  | succ k ih =>
    rw [wedgePowTwo_succ, wedge_def, pairedWedge_apply]
    have hstep (σ : Equiv.Perm (Fin (2 * k + 2))) :
        wedgePowTwo (fun i : Fin k ↦ α i.castSucc) (fun p ↦ v (σ (Fin.castAdd 2 p))) *
            α (Fin.last k) (fun q ↦ v (σ (Fin.natAdd (2 * k) q))) =
          ((2 : ℝ) ^ k)⁻¹ • ∑ τ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign τ •
            ∏ j : Fin (k + 1), α j
              ![v ((σ * finSumFinEquiv.permCongr
                  (Equiv.Perm.sumCongr τ (1 : Equiv.Perm (Fin 2)))) ⟨2 * j.val, by omega⟩),
                v ((σ * finSumFinEquiv.permCongr
                  (Equiv.Perm.sumCongr τ (1 : Equiv.Perm (Fin 2))))
                  ⟨2 * j.val + 1, by omega⟩)] := by
      rw [ih (fun i ↦ α i.castSucc) (fun p ↦ v (σ (Fin.castAdd 2 p))), mul_assoc, Finset.sum_mul,
        ← smul_eq_mul ((2 : ℝ) ^ k)⁻¹]
      refine congrArg (((2 : ℝ) ^ k)⁻¹ • ·) (Finset.sum_congr rfl fun τ _ ↦ ?_)
      rw [smul_mul_assoc]
      refine congrArg (Equiv.Perm.sign τ • ·) ?_
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h0 : (Fin.castAdd 2 (τ ⟨2 * j.val, by omega⟩) : Fin (2 * k + 2)) =
            finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ (1 : Equiv.Perm (Fin 2)))
              ⟨2 * j.castSucc.val, by omega⟩ := by
          change _ = finSumFinEquiv.permCongr _ (Fin.castAdd 2 ⟨2 * j.val, by omega⟩)
          rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
          simp [finSumFinEquiv_apply_left]
        have h1 : (Fin.castAdd 2 (τ ⟨2 * j.val + 1, by omega⟩) : Fin (2 * k + 2)) =
            finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ (1 : Equiv.Perm (Fin 2)))
              ⟨2 * j.castSucc.val + 1, by omega⟩ := by
          change _ = finSumFinEquiv.permCongr _ (Fin.castAdd 2 ⟨2 * j.val + 1, by omega⟩)
          rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
          simp [finSumFinEquiv_apply_left]
        simp only [Equiv.Perm.mul_apply, h0, h1]
      · have h0 : Fin.natAdd (2 * k) (0 : Fin 2) =
            finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ (1 : Equiv.Perm (Fin 2)))
              ⟨2 * (Fin.last k).val, by omega⟩ := by
          change _ = finSumFinEquiv.permCongr _ (Fin.natAdd (2 * k) 0)
          rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
          simp [finSumFinEquiv_apply_right]
        have h1 : Fin.natAdd (2 * k) (1 : Fin 2) =
            finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ (1 : Equiv.Perm (Fin 2)))
              ⟨2 * (Fin.last k).val + 1, by omega⟩ := by
          change _ = finSumFinEquiv.permCongr _ (Fin.natAdd (2 * k) 1)
          rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
          simp [finSumFinEquiv_apply_right]
        have harg : (fun q : Fin 2 ↦ v (σ (Fin.natAdd (2 * k) q))) =
            ![v (σ (Fin.natAdd (2 * k) 0)), v (σ (Fin.natAdd (2 * k) 1))] := by
          ext q; fin_cases q <;> rfl
        rw [harg, h0, h1]
        rfl
    simp_rw [ContinuousLinearMap.mul_apply', hstep,
      smul_comm (Equiv.Perm.sign _) (((2 : ℝ) ^ k)⁻¹), ← Finset.smul_sum]
    have key := TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul
      (fun τ : Equiv.Perm (Fin (2 * k)) ↦
        finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ (1 : Equiv.Perm (Fin 2))))
      (fun τ ↦ by simp)
      (fun σ : Equiv.Perm (Fin (2 * k + 2)) ↦
        ∏ j : Fin (k + 1), α j ![v (σ ⟨2 * j.val, by omega⟩), v (σ ⟨2 * j.val + 1, by omega⟩)])
    simp only [Fintype.card_perm, Fintype.card_fin] at key
    rw [key, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_eq_mul]
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    congr 1
    rw [Nat.factorial_two, Nat.cast_ofNat, pow_succ]
    field_simp

end ContinuousAlternatingMap

/-! ### 3. Inner-Product Evaluation, Parseval Identity, and Alternating Equivalence -/

namespace DifferentialGeometry

namespace BiForm

open exteriorPower

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Evaluation of an `(r, s)`-bi-form `T : BiForm ℝ V W r s` on tuples `u : Fin r → V` and
`w : Fin s → W` via the tensor-product inner product against `ιMulti ℝ r u ⊗ₜ[ℝ] ιMulti ℝ s w`. -/
def eval {r s : ℕ} (T : BiForm ℝ V W r s) (u : Fin r → V) (w : Fin s → W) : ℝ :=
  ⟪T, ιMulti ℝ r u ⊗ₜ[ℝ] ιMulti ℝ s w⟫

/-- Definitional unfolding of `BiForm.eval`. -/
theorem eval_def {r s : ℕ} (T : BiForm ℝ V W r s) (u : Fin r → V) (w : Fin s → W) :
    T.eval u w = ⟪T, ιMulti ℝ r u ⊗ₜ[ℝ] ιMulti ℝ s w⟫ := by rfl

/-- Evaluation of a pure tensor `x ⊗ₜ[ℝ] y` via `BiForm.eval`. -/
@[simp, grind =]
theorem eval_tmul {r s : ℕ} (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) (u : Fin r → V) (w : Fin s → W) :
    eval (x ⊗ₜ[ℝ] y) u w = ⟪x, ιMulti ℝ r u⟫ * ⟪y, ιMulti ℝ s w⟫ := by
  rw [eval_def, TensorProduct.inner_tmul]

/-- Evaluation of `0` vanishes. -/
@[simp]
theorem eval_zero {r s : ℕ} (u : Fin r → V) (w : Fin s → W) :
    (0 : BiForm ℝ V W r s).eval u w = 0 := by simp [eval_def]

/-- Additivity of `BiForm.eval`. -/
@[simp]
theorem eval_add {r s : ℕ} (T₁ T₂ : BiForm ℝ V W r s) (u : Fin r → V) (w : Fin s → W) :
    (T₁ + T₂).eval u w = T₁.eval u w + T₂.eval u w := by simp [eval_def, inner_add_left]

/-- Negation compatibility of `BiForm.eval`. -/
@[simp]
theorem eval_neg {r s : ℕ} (T : BiForm ℝ V W r s) (u : Fin r → V) (w : Fin s → W) :
    (-T).eval u w = -T.eval u w := by simp [eval_def]

/-- Subtraction compatibility of `BiForm.eval`. -/
@[simp]
theorem eval_sub {r s : ℕ} (T₁ T₂ : BiForm ℝ V W r s) (u : Fin r → V) (w : Fin s → W) :
    (T₁ - T₂).eval u w = T₁.eval u w - T₂.eval u w := by simp [eval_def, inner_sub_left]

/-- Scalar linearity of `BiForm.eval`. -/
@[simp]
theorem eval_smul {r s : ℕ} (c : ℝ) (T : BiForm ℝ V W r s) (u : Fin r → V) (w : Fin s → W) :
    (c • T).eval u w = c * T.eval u w := by simp [eval_def, real_inner_smul_left]

/-- Finite-sum compatibility of `BiForm.eval`. -/
theorem eval_sum {ι : Type*} {r s : ℕ} (t : Finset ι) (T : ι → BiForm ℝ V W r s)
    (u : Fin r → V) (w : Fin s → W) :
    (∑ i ∈ t, T i).eval u w = ∑ i ∈ t, (T i).eval u w := by simp [eval_def, sum_inner]

/-- Evaluation of the unit `(0, 0)`-bi-form `BiForm.one` equals `1`. -/
@[simp]
theorem eval_one (u : Fin 0 → V) (w : Fin 0 → W) :
    (one ℝ V W).eval u w = 1 := by
  rw [one_eq_ιMulti (R := ℝ) u w, eval_tmul, inner_ιMulti_ιMulti, inner_ιMulti_ιMulti,
    Matrix.det_isEmpty, Matrix.det_isEmpty, mul_one]

/-- Compatibility of `BiForm.eval` with degree transport `BiForm.ofEq`. -/
theorem eval_ofEq {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (T : BiForm ℝ V W r₁ s₁) (u : Fin r₂ → V) (w : Fin s₂ → W) :
    (ofEq hr hs T).eval u w = T.eval (u ∘ Fin.cast hr) (w ∘ Fin.cast hs) := by
  subst hr hs; simp

/-- Swapping factors of a bi-form reverses the evaluation arguments. -/
theorem eval_swap {r s : ℕ} (T : BiForm ℝ V W r s) (u : Fin s → W) (w : Fin r → V) :
    (swap ℝ V W r s T).eval u w = T.eval w u := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => rw [swap_tmul, eval_tmul, eval_tmul, mul_comm]
  | add T₁ T₂ h₁ h₂ => simp only [LinearEquiv.map_add, eval_add, h₁, h₂]

/-- Extensionality of bi-forms via `BiForm.eval`. -/
theorem ext_eval {r s : ℕ} {T₁ T₂ : BiForm ℝ V W r s}
    (h : ∀ u w, T₁.eval u w = T₂.eval u w) : T₁ = T₂ := by
  refine TensorProduct.ext_iff_inner_right.mpr fun x y ↦ ?_
  have hx : x ∈ Submodule.span ℝ (Set.range (ιMulti ℝ r)) := by rw [ιMulti_span]; trivial
  have hy : y ∈ Submodule.span ℝ (Set.range (ιMulti ℝ s)) := by rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    obtain ⟨u, rfl⟩ := hx_mem
    induction hy using Submodule.span_induction with
    | mem y hy_mem =>
      obtain ⟨w, rfl⟩ := hy_mem
      exact h u w
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, inner_add_right, h₁, h₂]
    | smul c y _ h₁ => simp only [TensorProduct.tmul_smul, real_inner_smul_right, h₁]
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, inner_add_right, h₁, h₂]
  | smul c x _ h₁ => simp only [← TensorProduct.smul_tmul', real_inner_smul_right, h₁]

section EvalRight

omit [FiniteDimensional ℝ V] in
/-- Partial evaluation of an `(r, s)`-bi-form `T` in its second factor at `w : Fin s → W`,
producing an element of `⋀[ℝ]^r V`. -/
def evalRight {r s : ℕ} (T : BiForm ℝ V W r s) (w : Fin s → W) : ⋀[ℝ]^r V :=
  (TensorProduct.rid ℝ (⋀[ℝ]^r V))
    (LinearMap.lTensor (⋀[ℝ]^r V) ((innerₗ (⋀[ℝ]^s W)).flip (ιMulti ℝ s w)) T)

omit [FiniteDimensional ℝ V] in
/-- Definitional unfolding of `BiForm.evalRight`. -/
theorem evalRight_def {r s : ℕ} (T : BiForm ℝ V W r s) (w : Fin s → W) :
    T.evalRight w =
      (TensorProduct.rid ℝ (⋀[ℝ]^r V))
        (LinearMap.lTensor (⋀[ℝ]^r V) ((innerₗ (⋀[ℝ]^s W)).flip (ιMulti ℝ s w)) T) := by rfl

omit [FiniteDimensional ℝ V] in
/-- Action of `BiForm.evalRight` on a pure tensor `x ⊗ₜ[ℝ] y`. -/
@[simp, grind =]
theorem evalRight_tmul {r s : ℕ} (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s W) (w : Fin s → W) :
    evalRight (x ⊗ₜ[ℝ] y) w = ⟪y, ιMulti ℝ s w⟫ • x := by rfl

omit [FiniteDimensional ℝ V] in
/-- `BiForm.evalRight` vanishes on `0`. -/
@[simp]
theorem evalRight_zero {r s : ℕ} (w : Fin s → W) :
    (0 : BiForm ℝ V W r s).evalRight w = 0 := by simp [evalRight_def]

omit [FiniteDimensional ℝ V] in
/-- Additivity of `BiForm.evalRight`. -/
@[simp]
theorem evalRight_add {r s : ℕ} (T₁ T₂ : BiForm ℝ V W r s) (w : Fin s → W) :
    (T₁ + T₂).evalRight w = T₁.evalRight w + T₂.evalRight w := by simp [evalRight_def]

omit [FiniteDimensional ℝ V] in
/-- Scalar linearity of `BiForm.evalRight`. -/
@[simp]
theorem evalRight_smul {r s : ℕ} (c : ℝ) (T : BiForm ℝ V W r s) (w : Fin s → W) :
    (c • T).evalRight w = c • T.evalRight w := by simp [evalRight_def]

omit [FiniteDimensional ℝ V] in
/-- Negation compatibility of `BiForm.evalRight`. -/
@[simp]
theorem evalRight_neg {r s : ℕ} (T : BiForm ℝ V W r s) (w : Fin s → W) :
    (-T).evalRight w = -T.evalRight w := by simp [evalRight_def]

omit [FiniteDimensional ℝ V] in
/-- Subtraction compatibility of `BiForm.evalRight`. -/
@[simp]
theorem evalRight_sub {r s : ℕ} (T₁ T₂ : BiForm ℝ V W r s) (w : Fin s → W) :
    (T₁ - T₂).evalRight w = T₁.evalRight w - T₂.evalRight w := by simp [evalRight_def]

omit [FiniteDimensional ℝ V] in
/-- Finite-sum compatibility of `BiForm.evalRight`. -/
theorem evalRight_sum {ι : Type*} {r s : ℕ} (t : Finset ι) (T : ι → BiForm ℝ V W r s)
    (w : Fin s → W) :
    (∑ i ∈ t, T i).evalRight w = ∑ i ∈ t, (T i).evalRight w := by simp [evalRight_def]

end EvalRight

/-- Inner-product compatibility between `BiForm.evalRight` and `BiForm.eval`. -/
theorem inner_evalRight_ιMulti {r s : ℕ} (T : BiForm ℝ V W r s) (u : Fin r → V)
    (w : Fin s → W) :
    ⟪T.evalRight w, ιMulti ℝ r u⟫ = T.eval u w := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => rw [evalRight_tmul, real_inner_smul_left, eval_tmul, mul_comm]
  | add T₁ T₂ h₁ h₂ => simp only [evalRight_add, inner_add_left, eval_add, h₁, h₂]

/-- **Parseval identity** for the bi-form inner product over any orthonormal basis `b` of `W`. -/
theorem inner_eq_sum_inner_evalRight {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ W) {r s : ℕ} (T₁ T₂ : BiForm ℝ V W r s) :
    ⟪T₁, T₂⟫ =
      ∑ k : Set.powersetCard ι s,
        ⟪T₁.evalRight (b ∘ Set.powersetCard.ofFinEmbEquiv.symm k),
          T₂.evalRight (b ∘ Set.powersetCard.ofFinEmbEquiv.symm k)⟫ := by
  induction T₁ using TensorProduct.inductionOn with
  | add A₁ A₂ h₁ h₂ =>
    simp only [inner_add_left, evalRight_add, h₁, h₂, Finset.sum_add_distrib]
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | add B₁ B₂ h₁ h₂ =>
      simp only [inner_add_right, evalRight_add, h₁, h₂, Finset.sum_add_distrib]
    | tmul x₂ y₂ =>
      rw [TensorProduct.inner_tmul, ← (b.exteriorPower s).sum_inner_mul_inner y₁ y₂,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (b.exteriorPower s k : ⋀[ℝ]^s W) =
          ιMulti ℝ s (b ∘ Set.powersetCard.ofFinEmbEquiv.symm k) := by
        rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, basis_apply,
          ιMulti_family, OrthonormalBasis.coe_toBasis]
      rw [evalRight_tmul, evalRight_tmul, real_inner_smul_left, real_inner_smul_right,
        hk, real_inner_comm (ιMulti ℝ s _) y₂]
      ring

/-- Partial evaluation of an `(r, s)`-bi-form `T` at `w : Fin s → W`, viewed as a continuous
alternating `r`-form on `V` via `TauCeti.alternatingFormEquiv`. -/
def evalRightForm {r s : ℕ} (T : BiForm ℝ V W r s) (w : Fin s → W) : V [⋀^Fin r]→L[ℝ] ℝ :=
  TauCeti.alternatingFormEquiv V r (T.evalRight w)

/-- Definitional unfolding of `BiForm.evalRightForm`. -/
theorem evalRightForm_def {r s : ℕ} (T : BiForm ℝ V W r s) (w : Fin s → W) :
    T.evalRightForm w = TauCeti.alternatingFormEquiv V r (T.evalRight w) := by rfl

/-- Pointwise evaluation of `BiForm.evalRightForm`. -/
@[simp, grind =]
theorem evalRightForm_apply {r s : ℕ} (T : BiForm ℝ V W r s) (w : Fin s → W)
    (u : Fin r → V) :
    T.evalRightForm w u = T.eval u w := by
  rw [evalRightForm_def, TauCeti.alternatingFormEquiv_apply, inner_evalRight_ιMulti]

/-- `BiForm.evalRightForm` vanishes on `0`. -/
@[simp]
theorem evalRightForm_zero {r s : ℕ} (w : Fin s → W) :
    (0 : BiForm ℝ V W r s).evalRightForm w = 0 := by
  rw [evalRightForm_def, evalRight_zero, map_zero]

/-- Additivity of `BiForm.evalRightForm`. -/
@[simp]
theorem evalRightForm_add {r s : ℕ} (T₁ T₂ : BiForm ℝ V W r s) (w : Fin s → W) :
    (T₁ + T₂).evalRightForm w = T₁.evalRightForm w + T₂.evalRightForm w := by
  rw [evalRightForm_def, evalRight_add, map_add]; rfl

/-- Scalar linearity of `BiForm.evalRightForm`. -/
@[simp]
theorem evalRightForm_smul {r s : ℕ} (c : ℝ) (T : BiForm ℝ V W r s) (w : Fin s → W) :
    (c • T).evalRightForm w = c • T.evalRightForm w := by
  rw [evalRightForm_def, evalRight_smul, map_smul]; rfl

variable (V W) in
private def equivAlternatingToFun (r s : ℕ) :
    BiForm ℝ V W r s →ₗ[ℝ] (V [⋀^Fin r]→ₗ[ℝ] (W [⋀^Fin s]→ₗ[ℝ] ℝ)) :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦
            (TauCeti.alternatingFormEquiv V r x).toAlternatingMap.smulRight
              (TauCeti.alternatingFormEquiv W s y).toAlternatingMap
          map_add' := fun y₁ y₂ ↦ by
            ext u w
            simp only [map_add, ContinuousAlternatingMap.toAlternatingMap_add,
              AlternatingMap.smulRight_apply, add_apply, smul_add]
          map_smul' := fun c y ↦ by
            ext u w
            simp only [map_smul, ContinuousAlternatingMap.toAlternatingMap_smul,
              AlternatingMap.smulRight_apply, RingHom.id_apply, smul_apply, smul_comm c] }
      map_add' := fun x₁ x₂ ↦ by
        refine LinearMap.ext fun y ↦ AlternatingMap.ext fun u ↦ AlternatingMap.ext fun w ↦ ?_
        simp only [map_add, ContinuousAlternatingMap.toAlternatingMap_add, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.add_apply, AlternatingMap.smulRight_apply, add_apply, add_smul]
      map_smul' := fun c x ↦ by
        refine LinearMap.ext fun y ↦ AlternatingMap.ext fun u ↦ AlternatingMap.ext fun w ↦ ?_
        simp only [map_smul, ContinuousAlternatingMap.toAlternatingMap_smul, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, AlternatingMap.smulRight_apply, RingHom.id_apply,
          smul_apply, smul_eq_mul, mul_smul] }

private lemma equivAlternatingToFun_apply {r s : ℕ} (T : BiForm ℝ V W r s)
    (u : Fin r → V) (w : Fin s → W) :
    equivAlternatingToFun V W r s T u w = T.eval u w := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [equivAlternatingToFun, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      AlternatingMap.smulRight_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
      TauCeti.alternatingFormEquiv_apply, smul_apply, smul_eq_mul, eval_tmul]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, add_apply, eval_add, h₁, h₂]

variable (V W) in
private def equivAlternatingInvFunFn (r s : ℕ)
    (f : V [⋀^Fin r]→ₗ[ℝ] (W [⋀^Fin s]→ₗ[ℝ] ℝ)) : BiForm ℝ V W r s :=
  have : Module.Finite ℝ (⋀[ℝ]^r V) :=
    Module.Finite.equiv (TauCeti.alternatingFormEquiv V r).symm
  have : Module.Finite ℝ (⋀[ℝ]^s W) :=
    Module.Finite.equiv (TauCeti.alternatingFormEquiv W s).symm
  (InnerProductSpace.toDual ℝ (BiForm ℝ V W r s)).symm
    (TensorProduct.lift
      ((exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := W) (n := s)
          (N := ℝ)).toLinearMap.comp
        (exteriorPower.alternatingMapLinearEquiv f))).toContinuousLinearMap

private lemma equivAlternatingInvFunFn_eval {r s : ℕ}
    (f : V [⋀^Fin r]→ₗ[ℝ] (W [⋀^Fin s]→ₗ[ℝ] ℝ)) (u : Fin r → V) (w : Fin s → W) :
    (equivAlternatingInvFunFn V W r s f).eval u w = f u w := by
  have : Module.Finite ℝ (⋀[ℝ]^r V) :=
    Module.Finite.equiv (TauCeti.alternatingFormEquiv V r).symm
  have : Module.Finite ℝ (⋀[ℝ]^s W) :=
    Module.Finite.equiv (TauCeti.alternatingFormEquiv W s).symm
  dsimp [equivAlternatingInvFunFn]
  rw [eval_def, InnerProductSpace.toDual_symm_apply]
  simp

variable (V W) in
private def equivAlternatingInvFun (r s : ℕ) :
    (V [⋀^Fin r]→ₗ[ℝ] (W [⋀^Fin s]→ₗ[ℝ] ℝ)) →ₗ[ℝ] BiForm ℝ V W r s where
  toFun := equivAlternatingInvFunFn V W r s
  map_add' f g := ext_eval fun u w ↦ by simp [equivAlternatingInvFunFn_eval]
  map_smul' c f := ext_eval fun u w ↦ by simp [equivAlternatingInvFunFn_eval]

private lemma equivAlternatingInvFun_eval {r s : ℕ}
    (f : V [⋀^Fin r]→ₗ[ℝ] (W [⋀^Fin s]→ₗ[ℝ] ℝ)) (u : Fin r → V) (w : Fin s → W) :
    (equivAlternatingInvFun V W r s f).eval u w = f u w :=
  equivAlternatingInvFunFn_eval f u w

variable (V W) in
/-- Canonical `ℝ`-linear equivalence identifying `(r, s)`-bi-forms `BiForm ℝ V W r s` with
alternating `r`-forms on `V` valued in alternating `s`-forms on `W`. -/
def equivAlternating (r s : ℕ) :
    BiForm ℝ V W r s ≃ₗ[ℝ] (V [⋀^Fin r]→ₗ[ℝ] (W [⋀^Fin s]→ₗ[ℝ] ℝ)) :=
  LinearEquiv.ofLinearMap (equivAlternatingToFun V W r s) (equivAlternatingInvFun V W r s)
    (LinearMap.ext fun f ↦ AlternatingMap.ext fun u ↦ AlternatingMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, equivAlternatingToFun_apply,
        equivAlternatingInvFun_eval])
    (LinearMap.ext fun T ↦ ext_eval fun u w ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, equivAlternatingInvFun_eval,
        equivAlternatingToFun_apply])

/-- Evaluation of `BiForm.equivAlternating` agrees with `BiForm.eval`. -/
@[simp, grind =]
theorem equivAlternating_apply {r s : ℕ} (T : BiForm ℝ V W r s) (u : Fin r → V)
    (w : Fin s → W) :
    equivAlternating V W r s T u w = T.eval u w :=
  equivAlternatingToFun_apply T u w

/-- Evaluation of the inverse of `BiForm.equivAlternating` via `BiForm.eval`. -/
@[simp, grind =]
theorem equivAlternating_symm_eval {r s : ℕ}
    (f : V [⋀^Fin r]→ₗ[ℝ] (W [⋀^Fin s]→ₗ[ℝ] ℝ)) (u : Fin r → V) (w : Fin s → W) :
    ((equivAlternating V W r s).symm f).eval u w = f u w :=
  equivAlternatingInvFun_eval f u w

private def snocEquiv {ι : Type*} (k : ℕ) : (Fin k → ι) × ι ≃ (Fin (k + 1) → ι) where
  toFun p := Fin.snoc p.1 p.2
  invFun g := (fun i ↦ g i.castSucc, g (Fin.last k))
  left_inv p := Prod.ext (funext fun _ ↦ by simp [Fin.snoc_castSucc]) (by simp)
  right_inv g := funext (Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.snoc_castSucc]))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private lemma wedgePow_two_two_eq_sum {m : ℕ} (x : Fin m → ⋀[ℝ]^2 V)
    (y : Fin m → ⋀[ℝ]^2 W) (k : ℕ) :
    BiForm.wedgePow (∑ i : Fin m, x i ⊗ₜ[ℝ] y i) k =
      ∑ f : Fin k → Fin m,
        exteriorPower.wedgePowTwo (x ∘ f) ⊗ₜ[ℝ] exteriorPower.wedgePowTwo (y ∘ f) := by
  induction k with
  | zero => rw [wedgePow_zero, one_def, Fintype.sum_unique]; rfl
  | succ k ih =>
    have hsum := (snocEquiv k).sum_comp
      (fun f : Fin (k + 1) → Fin m ↦ wedgePowTwo (x ∘ f) ⊗ₜ[ℝ] wedgePowTwo (y ∘ f))
    have hprod := Fintype.sum_prod_type
      (fun p : (Fin k → Fin m) × Fin m ↦
        wedgePowTwo (x ∘ snocEquiv k p) ⊗ₜ[ℝ] wedgePowTwo (y ∘ snocEquiv k p))
    rw [wedgePow_succ, ih, ← hsum, hprod]
    simp_rw [map_sum, LinearMap.sum_apply, wedge_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [snocEquiv, wedgePowTwo_succ]; rfl

private lemma alternatingFormEquiv_wedgePowTwo {k : ℕ} (z : Fin k → ⋀[ℝ]^2 W) :
    TauCeti.alternatingFormEquiv W (2 * k) (exteriorPower.wedgePowTwo z) =
      ContinuousAlternatingMap.wedgePowTwo fun i ↦ TauCeti.alternatingFormEquiv W 2 (z i) := by
  induction k with
  | zero =>
    ext w
    rw [wedgePowTwo_zero, TauCeti.alternatingFormEquiv_apply, zeroEquiv_symm_apply, one_smul,
      ContinuousAlternatingMap.wedgePowTwo_zero, ContinuousAlternatingMap.constOfIsEmpty_apply]
    have h0 : (0 : Fin 0 → W) = w := Subsingleton.elim _ _
    rw [← h0, inner_ιMulti_ιMulti, Matrix.det_isEmpty]
  | succ k ih =>
    change TauCeti.alternatingFormEquiv W (2 * k + 2)
        (exteriorPower.wedge ℝ W (2 * k) 2 (wedgePowTwo fun i ↦ z i.castSucc) (z (Fin.last k))) =
      ContinuousAlternatingMap.wedgePowTwo fun i ↦ TauCeti.alternatingFormEquiv W 2 (z i)
    rw [TauCeti.alternatingFormEquiv_wedge, ih, ContinuousAlternatingMap.wedgePowTwo_succ]

private lemma prod_smul_algebra {A : Type*} [Ring A] [Algebra ℝ A] {k : ℕ}
    (c : Fin k → ℝ) (a : Fin k → A) :
    (List.ofFn fun j : Fin k ↦ c j • a j).prod =
      (∏ j : Fin k, c j) • (List.ofFn a).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Fin.prod_univ_castSucc]
    change (List.ofFn fun j : Fin k ↦ c j.castSucc • a j.castSucc).prod *
        (c (Fin.last k) • a (Fin.last k)) = _
    rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (∏ _, _)]

private lemma prod_ofFn_sum {A : Type*} [Ring A] {m k : ℕ} (g : Fin k → Fin m → A) :
    (List.ofFn fun j : Fin k ↦ ∑ i : Fin m, g j i).prod =
      ∑ f : Fin k → Fin m, (List.ofFn fun j : Fin k ↦ g j (f j)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum := (snocEquiv k).sum_comp
      (fun f : Fin (k + 1) → Fin m ↦ (List.ofFn fun j : Fin (k + 1) ↦ g j (f j)).prod)
    rw [← hsum, Fintype.sum_prod_type]
    simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    change (List.ofFn fun j : Fin k ↦ ∑ i : Fin m, g j.castSucc i).prod *
        (∑ i : Fin m, g (Fin.last k) i) = _
    rw [ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [snocEquiv, Fin.snoc_castSucc]

omit [FiniteDimensional ℝ V] in
/-- Evaluation of the `k`-th wedge power of a `(2, 2)`-bi-form `T` on `w : Fin (2 * k) → W`,
expressed inside `ExteriorAlgebra ℝ V`. -/
theorem evalRight_wedgePow_two_two (T : BiForm ℝ V W 2 2) (k : ℕ) (w : Fin (2 * k) → W) :
    ((BiForm.wedgePow T k).evalRight w : ExteriorAlgebra ℝ V) =
      ((2 : ℝ) ^ k)⁻¹ • ∑ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ •
        (List.ofFn fun j : Fin k ↦
          (T.evalRight ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)] :
            ExteriorAlgebra ℝ V)).prod := by
  obtain ⟨m, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq T
  rw [wedgePow_two_two_eq_sum, evalRight_sum, Submodule.coe_sum]
  have hterm (f : Fin k → Fin m) :
      ((evalRight (wedgePowTwo (x ∘ f) ⊗ₜ[ℝ] wedgePowTwo (y ∘ f)) w : ⋀[ℝ]^(2 * k) V) :
          ExteriorAlgebra ℝ V) =
        ((2 : ℝ) ^ k)⁻¹ • ∑ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ •
          (List.ofFn fun j : Fin k ↦
            ⟪y (f j), ιMulti ℝ 2 ![w (σ ⟨2 * j.val, by omega⟩),
                w (σ ⟨2 * j.val + 1, by omega⟩)]⟫ • (x (f j) : ExteriorAlgebra ℝ V)).prod := by
    rw [evalRight_tmul, SetLike.val_smul, coe_wedgePowTwo,
      ← TauCeti.alternatingFormEquiv_apply, alternatingFormEquiv_wedgePowTwo,
      ContinuousAlternatingMap.wedgePowTwo_apply, mul_smul, Finset.sum_smul]
    refine congrArg (((2 : ℝ) ^ k)⁻¹ • ·) (Finset.sum_congr rfl fun σ _ ↦ ?_)
    rw [smul_assoc]
    refine congrArg (Equiv.Perm.sign σ • ·) ?_
    rw [← prod_smul_algebra]
    simp only [TauCeti.alternatingFormEquiv_apply, Function.comp_apply]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  refine congrArg (((2 : ℝ) ^ k)⁻¹ • ·) (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [← Finset.smul_sum]
  refine congrArg (Equiv.Perm.sign σ • ·) ?_
  have hprod :
      (List.ofFn fun j : Fin k ↦
          ((BiForm.evalRight (∑ i : Fin m, x i ⊗ₜ[ℝ] y i)
              ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)] : ⋀[ℝ]^2 V) :
            ExteriorAlgebra ℝ V)).prod =
        (List.ofFn fun j : Fin k ↦ ∑ i : Fin m,
          ⟪y i, ιMulti ℝ 2 ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)]⟫ •
            (x i : ExteriorAlgebra ℝ V)).prod := by
    congr 1
    refine List.ofFn_inj.mpr (funext fun j ↦ ?_)
    simp [evalRight_sum]
  rw [hprod, prod_ofFn_sum]

omit [FiniteDimensional ℝ V] in
/-- Evaluation of the `k`-th wedge power of a `(2, 2)`-bi-form `T` on `w : Fin (2 * k) → W`,
expressed in `⋀[ℝ]^(2 * k) V` via `exteriorPower.wedgePowTwo`. -/
theorem evalRight_wedgePow_two_two_eq_wedgePowTwo (T : BiForm ℝ V W 2 2) (k : ℕ)
    (w : Fin (2 * k) → W) :
    (BiForm.wedgePow T k).evalRight w =
      ((2 : ℝ) ^ k)⁻¹ • ∑ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ •
        exteriorPower.wedgePowTwo fun j : Fin k ↦
          T.evalRight ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)] := by
  apply Subtype.ext
  rw [evalRight_wedgePow_two_two]
  simp [SetLike.val_smul, Units.smul_def, coe_wedgePowTwo]

/-- Evaluation of `(BiForm.wedgePow T k).evalRightForm w` as a signed permutation average of
`ContinuousAlternatingMap.wedgePowTwo` applied to `T.evalRightForm` on permuted pairs. -/
theorem evalRightForm_wedgePow_two_two (T : BiForm ℝ V W 2 2) (k : ℕ)
    (w : Fin (2 * k) → W) :
    (BiForm.wedgePow T k).evalRightForm w =
      ((2 : ℝ) ^ k)⁻¹ • ∑ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ •
        ContinuousAlternatingMap.wedgePowTwo fun j : Fin k ↦
          T.evalRightForm ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)] := by
  rw [evalRightForm_def, evalRight_wedgePow_two_two_eq_wedgePowTwo, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, Units.smul_def, alternatingFormEquiv_wedgePowTwo]
  rfl

/-- Complete evaluation of the `k`-th wedge power of a `(2, 2)`-bi-form `T` on
`u : Fin (2 * k) → V` and `w : Fin (2 * k) → W` as a double signed permutation average. -/
theorem eval_wedgePow_two_two (T : BiForm ℝ V W 2 2) (k : ℕ) (u : Fin (2 * k) → V)
    (w : Fin (2 * k) → W) :
    (BiForm.wedgePow T k).eval u w =
      ((4 : ℝ) ^ k)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * k)), ∑ τ : Equiv.Perm (Fin (2 * k)),
        (Equiv.Perm.sign σ * Equiv.Perm.sign τ) •
          ∏ j : Fin k, T.eval
            ![u (τ ⟨2 * j.val, by omega⟩), u (τ ⟨2 * j.val + 1, by omega⟩)]
            ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)] := by
  rw [← evalRightForm_apply, evalRightForm_wedgePow_two_two, smul_apply, sum_apply, smul_eq_mul]
  have hterm (σ : Equiv.Perm (Fin (2 * k))) :
      (Equiv.Perm.sign σ • ContinuousAlternatingMap.wedgePowTwo fun j : Fin k ↦
          T.evalRightForm ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)]) u =
        ((2 : ℝ) ^ k)⁻¹ * ∑ τ : Equiv.Perm (Fin (2 * k)),
          (Equiv.Perm.sign σ * Equiv.Perm.sign τ) •
            ∏ j : Fin k, T.eval
              ![u (τ ⟨2 * j.val, by omega⟩), u (τ ⟨2 * j.val + 1, by omega⟩)]
              ![w (σ ⟨2 * j.val, by omega⟩), w (σ ⟨2 * j.val + 1, by omega⟩)] := by
    rw [smul_apply, ContinuousAlternatingMap.wedgePowTwo_apply, ← mul_smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [smul_smul]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ evalRightForm_apply _ _ _
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv]

end BiForm

/-! ### 4. Curvature Structures and Symmetric Double Two-Forms -/

namespace DoubleForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An `(r, r)`-double form `T : DoubleForm ℝ V r r` is a curvature structure if and only if
its evaluation `T.eval u w` is symmetric in `u` and `w`. -/
theorem isCurvatureStructure_iff_eval {r : ℕ} (T : DoubleForm ℝ V r r) :
    T.IsCurvatureStructure ↔ ∀ u w : Fin r → V, T.eval u w = T.eval w u := by
  rw [isCurvatureStructure_iff]
  refine ⟨fun h u w ↦ ?_, fun h ↦ BiForm.ext_eval fun u w ↦ ?_⟩
  · simpa [transpose_def, BiForm.eval_swap] using
      congrArg (fun S : DoubleForm ℝ V r r ↦ S.eval w u) h
  · simpa [transpose_def, BiForm.eval_swap] using (h u w).symm

variable (V) in
/-- Canonical `ℝ`-linear equivalence identifying `DifferentialGeometry.DoubleForm ℝ V p q` with
`PaperLib.DoubleForm ℝ V p q = V [⋀^Fin p]→ₗ[ℝ] (V [⋀^Fin q]→ₗ[ℝ] ℝ)`. -/
def equivAlternatingDoubleForm (p q : ℕ) :
    DifferentialGeometry.DoubleForm ℝ V p q ≃ₗ[ℝ] PaperLib.DoubleForm ℝ V p q :=
  BiForm.equivAlternating V V p q

/-- Definitional unfolding of `DoubleForm.equivAlternatingDoubleForm`. -/
theorem equivAlternatingDoubleForm_def (p q : ℕ) :
    equivAlternatingDoubleForm V p q = BiForm.equivAlternating V V p q := by rfl

/-- Evaluation of `DoubleForm.equivAlternatingDoubleForm` agrees with `BiForm.eval`. -/
@[simp, grind =]
theorem equivAlternatingDoubleForm_apply {p q : ℕ}
    (T : DifferentialGeometry.DoubleForm ℝ V p q) (u : Fin p → V) (w : Fin q → V) :
    equivAlternatingDoubleForm V p q T u w = T.eval u w :=
  BiForm.equivAlternating_apply T u w

/-- Evaluation of the inverse of `DoubleForm.equivAlternatingDoubleForm` via `BiForm.eval`. -/
@[simp, grind =]
theorem equivAlternatingDoubleForm_symm_eval {p q : ℕ} (f : PaperLib.DoubleForm ℝ V p q)
    (u : Fin p → V) (w : Fin q → V) :
    ((equivAlternatingDoubleForm V p q).symm f).eval u w = f u w :=
  BiForm.equivAlternating_symm_eval f u w

/-- A `(2, 2)`-double form `T` is a curvature structure if and only if its alternating
representation lies in `PaperLib.SymDoubleTwoForm ℝ V`. -/
theorem isCurvatureStructure_iff_mem_symDoubleTwoForm
    {T : DifferentialGeometry.DoubleForm ℝ V 2 2} :
    T.IsCurvatureStructure ↔
      equivAlternatingDoubleForm V 2 2 T ∈ PaperLib.SymDoubleTwoForm ℝ V := by
  rw [isCurvatureStructure_iff_eval, PaperLib.mem_symDoubleTwoForm_iff]
  simp only [equivAlternatingDoubleForm_apply]

variable (V) in
/-- Canonical `ℝ`-linear equivalence between degree-`2` curvature structures
`curvatureStructures ℝ V 2` and symmetric double `2`-forms `PaperLib.SymDoubleTwoForm ℝ V`. -/
def equivSymDoubleTwoForm : curvatureStructures ℝ V 2 ≃ₗ[ℝ] PaperLib.SymDoubleTwoForm ℝ V where
  toFun T := ⟨equivAlternatingDoubleForm V 2 2 T.val,
    isCurvatureStructure_iff_mem_symDoubleTwoForm.mp
        ((mem_curvatureStructures_iff T.val).mp T.property)⟩
  invFun ω := ⟨(equivAlternatingDoubleForm V 2 2).symm ω.val, by
    rw [mem_curvatureStructures_iff, isCurvatureStructure_iff_mem_symDoubleTwoForm,
      LinearEquiv.apply_symm_apply]
    exact ω.property⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv T := Subtype.ext ((equivAlternatingDoubleForm V 2 2).symm_apply_apply T.val)
  right_inv ω := Subtype.ext ((equivAlternatingDoubleForm V 2 2).apply_symm_apply ω.val)

/-- Underlying symmetric double `2`-form of `DoubleForm.equivSymDoubleTwoForm`. -/
@[simp]
theorem equivSymDoubleTwoForm_apply (T : curvatureStructures ℝ V 2) :
    (equivSymDoubleTwoForm V T).val = equivAlternatingDoubleForm V 2 2 T.val := by rfl

end DoubleForm

end DifferentialGeometry
