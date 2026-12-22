module

public import PaperLib.Analysis.MellinTransform.Differential
public import PaperLib.Analysis.MellinTransform.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Commuting Partial Euler Operators and Mellin--Barnes Differential Systems

Scale-invariant differential algebra of the commuting partial Euler homogeneity operators
`ϑ_j = x_j ∂_{x_j}` on `posOrthant p = (0, ∞)^p ⊆ (Fin p → ℝ)` and the Mellin--Barnes
hypergeometric PDE system theorem translating polynomial difference relations into linear PDEs:
1. **Partial derivatives, partial Euler operators, and multivariate polynomial Euler action**:
   `piPartialDeriv`, `piPartialDeriv_eq_fderiv`, `partialEulerOp`, `negPartialEulerOp`,
   `multiEulerIter`, `evalNegPartialEuler`, 1D bridge to `eulerHomogOp`, and `@[simp]` API.
2. **Falling-factorial expansion of iterated Euler operators**:
   `fallingEulerOp`, `fallingEulerOp_complex`, `fallingEulerOp_eq_pow_smul_iteratedDeriv`,
   `fallingEulerOp_eq_pow_mul_iteratedDeriv_complex`, `fallingPartialEulerOp`,
   `fallingPartialEulerOp_eq_pow_smul_iteratedDeriv`.
3. **Commutativity, polynomial algebra homomorphism, and monomial eigenfunctions**:
   `ContDiffOn ℝ ⊤` preservation, `partialEulerOp_comm`, `negPartialEulerOp_comm`,
   `evalNegPartialEuler_{add,smul,mul,finset_prod}`, `negPartialEulerOp_cpow_monomial`,
   `evalNegPartialEuler_cpow_monomial`.
4. **Mellin--Barnes hypergeometric PDE system**:
   `evalNegPartialEuler_mvMellinInv_of_exp_decay`, `evalNegPartialEuler_mvMellinInv_pde`,
   `evalNegPartialEuler_mvMellinInv_pde_complex`.
5. **Non-vacuity and sharpness witnesses**:
   `negPartialEulerOp_exp_neg_witness`, `evalNegPartialEuler_gamma_pde_witness`,
   `exists_negPartialEulerOp_mul_coord_ne`.

## References

* Wayne Lawton, *An Explanation of Mellin's 1921 Paper*, arXiv:2110.00281 (2021) (source
  licensed under CC BY 4.0).
-/
public section
open Filter Set Real Complex Metric
open scoped Topology ContDiff
namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### 1. Partial Derivatives, Partial Euler Operators, and Multivariate Polynomial Action -/
section PartialEulerDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinatewise `j`-th partial derivative of `y : (Fin p → ℝ) → E` at `x : Fin p → ℝ`. -/
noncomputable def piPartialDeriv {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) : E :=
  deriv (fun t : ℝ ↦ y (Function.update x j t)) (x j)

theorem piPartialDeriv_def {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    piPartialDeriv j y = fun x ↦ deriv (fun t : ℝ ↦ y (Function.update x j t)) (x j) := by rfl
@[simp, grind =]
theorem piPartialDeriv_apply {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    piPartialDeriv j y x = deriv (fun t : ℝ ↦ y (Function.update x j t)) (x j) := by rfl

/-- When `y` is Fréchet differentiable at `x`, `piPartialDeriv j y x` equals
`fderiv ℝ y x (Pi.single j 1)`. -/
theorem piPartialDeriv_eq_fderiv {p : ℕ} {j : Fin p} {y : (Fin p → ℝ) → E} {x : Fin p → ℝ}
    (hy : DifferentiableAt ℝ y x) : piPartialDeriv j y x = fderiv ℝ y x (Pi.single j 1) := by
  classical
  have hf : HasFDerivAt y (fderiv ℝ y x) (Function.update x j (x j)) := by
    simpa only [Function.update_eq_self] using hy.hasFDerivAt
  exact (hf.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))).deriv

@[simp] theorem piPartialDeriv_zero {p : ℕ} (j : Fin p) :
    piPartialDeriv j (0 : (Fin p → ℝ) → E) = 0 := by ext x; simp
@[simp] theorem piPartialDeriv_const {p : ℕ} (j : Fin p) (c : E) :
    piPartialDeriv j (fun _ : Fin p → ℝ ↦ c) = 0 := by ext x; simp
@[simp] theorem piPartialDeriv_neg {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    piPartialDeriv j (-y) = -piPartialDeriv j y := by ext x; simp
@[simp] theorem piPartialDeriv_const_smul {p : ℕ} (j : Fin p) {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (y : (Fin p → ℝ) → E) :
    piPartialDeriv j (c • y) = c • piPartialDeriv j y := by
  ext x; simp only [piPartialDeriv_apply, Pi.smul_apply]
  exact deriv_const_smul_field c (fun t : ℝ ↦ y (Function.update x j t))

/-- Local congruence: if `y₁ =ᶠ[𝓝 x] y₂`, then `piPartialDeriv j y₁ x = piPartialDeriv j y₂ x`. -/
theorem piPartialDeriv_congr_nhds {p : ℕ} (j : Fin p) {y₁ y₂ : (Fin p → ℝ) → E} {x : Fin p → ℝ}
    (h : y₁ =ᶠ[𝓝 x] y₂) : piPartialDeriv j y₁ x = piPartialDeriv j y₂ x := by
  classical
  have hcont : ContinuousAt (Function.update x j) (x j) :=
    (hasDerivAt_update x j (x j)).continuousAt
  have hev : (fun t : ℝ ↦ y₁ (Function.update x j t)) =ᶠ[𝓝 (x j)]
      (fun t : ℝ ↦ y₂ (Function.update x j t)) := by
    have hmem : y₁ =ᶠ[𝓝 (Function.update x j (x j))] y₂ := by rwa [Function.update_eq_self]
    exact hcont.tendsto.eventually hmem
  exact hev.deriv_eq

/-- Partial Euler homogeneity operator `ϑ_j = x_j ∂_{x_j}` on `(Fin p → ℝ) → E`. -/
noncomputable def partialEulerOp {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) : E :=
  x j • piPartialDeriv j y x
/-- Negated partial Euler operator `-ϑ_j = -x_j ∂_{x_j}` on `(Fin p → ℝ) → E`. -/
noncomputable def negPartialEulerOp {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) : E :=
  -partialEulerOp j y x

theorem partialEulerOp_def {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    partialEulerOp j y = fun x ↦ x j • piPartialDeriv j y x := by rfl
@[simp, grind =]
theorem partialEulerOp_apply {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    partialEulerOp j y x = x j • piPartialDeriv j y x := by rfl
theorem negPartialEulerOp_def {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    negPartialEulerOp j y = fun x ↦ -partialEulerOp j y x := by rfl
@[simp, grind =]
theorem negPartialEulerOp_apply {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    negPartialEulerOp j y x = -partialEulerOp j y x := by rfl

@[simp] theorem partialEulerOp_zero {p : ℕ} (j : Fin p) :
    partialEulerOp j (0 : (Fin p → ℝ) → E) = 0 := by ext x; simp
@[simp] theorem partialEulerOp_const {p : ℕ} (j : Fin p) (c : E) :
    partialEulerOp j (fun _ : Fin p → ℝ ↦ c) = 0 := by ext x; simp
@[simp] theorem partialEulerOp_neg {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    partialEulerOp j (-y) = -partialEulerOp j y := by ext x; simp
@[simp] theorem partialEulerOp_const_smul {p : ℕ} (j : Fin p) {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (y : (Fin p → ℝ) → E) :
    partialEulerOp j (c • y) = c • partialEulerOp j y := by
  ext x; simp only [partialEulerOp_apply, piPartialDeriv_const_smul, Pi.smul_apply, smul_comm]
@[simp] theorem negPartialEulerOp_zero {p : ℕ} (j : Fin p) :
    negPartialEulerOp j (0 : (Fin p → ℝ) → E) = 0 := by ext x; simp
@[simp] theorem negPartialEulerOp_const {p : ℕ} (j : Fin p) (c : E) :
    negPartialEulerOp j (fun _ : Fin p → ℝ ↦ c) = 0 := by ext x; simp
@[simp] theorem negPartialEulerOp_neg {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    negPartialEulerOp j (-y) = -negPartialEulerOp j y := by ext x; simp
@[simp] theorem negPartialEulerOp_const_smul {p : ℕ} (j : Fin p) {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (y : (Fin p → ℝ) → E) :
    negPartialEulerOp j (c • y) = c • negPartialEulerOp j y := by
  ext x; simp only [negPartialEulerOp_apply, partialEulerOp_const_smul, Pi.smul_apply, smul_neg]

/-- Pointwise additivity of `partialEulerOp j` when both slices are differentiable at `x j`. -/
theorem partialEulerOp_add {p : ℕ} (j : Fin p) {y₁ y₂ : (Fin p → ℝ) → E} {x : Fin p → ℝ}
    (h₁ : DifferentiableAt ℝ (fun t : ℝ ↦ y₁ (Function.update x j t)) (x j))
    (h₂ : DifferentiableAt ℝ (fun t : ℝ ↦ y₂ (Function.update x j t)) (x j)) :
    partialEulerOp j (y₁ + y₂) x = partialEulerOp j y₁ x + partialEulerOp j y₂ x := by
  simp only [partialEulerOp_apply, piPartialDeriv_apply, Pi.add_apply]
  change x j • deriv ((fun t : ℝ ↦ y₁ (Function.update x j t)) +
      (fun t : ℝ ↦ y₂ (Function.update x j t))) (x j) = _
  rw [deriv_add h₁ h₂, smul_add]
/-- Pointwise additivity of `negPartialEulerOp j` when both slices are differentiable at `x j`. -/
theorem negPartialEulerOp_add {p : ℕ} (j : Fin p) {y₁ y₂ : (Fin p → ℝ) → E} {x : Fin p → ℝ}
    (h₁ : DifferentiableAt ℝ (fun t : ℝ ↦ y₁ (Function.update x j t)) (x j))
    (h₂ : DifferentiableAt ℝ (fun t : ℝ ↦ y₂ (Function.update x j t)) (x j)) :
    negPartialEulerOp j (y₁ + y₂) x = negPartialEulerOp j y₁ x + negPartialEulerOp j y₂ x := by
  simp only [negPartialEulerOp_apply, partialEulerOp_add j h₁ h₂, neg_add]
/-- Local neighborhood congruence for `partialEulerOp j`. -/
theorem partialEulerOp_congr_nhds {p : ℕ} (j : Fin p) {y₁ y₂ : (Fin p → ℝ) → E} {x : Fin p → ℝ}
    (h : y₁ =ᶠ[𝓝 x] y₂) : partialEulerOp j y₁ x = partialEulerOp j y₂ x := by
  rw [partialEulerOp_apply, partialEulerOp_apply, piPartialDeriv_congr_nhds j h]
/-- Open-set congruence for `partialEulerOp j`. -/
theorem partialEulerOp_congr_open {p : ℕ} (j : Fin p) {y₁ y₂ : (Fin p → ℝ) → E}
    {U : Set (Fin p → ℝ)} (hU : IsOpen U) (h : Set.EqOn y₁ y₂ U) :
    Set.EqOn (partialEulerOp j y₁) (partialEulerOp j y₂) U :=
  fun _ hx ↦ partialEulerOp_congr_nhds j (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)
/-- Local neighborhood congruence for `negPartialEulerOp j`. -/
theorem negPartialEulerOp_congr_nhds {p : ℕ} (j : Fin p) {y₁ y₂ : (Fin p → ℝ) → E} {x : Fin p → ℝ}
    (h : y₁ =ᶠ[𝓝 x] y₂) : negPartialEulerOp j y₁ x = negPartialEulerOp j y₂ x := by
  simp only [negPartialEulerOp_apply, partialEulerOp_congr_nhds j h]
/-- Open-set congruence for `negPartialEulerOp j`. -/
theorem negPartialEulerOp_congr_open {p : ℕ} (j : Fin p) {y₁ y₂ : (Fin p → ℝ) → E}
    {U : Set (Fin p → ℝ)} (hU : IsOpen U) (h : Set.EqOn y₁ y₂ U) :
    Set.EqOn (negPartialEulerOp j y₁) (negPartialEulerOp j y₂) U :=
  fun _ hx ↦ negPartialEulerOp_congr_nhds j (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h)
/-- Slice-level 1D bridge to `MeasureTheory.eulerHomogOp`. -/
theorem partialEulerOp_eq_eulerHomogOp_slice {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E)
    (x : Fin p → ℝ) :
    partialEulerOp j y x = eulerHomogOp (fun t : ℝ ↦ y (Function.update x j t)) (x j) := by
  simp [eulerHomogOp_apply]
/-- Exact 1D bridge (`p = 1`) identifying `partialEulerOp 0` with `eulerHomogOp`. -/
theorem partialEulerOp_fin_one (y : (Fin 1 → ℝ) → E) (t : ℝ) :
    partialEulerOp 0 y (fun _ ↦ t) = eulerHomogOp (fun s : ℝ ↦ y (fun _ ↦ s)) t := by
  rw [partialEulerOp_eq_eulerHomogOp_slice]
  have heq : (fun s : ℝ ↦ y (Function.update (fun _ : Fin 1 ↦ t) 0 s)) =
      fun s : ℝ ↦ y (fun _ ↦ s) := by ext s; congr 1; ext i; fin_cases i; simp
  rw [heq]
end PartialEulerDefs

section PolynomialEulerDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Multi-index composition `((-ϑ_0)^[α 0] ∘ ⋯ ∘ (-ϑ_{p-1})^[α (p-1)])(y)` in coordinate order
`0, 1, ..., p - 1`, defined by `Fin.foldl p (fun g i ↦ (negPartialEulerOp i)^[α i] g) y`. -/
noncomputable def multiEulerIter {p : ℕ} (α : Fin p →₀ ℕ) (y : (Fin p → ℝ) → E) :
    (Fin p → ℝ) → E := Fin.foldl p (fun g i ↦ (negPartialEulerOp i)^[α i] g) y
theorem multiEulerIter_def {p : ℕ} (α : Fin p →₀ ℕ) (y : (Fin p → ℝ) → E) :
    multiEulerIter α y = Fin.foldl p (fun g i ↦ (negPartialEulerOp i)^[α i] g) y := by rfl
private lemma foldl_id_of_all_id {p : ℕ} {E : Type*} : ∀ (k : ℕ)
    (φ : Fin k → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)) (y : (Fin p → ℝ) → E),
    (∀ i, φ i = id) → Fin.foldl k (fun g i ↦ φ i g) y = y := by
  intro k φ y hφ; induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, hφ (Fin.last k), id_eq]
    exact ih (fun i ↦ φ i.castSucc) fun i ↦ hφ i.castSucc
private lemma foldl_hom_eq {p : ℕ} {E : Type*} (T : ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)) :
    ∀ (k : ℕ) (f : Fin k → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)),
    (∀ i g, f i (T g) = T (f i g)) → ∀ g, Fin.foldl k (fun h i ↦ f i h) (T g) =
      T (Fin.foldl k (fun h i ↦ f i h) g) := by
  intro k f hf g; induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih (fun i ↦ f i.castSucc) (fun i ↦ hf _) g, hf]

@[simp] theorem multiEulerIter_zero_index {p : ℕ} (y : (Fin p → ℝ) → E) :
    multiEulerIter (0 : Fin p →₀ ℕ) y = y :=
  foldl_id_of_all_id p (fun i g ↦ (negPartialEulerOp i)^[(0 : Fin p →₀ ℕ) i] g) y
    fun _ ↦ by ext g x; simp

@[simp] theorem multiEulerIter_zero_fun {p : ℕ} (α : Fin p →₀ ℕ) :
    multiEulerIter α (0 : (Fin p → ℝ) → E) = 0 := by
  unfold multiEulerIter
  have hfold : ∀ (k : ℕ) (f : Fin k → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)),
      (∀ i, f i 0 = 0) → Fin.foldl k (fun g i ↦ f i g) (0 : (Fin p → ℝ) → E) = 0 := by
    intro k f hf; induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.foldl_succ_last, ih (fun i ↦ f i.castSucc) fun i ↦ hf _, hf (Fin.last k)]
  refine hfold p (fun i g ↦ (negPartialEulerOp i)^[α i] g) fun i ↦ ?_
  induction α i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, negPartialEulerOp_zero]

@[simp] theorem multiEulerIter_neg {p : ℕ} (α : Fin p →₀ ℕ) (y : (Fin p → ℝ) → E) :
    multiEulerIter α (-y) = -multiEulerIter α y := by
  refine foldl_hom_eq (fun g : (Fin p → ℝ) → E ↦ -g) p
    (fun i g ↦ (negPartialEulerOp i)^[α i] g) (fun i g ↦ ?_) y
  induction α i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', negPartialEulerOp_neg]

@[simp] theorem multiEulerIter_const_smul {p : ℕ} {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (α : Fin p →₀ ℕ) (c : 𝕜) (y : (Fin p → ℝ) → E) :
    multiEulerIter α (c • y) = c • multiEulerIter α y := by
  refine foldl_hom_eq (fun g : (Fin p → ℝ) → E ↦ c • g) p
    (fun i g ↦ (negPartialEulerOp i)^[α i] g) (fun i g ↦ ?_) y
  induction α i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      negPartialEulerOp_const_smul]

private lemma negPartialEulerOp_iterate_congr_open {p : ℕ} (i : Fin p) (n : ℕ)
    {y₁ y₂ : (Fin p → ℝ) → E} {U : Set (Fin p → ℝ)} (hU : IsOpen U) (h : Set.EqOn y₁ y₂ U) :
    Set.EqOn ((negPartialEulerOp i)^[n] y₁) ((negPartialEulerOp i)^[n] y₂) U := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact negPartialEulerOp_congr_open i hU ih

/-- Open-set congruence for `multiEulerIter α`. -/
theorem multiEulerIter_congr_open {p : ℕ} (α : Fin p →₀ ℕ) {y₁ y₂ : (Fin p → ℝ) → E}
    {U : Set (Fin p → ℝ)} (hU : IsOpen U) (h : Set.EqOn y₁ y₂ U) :
    Set.EqOn (multiEulerIter α y₁) (multiEulerIter α y₂) U := by
  unfold multiEulerIter
  have hfold : ∀ (k : ℕ) (f : Fin k → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)),
      (∀ i g₁ g₂, Set.EqOn g₁ g₂ U → Set.EqOn (f i g₁) (f i g₂) U) →
      Set.EqOn (Fin.foldl k (fun g i ↦ f i g) y₁) (Fin.foldl k (fun g i ↦ f i g) y₂) U := by
    intro k f hf; induction k with
    | zero => exact h
    | succ k ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      exact hf _ _ _ (ih (fun i ↦ f i.castSucc) fun i ↦ hf _)
  exact hfold p (fun i g ↦ (negPartialEulerOp i)^[α i] g)
    fun i _ _ h' ↦ negPartialEulerOp_iterate_congr_open i (α i) hU h'

/-- Evaluation of a multivariate complex polynomial `P : MvPolynomial (Fin p) ℂ` at the negated
partial Euler operators `(-ϑ_0, ..., -ϑ_{p-1})` acting on `y : (Fin p → ℝ) → E`. -/
noncomputable def evalNegPartialEuler [NormedSpace ℂ E] {p : ℕ}
    (P : MvPolynomial (Fin p) ℂ) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) : E :=
  ∑ α ∈ P.support, P.coeff α • multiEulerIter α y x

theorem evalNegPartialEuler_def [NormedSpace ℂ E] {p : ℕ} (P : MvPolynomial (Fin p) ℂ)
    (y : (Fin p → ℝ) → E) :
    evalNegPartialEuler P y = fun x ↦ ∑ α ∈ P.support, P.coeff α • multiEulerIter α y x := by rfl

@[grind =]
theorem evalNegPartialEuler_apply [NormedSpace ℂ E] {p : ℕ} (P : MvPolynomial (Fin p) ℂ)
    (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    evalNegPartialEuler P y x = ∑ α ∈ P.support, P.coeff α • multiEulerIter α y x := by rfl

@[simp] theorem evalNegPartialEuler_zero [NormedSpace ℂ E] {p : ℕ} (y : (Fin p → ℝ) → E)
    (x : Fin p → ℝ) : evalNegPartialEuler (0 : MvPolynomial (Fin p) ℂ) y x = 0 := by
  simp [evalNegPartialEuler_apply]

@[simp] theorem evalNegPartialEuler_zero_fun [NormedSpace ℂ E] {p : ℕ}
    (P : MvPolynomial (Fin p) ℂ) (x : Fin p → ℝ) :
    evalNegPartialEuler P (0 : (Fin p → ℝ) → E) x = 0 := by simp [evalNegPartialEuler_apply]

@[simp] theorem evalNegPartialEuler_C [NormedSpace ℂ E] {p : ℕ} (c : ℂ) (y : (Fin p → ℝ) → E)
    (x : Fin p → ℝ) :
    evalNegPartialEuler (MvPolynomial.C c : MvPolynomial (Fin p) ℂ) y x = c • y x := by
  classical
  rw [evalNegPartialEuler_apply, MvPolynomial.C_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial]
    simp only [hc, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_monomial,
      multiEulerIter_zero_index]

@[simp] theorem evalNegPartialEuler_one [NormedSpace ℂ E] {p : ℕ} (y : (Fin p → ℝ) → E)
    (x : Fin p → ℝ) : evalNegPartialEuler (1 : MvPolynomial (Fin p) ℂ) y x = y x := by
  simpa using evalNegPartialEuler_C (1 : ℂ) y x

private lemma multiEulerIter_single_one {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    multiEulerIter (Finsupp.single j 1) y = negPartialEulerOp j y := by
  unfold multiEulerIter
  have hfold : ∀ (k : ℕ) (f : Fin k → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)) (g : (Fin p → ℝ) → E)
      (a : Fin k), (∀ i : Fin k, i ≠ a → f i = id) → Fin.foldl k (fun h i ↦ f i h) g = f a g := by
    intro k; induction k with
    | zero => intro _ _ a _; exact Fin.elim0 a
    | succ k ih =>
      intro f g a ha; rw [Fin.foldl_succ_last]
      induction a using Fin.lastCases with
      | last =>
        rw [foldl_id_of_all_id k (fun i ↦ f i.castSucc) g
          fun i ↦ ha i.castSucc (Fin.castSucc_lt_last i).ne]
      | cast a' =>
        have hne : Fin.last k ≠ a'.castSucc := (Fin.castSucc_lt_last a').ne.symm
        rw [ha (Fin.last k) hne, id_eq]
        exact ih (fun i ↦ f i.castSucc) g a' fun i hi ↦ ha i.castSucc (Fin.castSucc_inj.ne.mpr hi)
  have hres := hfold p (fun i g ↦ (negPartialEulerOp i)^[Finsupp.single j 1 i] g) y j
    fun i hij ↦ by
      have h0 : Finsupp.single j 1 i = 0 := Finsupp.single_eq_of_ne hij
      ext g x; simp [h0]
  simpa only [Finsupp.single_eq_same, Function.iterate_one] using hres

@[simp] theorem evalNegPartialEuler_X [NormedSpace ℂ E] {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E)
    (x : Fin p → ℝ) :
    evalNegPartialEuler (MvPolynomial.X j : MvPolynomial (Fin p) ℂ) y x =
      negPartialEulerOp j y x := by
  rw [evalNegPartialEuler_apply, MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp [multiEulerIter_single_one]

@[simp] theorem evalNegPartialEuler_neg_fun [NormedSpace ℂ E] {p : ℕ}
    (P : MvPolynomial (Fin p) ℂ) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    evalNegPartialEuler P (-y) x = -evalNegPartialEuler P y x := by
  simp [evalNegPartialEuler_apply, smul_neg, Finset.sum_neg_distrib]

@[simp] theorem evalNegPartialEuler_const_smul_fun [NormedSpace ℂ E] {p : ℕ}
    (P : MvPolynomial (Fin p) ℂ) (c : ℂ) (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    evalNegPartialEuler P (c • y) x = c • evalNegPartialEuler P y x := by
  simp [evalNegPartialEuler_apply, Finset.smul_sum, smul_comm _ c]

/-- Open-set congruence for `evalNegPartialEuler P`. -/
theorem evalNegPartialEuler_congr_open [NormedSpace ℂ E] {p : ℕ} (P : MvPolynomial (Fin p) ℂ)
    {y₁ y₂ : (Fin p → ℝ) → E} {U : Set (Fin p → ℝ)} (hU : IsOpen U) (h : Set.EqOn y₁ y₂ U) :
    Set.EqOn (evalNegPartialEuler P y₁) (evalNegPartialEuler P y₂) U := fun x hx ↦ by
  simp only [evalNegPartialEuler_apply]
  exact Finset.sum_congr rfl fun α _ ↦
    congrArg (P.coeff α • ·) (multiEulerIter_congr_open α hU h hx)

/-- Neighborhood congruence for `evalNegPartialEuler P`. -/
theorem evalNegPartialEuler_congr_nhds [NormedSpace ℂ E] {p : ℕ} (P : MvPolynomial (Fin p) ℂ)
    {y₁ y₂ : (Fin p → ℝ) → E} {x : Fin p → ℝ} (h : y₁ =ᶠ[𝓝 x] y₂) :
    evalNegPartialEuler P y₁ x = evalNegPartialEuler P y₂ x := by
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp h
  exact evalNegPartialEuler_congr_open P hU_open (fun _ hz ↦ hU_sub hz) hxU

end PolynomialEulerDefs

/-! ### 2. Falling-Factorial Expansion of Iterated Euler Operators -/
section FallingFactorial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Univariate falling-factorial Euler operator `∏_{k=0}^{m-1} (ϑ - k · id)`. -/
noncomputable def fallingEulerOp : ℕ → (ℝ → E) → (ℝ → E)
  | 0, g => g
  | k + 1, g => fun x ↦ eulerHomogOp (fallingEulerOp k g) x - (k : ℝ) • fallingEulerOp k g x
@[simp] theorem fallingEulerOp_zero (g : ℝ → E) : fallingEulerOp 0 g = g := by rfl
theorem fallingEulerOp_succ (k : ℕ) (g : ℝ → E) (x : ℝ) :
    fallingEulerOp (k + 1) g x =
      eulerHomogOp (fallingEulerOp k g) x - (k : ℝ) • fallingEulerOp k g x := by rfl
/-- Complex-scalar formulation of `fallingEulerOp` for `g : ℝ → ℂ`. -/
theorem fallingEulerOp_complex (k : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    fallingEulerOp (k + 1) g x =
      eulerHomogOp (fallingEulerOp k g) x - (k : ℂ) * fallingEulerOp k g x := by
  rw [fallingEulerOp_succ, Complex.real_smul, Complex.ofReal_natCast]

private lemma contDiffOn_iteratedDeriv_Ioi (m : ℕ) {g : ℝ → E}
    (hg : ContDiffOn ℝ ⊤ g (Set.Ioi 0)) : ContDiffOn ℝ ⊤ (iteratedDeriv m g) (Set.Ioi 0) := by
  induction m with
  | zero => simpa using hg
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioi le_top

/-- For `ContDiffOn ℝ ⊤ g (Set.Ioi 0)` and `0 < x`, the falling-factorial Euler operator satisfies
`fallingEulerOp m g x = x ^ m • iteratedDeriv m g x`. -/
theorem fallingEulerOp_eq_pow_smul_iteratedDeriv (m : ℕ) {g : ℝ → E}
    (hg : ContDiffOn ℝ ⊤ g (Set.Ioi 0)) :
    ∀ {x : ℝ}, 0 < x → fallingEulerOp m g x = x ^ m • iteratedDeriv m g x := by
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    have hEq : Set.EqOn (fallingEulerOp m g) (fun t : ℝ ↦ t ^ m • iteratedDeriv m g t)
        (Set.Ioi 0) := fun _ ht ↦ ih ht
    have heul := eulerHomogOp_congr_open isOpen_Ioi hEq hx
    have hdiff_iter : DifferentiableAt ℝ (iteratedDeriv m g) x :=
      ((contDiffOn_iteratedDeriv_Ioi m hg).differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hderiv_pow : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * x ^ (m - 1)) x := by
      simpa using hasDerivAt_pow m x
    have hsmul_deriv : HasDerivAt (fun t : ℝ ↦ t ^ m • iteratedDeriv m g t)
        (((m : ℝ) * x ^ (m - 1)) • iteratedDeriv m g x + x ^ m • deriv (iteratedDeriv m g) x) x :=
      by have h0 := hderiv_pow.smul hdiff_iter.hasDerivAt; rw [add_comm] at h0; exact h0
    rw [fallingEulerOp_succ, heul, eulerHomogOp_apply, hsmul_deriv.deriv, ih hx,
      ← iteratedDeriv_succ, smul_add, smul_smul, smul_smul, ← pow_succ']
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, zero_add]; rw [pow_one, sub_zero]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hsub : k.succ - 1 = k := Nat.succ_sub_one k
      have hcoef : x * (↑k.succ * x ^ k) = ↑k.succ * x ^ k.succ := by
        rw [Nat.succ_eq_add_one, pow_succ']; ring
      rw [hsub, hcoef, smul_smul, add_sub_cancel_left]

/-- Scalar complex specialization of `fallingEulerOp_eq_pow_smul_iteratedDeriv`. -/
theorem fallingEulerOp_eq_pow_mul_iteratedDeriv_complex (m : ℕ) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ⊤ g (Set.Ioi 0)) {x : ℝ} (hx : 0 < x) :
    fallingEulerOp m g x = (x : ℂ) ^ m * iteratedDeriv m g x := by
  rw [fallingEulerOp_eq_pow_smul_iteratedDeriv m hg hx, Complex.real_smul, Complex.ofReal_pow]

/-- Coordinatewise multivariate falling-factorial Euler operator `∏_{k=0}^{m-1} (ϑ_j - k · id)`. -/
noncomputable def fallingPartialEulerOp {p : ℕ} (j : Fin p) :
    ℕ → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)
  | 0, y => y
  | k + 1, y => fun x ↦
      partialEulerOp j (fallingPartialEulerOp j k y) x - (k : ℝ) • fallingPartialEulerOp j k y x
@[simp] theorem fallingPartialEulerOp_zero {p : ℕ} (j : Fin p) (y : (Fin p → ℝ) → E) :
    fallingPartialEulerOp j 0 y = y := by rfl
theorem fallingPartialEulerOp_succ {p : ℕ} (j : Fin p) (k : ℕ) (y : (Fin p → ℝ) → E)
    (x : Fin p → ℝ) : fallingPartialEulerOp j (k + 1) y x =
      partialEulerOp j (fallingPartialEulerOp j k y) x - (k : ℝ) • fallingPartialEulerOp j k y x :=
  by rfl

private lemma fallingPartialEulerOp_eq_slice {p : ℕ} (j : Fin p) (m : ℕ)
    (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) : fallingPartialEulerOp j m y x =
      fallingEulerOp m (fun t : ℝ ↦ y (Function.update x j t)) (x j) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [fallingPartialEulerOp_succ, fallingEulerOp_succ, partialEulerOp_eq_eulerHomogOp_slice]
    have hslice : (fun t : ℝ ↦ fallingPartialEulerOp j m y (Function.update x j t)) =
        fallingEulerOp m (fun s : ℝ ↦ y (Function.update x j s)) := by
      ext t; rw [ih (Function.update x j t), Function.update_self]; simp [Function.update_idem]
    rw [hslice, ih x]

/-- For `y : (Fin p → ℝ) → E` smooth on `posOrthant p` and `x ∈ posOrthant p`,
`fallingPartialEulerOp j m y x` equals
`(x j) ^ m • iteratedDeriv m (fun t ↦ y (Function.update x j t)) (x j)`. -/
theorem fallingPartialEulerOp_eq_pow_smul_iteratedDeriv {p : ℕ} (j : Fin p) (m : ℕ)
    {y : (Fin p → ℝ) → E} (hy : ContDiffOn ℝ ⊤ y (posOrthant p))
    {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    fallingPartialEulerOp j m y x =
      (x j) ^ m • iteratedDeriv m (fun t ↦ y (Function.update x j t)) (x j) := by
  classical
  rw [fallingPartialEulerOp_eq_slice]
  have hmaps : Set.MapsTo (Function.update x j) (Set.Ioi (0 : ℝ)) (posOrthant p) := fun t ht i ↦ by
    by_cases hij : i = j
    · subst hij; simpa using ht
    · rw [Function.update_of_ne hij]; exact mem_posOrthant.mp hx i
  exact fallingEulerOp_eq_pow_smul_iteratedDeriv m
    (hy.comp (contDiff_update ⊤ x j).contDiffOn hmaps) (mem_posOrthant.mp hx j)
end FallingFactorial

/-! ### 3. Commutativity, Polynomial Algebra Homomorphism, and Monomial Eigenfunctions -/
section CommutativityAndMonomials
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On `posOrthant p`, `piPartialDeriv j` preserves `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_piPartialDeriv {p : ℕ} (j : Fin p) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) :
    ContDiffOn ℝ ⊤ (piPartialDeriv j y) (posOrthant p) := by
  classical
  have heq : Set.EqOn (piPartialDeriv j y) (fun x ↦ fderiv ℝ y x (Pi.single j 1)) (posOrthant p) :=
    fun x hx ↦ piPartialDeriv_eq_fderiv ((hy.differentiableOn (by simp)).differentiableAt
      ((isOpen_posOrthant p).mem_nhds hx))
  exact ((hy.fderiv_of_isOpen (isOpen_posOrthant p) le_top).clm_apply contDiffOn_const).congr heq
/-- On `posOrthant p`, `partialEulerOp j` preserves `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_partialEulerOp {p : ℕ} (j : Fin p) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) :
    ContDiffOn ℝ ⊤ (partialEulerOp j y) (posOrthant p) := by
  rw [partialEulerOp_def]
  exact (contDiffOn_apply ℝ (fun _ : Fin p ↦ ℝ) j (posOrthant p)).smul
    (contDiffOn_piPartialDeriv j hy)
/-- On `posOrthant p`, `negPartialEulerOp j` preserves `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_negPartialEulerOp {p : ℕ} (j : Fin p) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) :
    ContDiffOn ℝ ⊤ (negPartialEulerOp j y) (posOrthant p) := by
  rw [negPartialEulerOp_def]; exact (contDiffOn_partialEulerOp j hy).neg
private lemma contDiffOn_negPartialEulerOp_iterate {p : ℕ} (j : Fin p) (n : ℕ)
    {y : (Fin p → ℝ) → E} (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) :
    ContDiffOn ℝ ⊤ ((negPartialEulerOp j)^[n] y) (posOrthant p) := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact contDiffOn_negPartialEulerOp j ih
/-- On `posOrthant p`, `multiEulerIter α` preserves `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_multiEulerIter {p : ℕ} (α : Fin p →₀ ℕ) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) :
    ContDiffOn ℝ ⊤ (multiEulerIter α y) (posOrthant p) := by
  unfold multiEulerIter
  have hfold : ∀ (k : ℕ) (f : Fin k → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E)),
      (∀ i g, ContDiffOn ℝ ⊤ g (posOrthant p) → ContDiffOn ℝ ⊤ (f i g) (posOrthant p)) →
      ContDiffOn ℝ ⊤ (Fin.foldl k (fun g i ↦ f i g) y) (posOrthant p) := fun k f hf ↦ by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Fin.foldl_succ_last]; exact hf _ _ (ih (fun i ↦ f i.castSucc) fun i ↦ hf _)
  exact hfold p (fun i g ↦ (negPartialEulerOp i)^[α i] g)
    fun i _ hg ↦ contDiffOn_negPartialEulerOp_iterate i (α i) hg
/-- On `posOrthant p`, `evalNegPartialEuler P` preserves `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_evalNegPartialEuler [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {p : ℕ}
    (P : MvPolynomial (Fin p) ℂ) {y : (Fin p → ℝ) → E} (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) :
    ContDiffOn ℝ ⊤ (evalNegPartialEuler P y) (posOrthant p) := by
  rw [evalNegPartialEuler_def]
  exact ContDiffOn.sum fun α _ ↦ ((contDiffOn_multiEulerIter α hy).const_smul (P.coeff α))
/-- **Schwarz commutativity of partial derivatives** on `posOrthant p`. -/
theorem piPartialDeriv_comm {p : ℕ} (i j : Fin p) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    piPartialDeriv i (piPartialDeriv j y) x = piPartialDeriv j (piPartialDeriv i y) x := by
  classical
  have hy_at : ContDiffAt ℝ ⊤ y x := hy.contDiffAt ((isOpen_posOrthant p).mem_nhds hx)
  have hev : ∀ k : Fin p, piPartialDeriv k y =ᶠ[𝓝 x] fun z ↦ fderiv ℝ y z (Pi.single k 1) :=
    fun k ↦ Filter.eventually_of_mem ((isOpen_posOrthant p).mem_nhds hx) fun z hz ↦
      piPartialDeriv_eq_fderiv ((hy.differentiableOn (by simp)).differentiableAt
        ((isOpen_posOrthant p).mem_nhds hz))
  have hfd_eq : ∀ k l : Fin p,
      piPartialDeriv k (piPartialDeriv l y) x =
        fderiv ℝ (fderiv ℝ y) x (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    have hdiff_l : DifferentiableAt ℝ (piPartialDeriv l y) x :=
      ((contDiffOn_piPartialDeriv l hy).differentiableOn (by simp)).differentiableAt
        ((isOpen_posOrthant p).mem_nhds hx)
    rw [piPartialDeriv_eq_fderiv hdiff_l, (hev l).fderiv_eq]
    have hfd_y : DifferentiableAt ℝ (fderiv ℝ y) x :=
      ((hy.fderiv_of_isOpen (isOpen_posOrthant p) le_top).differentiableOn
        (by simp : (⊤ : WithTop ℕ∞) ≠ 0)).differentiableAt ((isOpen_posOrthant p).mem_nhds hx)
    have heval := ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.apply ℝ E (Pi.single l (1 : ℝ))) (x := fderiv ℝ y x)
    exact congrArg (fun L : (Fin p → ℝ) →L[ℝ] E ↦ L (Pi.single k 1))
      (heval.comp x hfd_y.hasFDerivAt).fderiv
  rw [hfd_eq i j, hfd_eq j i]
  exact ((hy_at.isSymmSndFDerivAt le_top) (Pi.single j 1) (Pi.single i 1)).symm
/-- Partial Euler operators `partialEulerOp i` and `partialEulerOp j` commute on smooth functions
over `posOrthant p`. -/
theorem partialEulerOp_comm {p : ℕ} (i j : Fin p) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    partialEulerOp i (partialEulerOp j y) x = partialEulerOp j (partialEulerOp i y) x := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have hcoord : ∀ a b : Fin p, a ≠ b →
        partialEulerOp a (partialEulerOp b y) x =
          (x a * x b) • piPartialDeriv a (piPartialDeriv b y) x := by
      intro a b hab
      have hdiff_b : DifferentiableAt ℝ (piPartialDeriv b y) x :=
        ((contDiffOn_piPartialDeriv b hy).differentiableOn (by simp)).differentiableAt
          ((isOpen_posOrthant p).mem_nhds hx)
      have hdiff_upd : DifferentiableAt ℝ (piPartialDeriv b y) (Function.update x a (x a)) := by
        simpa only [Function.update_eq_self] using hdiff_b
      have hslice_diff : DifferentiableAt ℝ
          (fun t : ℝ ↦ piPartialDeriv b y (Function.update x a t)) (x a) :=
        hdiff_upd.comp (x a) (hasDerivAt_update x a (x a)).differentiableAt
      have heq_slice : (fun t : ℝ ↦ partialEulerOp b y (Function.update x a t)) =
          fun t : ℝ ↦ x b • piPartialDeriv b y (Function.update x a t) := by
        ext t; simp [Function.update_of_ne hab.symm]
      rw [partialEulerOp_apply, piPartialDeriv_apply, heq_slice]
      change x a • deriv (x b • fun t : ℝ ↦ piPartialDeriv b y (Function.update x a t)) (x a) = _
      rw [deriv_const_smul _ hslice_diff, ← piPartialDeriv_apply, smul_smul]
    rw [hcoord i j hij, hcoord j i hij.symm, mul_comm (x i) (x j), piPartialDeriv_comm i j hy hx]

/-- **Pairwise commutativity of negated partial Euler operators** on `posOrthant p`. -/
theorem negPartialEulerOp_comm {p : ℕ} (i j : Fin p) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    negPartialEulerOp i (negPartialEulerOp j y) x =
      negPartialEulerOp j (negPartialEulerOp i y) x := by
  have heq : ∀ a b : Fin p,
      negPartialEulerOp a (negPartialEulerOp b y) x = partialEulerOp a (partialEulerOp b y) x := by
    intro a b; have hfun : negPartialEulerOp b y = -partialEulerOp b y := by ext z; rfl
    rw [negPartialEulerOp_apply, hfun, partialEulerOp_neg, Pi.neg_apply, neg_neg]
  rw [heq i j, heq j i, partialEulerOp_comm i j hy hx]

private lemma negPartialEulerOp_comm_iterate {p : ℕ} (i j : Fin p) (n : ℕ)
    {y : (Fin p → ℝ) → E} (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ}
    (hx : x ∈ posOrthant p) :
    negPartialEulerOp i ((negPartialEulerOp j)^[n] y) x =
      (negPartialEulerOp j)^[n] (negPartialEulerOp i y) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      negPartialEulerOp_comm i j (contDiffOn_negPartialEulerOp_iterate j n hy) hx,
      Function.iterate_succ_apply']
    exact negPartialEulerOp_congr_open j (isOpen_posOrthant p) (fun _ hz ↦ ih hz) hx

private lemma negPartialEulerOp_iterate_comm_iterate {p : ℕ} (i j : Fin p) (m n : ℕ)
    {y : (Fin p → ℝ) → E} (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ}
    (hx : x ∈ posOrthant p) :
    (negPartialEulerOp i)^[m] ((negPartialEulerOp j)^[n] y) x =
      (negPartialEulerOp j)^[n] ((negPartialEulerOp i)^[m] y) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have h1 : (negPartialEulerOp i)^[m + 1] ((negPartialEulerOp j)^[n] y) x =
        negPartialEulerOp i ((negPartialEulerOp j)^[n] ((negPartialEulerOp i)^[m] y)) x := by
      rw [Function.iterate_succ_apply']
      exact negPartialEulerOp_congr_open i (isOpen_posOrthant p) (fun _ hz ↦ ih hz) hx
    rw [h1, negPartialEulerOp_comm_iterate i j n (contDiffOn_negPartialEulerOp_iterate i m hy) hx,
      Function.iterate_succ_apply']

private lemma foldl_generic_cd {p : ℕ} (f : Fin p → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E))
    (hf : ∀ i g, ContDiffOn ℝ ⊤ g (posOrthant p) → ContDiffOn ℝ ⊤ (f i g) (posOrthant p))
    (k : ℕ) (hk : k ≤ p) {g : (Fin p → ℝ) → E} (hg : ContDiffOn ℝ ⊤ g (posOrthant p)) :
    ContDiffOn ℝ ⊤ (Fin.foldl k (fun h i ↦ f (i.castLE hk) h) g) (posOrthant p) := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [Fin.foldl_succ_last]; exact hf _ _ (ih (Nat.le_of_succ_le hk))

private lemma foldl_generic_comm {p : ℕ} (j : Fin p) (m : ℕ) (α : Fin p →₀ ℕ) (k : ℕ) (hk : k ≤ p)
    {y : (Fin p → ℝ) → E} (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ}
    (hx : x ∈ posOrthant p) :
    (negPartialEulerOp j)^[m]
        (Fin.foldl k (fun g i ↦ (negPartialEulerOp (i.castLE hk))^[α (i.castLE hk)] g) y) x =
      Fin.foldl k (fun g i ↦ (negPartialEulerOp (i.castLE hk))^[α (i.castLE hk)] g)
        ((negPartialEulerOp j)^[m] y) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hk' : k ≤ p := Nat.le_of_succ_le hk
    have hfold_cd := foldl_generic_cd (fun i g ↦ (negPartialEulerOp i)^[α i] g)
      (fun i _ hg ↦ contDiffOn_negPartialEulerOp_iterate i (α i) hg) k hk' hy
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    have hcomm := negPartialEulerOp_iterate_comm_iterate j ⟨k, hk⟩ m (α ⟨k, hk⟩) hfold_cd hx
    change (negPartialEulerOp j)^[m] ((negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩] _) x = _ at hcomm
    calc (negPartialEulerOp j)^[m] ((negPartialEulerOp (Fin.castLE hk (Fin.last k)))^[α _] _) x
        = (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩] ((negPartialEulerOp j)^[m] _) x := hcomm
      _ = _ := negPartialEulerOp_iterate_congr_open ⟨k, hk⟩ (α ⟨k, hk⟩) (isOpen_posOrthant p)
            (fun _ hz ↦ ih hk' hz) hx

/-- Monomial multiplication identity on `posOrthant p`:
`multiEulerIter (α + β) y x = multiEulerIter α (multiEulerIter β y) x`. -/
theorem multiEulerIter_add {p : ℕ} (α β : Fin p →₀ ℕ) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    multiEulerIter (α + β) y x = multiEulerIter α (multiEulerIter β y) x := by
  unfold multiEulerIter
  let F (γ : Fin p →₀ ℕ) (k : ℕ) (hk : k ≤ p) (g : (Fin p → ℝ) → E) : (Fin p → ℝ) → E :=
    Fin.foldl k (fun h i ↦ (negPartialEulerOp (i.castLE hk))^[γ (i.castLE hk)] h) g
  have hgen : ∀ (k : ℕ) (hk : k ≤ p) (g : (Fin p → ℝ) → E), ContDiffOn ℝ ⊤ g (posOrthant p) →
      ∀ {z : Fin p → ℝ}, z ∈ posOrthant p → F (α + β) k hk g z = F α k hk (F β k hk g) z := by
    intro k hk; induction k with
    | zero => intro g _ z _; simp [F]
    | succ k ih =>
      intro g hg z hz; have hk' : k ≤ p := Nat.le_of_succ_le hk
      have hB_cd : ContDiffOn ℝ ⊤ (F β k hk' g) (posOrthant p) := foldl_generic_cd
        (fun i h ↦ (negPartialEulerOp i)^[β i] h)
        (fun i _ hg₀ ↦ contDiffOn_negPartialEulerOp_iterate i (β i) hg₀) k hk' hg
      dsimp only [F]
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      change (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩ + β ⟨k, hk⟩] (F (α + β) k hk' g) z =
        (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩]
          (F α k hk' ((negPartialEulerOp ⟨k, hk⟩)^[β ⟨k, hk⟩] (F β k hk' g))) z
      have h1 : (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩ + β ⟨k, hk⟩] (F (α + β) k hk' g) z =
          (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩ + β ⟨k, hk⟩] (F α k hk' (F β k hk' g)) z :=
        negPartialEulerOp_iterate_congr_open ⟨k, hk⟩ _ (isOpen_posOrthant p)
          (fun _ hw ↦ ih hk' g hg hw) hz
      rw [h1, Function.iterate_add_apply]
      exact negPartialEulerOp_iterate_congr_open ⟨k, hk⟩ (α ⟨k, hk⟩) (isOpen_posOrthant p)
        (fun _ hw ↦ foldl_generic_comm ⟨k, hk⟩ (β ⟨k, hk⟩) α k hk' hB_cd hw) hz
  exact hgen p le_rfl y hy hx

section EvalAlgebra

private lemma multiEulerIter_add_fun {p : ℕ} {y₁ y₂ : (Fin p → ℝ) → E}
    (hy₁ : ContDiffOn ℝ ⊤ y₁ (posOrthant p)) (hy₂ : ContDiffOn ℝ ⊤ y₂ (posOrthant p))
    (α : Fin p →₀ ℕ) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    multiEulerIter α (y₁ + y₂) x = multiEulerIter α y₁ x + multiEulerIter α y₂ x := by
  unfold multiEulerIter
  have hiter_add : ∀ (i : Fin p) (n : ℕ) (g₁ g₂ : (Fin p → ℝ) → E),
      ContDiffOn ℝ ⊤ g₁ (posOrthant p) → ContDiffOn ℝ ⊤ g₂ (posOrthant p) →
      ∀ {z : Fin p → ℝ}, z ∈ posOrthant p → (negPartialEulerOp i)^[n] (g₁ + g₂) z =
        (negPartialEulerOp i)^[n] g₁ z + (negPartialEulerOp i)^[n] g₂ z := by
    intro i n g₁ g₂ hg₁ hg₂; induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      have hcongr : (negPartialEulerOp i)^[n + 1] (g₁ + g₂) z =
          negPartialEulerOp i ((negPartialEulerOp i)^[n] g₁ + (negPartialEulerOp i)^[n] g₂) z := by
        rw [Function.iterate_succ_apply']
        exact negPartialEulerOp_congr_open i (isOpen_posOrthant p) (fun _ hw ↦ ih hw) hz
      have hmaps : Set.MapsTo (Function.update z i) (Set.Ioi 0) (posOrthant p) := fun t ht k ↦ by
        classical
        by_cases hki : k = i
        · subst hki; simpa using ht
        · rw [Function.update_of_ne hki]; exact mem_posOrthant.mp hz k
      have hd1 : DifferentiableAt ℝ
          (fun t ↦ (negPartialEulerOp i)^[n] g₁ (Function.update z i t)) (z i) :=
        (((contDiffOn_negPartialEulerOp_iterate i n hg₁).comp
          (contDiff_update ⊤ z i).contDiffOn hmaps).differentiableOn
          (by simp)).differentiableAt (isOpen_Ioi.mem_nhds (mem_posOrthant.mp hz i))
      have hd2 : DifferentiableAt ℝ
          (fun t ↦ (negPartialEulerOp i)^[n] g₂ (Function.update z i t)) (z i) :=
        (((contDiffOn_negPartialEulerOp_iterate i n hg₂).comp
          (contDiff_update ⊤ z i).contDiffOn hmaps).differentiableOn
          (by simp)).differentiableAt (isOpen_Ioi.mem_nhds (mem_posOrthant.mp hz i))
      rw [hcongr, negPartialEulerOp_add i hd1 hd2, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  let G (k : ℕ) (hk : k ≤ p) (g : (Fin p → ℝ) → E) : (Fin p → ℝ) → E :=
    Fin.foldl k (fun h i ↦ (negPartialEulerOp (i.castLE hk))^[α (i.castLE hk)] h) g
  have hgen : ∀ (k : ℕ) (hk : k ≤ p) {z : Fin p → ℝ}, z ∈ posOrthant p →
      G k hk (y₁ + y₂) z = G k hk y₁ z + G k hk y₂ z := by
    intro k hk; induction k with
    | zero => intro z _; rfl
    | succ k ih =>
      intro z hz; have hk' : k ≤ p := Nat.le_of_succ_le hk
      let f : Fin p → ((Fin p → ℝ) → E) → ((Fin p → ℝ) → E) := fun i g ↦
        (negPartialEulerOp i)^[α i] g
      have hf_cd : ∀ i g, ContDiffOn ℝ ⊤ g (posOrthant p) → ContDiffOn ℝ ⊤ (f i g) (posOrthant p) :=
        fun i _ hg ↦ contDiffOn_negPartialEulerOp_iterate i (α i) hg
      dsimp only [G]
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      change (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩] (G k hk' (y₁ + y₂)) z =
        (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩] (G k hk' y₁) z +
          (negPartialEulerOp ⟨k, hk⟩)^[α ⟨k, hk⟩] (G k hk' y₂) z
      have hcongr := negPartialEulerOp_iterate_congr_open ⟨k, hk⟩ (α ⟨k, hk⟩)
        (isOpen_posOrthant p) (fun _ hw ↦ ih hk' hw) hz
      exact hcongr.trans (hiter_add ⟨k, hk⟩ (α ⟨k, hk⟩) _ _
        (foldl_generic_cd f hf_cd k hk' hy₁) (foldl_generic_cd f hf_cd k hk' hy₂) hz)
  exact hgen p le_rfl hx

variable [NormedSpace ℂ E]

/-- Pointwise additivity of `evalNegPartialEuler P` on smooth functions on `posOrthant p`. -/
theorem evalNegPartialEuler_add_fun {p : ℕ} (P : MvPolynomial (Fin p) ℂ)
    {y₁ y₂ : (Fin p → ℝ) → E} (hy₁ : ContDiffOn ℝ ⊤ y₁ (posOrthant p))
    (hy₂ : ContDiffOn ℝ ⊤ y₂ (posOrthant p)) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    evalNegPartialEuler P (y₁ + y₂) x =
      evalNegPartialEuler P y₁ x + evalNegPartialEuler P y₂ x := by
  simp only [evalNegPartialEuler_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [multiEulerIter_add_fun hy₁ hy₂ α hx, smul_add]

/-- Polynomial additivity:
`evalNegPartialEuler (P + Q) y x = evalNegPartialEuler P y x + evalNegPartialEuler Q y x`. -/
theorem evalNegPartialEuler_add {p : ℕ} (P Q : MvPolynomial (Fin p) ℂ)
    (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    evalNegPartialEuler (P + Q) y x = evalNegPartialEuler P y x + evalNegPartialEuler Q y x := by
  classical
  simp only [evalNegPartialEuler_apply]
  have hsub (R : MvPolynomial (Fin p) ℂ) (hs : R.support ⊆ P.support ∪ Q.support) :
      (∑ α ∈ R.support, R.coeff α • multiEulerIter α y x) =
        ∑ α ∈ P.support ∪ Q.support, R.coeff α • multiEulerIter α y x :=
    Finset.sum_subset hs fun α _ hna ↦ by rw [MvPolynomial.notMem_support_iff.mp hna, zero_smul]
  rw [hsub (P + Q) MvPolynomial.support_add, hsub P Finset.subset_union_left,
    hsub Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change (P.coeff α + Q.coeff α) • multiEulerIter α y x = _
  rw [add_smul]

/-- Polynomial scalar multiplication:
`evalNegPartialEuler (c • P) y x = c • evalNegPartialEuler P y x`. -/
theorem evalNegPartialEuler_smul {p : ℕ} (c : ℂ) (P : MvPolynomial (Fin p) ℂ)
    (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    evalNegPartialEuler (c • P) y x = c • evalNegPartialEuler P y x := by
  classical
  simp only [evalNegPartialEuler_apply, Finset.smul_sum]
  rw [Finset.sum_subset MvPolynomial.support_smul fun α _ hna ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hna, zero_smul]]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [AddMonoidAlgebra.coeff_smul]; simp [mul_smul]

private lemma evalNegPartialEuler_monomial {p : ℕ} (α : Fin p →₀ ℕ) (c : ℂ)
    (y : (Fin p → ℝ) → E) (x : Fin p → ℝ) :
    evalNegPartialEuler (MvPolynomial.monomial α c) y x = c • multiEulerIter α y x := by
  classical
  rw [evalNegPartialEuler_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial]
    simp only [hc, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_monomial]

/-- Multiplicativity of `evalNegPartialEuler` under operator composition: for smooth `y` on
`posOrthant p` and `x ∈ posOrthant p`,
`evalNegPartialEuler (P * Q) y x = evalNegPartialEuler P (evalNegPartialEuler Q y) x`. -/
theorem evalNegPartialEuler_mul [IsScalarTower ℝ ℂ E] {p : ℕ} (P Q : MvPolynomial (Fin p) ℂ)
    {y : (Fin p → ℝ) → E} (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ}
    (hx : x ∈ posOrthant p) :
    evalNegPartialEuler (P * Q) y x = evalNegPartialEuler P (evalNegPartialEuler Q y) x := by
  induction P using MvPolynomial.induction_on' generalizing x with
  | add P₁ P₂ h₁ h₂ => rw [add_mul, evalNegPartialEuler_add, evalNegPartialEuler_add, h₁ hx, h₂ hx]
  | monomial α c =>
    have hmul_eq : MvPolynomial.monomial α c * Q =
        ∑ β ∈ Q.support, MvPolynomial.monomial (α + β) (c * Q.coeff β) := by
      calc MvPolynomial.monomial α c * Q
          = MvPolynomial.monomial α c * ∑ β ∈ Q.support, MvPolynomial.monomial β (Q.coeff β) := by
            rw [← Q.as_sum]
        _ = ∑ β ∈ Q.support, MvPolynomial.monomial α c *
              MvPolynomial.monomial β (Q.coeff β) := Finset.mul_sum _ _ _
        _ = ∑ β ∈ Q.support, MvPolynomial.monomial (α + β) (c * Q.coeff β) :=
            Finset.sum_congr rfl fun β _ ↦ MvPolynomial.monomial_mul_monomial
    have hsum_eval : ∀ (s : Finset (Fin p →₀ ℕ)) (F : (Fin p →₀ ℕ) → MvPolynomial (Fin p) ℂ)
        (z : Fin p → ℝ), evalNegPartialEuler (∑ β ∈ s, F β) y z =
          ∑ β ∈ s, evalNegPartialEuler (F β) y z := fun s F z ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert β s hβ ih =>
        rw [Finset.sum_insert hβ, evalNegPartialEuler_add, ih, Finset.sum_insert hβ]
    rw [hmul_eq, hsum_eval, evalNegPartialEuler_monomial]
    have hQ_eq : evalNegPartialEuler Q y =
        fun z ↦ ∑ β ∈ Q.support, Q.coeff β • multiEulerIter β y z := by ext z; rfl
    have hsum_iter : ∀ (s : Finset (Fin p →₀ ℕ)) {z : Fin p → ℝ}, z ∈ posOrthant p →
        multiEulerIter α (fun w ↦ ∑ β ∈ s, Q.coeff β • multiEulerIter β y w) z =
          ∑ β ∈ s, Q.coeff β • multiEulerIter α (multiEulerIter β y) z := by
      intro s; classical
      induction s using Finset.induction with
      | empty =>
        intro z _; change multiEulerIter α (0 : (Fin p → ℝ) → E) z = 0
        rw [multiEulerIter_zero_fun]; rfl
      | insert β s hβ ih =>
        intro z hz
        have hfn : (fun w ↦ ∑ γ ∈ insert β s, Q.coeff γ • multiEulerIter γ y w) =
            (fun w ↦ Q.coeff β • multiEulerIter β y w) +
              (fun w ↦ ∑ γ ∈ s, Q.coeff γ • multiEulerIter γ y w) := by
          ext w; exact Finset.sum_insert hβ
        have hcd1 := (contDiffOn_multiEulerIter β hy).const_smul (Q.coeff β)
        have hcd2 : ContDiffOn ℝ ⊤ (fun w ↦ ∑ γ ∈ s, Q.coeff γ • multiEulerIter γ y w)
            (posOrthant p) :=
          ContDiffOn.sum fun γ _ ↦ (contDiffOn_multiEulerIter γ hy).const_smul (Q.coeff γ)
        have hhead : multiEulerIter α (fun w ↦ Q.coeff β • multiEulerIter β y w) z =
            Q.coeff β • multiEulerIter α (multiEulerIter β y) z :=
          congrFun (multiEulerIter_const_smul α (Q.coeff β) (multiEulerIter β y)) z
        rw [hfn, multiEulerIter_add_fun hcd1 hcd2 α hz, hhead, ih hz, Finset.sum_insert hβ]
    rw [hQ_eq, hsum_iter Q.support hx, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [evalNegPartialEuler_monomial, multiEulerIter_add α β hy hx, smul_smul]

/-- Finite-product composition rule for `evalNegPartialEuler`. -/
theorem evalNegPartialEuler_finset_prod [IsScalarTower ℝ ℂ E] {ι : Type*} {p : ℕ} (s : Finset ι)
    (P : ι → MvPolynomial (Fin p) ℂ) {y : (Fin p → ℝ) → E}
    (hy : ContDiffOn ℝ ⊤ y (posOrthant p)) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    evalNegPartialEuler (∏ i ∈ s, P i) y x =
      s.toList.foldr (fun i g ↦ evalNegPartialEuler (P i) g) y x := by
  classical
  have hlist : ∀ (l : List ι) {g : (Fin p → ℝ) → E}, ContDiffOn ℝ ⊤ g (posOrthant p) →
      ∀ {z : Fin p → ℝ}, z ∈ posOrthant p →
      evalNegPartialEuler (l.map P).prod g z =
        l.foldr (fun i h ↦ evalNegPartialEuler (P i) h) g z := by
    intro l; induction l with
    | nil => intro g _ z _; simp
    | cons a l ih =>
      intro g hg z hz
      have _hcd : ContDiffOn ℝ ⊤ (l.foldr (fun i h ↦ evalNegPartialEuler (P i) h) g)
          (posOrthant p) := by
        clear hz z ih; induction l with
        | nil => exact hg
        | cons b _ ihl => exact contDiffOn_evalNegPartialEuler (P b) ihl
      rw [List.map_cons, List.prod_cons, List.foldr_cons, evalNegPartialEuler_mul (P a) _ hg hz]
      exact evalNegPartialEuler_congr_open (P a) (isOpen_posOrthant p) (fun _ hw ↦ ih hg hw) hz
  rw [← s.prod_map_toList P]; exact hlist s.toList hy hx

/-- Smoothness of complex power monomials `x ↦ (∏ k, (x k : ℂ) ^ (-u k)) • w` on `posOrthant p`. -/
theorem contDiffOn_cpow_monomial [IsScalarTower ℝ ℂ E] {p : ℕ} (u : Fin p → ℂ) (w : E) :
    ContDiffOn ℝ ⊤ (fun x : Fin p → ℝ ↦ (∏ k : Fin p, (x k : ℂ) ^ (-u k)) • w) (posOrthant p) := by
  have heq : ∀ x ∈ posOrthant p, (∏ k : Fin p, (x k : ℂ) ^ (-u k)) • w =
      (∏ k : Fin p, Complex.exp (-u k * (Real.log (x k) : ℂ))) • w := fun x hx ↦ by
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hxk : 0 < x k := mem_posOrthant.mp hx k
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxk.ne'),
      ← Complex.ofReal_log hxk.le, mul_comm]
  have hprod : ContDiffOn ℝ ⊤
      (fun x : Fin p → ℝ ↦ ∏ k : Fin p, Complex.exp (-u k * (Real.log (x k) : ℂ)))
      (posOrthant p) := by
    have hind : ∀ (s : Finset (Fin p)), ContDiffOn ℝ ⊤
        (fun x : Fin p → ℝ ↦ ∏ k ∈ s, Complex.exp (-u k * (Real.log (x k) : ℂ)))
        (posOrthant p) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty =>
        simpa only [Finset.prod_empty] using
          (contDiffOn_const (𝕜 := ℝ) (s := posOrthant p) (c := (1 : ℂ)))
      | insert k s hks ih =>
        have hlog : ContDiffOn ℝ ⊤ (fun x : Fin p → ℝ ↦ Real.log (x k)) (posOrthant p) :=
          contDiffOn_log.comp (contDiffOn_apply ℝ (fun _ : Fin p ↦ ℝ) k (posOrthant p))
            fun x hx ↦ (mem_posOrthant.mp hx k).ne'
        have hterm : ContDiffOn ℝ ⊤
            (fun x : Fin p → ℝ ↦ Complex.exp (-u k * (Real.log (x k) : ℂ))) (posOrthant p) :=
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn hlog).const_smul (-u k)).cexp
        simpa only [Finset.prod_insert hks] using hterm.mul ih
    exact hind (Finset.univ : Finset (Fin p))
  exact (hprod.smul_const w).congr fun x hx ↦ heq x hx

/-- On `posOrthant p`, `negPartialEulerOp j` acts on the monomial `(∏ k, (y k : ℂ) ^ (-u k)) • w`
with eigenvalue `u j`. -/
theorem negPartialEulerOp_cpow_monomial [IsScalarTower ℝ ℂ E] {p : ℕ} (j : Fin p)
    (u : Fin p → ℂ) (w : E) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    negPartialEulerOp j (fun y : Fin p → ℝ ↦ (∏ k : Fin p, (y k : ℂ) ^ (-u k)) • w) x =
      u j • ((∏ k : Fin p, (x k : ℂ) ^ (-u k)) • w) := by
  classical
  let rest : ℂ := ∏ k ∈ Finset.univ.erase j, (x k : ℂ) ^ (-u k)
  have hslice : (fun t : ℝ ↦ (∏ k : Fin p, (Function.update x j t k : ℂ) ^ (-u k)) • w) =
      fun t : ℝ ↦ (t : ℂ) ^ (-u j) • (rest • w) := by
    ext t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, smul_smul]
    congr 2; exact Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hxj : 0 < x j := mem_posOrthant.mp hx j
  rw [negPartialEulerOp_apply, partialEulerOp_eq_eulerHomogOp_slice, hslice]
  have heul : eulerHomogOp (fun t : ℝ ↦ (t : ℂ) ^ (-u j) • (rest • w)) (x j) =
      (-u j) • ((x j : ℂ) ^ (-u j) • (rest • w)) := by
    by_cases huj : u j = 0
    · simp [huj]
    · have hd := (hasDerivAt_ofReal_cpow_const hxj.ne' (neg_ne_zero.mpr huj)).smul_const (rest • w)
      rw [eulerHomogOp_apply, hd.deriv]
      have hxj0 : (x j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxj.ne'
      have hpow_eq : (x j : ℂ) * (-u j * (x j : ℂ) ^ (-u j - 1)) = -u j * (x j : ℂ) ^ (-u j) := by
        calc (x j : ℂ) * (-u j * (x j : ℂ) ^ (-u j - 1))
            = -u j * ((x j : ℂ) ^ (1 : ℂ) * (x j : ℂ) ^ (-u j - 1)) := by
                rw [Complex.cpow_one]; ring
          _ = -u j * (x j : ℂ) ^ (-u j) := by rw [← Complex.cpow_add _ _ hxj0]; congr 2; ring
      rw [← smul_assoc, ← Complex.coe_smul (x j), smul_eq_mul, hpow_eq, ← smul_smul]
  rw [heul, neg_smul, neg_neg, smul_smul, smul_smul, mul_assoc,
    Finset.mul_prod_erase Finset.univ (fun k : Fin p ↦ (x k : ℂ) ^ (-u k)) (Finset.mem_univ j),
    ← smul_smul]

/-- On `posOrthant p`, `evalNegPartialEuler P` acts on `(∏ k, (y k : ℂ) ^ (-u k)) • w` by scalar
multiplication with `MvPolynomial.aeval u P`. -/
theorem evalNegPartialEuler_cpow_monomial [IsScalarTower ℝ ℂ E] {p : ℕ}
    (P : MvPolynomial (Fin p) ℂ) (u : Fin p → ℂ) (w : E) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    evalNegPartialEuler P (fun y : Fin p → ℝ ↦ (∏ k : Fin p, (y k : ℂ) ^ (-u k)) • w) x =
      (MvPolynomial.aeval u P) • ((∏ k : Fin p, (x k : ℂ) ^ (-u k)) • w) := by
  let μ : (Fin p → ℝ) → E := fun y ↦ (∏ k : Fin p, (y k : ℂ) ^ (-u k)) • w
  have hμ_cd := contDiffOn_cpow_monomial u w
  induction P using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add P Q hP hQ => rw [evalNegPartialEuler_add, hP hx, hQ hx, map_add, add_smul]
  | mul_X P j hP =>
    rw [evalNegPartialEuler_mul P (MvPolynomial.X j) hμ_cd hx, map_mul, MvPolynomial.aeval_X,
      mul_comm, ← smul_smul]
    have hX_eq : Set.EqOn (evalNegPartialEuler (MvPolynomial.X j : MvPolynomial (Fin p) ℂ) μ)
        (fun y ↦ u j • μ y) (posOrthant p) := fun y hy ↦ by
      rw [evalNegPartialEuler_X]; exact negPartialEulerOp_cpow_monomial j u w hy
    rw [evalNegPartialEuler_congr_open P (isOpen_posOrthant p) hX_eq hx]
    change evalNegPartialEuler P (u j • μ) x = u j • (MvPolynomial.aeval u) P • μ x
    rw [evalNegPartialEuler_const_smul_fun, hP hx]
end EvalAlgebra
end CommutativityAndMonomials

/-! ### 4. Mellin--Barnes Hypergeometric Partial Differential System -/

section MellinBarnesPDE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private lemma integrable_exp_neg_abs_1d_euler {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun _ ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun _ ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi

private lemma integrable_exp_neg_sum_abs_euler {p : ℕ} {η : Fin p → ℝ} (hη : ∀ i, 0 < η i) :
    Integrable (fun t : Fin p → ℝ ↦ Real.exp (-∑ i : Fin p, η i * |t i|)) volume := by
  rw [volume_pi]
  refine (Integrable.fintype_prod (f := fun i (τ : ℝ) ↦ Real.exp (-η i * |τ|))
    fun i ↦ integrable_exp_neg_abs_1d_euler (hη i)).congr (.of_forall fun t ↦ ?_)
  dsimp only; rw [← Real.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ neg_mul (η i) |t i|

private lemma integrable_abs_coord_mul_exp_neg_sum_abs_euler {p : ℕ} (k : Fin p)
    {δ : Fin p → ℝ} (hδ : ∀ i, 0 < δ i) :
    Integrable (fun t : Fin p → ℝ ↦ |t k| * Real.exp (-∑ i : Fin p, δ i * |t i|)) volume := by
  classical
  have h1d_abs : Integrable (fun t : ℝ ↦ |t| * Real.exp (-δ k * |t|)) volume := by
    refine ((integrable_exp_neg_abs_1d_euler (half_pos (hδ k))).const_mul (2 / δ k)).mono'
      (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le)]
    have h1 : |t| * Real.exp (-(δ k / 2) * |t|) * (δ k / 2) ≤ 1 := by
      have hexp : (δ k / 2) * |t| ≤ Real.exp ((δ k / 2) * |t|) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      calc |t| * Real.exp (-(δ k / 2) * |t|) * (δ k / 2)
          = ((δ k / 2) * |t|) * Real.exp (-((δ k / 2) * |t|)) := by rw [neg_mul]; ring
        _ ≤ Real.exp ((δ k / 2) * |t|) * Real.exp (-((δ k / 2) * |t|)) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc |t| * Real.exp (-δ k * |t|)
        = (|t| * Real.exp (-(δ k / 2) * |t|) * (δ k / 2)) * (2 / δ k) *
            Real.exp (-(δ k / 2) * |t|) := by
          have h1_eq : (|t| * Real.exp (-(δ k / 2) * |t|) * (δ k / 2)) * (2 / δ k) =
              |t| * Real.exp (-(δ k / 2) * |t|) := by field_simp [(hδ k).ne']
          rw [h1_eq, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * (2 / δ k) * Real.exp (-(δ k / 2) * |t|) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_two (hδ k).le)) (Real.exp_pos _).le
      _ = (2 / δ k) * Real.exp (-(δ k / 2) * |t|) := by ring
  rw [volume_pi]
  let g : Fin p → ℝ → ℝ := Function.update (fun i (τ : ℝ) ↦ Real.exp (-δ i * |τ|)) k
    (fun τ : ℝ ↦ |τ| * Real.exp (-δ k * |τ|))
  have hg_int : ∀ i, Integrable (g i) volume := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa [g] using h1d_abs
    · simpa [g, Function.update_of_ne hik] using integrable_exp_neg_abs_1d_euler (hδ i)
  refine (Integrable.fintype_prod hg_int).congr (.of_forall fun t ↦ ?_)
  dsimp only [g]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self, mul_assoc]
  congr 1
  have herase : (∏ i ∈ Finset.univ.erase k,
      Function.update (fun i (τ : ℝ) ↦ Real.exp (-δ i * |τ|)) k
        (fun τ : ℝ ↦ |τ| * Real.exp (-δ k * |τ|)) i (t i)) =
      ∏ i ∈ Finset.univ.erase k, Real.exp (-δ i * |t i|) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase, Finset.mul_prod_erase Finset.univ (fun i ↦ Real.exp (-δ i * |t i|))
    (Finset.mem_univ k), ← Real.exp_sum]
  congr 1; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ neg_mul (δ i) |t i|

private lemma abs_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, |τ| * Real.exp (-δ * |τ|) ≤ K := by
  refine ⟨δ⁻¹, by positivity, fun τ ↦ ?_⟩
  have h1 : δ * |τ| ≤ Real.exp (δ * |τ|) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc |τ| * Real.exp (-δ * |τ|)
      = δ⁻¹ * ((δ * |τ|) * Real.exp (-(δ * |τ|))) := by rw [neg_mul]; field_simp [hδ.ne']
    _ ≤ δ⁻¹ * (Real.exp (δ * |τ|) * Real.exp (-(δ * |τ|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (by positivity)
    _ = δ⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

omit [CompleteSpace E] in
private lemma aeval_poly_exp_decay {p : ℕ} {a θ : Fin p → ℝ} {H : (Fin p → ℂ) → E}
    (P : MvPolynomial (Fin p) ℂ) (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|)) :
    AEStronglyMeasurable
        (fun t : Fin p → ℝ ↦
          ((MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P) •
            H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I))) volume ∧
      ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
        ‖(MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P) •
            H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-∑ i : Fin p, η i * |t i|) := by
  have hcont_P : Continuous fun t : Fin p → ℝ ↦
      MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P := by
    induction P using MvPolynomial.induction_on with
    | C c => simpa only [MvPolynomial.aeval_C] using continuous_const
    | add P₁ P₂ h₁ h₂ => simp only [map_add]; exact Continuous.add h₁ h₂
    | mul_X P₁ k h₁ => simp only [map_mul, MvPolynomial.aeval_X]; exact h₁.mul (by fun_prop)
  refine ⟨hcont_P.aestronglyMeasurable.smul hmeas, fun η hη ↦ ?_⟩
  let η' : Fin p → ℝ := fun i ↦ (η i + θ i) / 2
  have hη'_spec : ∀ i, 0 < η' i ∧ η' i < θ i := fun i ↦ by
    dsimp only [η']; exact ⟨by linarith [(hη i).1, (hη i).2], by linarith [(hη i).1, (hη i).2]⟩
  let δ : Fin p → ℝ := fun i ↦ η' i - η i
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ by dsimp only [δ, η']; linarith [(hη i).2]
  obtain ⟨M, hM⟩ := hbd η' hη'_spec
  have hM_nn : 0 ≤ M := by simpa using (norm_nonneg _).trans (hM 0)
  have hex_poly : ∀ Q : MvPolynomial (Fin p) ℂ, ∀ δ' : Fin p → ℝ, (∀ i, 0 < δ' i) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin p → ℝ,
        ‖MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) Q‖ *
          Real.exp (-∑ i : Fin p, δ' i * |t i|) ≤ C := by
    intro Q; induction Q using MvPolynomial.induction_on with
    | C c =>
      intro δ' hδ'; refine ⟨‖c‖, norm_nonneg _, fun t ↦ ?_⟩
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hδ' i).le (abs_nonneg _))))
    | add Q₁ Q₂ h₁ h₂ =>
      intro δ' hδ'
      obtain ⟨C₁, hC₁, hb₁⟩ := h₁ δ' hδ'; obtain ⟨C₂, hC₂, hb₂⟩ := h₂ δ' hδ'
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun t ↦ ?_⟩; rw [map_add]
      calc ‖MvPolynomial.aeval _ Q₁ + MvPolynomial.aeval _ Q₂‖ *
            Real.exp (-∑ i : Fin p, δ' i * |t i|)
          ≤ (‖MvPolynomial.aeval _ Q₁‖ + ‖MvPolynomial.aeval _ Q₂‖) *
              Real.exp (-∑ i : Fin p, δ' i * |t i|) :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
        _ = ‖MvPolynomial.aeval _ Q₁‖ * Real.exp (-∑ i : Fin p, δ' i * |t i|) +
              ‖MvPolynomial.aeval _ Q₂‖ * Real.exp (-∑ i : Fin p, δ' i * |t i|) := add_mul _ _ _
        _ ≤ C₁ + C₂ := add_le_add (hb₁ t) (hb₂ t)
    | mul_X Q₁ k h₁ =>
      intro δ' hδ'
      let δ'' : Fin p → ℝ := fun i ↦ δ' i / 2
      have hδ'' : ∀ i, 0 < δ'' i := fun i ↦ half_pos (hδ' i)
      obtain ⟨C₁, hC₁, hb₁⟩ := h₁ δ'' hδ''; obtain ⟨K, _, hK_bd⟩ := abs_mul_exp_neg_le (hδ'' k)
      refine ⟨C₁ * (|a k| + K), mul_nonneg hC₁ (by positivity), fun t ↦ ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, norm_mul]
      have hsplit_le : Real.exp (-∑ i : Fin p, δ' i * |t i|) ≤
          Real.exp (-δ'' k * |t k|) * Real.exp (-∑ i : Fin p, δ'' i * |t i|) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hδ'' i).le (abs_nonneg (t i)))
          (Finset.mem_univ k)
        have h2 : ∑ i : Fin p, δ' i * |t i| = 2 * ∑ i : Fin p, δ'' i * |t i| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [δ'']; ring
        linarith
      have hx_bd : ‖(a k : ℂ) + (t k : ℂ) * Complex.I‖ * Real.exp (-δ'' k * |t k|) ≤ |a k| + K := by
        have hadd : ‖(a k : ℂ) + (t k : ℂ) * Complex.I‖ ≤ |a k| + |t k| := by
          simpa [Complex.norm_real] using norm_add_le (a k : ℂ) ((t k : ℂ) * Complex.I)
        have hexp_le1 : Real.exp (-δ'' k * |t k|) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hδ'' k).le) (abs_nonneg _))
        calc ‖(a k : ℂ) + (t k : ℂ) * Complex.I‖ * Real.exp (-δ'' k * |t k|)
            ≤ (|a k| + |t k|) * Real.exp (-δ'' k * |t k|) :=
              mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
          _ = |a k| * Real.exp (-δ'' k * |t k|) + |t k| * Real.exp (-δ'' k * |t k|) := add_mul _ _ _
          _ ≤ |a k| * 1 + K :=
              add_le_add (mul_le_mul_of_nonneg_left hexp_le1 (abs_nonneg _)) (hK_bd (t k))
          _ = |a k| + K := by rw [mul_one]
      calc (‖MvPolynomial.aeval _ Q₁‖ * ‖(a k : ℂ) + (t k : ℂ) * Complex.I‖) *
            Real.exp (-∑ i : Fin p, δ' i * |t i|)
          ≤ (‖MvPolynomial.aeval _ Q₁‖ * ‖(a k : ℂ) + (t k : ℂ) * Complex.I‖) *
              (Real.exp (-δ'' k * |t k|) * Real.exp (-∑ i : Fin p, δ'' i * |t i|)) :=
            mul_le_mul_of_nonneg_left hsplit_le (by positivity)
        _ = (‖MvPolynomial.aeval _ Q₁‖ * Real.exp (-∑ i : Fin p, δ'' i * |t i|)) *
              (‖(a k : ℂ) + (t k : ℂ) * Complex.I‖ * Real.exp (-δ'' k * |t k|)) := by ring
        _ ≤ C₁ * (|a k| + K) := mul_le_mul (hb₁ t) hx_bd (by positivity) hC₁
  obtain ⟨C, _, hC_bd⟩ := hex_poly P δ hδ_pos
  refine ⟨C * M, fun t ↦ ?_⟩; rw [norm_smul]
  have hexp_split : Real.exp (-∑ i : Fin p, η' i * |t i|) =
      Real.exp (-∑ i : Fin p, δ i * |t i|) * Real.exp (-∑ i : Fin p, η i * |t i|) := by
    rw [← Real.exp_add]; refine congrArg Real.exp ?_
    rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [δ]; ring
  calc ‖MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P‖ *
        ‖H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖
      ≤ ‖MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P‖ *
          (M * Real.exp (-∑ i : Fin p, η' i * |t i|)) :=
        mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)
    _ = (‖MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P‖ *
          Real.exp (-∑ i : Fin p, δ i * |t i|)) * M * Real.exp (-∑ i : Fin p, η i * |t i|) := by
        rw [hexp_split]; ring
    _ ≤ C * M * Real.exp (-∑ i : Fin p, η i * |t i|) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC_bd t) hM_nn) (Real.exp_pos _).le

omit [CompleteSpace E] in
private lemma negPartialEulerOp_mvMellinInv_of_exp_decay {p : ℕ} {a θ : Fin p → ℝ}
    {H : (Fin p → ℂ) → E} (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (k : Fin p) {x : Fin p → ℝ} (hx : x ∈ posOrthant p) :
    negPartialEulerOp k (mvMellinInv a H) x = mvMellinInv a (fun u ↦ u k • H u) x := by
  let η : Fin p → ℝ := fun i ↦ θ i / 2
  have hη : ∀ i, 0 < η i ∧ η i < θ i := fun i ↦ ⟨half_pos (hθ_pos i), half_lt_self (hθ_pos i)⟩
  obtain ⟨M, hM⟩ := hbd η hη
  have hxk : 0 < x k := mem_posOrthant.mp hx k
  let Rk : ℝ := max ((x k / 2) ^ (-a k - 1)) ((3 * x k / 2) ^ (-a k - 1))
  let Crest : ℝ := ∏ i ∈ Finset.univ.erase k, (x i) ^ (-a i)
  have hCrest_nn : 0 ≤ Crest := Finset.prod_nonneg fun i _ ↦
    Real.rpow_nonneg (mem_posOrthant.mp hx i).le _
  let Φ : ℝ → (Fin p → ℝ) → E := fun τ t ↦
    (∏ i : Fin p, (Function.update x k τ i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
      H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)
  let Φ' : ℝ → (Fin p → ℝ) → E := fun τ t ↦
    ((-((a k : ℂ) + (t k : ℂ) * Complex.I) * (τ : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1)) *
      ∏ i ∈ Finset.univ.erase k, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) •
      H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)
  let K : ℝ := Rk * Crest * M
  let bound : (Fin p → ℝ) → ℝ := fun t ↦ K * |a k| * Real.exp (-∑ i : Fin p, η i * |t i|) +
    K * (|t k| * Real.exp (-∑ i : Fin p, η i * |t i|))
  have hbound_int : Integrable bound volume :=
    ((integrable_exp_neg_sum_abs_euler fun i ↦ (hη i).1).const_mul (K * |a k|)).add
      ((integrable_abs_coord_mul_exp_neg_sum_abs_euler k fun i ↦ (hη i).1).const_mul K)
  have hΦ_meas : ∀ τ : ℝ, 0 < τ → AEStronglyMeasurable (Φ τ) volume := fun τ hτ ↦ by
    have hcont : Continuous fun t : Fin p → ℝ ↦ ∏ i : Fin p,
        (Function.update x k τ i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I)) := by
      refine continuous_finsetProd Finset.univ fun i _ ↦
        Continuous.const_cpow (by fun_prop) (Or.inl ?_)
      by_cases hik : i = k
      · subst hik; simp [hτ.ne']
      · simp [Function.update_of_ne hik, (mem_posOrthant.mp hx i).ne']
    exact hcont.aestronglyMeasurable.smul hmeas
  have hΦ_int : Integrable (Φ (x k)) volume := by
    have hvi : MvVerticalIntegrable H a := mvVerticalIntegrable_of_exp_decay hθ_pos hmeas hbd
    simpa [Φ, Function.update_eq_self] using hvi.integrable_prod_cpow_smul hx
  have hΦ'_meas : AEStronglyMeasurable (Φ' (x k)) volume := by
    have hcont1 : Continuous fun t : Fin p → ℝ ↦ -((a k : ℂ) + (t k : ℂ) * Complex.I) *
        (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1) :=
      (by fun_prop : Continuous fun t : Fin p → ℝ ↦
        -((a k : ℂ) + (t k : ℂ) * Complex.I)).mul
          (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hxk.ne')))
    have hcont2 : Continuous fun t : Fin p → ℝ ↦
        ∏ i ∈ Finset.univ.erase k, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I)) :=
      continuous_finsetProd _ fun i _ ↦ Continuous.const_cpow (by fun_prop)
        (Or.inl (Complex.ofReal_ne_zero.mpr (mem_posOrthant.mp hx i).ne'))
    exact (hcont1.mul hcont2).aestronglyMeasurable.smul hmeas
  have hball_pos : ∀ τ ∈ Metric.ball (x k) (x k / 2),
      0 < τ ∧ τ ∈ Icc (x k / 2) (3 * x k / 2) := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
  have hderiv_at : ∀ t : Fin p → ℝ, ∀ τ ∈ Metric.ball (x k) (x k / 2),
      HasDerivAt (fun ζ ↦ Φ ζ t) (Φ' τ t) τ := fun t τ hτ ↦ by
    obtain ⟨hτ_pos, _⟩ := hball_pos τ hτ
    let rest : ℂ := ∏ i ∈ Finset.univ.erase k, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))
    have hsplit : ∀ ζ : ℝ,
        (∏ i : Fin p, (Function.update x k ζ i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) =
        (ζ : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I)) * rest := fun ζ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]; congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hd_pow : HasDerivAt (fun ζ : ℝ ↦ (ζ : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I)))
        (-((a k : ℂ) + (t k : ℂ) * Complex.I) *
          (τ : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1)) τ := by
      rcases eq_or_ne (-((a k : ℂ) + (t k : ℂ) * Complex.I)) 0 with h0 | hne
      · have hzero : (fun ζ : ℝ ↦ (ζ : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I))) =
            fun _ : ℝ ↦ (1 : ℂ) := by ext ζ; simp [h0]
        rw [hzero, h0, zero_mul]; exact hasDerivAt_const τ (1 : ℂ)
      have h0 := (hasDerivAt_ofReal_cpow_const hτ_pos.ne' hne)
      exact h0
    exact ((hd_pow.mul_const rest).smul_const
      (H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I))).congr_of_eventuallyEq
      (.of_forall fun ζ ↦ by dsimp only [Φ]; rw [hsplit ζ])
  have hle_bd : ∀ t : Fin p → ℝ, ∀ τ ∈ Metric.ball (x k) (x k / 2),
      ‖Φ' τ t‖ ≤ bound t := fun t τ hτ ↦ by
    obtain ⟨hτ_pos, hτ_Icc⟩ := hball_pos τ hτ
    have hτ_rpow : τ ^ (-a k - 1) ≤ Rk := by
      rcases le_total 0 (-a k - 1) with h0 | h0
      · exact (Real.rpow_le_rpow hτ_pos.le hτ_Icc.2 h0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (half_pos hxk) hτ_Icc.1 h0).trans (le_max_left _ _)
    have hrest_norm : ‖∏ i ∈ Finset.univ.erase k,
        (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))‖ = Crest := by
      rw [norm_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (mem_posOrthant.mp hx i)]; simp
    have hpow_norm : ‖(τ : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1)‖ = τ ^ (-a k - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hτ_pos]; simp [sub_eq_add_neg]
    have hnorm_s : ‖-((a k : ℂ) + (t k : ℂ) * Complex.I)‖ ≤ |a k| + |t k| := by
      rw [norm_neg]; simpa [Complex.norm_real] using norm_add_le (a k : ℂ) ((t k : ℂ) * Complex.I)
    dsimp only [Φ', bound]; rw [norm_smul, norm_mul, norm_mul, hpow_norm, hrest_norm]
    have hmul1 : ‖-((a k : ℂ) + (t k : ℂ) * Complex.I)‖ * τ ^ (-a k - 1) * Crest ≤
        (|a k| + |t k|) * Rk * Crest := mul_le_mul_of_nonneg_right
      (mul_le_mul hnorm_s hτ_rpow (Real.rpow_nonneg hτ_pos.le _) (by positivity)) hCrest_nn
    have hcre_nn : 0 ≤ (|a k| + |t k|) * Rk * Crest := mul_nonneg (mul_nonneg (by positivity)
      (le_trans (Real.rpow_nonneg hτ_pos.le _) hτ_rpow)) hCrest_nn
    calc ‖-((a k : ℂ) + (t k : ℂ) * Complex.I)‖ * τ ^ (-a k - 1) * Crest *
          ‖H (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖
        ≤ (|a k| + |t k|) * Rk * Crest * (M * Real.exp (-∑ i : Fin p, η i * |t i|)) :=
          mul_le_mul hmul1 (hM t) (norm_nonneg _) hcre_nn
      _ = K * |a k| * Real.exp (-∑ i : Fin p, η i * |t i|) +
            K * (|t k| * Real.exp (-∑ i : Fin p, η i * |t i|)) := by dsimp only [K]; ring
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ')
    (bound := bound) (Metric.ball_mem_nhds (x k) (half_pos hxk))
    (eventually_of_mem (Metric.ball_mem_nhds (x k) (half_pos hxk)) fun τ hτ ↦
      hΦ_meas τ (hball_pos τ hτ).1)
    hΦ_int hΦ'_meas (.of_forall hle_bd) hbound_int (.of_forall hderiv_at)).2
  have hmv_slice : (fun τ : ℝ ↦ mvMellinInv a H (Function.update x k τ)) =
      fun τ : ℝ ↦ ((2 * Real.pi) ^ p)⁻¹ • ∫ t : Fin p → ℝ, Φ τ t := by
    ext τ; rw [mvMellinInv_apply]
  rw [negPartialEulerOp_apply, partialEulerOp_apply, piPartialDeriv_apply, hmv_slice]
  have hd_scaled := (hd_int.const_smul (((2 * Real.pi) ^ p)⁻¹ : ℝ)).deriv
  change -(x k • deriv (((2 * Real.pi) ^ p)⁻¹ • fun τ ↦ ∫ t : Fin p → ℝ, Φ τ t) (x k)) = _
  rw [hd_scaled]
  have hneg_smul : -(x k • (((2 * Real.pi) ^ p)⁻¹ • ∫ t : Fin p → ℝ, Φ' (x k) t)) =
      ((2 * Real.pi) ^ p)⁻¹ • ((-x k) • ∫ t : Fin p → ℝ, Φ' (x k) t) := by
    rw [smul_comm (x k), ← smul_neg, ← neg_smul]
  rw [hneg_smul, mvMellinInv_apply, ← integral_smul]
  congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [Φ']
  rw [smul_smul, ← Complex.coe_smul (-x k), smul_smul]; congr 1
  have hxk0 : (x k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxk.ne'
  have hpow_mul : (x k : ℂ) * (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1) =
      (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I)) := by
    calc (x k : ℂ) * (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1)
        = (x k : ℂ) ^ (1 : ℂ) * (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1) := by
            rw [Complex.cpow_one]
      _ = (x k : ℂ) ^ (1 + (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1)) :=
            (Complex.cpow_add _ _ hxk0).symm
      _ = (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I)) := by congr 1; ring
  rw [(Finset.mul_prod_erase Finset.univ
    (fun i : Fin p ↦ (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) (Finset.mem_univ k)).symm]
  have hrng : ((-x k : ℝ) : ℂ) * (-((a k : ℂ) + (t k : ℂ) * Complex.I) *
        (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1) *
        ∏ i ∈ Finset.univ.erase k, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) =
      ((x k : ℂ) * (x k : ℂ) ^ (-((a k : ℂ) + (t k : ℂ) * Complex.I) - 1) *
        ∏ i ∈ Finset.univ.erase k, (x i : ℂ) ^ (-((a i : ℂ) + (t i : ℂ) * Complex.I))) *
        ((a k : ℂ) + (t k : ℂ) * Complex.I) := by push_cast; ring
  rw [hrng, hpow_mul]

/-- Under sub-sectorial exponential decay of `F` along `a + i ℝ^p`, `evalNegPartialEuler P`
commutes with `mvMellinInv a` by multiplying the integrand symbol by `MvPolynomial.aeval u P`. -/
theorem evalNegPartialEuler_mvMellinInv_of_exp_decay {p : ℕ} {a θ : Fin p → ℝ}
    {F : (Fin p → ℂ) → E} (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (P : MvPolynomial (Fin p) ℂ) :
    (AEStronglyMeasurable (fun t : Fin p → ℝ ↦
          (MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P) •
            F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume ∧
      ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
        ‖(MvPolynomial.aeval (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) P) •
            F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-∑ i : Fin p, η i * |t i|)) ∧
    ∀ {x : Fin p → ℝ}, x ∈ posOrthant p → evalNegPartialEuler P (mvMellinInv a F) x =
        mvMellinInv a (fun u ↦ (MvPolynomial.aeval u P) • F u) x := by
  refine ⟨aeval_poly_exp_decay P hmeas hbd, fun {x} hx ↦ ?_⟩
  have hrec : ∀ Q : MvPolynomial (Fin p) ℂ, ∀ {z : Fin p → ℝ}, z ∈ posOrthant p →
      evalNegPartialEuler Q (mvMellinInv a F) z =
        mvMellinInv a (fun u ↦ (MvPolynomial.aeval u Q) • F u) z := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c => intro z _; simp [mvMellinInv_const_smul]
    | add Q₁ Q₂ h₁ h₂ =>
      intro z hz; rw [evalNegPartialEuler_add, h₁ hz, h₂ hz]
      obtain ⟨hm₁, hb₁⟩ := aeval_poly_exp_decay Q₁ hmeas hbd
      obtain ⟨hm₂, hb₂⟩ := aeval_poly_exp_decay Q₂ hmeas hbd
      have hvi₁ : MvVerticalIntegrable (fun u ↦ (MvPolynomial.aeval u Q₁) • F u) a :=
        mvVerticalIntegrable_of_exp_decay hθ_pos hm₁ hb₁
      have hvi₂ : MvVerticalIntegrable (fun u ↦ (MvPolynomial.aeval u Q₂) • F u) a :=
        mvVerticalIntegrable_of_exp_decay hθ_pos hm₂ hb₂
      simp only [mvMellinInv_apply, map_add, add_smul, smul_add]
      rw [← smul_add, integral_add (hvi₁.integrable_prod_cpow_smul hz)
        (hvi₂.integrable_prod_cpow_smul hz)]
    | mul_X Q k hQ =>
      intro z hz
      rw [mul_comm Q (MvPolynomial.X k), evalNegPartialEuler_mul (MvPolynomial.X k) Q
          (contDiffOn_mvMellinInv_of_exp_decay hθ_pos hmeas hbd) hz,
        evalNegPartialEuler_X,
        negPartialEulerOp_congr_open k (isOpen_posOrthant p) (fun _ hw ↦ hQ hw) hz]
      obtain ⟨hmQ, hbQ⟩ := aeval_poly_exp_decay Q hmeas hbd
      rw [negPartialEulerOp_mvMellinInv_of_exp_decay hθ_pos hmQ hbQ k hz]
      congr 1; ext u; simp only [map_mul, MvPolynomial.aeval_X, mul_comm, smul_smul]
  exact hrec P hx

/-- If `F` has sub-sectorial exponential decay along both `a + i ℝ^p` and the shifted line
`Function.update a s (a s + n) + i ℝ^p`, satisfies `g_s(u) • F(u + n e_s) = f_s(u) • F(u)`, and
`mvMellinInv` is invariant under shifting coordinate `s` by `+ n`, then `mvMellinInv a F` solves
`evalNegPartialEuler f_s y = evalNegPartialEuler g_s (x_s^n • y)` on `posOrthant p`. -/
theorem evalNegPartialEuler_mvMellinInv_pde {p : ℕ} (s : Fin p) (a θ : Fin p → ℝ) (n : ℕ)
    (f_s g_s : MvPolynomial (Fin p) ℂ) {F : (Fin p → ℂ) → E} (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hmeas_sh : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦
        F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd_sh : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hrel : ∀ᵐ t : Fin p → ℝ ∂volume,
      let u : Fin p → ℂ := fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I
      (MvPolynomial.aeval u g_s) • F (Function.update u s (u s + (n : ℂ))) =
        (MvPolynomial.aeval u f_s) • F u)
    (hshift : ∀ {x : Fin p → ℝ}, x ∈ posOrthant p →
      mvMellinInv (Function.update a s (a s + n)) F x = mvMellinInv a F x) :
    ContDiffOn ℝ ⊤ (mvMellinInv a F) (posOrthant p) ∧
    ContDiffOn ℝ ⊤ (fun x : Fin p → ℝ ↦ (x s) ^ n • mvMellinInv a F x) (posOrthant p) ∧
    ∀ {x : Fin p → ℝ}, x ∈ posOrthant p →
      evalNegPartialEuler f_s (mvMellinInv a F) x =
        evalNegPartialEuler g_s (fun x' : Fin p → ℝ ↦ (x' s) ^ n • mvMellinInv a F x') x := by
  have hy_cd : ContDiffOn ℝ ⊤ (mvMellinInv a F) (posOrthant p) :=
    contDiffOn_mvMellinInv_of_exp_decay hθ_pos hmeas hbd
  refine ⟨hy_cd, ((contDiffOn_apply ℝ (fun _ : Fin p ↦ ℝ) s (posOrthant p)).pow n).smul hy_cd,
    fun {x} hx ↦ ?_⟩
  let F_sh : (Fin p → ℂ) → E := fun u ↦ F (Function.update u s (u s + (n : ℂ)))
  have harg_sh : ∀ t : Fin p → ℝ,
      (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I) =
      Function.update (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I) s
        (((a s : ℂ) + (t s : ℂ) * Complex.I) + (n : ℂ)) := fun t ↦ by
    ext i; by_cases his : i = s
    · subst his; simp; ring
    · simp [Function.update_of_ne his]
  have hmeas_Fsh : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F_sh (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume := by
    simpa only [F_sh, ← harg_sh] using hmeas_sh
  have hbd_Fsh : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F_sh (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|) := fun η hη ↦ by
    obtain ⟨M, hM⟩ := hbd_sh η hη; exact ⟨M, fun t ↦ by simpa only [F_sh, ← harg_sh] using hM t⟩
  have hmul_eq : Set.EqOn (fun x' : Fin p → ℝ ↦ (x' s) ^ n • mvMellinInv a F x')
      (mvMellinInv a F_sh) (posOrthant p) := fun x' hx' ↦ by
    dsimp only
    rw [← hshift hx', mvMellinInv_apply, mvMellinInv_apply, ← smul_comm, ← integral_smul]
    congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [F_sh]
    rw [← harg_sh t, ← Complex.coe_smul ((x' s) ^ n), smul_smul]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Function.update_self, ← mul_assoc]
    congr 1
    · have hxs0 : (x' s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_posOrthant.mp hx' s).ne'
      rw [Complex.ofReal_pow, ← Complex.cpow_natCast (x' s : ℂ) n, ← Complex.cpow_add _ _ hxs0]
      congr 1; push_cast; ring
    · exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hlhs := (evalNegPartialEuler_mvMellinInv_of_exp_decay hθ_pos hmeas hbd f_s).2 hx
  have hrhs := (evalNegPartialEuler_mvMellinInv_of_exp_decay hθ_pos hmeas_Fsh hbd_Fsh g_s).2 hx
  rw [evalNegPartialEuler_congr_open g_s (isOpen_posOrthant p) hmul_eq hx, hrhs, hlhs,
    mvMellinInv_apply, mvMellinInv_apply]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hrel] with t ht; dsimp only [F_sh]; rw [ht]

/-- Complex-scalar specialization of `evalNegPartialEuler_mvMellinInv_pde` for
`F : (Fin p → ℂ) → ℂ`. -/
theorem evalNegPartialEuler_mvMellinInv_pde_complex {p : ℕ} (s : Fin p) (a θ : Fin p → ℝ) (n : ℕ)
    (f_s g_s : MvPolynomial (Fin p) ℂ) {F : (Fin p → ℂ) → ℂ} (hθ_pos : ∀ i, 0 < θ i)
    (hmeas : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦ F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hmeas_sh : AEStronglyMeasurable
      (fun t : Fin p → ℝ ↦
        F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)) volume)
    (hbd_sh : ∀ η : Fin p → ℝ, (∀ i, 0 < η i ∧ η i < θ i) → ∃ M : ℝ, ∀ t : Fin p → ℝ,
      ‖F (fun i ↦ (Function.update a s (a s + n) i : ℂ) + (t i : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-∑ i : Fin p, η i * |t i|))
    (hrel : ∀ᵐ t : Fin p → ℝ ∂volume,
      let u : Fin p → ℂ := fun i ↦ (a i : ℂ) + (t i : ℂ) * Complex.I
      (MvPolynomial.aeval u g_s) * F (Function.update u s (u s + (n : ℂ))) =
        (MvPolynomial.aeval u f_s) * F u)
    (hshift : ∀ {x : Fin p → ℝ}, x ∈ posOrthant p →
      mvMellinInv (Function.update a s (a s + n)) F x = mvMellinInv a F x) :
    ContDiffOn ℝ ⊤ (mvMellinInv a F) (posOrthant p) ∧
    ContDiffOn ℝ ⊤ (fun x : Fin p → ℝ ↦ (x s : ℂ) ^ n * mvMellinInv a F x) (posOrthant p) ∧
    ∀ {x : Fin p → ℝ}, x ∈ posOrthant p →
      evalNegPartialEuler f_s (mvMellinInv a F) x =
        evalNegPartialEuler g_s (fun x' : Fin p → ℝ ↦ (x' s : ℂ) ^ n * mvMellinInv a F x') x := by
  have hpde := evalNegPartialEuler_mvMellinInv_pde s a θ n f_s g_s hθ_pos hmeas hbd hmeas_sh hbd_sh
    (by simpa only [smul_eq_mul] using hrel) hshift
  have hfun : (fun x' : Fin p → ℝ ↦ (x' s : ℂ) ^ n * mvMellinInv a F x') =
      fun x' : Fin p → ℝ ↦ (x' s) ^ n • mvMellinInv a F x' := by
    ext x'; simp [Complex.real_smul, Complex.ofReal_pow]
  rw [hfun]; exact hpde
end MellinBarnesPDE

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- **Non-vacuity witness**: `negPartialEulerOp 0 (fun y ↦ (Real.exp (-y 0) : ℂ)) x =
(x 0 : ℂ) * (Real.exp (-x 0) : ℂ)`. -/
theorem negPartialEulerOp_exp_neg_witness {x : Fin 1 → ℝ} :
    negPartialEulerOp 0 (fun y : Fin 1 → ℝ ↦ (Real.exp (-y 0) : ℂ)) x =
      (x 0 : ℂ) * (Real.exp (-x 0) : ℂ) := by
  have hslice : (fun t : ℝ ↦ (Real.exp (-Function.update x 0 t 0) : ℂ)) =
      fun t : ℝ ↦ (Real.exp (-t) : ℂ) := by ext t; simp
  have hd : HasDerivAt (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (-(Real.exp (-x 0) : ℂ)) (x 0) := by
    have hr := (Real.hasDerivAt_exp (-x 0)).comp (x 0) (hasDerivAt_neg (x 0))
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_neg_one, Complex.ofReal_neg] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x 0) hr
  rw [negPartialEulerOp_apply, partialEulerOp_apply, piPartialDeriv_apply, hslice, hd.deriv,
    Complex.real_smul]; ring

/-- **Mellin--Barnes PDE witness**: for `f₀ = X 0` and `g₀ = 1`,
`y x := ∏ i : Fin 1, (Real.exp (-x i) : ℂ)` satisfies the Euler PDE corresponding to
`Γ(u₀ + 1) = u₀ Γ(u₀)`. -/
theorem evalNegPartialEuler_gamma_pde_witness {x : Fin 1 → ℝ} :
    evalNegPartialEuler (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)
        (fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, (Real.exp (-y i) : ℂ)) x =
      evalNegPartialEuler (1 : MvPolynomial (Fin 1) ℂ)
        (fun x' : Fin 1 → ℝ ↦ (x' 0 : ℂ) ^ 1 * ∏ i : Fin 1, (Real.exp (-x' i) : ℂ)) x := by
  have hprod : (fun y : Fin 1 → ℝ ↦ ∏ i : Fin 1, (Real.exp (-y i) : ℂ)) =
      fun y : Fin 1 → ℝ ↦ (Real.exp (-y 0) : ℂ) := by ext y; simp [Finset.univ_unique]
  rw [evalNegPartialEuler_X, evalNegPartialEuler_one, hprod, negPartialEulerOp_exp_neg_witness,
    pow_one]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]

/-- **Sharpness witness**: `x₀` multiplication does NOT commute with `-ϑ₀` on `posOrthant 1`. -/
theorem exists_negPartialEulerOp_mul_coord_ne :
    ∃ (y : (Fin 1 → ℝ) → ℂ) (x : Fin 1 → ℝ), x ∈ posOrthant 1 ∧
      negPartialEulerOp 0 (fun x' ↦ (x' 0 : ℂ) * y x') x ≠
        (x 0 : ℂ) * negPartialEulerOp 0 y x := by
  refine ⟨fun y ↦ (Real.exp (-y 0) : ℂ), fun _ ↦ 1, mem_posOrthant.mpr fun _ ↦ zero_lt_one, ?_⟩
  have hrhs : ((1 : ℝ) : ℂ) * negPartialEulerOp 0 (fun y : Fin 1 → ℝ ↦ (Real.exp (-y 0) : ℂ))
      (fun _ ↦ 1) = (Real.exp (-1) : ℂ) := by rw [negPartialEulerOp_exp_neg_witness]; simp
  have hslice : (fun t : ℝ ↦ ((Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 t 0 : ℝ) : ℂ) *
      (Real.exp (-Function.update (fun _ : Fin 1 ↦ (1 : ℝ)) 0 t 0) : ℂ)) =
      fun t : ℝ ↦ (t : ℂ) * (Real.exp (-t) : ℂ) := by ext t; simp
  have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) (1 : ℝ) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) (hasDerivAt_id (1 : ℝ))).congr_deriv
      (by simp)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) (-(Real.exp (-1) : ℂ)) (1 : ℝ) := by
    have hr := (Real.hasDerivAt_exp (-1)).comp (1 : ℝ) (hasDerivAt_neg (1 : ℝ))
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_neg_one, Complex.ofReal_neg] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hr
  have hlhs : negPartialEulerOp 0 (fun x' : Fin 1 → ℝ ↦ (x' 0 : ℂ) * (Real.exp (-x' 0) : ℂ))
      (fun _ ↦ 1) = 0 := by
    rw [negPartialEulerOp_apply, partialEulerOp_apply, piPartialDeriv_apply, hslice]
    have hmul : deriv (fun t : ℝ ↦ (t : ℂ) * (Real.exp (-t) : ℂ)) 1 =
        (1 : ℂ) * (Real.exp (-1) : ℂ) + (1 : ℂ) * -(Real.exp (-1) : ℂ) := (hd1.mul hd2).deriv
    change -((1 : ℝ) • deriv (fun t : ℝ ↦ (t : ℂ) * (Real.exp (-t) : ℂ)) 1) = 0
    rw [hmul, one_smul]; ring
  rw [hlhs, hrhs]; exact Ne.symm (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-1)).ne')
end Witnesses
end MeasureTheory
