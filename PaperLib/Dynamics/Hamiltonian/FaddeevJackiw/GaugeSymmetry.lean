module

public import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Montani–Wotzasek Gauge Variation and Finite Gauge Symmetry

Gauge-symmetry theory for singular first-order Faddeev–Jackiw dynamical systems on `Fin n → ℝ`:
module closure of Montani–Wotzasek gauge zero modes over scalar functions, total-derivative gauge
variation identities for first-order canonical one-form Lagrangians, constant-matrix finite gauge
symmetry of the equations of motion and shift-invariant Lagrangians, and explicit three-dimensional
witnesses contrasting true gauge zero modes with constraint-extracting kernel fields.

## Main declarations

- **Gauge zero-mode closure**: `Dynamics.isGaugeZeroMode_zero`,
  `Dynamics.IsGaugeZeroMode.zeroModeConstraint_eq_zero`, `Dynamics.IsGaugeZeroMode.add`,
  `Dynamics.IsGaugeZeroMode.neg`, `Dynamics.IsGaugeZeroMode.fun_smul`,
  `Dynamics.isGaugeZeroMode_finset_sum_smul`.
- **Montani–Wotzasek gauge variation & finite gauge symmetry**:
  `Dynamics.hasDerivAt_dotProduct_comp`, `Dynamics.fderiv_faddeevJackiwLagrangian_sub_dotProduct`,
  `Dynamics.fderiv_faddeevJackiwLagrangian_sub_deriv_dotProduct`,
  `Dynamics.fderiv_faddeevJackiwLagrangian_gauge_eq_deriv_boundary`,
  `Dynamics.faddeevJackiw_const_matrix_gauge_iff`,
  `Dynamics.faddeevJackiwLagrangian_const_gauge_eq`.
- **Gauge vs. kernel sharpness witnesses**: `Dynamics.isGaugeZeroMode_shiftInvariantThree`,
  `Dynamics.exists_isGaugeZeroMode_ne_zero`, `Dynamics.exists_isKernelField_not_isGaugeZeroMode`.

## References

* Jorge Mauricio Paulin Fuentes, Carlos Manuel López Arellano, Jaime Manuel Cabrera, *Singular
  Lagrangians and the Faddeev-Jackiw Formalism in Classical Mechanics*, arXiv:2311.09407 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Dynamics

namespace Dynamics

open scoped Matrix

/-! ### 1. Module closure of Montani–Wotzasek gauge zero modes -/

section ZeroModeClosure

variable {n : ℕ}

private lemma gs_mulVec_finset_sum_smul {κ α : Type*} [Fintype κ]
    (M : Matrix κ κ ℝ) (s : Finset α) (c : α → ℝ) (u : α → κ → ℝ) :
    M.mulVec (∑ r ∈ s, c r • u r) = ∑ r ∈ s, c r • M.mulVec (u r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, Matrix.mulVec_add, Matrix.mulVec_smul, ih, Finset.sum_insert hr]

private lemma gs_dotProduct_finset_sum_smul {κ α : Type*} [Fintype κ]
    (s : Finset α) (c : α → ℝ) (u : α → κ → ℝ) (w : κ → ℝ) :
    dotProduct (∑ r ∈ s, c r • u r) w = ∑ r ∈ s, c r * dotProduct (u r) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    rw [Finset.sum_insert hr, add_dotProduct, smul_dotProduct, smul_eq_mul, ih,
      Finset.sum_insert hr]

/-- The identically zero vector field is a Montani–Wotzasek gauge zero mode of any `(a, V)`. -/
theorem isGaugeZeroMode_zero (a : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ) :
    IsGaugeZeroMode a V 0 := by
  rw [isGaugeZeroMode_iff]
  exact ⟨fun _ ↦ Matrix.mulVec_zero _, fun _ ↦ zero_dotProduct _⟩

/-- Every Montani–Wotzasek gauge zero mode `v` of `(a, V)` has vanishing extracted zero-mode
constraint `zeroModeConstraint (v ξ) V ξ = 0` at every state `ξ`. -/
theorem IsGaugeZeroMode.zeroModeConstraint_eq_zero
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → Fin n → ℝ}
    (hv : IsGaugeZeroMode a V v) (ξ : Fin n → ℝ) :
    zeroModeConstraint (v ξ) V ξ = 0 := by
  rw [zeroModeConstraint_apply]
  exact (isGaugeZeroMode_iff.mp hv).2 ξ

/-- Pointwise sum closure of Montani–Wotzasek gauge zero modes. -/
theorem IsGaugeZeroMode.add
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {v w : (Fin n → ℝ) → Fin n → ℝ}
    (hv : IsGaugeZeroMode a V v) (hw : IsGaugeZeroMode a V w) :
    IsGaugeZeroMode a V (v + w) := by
  rw [isGaugeZeroMode_iff] at hv hw ⊢
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [Pi.add_apply, Matrix.mulVec_add, hv.1 ξ, hw.1 ξ, add_zero]
  · rw [Pi.add_apply, add_dotProduct, hv.2 ξ, hw.2 ξ, add_zero]

/-- Pointwise negation closure of Montani–Wotzasek gauge zero modes. -/
theorem IsGaugeZeroMode.neg
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → Fin n → ℝ}
    (hv : IsGaugeZeroMode a V v) :
    IsGaugeZeroMode a V (-v) := by
  rw [isGaugeZeroMode_iff] at hv ⊢
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [Pi.neg_apply, Matrix.mulVec_neg, hv.1 ξ, neg_zero]
  · rw [Pi.neg_apply, neg_dotProduct, hv.2 ξ, neg_zero]

/-- Pointwise scalar-function multiplication preserves Montani–Wotzasek gauge zero modes. -/
theorem IsGaugeZeroMode.fun_smul
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    (c : (Fin n → ℝ) → ℝ) {v : (Fin n → ℝ) → Fin n → ℝ}
    (hv : IsGaugeZeroMode a V v) :
    IsGaugeZeroMode a V (fun ξ ↦ c ξ • v ξ) := by
  rw [isGaugeZeroMode_iff] at hv ⊢
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [Matrix.mulVec_smul, hv.1 ξ, smul_zero]
  · rw [smul_dotProduct, hv.2 ξ, smul_zero]

/-- Any finite linear combination `ξ ↦ ∑ α ∈ s, c α ξ • v α ξ` with arbitrary scalar-function
coefficients of Montani–Wotzasek gauge zero modes is again a Montani–Wotzasek gauge zero mode. -/
theorem isGaugeZeroMode_finset_sum_smul {ι : Type*}
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    (s : Finset ι) (c : ι → (Fin n → ℝ) → ℝ) {v : ι → (Fin n → ℝ) → Fin n → ℝ}
    (hv : ∀ α ∈ s, IsGaugeZeroMode a V (v α)) :
    IsGaugeZeroMode a V (fun ξ ↦ ∑ α ∈ s, c α ξ • v α ξ) := by
  rw [isGaugeZeroMode_iff]
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rw [gs_mulVec_finset_sum_smul]
    exact Finset.sum_eq_zero fun α hα ↦ by
      rw [(isGaugeZeroMode_iff.mp (hv α hα)).1 ξ, smul_zero]
  · rw [gs_dotProduct_finset_sum_smul]
    exact Finset.sum_eq_zero fun α hα ↦ by
      rw [(isGaugeZeroMode_iff.mp (hv α hα)).2 ξ, mul_zero]

end ZeroModeClosure

/-! ### 2. Montani–Wotzasek gauge variation and finite gauge symmetry -/

section MontaniWotzasekGauge

variable {n r : ℕ}

private lemma gs_faddeevJackiwMatrix_transpose_eq_neg
    (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    (faddeevJackiwMatrix a ξ).transpose = -faddeevJackiwMatrix a ξ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, faddeevJackiwMatrix_apply]
  ring

private lemma gs_shift_finset_sum {E α β : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → β} {s : Finset α} {v : α → E}
    (hf : ∀ (y : E) (c : ℝ) (i : α), i ∈ s → f (y + c • v i) = f y)
    (x : E) (c : α → ℝ) :
    f (x + ∑ i ∈ s, c i • v i) = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hassoc : x + ∑ j ∈ insert i s, c j • v j =
        (x + ∑ j ∈ s, c j • v j) + c i • v i := by
      rw [Finset.sum_insert hi, add_comm (c i • v i), add_assoc]
    rw [hassoc, hf _ _ i (Finset.mem_insert_self i s)]
    exact ih fun y d j hj ↦ hf y d j (Finset.mem_insert_of_mem hj)

/-- Product-and-chain-rule derivative of the canonical boundary pairing `s ↦ a(ξ s) ⬝ᵥ η s` at
`t` in terms of `coordJacobianMatrix a (ξ t)`. -/
theorem hasDerivAt_dotProduct_comp
    {a : (Fin n → ℝ) → Fin n → ℝ} {ξ η : ℝ → Fin n → ℝ} {dξ dη : Fin n → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ dξ t) (hη : HasDerivAt η dη t)
    (ha : DifferentiableAt ℝ a (ξ t)) :
    HasDerivAt (fun s ↦ dotProduct (a (ξ s)) (η s))
      (dotProduct ((coordJacobianMatrix a (ξ t)).mulVec dξ) (η t) +
        dotProduct (a (ξ t)) dη) t := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun s ↦ a (ξ s) i * η s i)
        (((coordJacobianMatrix a (ξ t)).mulVec dξ) i * η t i + a (ξ t) i * dη i) t := by
    intro i
    have hai : DifferentiableAt ℝ (fun y ↦ a y i) (ξ t) :=
      differentiableAt_pi.mp ha i
    have ha_comp : HasDerivAt (fun s ↦ a (ξ s) i)
        (((coordJacobianMatrix a (ξ t)).mulVec dξ) i) t := by
      have hc := hai.hasFDerivAt.comp_hasDerivAt t hξ
      have hval : fderiv ℝ (fun y ↦ a y i) (ξ t) dξ =
          ((coordJacobianMatrix a (ξ t)).mulVec dξ) i := by
        rw [fderiv_apply_eq_dotProduct_grad]
        simp only [Matrix.mulVec, dotProduct, grad_apply, coordJacobianMatrix_apply]
      simpa only [Function.comp_def, hval] using hc
    have hηi : HasDerivAt (fun s ↦ η s i) (dη i) t := hasDerivAt_pi.mp hη i
    exact ha_comp.mul hηi
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  simpa only [dotProduct, Finset.sum_add_distrib] using hsum

/-- Pointwise Montani–Wotzasek variation identity: subtracting
`(J a(ξ) *ᵥ dξ) ⬝ᵥ η + a(ξ) ⬝ᵥ dη` from `D L_{a, V}(ξ, dξ)(η, dη)` leaves
`η ⬝ᵥ (f_a(ξ) *ᵥ dξ) - η ⬝ᵥ ∇V(ξ)`. -/
theorem fderiv_faddeevJackiwLagrangian_sub_dotProduct
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {ξ dξ η dη : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a ξ) (hV : DifferentiableAt ℝ V ξ) :
    fderiv ℝ (faddeevJackiwLagrangian a V) (ξ, dξ) (η, dη) -
        (dotProduct ((coordJacobianMatrix a ξ).mulVec dξ) η + dotProduct (a ξ) dη) =
      dotProduct η ((faddeevJackiwMatrix a ξ).mulVec dξ) - dotProduct η (grad V ξ) := by
  have hfst : HasFDerivAt (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) (ξ, dξ) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) (ξ, dξ) :=
    hasFDerivAt_snd
  have hterm : ∀ j : Fin n,
      HasFDerivAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ a p.1 j * p.2 j)
        (a ξ j • (ContinuousLinearMap.proj j).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) +
          dξ j • (fderiv ℝ (fun y ↦ a y j) ξ).comp
            (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)))
        (ξ, dξ) := by
    intro j
    have haj : HasFDerivAt ((fun y : Fin n → ℝ ↦ a y j) ∘ Prod.fst)
        ((fderiv ℝ (fun y ↦ a y j) ξ).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) (ξ, dξ) :=
      (differentiableAt_pi.mp ha j).hasFDerivAt.comp (ξ, dξ) hfst
    have hvj : HasFDerivAt ((fun y : Fin n → ℝ ↦ y j) ∘ Prod.snd)
        ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) (ξ, dξ) :=
      (hasFDerivAt_apply j dξ).comp (ξ, dξ) hsnd
    exact haj.fun_mul hvj
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hV_comp : HasFDerivAt (V ∘ Prod.fst)
      ((fderiv ℝ V ξ).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) (ξ, dξ) :=
    hV.hasFDerivAt.comp (ξ, dξ) hfst
  have hL := hsum.sub hV_comp
  have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ j : Fin n, a p.1 j * p.2 j) -
      V ∘ Prod.fst = faddeevJackiwLagrangian a V := by
    ext p
    rw [Pi.sub_apply, Function.comp_apply, faddeevJackiwLagrangian_def, dotProduct]
  rw [hfun] at hL
  have hfderiv := congrArg (fun L ↦ L (η, dη)) hL.fderiv
  simp only [sub_apply, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, fderiv_apply_eq_dotProduct_grad] at hfderiv
  rw [hfderiv]
  change (∑ x : Fin n, (a ξ x * dη x + dξ x * dotProduct (grad (fun y ↦ a y x) ξ) η)) -
      dotProduct (grad V ξ) η -
      (dotProduct ((coordJacobianMatrix a ξ).mulVec dξ) η + dotProduct (a ξ) dη) =
    dotProduct η ((faddeevJackiwMatrix a ξ).mulVec dξ) - dotProduct η (grad V ξ)
  simp only [dotProduct, Matrix.mulVec, coordJacobianMatrix_apply, faddeevJackiwMatrix_apply,
    grad_apply, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  have hswap : (∑ x : Fin n, ∑ i : Fin n, dξ x * (partialDeriv i (fun y ↦ a y x) ξ * η i)) =
      ∑ i : Fin n, ∑ x : Fin n, dξ x * (partialDeriv i (fun y ↦ a y x) ξ * η i) :=
    Finset.sum_comm
  rw [hswap]
  have hcombine :
      (∑ i : Fin n, ∑ x : Fin n, dξ x * (partialDeriv i (fun y ↦ a y x) ξ * η i)) -
        (∑ i : Fin n, ∑ x : Fin n, partialDeriv x (fun y ↦ a y i) ξ * dξ x * η i) =
      ∑ i : Fin n, ∑ x : Fin n,
        η i * ((partialDeriv i (fun y ↦ a y x) ξ - partialDeriv x (fun y ↦ a y i) ξ) * dξ x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hV_comm : (∑ i : Fin n, partialDeriv i V ξ * η i) =
      ∑ i : Fin n, η i * partialDeriv i V ξ :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

/-- Total-derivative Montani–Wotzasek variation identity along differentiable curves `ξ` and `η`:
subtracting the time derivative of `s ↦ a(ξ s) ⬝ᵥ η s` at `t` from
`D L_{a, V}(ξ t, dξ)(η t, dη)` gives `η t ⬝ᵥ (f_a(ξ t) dξ) - η t ⬝ᵥ ∇V(ξ t)`. -/
theorem fderiv_faddeevJackiwLagrangian_sub_deriv_dotProduct
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {ξ η : ℝ → Fin n → ℝ} {dξ dη : Fin n → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ dξ t) (hη : HasDerivAt η dη t)
    (ha : DifferentiableAt ℝ a (ξ t)) (hV : DifferentiableAt ℝ V (ξ t)) :
    fderiv ℝ (faddeevJackiwLagrangian a V) (ξ t, dξ) (η t, dη) -
        deriv (fun s ↦ dotProduct (a (ξ s)) (η s)) t =
      dotProduct (η t) ((faddeevJackiwMatrix a (ξ t)).mulVec dξ) -
        dotProduct (η t) (grad V (ξ t)) := by
  rw [(hasDerivAt_dotProduct_comp hξ hη ha).deriv]
  exact fderiv_faddeevJackiwLagrangian_sub_dotProduct ha hV

/-- Montani–Wotzasek infinitesimal gauge invariance of the first-order Lagrangian up to an exact
time derivative: for `η(s) = ∑ α, ε_α(s) • v_α(ξ s)` built from Montani–Wotzasek gauge zero modes
`v_α`, the boundary pairing `s ↦ a(ξ s) ⬝ᵥ η(s)` has derivative equal to
`D L_{a, V}(ξ t, ξ'(t))(η t, η'(t))` at `t`. -/
theorem fderiv_faddeevJackiwLagrangian_gauge_eq_deriv_boundary
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {v : Fin r → (Fin n → ℝ) → Fin n → ℝ} {ε : Fin r → ℝ → ℝ}
    {ξ : ℝ → Fin n → ℝ} {t : ℝ}
    (hξ : DifferentiableAt ℝ ξ t)
    (ha : DifferentiableAt ℝ a (ξ t)) (hV : DifferentiableAt ℝ V (ξ t))
    (hv_mode : ∀ α : Fin r, IsGaugeZeroMode a V (v α))
    (hv_diff : ∀ α : Fin r, DifferentiableAt ℝ (v α) (ξ t))
    (hε : ∀ α : Fin r, DifferentiableAt ℝ (ε α) t) :
    HasDerivAt (fun s ↦ dotProduct (a (ξ s)) (∑ α : Fin r, ε α s • v α (ξ s)))
      (fderiv ℝ (faddeevJackiwLagrangian a V) (ξ t, deriv ξ t)
        (∑ α : Fin r, ε α t • v α (ξ t),
          deriv (fun s ↦ ∑ α : Fin r, ε α s • v α (ξ s)) t)) t := by
  let η : ℝ → Fin n → ℝ := fun s ↦ ∑ α : Fin r, ε α s • v α (ξ s)
  have hη : DifferentiableAt ℝ η t :=
    DifferentiableAt.fun_sum fun α _ ↦ (hε α).smul ((hv_diff α).comp t hξ)
  have hbd := hasDerivAt_dotProduct_comp hξ.hasDerivAt hη.hasDerivAt ha
  have hdiff := fderiv_faddeevJackiwLagrangian_sub_dotProduct
    (dξ := deriv ξ t) (η := η t) (dη := deriv η t) ha hV
  have hmode_sum : IsGaugeZeroMode a V (fun y ↦ ∑ α : Fin r, ε α t • v α y) :=
    isGaugeZeroMode_finset_sum_smul Finset.univ (fun α _ ↦ ε α t) fun α _ ↦ hv_mode α
  have hker_η : (faddeevJackiwMatrix a (ξ t)).mulVec (η t) = 0 :=
    (isGaugeZeroMode_iff.mp hmode_sum).1 (ξ t)
  have hterm1 : dotProduct (η t) ((faddeevJackiwMatrix a (ξ t)).mulVec (deriv ξ t)) = 0 :=
    dotProduct_mulVec_eq_zero_of_mulVec_eq_zero
      (gs_faddeevJackiwMatrix_transpose_eq_neg a (ξ t)) hker_η (deriv ξ t)
  have hterm2 : dotProduct (η t) (grad V (ξ t)) = 0 :=
    (isGaugeZeroMode_iff.mp hmode_sum).2 (ξ t)
  rw [hterm1, hterm2, sub_zero] at hdiff
  have heq : dotProduct ((coordJacobianMatrix a (ξ t)).mulVec (deriv ξ t)) (η t) +
      dotProduct (a (ξ t)) (deriv η t) =
      fderiv ℝ (faddeevJackiwLagrangian a V) (ξ t, deriv ξ t) (η t, deriv η t) :=
    (sub_eq_zero.mp hdiff).symm
  rwa [← heq]

/-- Constant-matrix finite Montani–Wotzasek gauge symmetry of the Faddeev–Jackiw equations of
motion: if `faddeevJackiwMatrix a y = F` is constant, `F *ᵥ v α = 0`, and `∇V` is invariant under
translations along each `v α`, then shifting a curve `ξ` by `∑ α, ε α s • v α` preserves the
pointwise Faddeev–Jackiw equation of motion at `t`. -/
theorem faddeevJackiw_const_matrix_gauge_iff
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {v : Fin r → Fin n → ℝ}
    {ξ : ℝ → Fin n → ℝ} {ε : Fin r → ℝ → ℝ} {t : ℝ}
    (hF : ∀ y : Fin n → ℝ, faddeevJackiwMatrix a y = F)
    (hv : ∀ α : Fin r, F.mulVec (v α) = 0)
    (hV_shift : ∀ (y : Fin n → ℝ) (c : ℝ) (α : Fin r), grad V (y + c • v α) = grad V y)
    (hξ : DifferentiableAt ℝ ξ t)
    (hε : ∀ α : Fin r, DifferentiableAt ℝ (ε α) t) :
    (faddeevJackiwMatrix a (ξ t + ∑ α : Fin r, ε α t • v α)).mulVec
        (deriv (fun s ↦ ξ s + ∑ α : Fin r, ε α s • v α) t) =
      grad V (ξ t + ∑ α : Fin r, ε α t • v α) ↔
      (faddeevJackiwMatrix a (ξ t)).mulVec (deriv ξ t) = grad V (ξ t) := by
  let ξ' : ℝ → Fin n → ℝ := fun s ↦ ξ s + ∑ α : Fin r, ε α s • v α
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ α : Fin r, ε α s • v α)
      (∑ α : Fin r, deriv (ε α) t • v α) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦ (hε α).hasDerivAt.smul_const (v α)
  have hξ'_deriv : deriv ξ' t = deriv ξ t + ∑ α : Fin r, deriv (ε α) t • v α :=
    (hξ.hasDerivAt.add hsum_deriv).deriv
  have hmul_zero : F.mulVec (∑ α : Fin r, deriv (ε α) t • v α) = 0 := by
    rw [gs_mulVec_finset_sum_smul]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [hv α, smul_zero]
  have hlhs : (faddeevJackiwMatrix a (ξ' t)).mulVec (deriv ξ' t) =
      (faddeevJackiwMatrix a (ξ t)).mulVec (deriv ξ t) := by
    rw [hF (ξ' t), hF (ξ t), hξ'_deriv, Matrix.mulVec_add, hmul_zero, add_zero]
  have hrhs : grad V (ξ' t) = grad V (ξ t) :=
    gs_shift_finset_sum (fun y c α _ ↦ hV_shift y c α) (ξ t) (fun α ↦ ε α t)
  rw [hlhs, hrhs]

/-- Exact finite gauge invariance of a shift-invariant first-order Faddeev–Jackiw Lagrangian: if
`a` and `V` are invariant under translations along each `v α` and `a(ξ t)` is orthogonal to every
`v α`, then shifting `ξ` by `∑ α, ε α s • v α` leaves `faddeevJackiwLagrangian a V` unchanged at
`t`. -/
theorem faddeevJackiwLagrangian_const_gauge_eq
    {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {v : Fin r → Fin n → ℝ} {ξ : ℝ → Fin n → ℝ} {ε : Fin r → ℝ → ℝ} {t : ℝ}
    (ha_shift : ∀ (y : Fin n → ℝ) (c : ℝ) (α : Fin r), a (y + c • v α) = a y)
    (hV_shift : ∀ (y : Fin n → ℝ) (c : ℝ) (α : Fin r), V (y + c • v α) = V y)
    (ha_orth : ∀ α : Fin r, dotProduct (a (ξ t)) (v α) = 0)
    (hξ : DifferentiableAt ℝ ξ t)
    (hε : ∀ α : Fin r, DifferentiableAt ℝ (ε α) t) :
    faddeevJackiwLagrangian a V
        (ξ t + ∑ α : Fin r, ε α t • v α,
          deriv (fun s ↦ ξ s + ∑ α : Fin r, ε α s • v α) t) =
      faddeevJackiwLagrangian a V (ξ t, deriv ξ t) := by
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ α : Fin r, ε α s • v α)
      (∑ α : Fin r, deriv (ε α) t • v α) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun α _ ↦ (hε α).hasDerivAt.smul_const (v α)
  have hderiv : deriv (fun s ↦ ξ s + ∑ α : Fin r, ε α s • v α) t =
      deriv ξ t + ∑ α : Fin r, deriv (ε α) t • v α :=
    (hξ.hasDerivAt.add hsum_deriv).deriv
  have ha_eq : a (ξ t + ∑ α : Fin r, ε α t • v α) = a (ξ t) :=
    gs_shift_finset_sum (fun y c α _ ↦ ha_shift y c α) (ξ t) (fun α ↦ ε α t)
  have hV_eq : V (ξ t + ∑ α : Fin r, ε α t • v α) = V (ξ t) :=
    gs_shift_finset_sum (fun y c α _ ↦ hV_shift y c α) (ξ t) (fun α ↦ ε α t)
  have hdot_zero : dotProduct (a (ξ t)) (∑ α : Fin r, deriv (ε α) t • v α) = 0 := by
    rw [dotProduct_comm, gs_dotProduct_finset_sum_smul]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [dotProduct_comm, ha_orth α, mul_zero]
  rw [faddeevJackiwLagrangian_mk, faddeevJackiwLagrangian_mk, ha_eq, hV_eq, hderiv,
    dotProduct_add, hdot_zero, add_zero]

end MontaniWotzasekGauge

/-! ### 3. Three-dimensional Montani–Wotzasek gauge and sharpness witnesses -/

section GaugeWitnesses

private lemma gs_coupledThree_faddeevJackiwMatrix (ξ : Fin 3 → ℝ) :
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

private lemma gs_coupledThree_det_eq_zero (ξ : Fin 3 → ℝ) :
    (faddeevJackiwMatrix (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0]) ξ).det = 0 := by
  rw [gs_coupledThree_faddeevJackiwMatrix, Matrix.det_fin_three]
  norm_num [Matrix.of_apply]

private lemma gs_coupledThree_isKernelField :
    IsKernelField (faddeevJackiwMatrix (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0]))
      (fun _ ↦ ![-1, 1, 0]) := by
  rw [isKernelField_iff]
  intro ξ
  rw [gs_coupledThree_faddeevJackiwMatrix]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]

private lemma gs_secondClassThree_not_isGaugeZeroMode :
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

/-- For the shift-invariant potential `V_gauge(ξ) = ξ₂² / 2 + (ξ₀ + ξ₁)² / 2` on `Fin 3 → ℝ` with
`a(ξ) = (ξ₂, ξ₂, 0)`, the constant nonzero vector `(-1, 1, 0)` is a genuine Montani–Wotzasek
gauge zero mode everywhere. -/
theorem isGaugeZeroMode_shiftInvariantThree :
    IsGaugeZeroMode (fun y : Fin 3 → ℝ ↦ ![y 2, y 2, 0])
      (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 / 2 + (y 0 + y 1) ^ 2 / 2)
      (fun _ ↦ ![-1, 1, 0]) := by
  rw [isGaugeZeroMode_iff]
  refine ⟨(isKernelField_iff _).mp gs_coupledThree_isKernelField, fun ξ ↦ ?_⟩
  have hd0 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0) ξ := differentiableAt_apply 0 ξ
  have hd1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) ξ := differentiableAt_apply 1 ξ
  have hd2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) ξ := differentiableAt_apply 2 ξ
  have hd01 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 0 + y 1) ξ := hd0.add hd1
  have hsq : ∀ (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ), DifferentiableAt ℝ f ξ →
      partialDeriv i (fun y : Fin 3 → ℝ ↦ f y * f y) ξ = 2 * f ξ * partialDeriv i f ξ := by
    intro i f hf
    rw [partialDeriv_mul i hf hf]
    ring
  have hp : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      partialDeriv i (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 / 2 + (y 0 + y 1) ^ 2 / 2) ξ =
        ξ 0 + ξ 1 := by
    intro i hi
    have hrew : (fun y : Fin 3 → ℝ ↦ y 2 ^ 2 / 2 + (y 0 + y 1) ^ 2 / 2) =
        fun y ↦ (1 / 2 : ℝ) * (y 2 * y 2) + (1 / 2 : ℝ) * ((y 0 + y 1) * (y 0 + y 1)) := by
      ext y; ring
    rw [hrew, partialDeriv_add i ((hd2.fun_mul hd2).const_mul _)
        ((hd01.fun_mul hd01).const_mul _),
      partialDeriv_const_mul, partialDeriv_const_mul, hsq i _ hd2, hsq i _ hd01,
      partialDeriv_add i hd0 hd1]
    rcases hi with rfl | rfl
    · rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1),
        partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      ring
    · rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0), partialDeriv_coord_self,
        partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
  rw [dotProduct, Fin.sum_univ_three]
  change (-1 : ℝ) * grad _ ξ 0 + 1 * grad _ ξ 1 + 0 * grad _ ξ 2 = 0
  rw [grad_apply, grad_apply, hp 0 (Or.inl rfl), hp 1 (Or.inr rfl)]
  ring

/-- Non-vacuity witness for `PaperLib.Dynamics.IsGaugeZeroMode`: there exist a singular
Faddeev–Jackiw system `(a, V)` on `Fin 3 → ℝ` with a non-constant potential and an everywhere
nonzero Montani–Wotzasek gauge zero mode. -/
theorem exists_isGaugeZeroMode_ne_zero :
    ∃ (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (V : (Fin 3 → ℝ) → ℝ)
      (v : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ ξ, (faddeevJackiwMatrix a ξ).det = 0) ∧
      (∃ x y, V x ≠ V y) ∧
      (∀ ξ, v ξ ≠ 0) ∧
      IsGaugeZeroMode a V v := by
  refine ⟨fun y ↦ ![y 2, y 2, 0], fun y ↦ y 2 ^ 2 / 2 + (y 0 + y 1) ^ 2 / 2,
    fun _ ↦ ![-1, 1, 0],
    gs_coupledThree_det_eq_zero,
    ⟨0, ![1, 0, 0], by norm_num⟩,
    fun _ h ↦ ?_,
    isGaugeZeroMode_shiftInvariantThree⟩
  have h0 := congrFun h 0
  norm_num at h0

/-- Sharpness witness distinguishing `PaperLib.Dynamics.IsKernelField` from
`PaperLib.Dynamics.IsGaugeZeroMode` on `Fin 3 → ℝ`: there exist a singular Faddeev–Jackiw system
`(a, V)` and an everywhere nonzero kernel vector field `v` of `faddeevJackiwMatrix a` that fails
`IsGaugeZeroMode a V v` because `v · ∇V ≠ 0`. -/
theorem exists_isKernelField_not_isGaugeZeroMode :
    ∃ (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (V : (Fin 3 → ℝ) → ℝ)
      (v : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ ξ, (faddeevJackiwMatrix a ξ).det = 0) ∧
      IsKernelField (faddeevJackiwMatrix a) v ∧
      (∀ ξ, v ξ ≠ 0) ∧
      ¬ IsGaugeZeroMode a V v := by
  refine ⟨fun y ↦ ![y 2, y 2, 0], fun y ↦ y 2 ^ 2 / 2 + (y 0 ^ 2 + y 1 ^ 2) / 2,
    fun _ ↦ ![-1, 1, 0],
    gs_coupledThree_det_eq_zero,
    gs_coupledThree_isKernelField,
    fun _ h ↦ ?_,
    gs_secondClassThree_not_isGaugeZeroMode⟩
  have h0 := congrFun h 0
  norm_num at h0

end GaugeWitnesses

end Dynamics
