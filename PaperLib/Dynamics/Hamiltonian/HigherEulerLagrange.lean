module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Higher-Order Euler--Lagrange Equations and Ostrogradsky Momenta

In Lean under standard Lean axioms, this module develops higher-order Lagrangian mechanics on a
real normed space `E`, establishing $n$-jet prolongations, slot-wise partial Fr\'echet derivatives,
the $n$-th order Euler--Lagrange operator, $k$-fold integration by parts, the first variation
formula and du Bois--Reymond stationarity theorem for higher-order action functionals, Ostrogradsky
conjugate momenta with their recurrence and Noether conservation laws, and exact equivalence with
first-order Lagrange-multiplier reduction.

## Main declarations

- `Dynamics.jetProlongation`, `Dynamics.jetProlongation_def`, `Dynamics.jetProlongation_apply`,
  `Dynamics.jetProlongation_zero`, `Dynamics.jetProlongation_one`: the $n$-jet prolongation
  $j^n\phi(t) = (\phi(t), \phi'(t), \dots, \phi^{(n)}(t)) \in E^{n+1}$.
- `Dynamics.jetSlotDeriv`, `Dynamics.jetSlotDeriv_def`, `Dynamics.jetSlotDeriv_apply`,
  `Dynamics.scalarJetPartial`, `Dynamics.scalarJetPartial_def`,
  `Dynamics.scalarJetPartial_apply`, `Dynamics.jetSlotDeriv_real_apply_one`: slot-wise partial
  Fr\'echet and scalar derivatives $D_k L(j)$ of a higher-order Lagrangian.
- `Dynamics.higherEulerLagrange`, `Dynamics.higherEulerLagrange_def`,
  `Dynamics.higherEulerLagrange_apply`, `Dynamics.scalarHigherEulerLagrange`,
  `Dynamics.scalarHigherEulerLagrange_def`, `Dynamics.higherEulerLagrange_real_apply_one`,
  `Dynamics.scalarHigherEulerLagrange_fin_two`, `Dynamics.scalarHigherEulerLagrange_fin_three`:
  the $n$-th order Euler--Lagrange operator $\mathcal{E}_n(L)(\phi)(t)$ and its first- and
  second-order scalar specializations.
- `Dynamics.higherLagrangianAction`, `Dynamics.higherLagrangianAction_def`,
  `Dynamics.integral_mul_iteratedDeriv_eq_of_boundary_zero`,
  `Dynamics.integral_mul_iteratedDeriv_real_eq_of_boundary_zero`,
  `Dynamics.hasDerivAt_higherLagrangianAction`,
  `Dynamics.higherEulerLagrange_eq_zero_of_isStationary`: higher-order action functional, $k$-fold
  integration by parts with vanishing boundary jets, first variation formula, and du Bois--Reymond
  variational stationarity theorem.
- `Dynamics.ostrogradskyMomentum`, `Dynamics.ostrogradskyMomentum_def`,
  `Dynamics.ostrogradskyMomentum_apply`, `Dynamics.ostrogradskyMomentum_last`,
  `Dynamics.hasDerivAt_ostrogradskyMomentum_succ`, `Dynamics.hasDerivAt_ostrogradskyMomentum_zero`,
  `Dynamics.hasDerivAt_ostrogradskyMomentum_zero_eq_zero`, `Dynamics.scalarOstrogradskyMomentum`,
  `Dynamics.scalarOstrogradskyMomentum_def`, `Dynamics.ostrogradskyMomentum_real_apply_one`,
  `Dynamics.scalarOstrogradskyMomentum_last`,
  `Dynamics.hasDerivAt_scalarOstrogradskyMomentum_succ`,
  `Dynamics.hasDerivAt_scalarOstrogradskyMomentum_zero`: Ostrogradsky conjugate momenta $P_k(t)$,
  top-order identity $P_{n-1} = D_n L$, downward recurrence, and conservation of physical momentum
  $P_0(t)$ under shift-invariant Euler--Lagrange dynamics.
- `Dynamics.scalarLagrangeMultiplierLagrangian`,
  `Dynamics.scalarLagrangeMultiplierLagrangian_def`,
  `Dynamics.scalarHigherEulerLagrange_eq_zero_iff_lagrangeMultiplier`,
  `Dynamics.lagrangeMultiplier_solution_eq_jetProlongation_momentum`: first-order augmented
  Lagrangian $\widetilde{L}$, exact equivalence between $\mathcal{E}_{m+1}(L)(\phi) = 0$ and
  the first-order Euler--Lagrange equations for $\widetilde{L}$, and identification of
  $(x, \lambda)$ with $(j^m\phi, P)$.

## References

* Eleonora Svanberg, *Theories with higher-order time derivatives and the Ostrogradsky ghost*,
  arXiv:2211.14319 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Dynamics

/-! ### Jet Prolongations and Partial Slot Derivatives -/

section Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $n$-jet prolongation $j^n\phi(t) = (\phi(t), \phi'(t), \dots, \phi^{(n)}(t))$ of a curve
$\phi \colon \mathbb{R} \to E$ at time $t \in \mathbb{R}$. -/
noncomputable def jetProlongation (n : ℕ) (φ : ℝ → E) (t : ℝ) : Fin (n + 1) → E :=
  fun k ↦ iteratedDeriv k.val φ t

/-- Unfolding `Dynamics.jetProlongation`. -/
theorem jetProlongation_def (n : ℕ) (φ : ℝ → E) (t : ℝ) :
    jetProlongation n φ t = fun k ↦ iteratedDeriv k.val φ t :=
  (rfl)

@[simp, grind =]
theorem jetProlongation_apply (n : ℕ) (φ : ℝ → E) (t : ℝ) (k : Fin (n + 1)) :
    jetProlongation n φ t k = iteratedDeriv k.val φ t :=
  (rfl)

theorem jetProlongation_zero (n : ℕ) (φ : ℝ → E) (t : ℝ) :
    jetProlongation n φ t 0 = φ t := by
  simp

theorem jetProlongation_one (n : ℕ) (φ : ℝ → E) (t : ℝ) :
    jetProlongation (n + 1) φ t 1 = deriv φ t := by
  rw [jetProlongation_apply, Fin.val_one', Nat.mod_eq_of_lt (by omega), iteratedDeriv_one]

/-- The partial Fr\'echet derivative $D_k L(j) \in E^*$ of a higher-order Lagrangian
$L \colon E^{n+1} \to \mathbb{R}$ with respect to its $k$-th jet slot at $j \in E^{n+1}$. -/
noncomputable def jetSlotDeriv {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (j : Fin (n + 1) → E) (k : Fin (n + 1)) : StrongDual ℝ E :=
  fderiv ℝ (fun v : E ↦ L (Function.update j k v)) (j k)

/-- Unfolding `Dynamics.jetSlotDeriv`. -/
theorem jetSlotDeriv_def {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (j : Fin (n + 1) → E) (k : Fin (n + 1)) :
    jetSlotDeriv L j k = fderiv ℝ (fun v : E ↦ L (Function.update j k v)) (j k) :=
  (rfl)

@[simp, grind =]
theorem jetSlotDeriv_apply {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (j : Fin (n + 1) → E) (k : Fin (n + 1)) (v : E) :
    jetSlotDeriv L j k v = fderiv ℝ (fun u : E ↦ L (Function.update j k u)) (j k) v :=
  (rfl)

/-- The scalar partial derivative $\partial_k L(j) \in \mathbb{R}$ of a higher-order scalar
Lagrangian $L \colon \mathbb{R}^{n+1} \to \mathbb{R}$ with respect to its $k$-th jet slot. -/
noncomputable def scalarJetPartial {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (j : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  deriv (fun v : ℝ ↦ L (Function.update j k v)) (j k)

/-- Unfolding `Dynamics.scalarJetPartial`. -/
theorem scalarJetPartial_def {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (j : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    scalarJetPartial L j k = deriv (fun v : ℝ ↦ L (Function.update j k v)) (j k) :=
  (rfl)

@[simp, grind =]
theorem scalarJetPartial_apply {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (j : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    scalarJetPartial L j k = deriv (fun v : ℝ ↦ L (Function.update j k v)) (j k) :=
  (rfl)

/-- Evaluating `Dynamics.jetSlotDeriv` at `1 : ℝ` recovers `Dynamics.scalarJetPartial`. -/
theorem jetSlotDeriv_real_apply_one {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (j : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    jetSlotDeriv L j k 1 = scalarJetPartial L j k :=
  (rfl)

private lemma jetSlotDeriv_real_apply {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (j : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (v : ℝ) :
    jetSlotDeriv L j k v = scalarJetPartial L j k * v := by
  have hv : v = v • (1 : ℝ) := by simp
  conv_lhs => rw [hv, map_smul, jetSlotDeriv_real_apply_one, smul_eq_mul, mul_comm]

private lemma fderiv_jet_single {n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {j : Fin (n + 1) → E} (hL : DifferentiableAt ℝ L j) (k : Fin (n + 1)) (v : E) :
    fderiv ℝ L j (Pi.single k v) = jetSlotDeriv L j k v := by
  have hLj : HasFDerivAt L (fderiv ℝ L j) (Function.update j k (j k)) := by
    rw [Function.update_eq_self]; exact hL.hasFDerivAt
  have hfd : fderiv ℝ (fun u ↦ L (Function.update j k u)) (j k) =
      (fderiv ℝ L j).comp (ContinuousLinearMap.pi (Pi.single k (ContinuousLinearMap.id ℝ E))) :=
    (hLj.comp (j k) (hasFDerivAt_update j (j k))).fderiv
  rw [jetSlotDeriv_apply, hfd, ContinuousLinearMap.comp_apply]
  refine congrArg (fderiv ℝ L j) (funext fun i ↦ ?_)
  simp only [ContinuousLinearMap.pi_apply]
  rcases eq_or_ne i k with rfl | hik
  · simp
  · simp [hik]

/-- Decomposition of `fderiv ℝ L j w` across the $n + 1$ jet slots via `Dynamics.jetSlotDeriv`. -/
theorem fderiv_jet_apply {n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {j : Fin (n + 1) → E} (hL : DifferentiableAt ℝ L j) (w : Fin (n + 1) → E) :
    fderiv ℝ L j w = ∑ k : Fin (n + 1), jetSlotDeriv L j k (w k) := by
  simp_rw [← fderiv_jet_single hL]; rw [← map_sum]
  refine congrArg (fderiv ℝ L j) (funext fun i ↦ ?_)
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · exact fun k _ hki ↦ Pi.single_eq_of_ne hki.symm _
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma hasDerivAt_finset_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → ℝ → F} {f' : ι → F} {t : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  convert HasDerivAt.sum (u := s) h using 1; ext x; simp

private lemma continuousOn_sum {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} {t : Set α}
    (h : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h' : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [h']
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_iteratedDeriv_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m k r : ℕ} {f : ℝ → F} {t : ℝ} (hf : ContDiffAt ℝ r f t) (hmkr : m + k ≤ r) :
    ContDiffAt ℝ m (iteratedDeriv k f) t := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k)
    F).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
      (hf.iteratedFDeriv_right (i := k) (m := m) (by exact_mod_cast hmkr))

/-- If $f \colon \mathbb{R} \to F$ is $C^r$ at $t$ and $k < r$, then `iteratedDeriv k f` has
derivative `iteratedDeriv (k + 1) f t` at $t$. -/
theorem hasDerivAt_iteratedDeriv_of_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k r : ℕ} {f : ℝ → F} {t : ℝ} (hf : ContDiffAt ℝ r f t) (hkr : k < r) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv_of_le hf (by omega) : ContDiffAt ℝ 1 _ t).differentiableAt
    one_ne_zero).hasDerivAt

private lemma contDiffAt_jetProlongation {m n r : ℕ} {φ : ℝ → E} {t : ℝ}
    (hφ : ContDiffAt ℝ r φ t) (hmnr : m + n ≤ r) :
    ContDiffAt ℝ m (jetProlongation n φ) t :=
  contDiffAt_pi.2 fun k ↦ contDiffAt_iteratedDeriv_of_le hφ (by omega)

/-- If $L \colon E^{n+1} \to \mathbb{R}$ is $C^{m+1}$ at $j$, then `Dynamics.jetSlotDeriv L · k`
is $C^m$ at $j$. -/
theorem contDiffAt_jetSlotDeriv {m n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {j : Fin (n + 1) → E} (hL : ContDiffAt ℝ (m + 1) L j) (k : Fin (n + 1)) :
    ContDiffAt ℝ m (fun j' ↦ jetSlotDeriv L j' k) j := by
  have hupd : ContDiff ℝ (m + 1) (fun p : (Fin (n + 1) → E) × E ↦ Function.update p.1 k p.2) := by
    rw [contDiff_pi]; intro i
    by_cases hik : i = k
    · subst hik
      rw [show (fun p : (Fin (n + 1) → E) × E ↦ Function.update p.1 i p.2 i) = Prod.snd from
        funext fun p ↦ Function.update_self i p.2 p.1]
      exact contDiff_snd (𝕜 := ℝ) (E := Fin (n + 1) → E) (F := E)
    · rw [show (fun p : (Fin (n + 1) → E) × E ↦ Function.update p.1 k p.2 i) =
        (fun j' : Fin (n + 1) → E ↦ j' i) ∘ Prod.fst from
        funext fun p ↦ Function.update_of_ne hik p.2 p.1]
      exact (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ E) i).comp
        (contDiff_fst (𝕜 := ℝ) (E := Fin (n + 1) → E) (F := E))
  have hcomp : ContDiffAt ℝ (m + 1)
      (Function.uncurry fun (j' : Fin (n + 1) → E) (v : E) ↦ L (Function.update j' k v))
      (j, j k) := (Function.update_eq_self k j ▸ hL).comp (j, j k) hupd.contDiffAt
  exact ContDiffAt.fderiv (f := fun (j' : Fin (n + 1) → E) (v : E) ↦ L (Function.update j' k v))
    hcomp (contDiff_apply ℝ (fun _ : Fin (n + 1) ↦ E) k).contDiffAt le_rfl

private lemma contDiffAt_jetSlotDeriv_jetProlongation {n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {φ : ℝ → E} {t : ℝ} (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) (k : Fin (n + 1)) :
    ContDiffAt ℝ n (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) t :=
  (contDiffAt_jetSlotDeriv hL k).comp t
    (contDiffAt_jetProlongation hφ (by exact_mod_cast (by omega : n + n ≤ 2 * n)))

private noncomputable def strongDualRealEquiv : StrongDual ℝ ℝ ≃L[ℝ] ℝ where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • ContinuousLinearMap.id ℝ ℝ
  left_inv f := ContinuousLinearMap.ext fun y ↦ by
    change (f 1 • ContinuousLinearMap.id ℝ ℝ) y = f y
    have hy : y = y • (1 : ℝ) := by simp
    conv_rhs => rw [hy, map_smul, smul_eq_mul, mul_comm]
    simp
  right_inv c := by simp
  continuous_toFun := continuous_eval_const 1
  continuous_invFun := continuous_id.smul continuous_const

private lemma strongDualRealEquiv_symm_apply (c y : ℝ) :
    (strongDualRealEquiv.symm c) y = c * y := by
  change (c • ContinuousLinearMap.id ℝ ℝ) y = c * y; simp

/-- Iterated differentiation commutes unconditionally with a continuous $\mathbb{R}$-linear
equivalence $e \colon F \simeq_L G$. -/
theorem iteratedDeriv_comp_continuousLinearEquiv {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (g : ℝ → F) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s ↦ e (g s)) t = e (iteratedDeriv m g t) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv m (fun s ↦ e (g s)) = fun s ↦ e (iteratedDeriv m g s) from funext ih]
    by_cases hd : DifferentiableAt ℝ (iteratedDeriv m g) t
    · exact (e.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
    · have hd' : ¬ DifferentiableAt ℝ (fun s ↦ e (iteratedDeriv m g s)) t := by
        intro h
        have hid : (⇑e.symm ∘ fun s ↦ e (iteratedDeriv m g s)) = iteratedDeriv m g :=
          funext fun s ↦ e.symm_apply_apply _
        exact hd (hid ▸ e.symm.differentiableAt.comp t h)
      rw [deriv_zero_of_not_differentiableAt hd', deriv_zero_of_not_differentiableAt hd, map_zero]

private lemma contDiffAt_scalarJetPartial_jetProlongation {n : ℕ} {L : (Fin (n + 1) → ℝ) → ℝ}
    {φ : ℝ → ℝ} {t : ℝ} (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) (k : Fin (n + 1)) :
    ContDiffAt ℝ n (fun s ↦ scalarJetPartial L (jetProlongation n φ s) k) t :=
  strongDualRealEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
    (contDiffAt_jetSlotDeriv_jetProlongation hL hφ k)

end Jet

/-! ### Higher-Order Euler--Lagrange Operator -/

section EulerLagrangeOp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $n$-th order Euler--Lagrange operator
$\mathcal{E}_n(L)(\phi)(t) = \sum_{k=0}^n (-1)^k \frac{\mathrm{d}^k}{\mathrm{d}t^k}
D_k L(j^n\phi(t)) \in E^*$. -/
noncomputable def higherEulerLagrange {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (φ : ℝ → E) (t : ℝ) : StrongDual ℝ E :=
  ∑ k : Fin (n + 1),
    (-1 : ℝ) ^ k.val • iteratedDeriv k.val (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) t

/-- Unfolding `Dynamics.higherEulerLagrange`. -/
theorem higherEulerLagrange_def {n : ℕ} (L : (Fin (n + 1) → E) → ℝ) (φ : ℝ → E) (t : ℝ) :
    higherEulerLagrange L φ t =
      ∑ k : Fin (n + 1),
        (-1 : ℝ) ^ k.val • iteratedDeriv k.val (fun s ↦
          jetSlotDeriv L (jetProlongation n φ s) k) t :=
  (rfl)

@[simp, grind =]
theorem higherEulerLagrange_apply {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (φ : ℝ → E) (t : ℝ) (v : E) :
    higherEulerLagrange L φ t v =
      ∑ k : Fin (n + 1),
        (-1 : ℝ) ^ k.val *
          iteratedDeriv k.val (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) t v := by
  simp [higherEulerLagrange]

/-- The scalar $n$-th order Euler--Lagrange expression
$\mathcal{E}_n(L)(\phi)(t) = \sum_{k=0}^n (-1)^k \frac{\mathrm{d}^k}{\mathrm{d}t^k}
\partial_k L(j^n\phi(t)) \in \mathbb{R}$. -/
noncomputable def scalarHigherEulerLagrange {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1),
    (-1 : ℝ) ^ k.val * iteratedDeriv k.val (fun s ↦ scalarJetPartial L (jetProlongation n φ s) k) t

/-- Unfolding `Dynamics.scalarHigherEulerLagrange`. -/
theorem scalarHigherEulerLagrange_def {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) :
    scalarHigherEulerLagrange L φ t =
      ∑ k : Fin (n + 1),
        (-1 : ℝ) ^ k.val *
          iteratedDeriv k.val (fun s ↦ scalarJetPartial L (jetProlongation n φ s) k) t :=
  (rfl)

/-- Evaluating `Dynamics.higherEulerLagrange` at `1 : ℝ` recovers
`Dynamics.scalarHigherEulerLagrange`. -/
theorem higherEulerLagrange_real_apply_one {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) :
    higherEulerLagrange L φ t 1 = scalarHigherEulerLagrange L φ t := by
  rw [higherEulerLagrange_apply, scalarHigherEulerLagrange_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact (iteratedDeriv_comp_continuousLinearEquiv strongDualRealEquiv
    (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) k.val t).symm

/-- Explicit two-term expansion of the first-order (`n = 1`) scalar Euler--Lagrange expression. -/
theorem scalarHigherEulerLagrange_fin_two (L : (Fin 2 → ℝ) → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    scalarHigherEulerLagrange L φ t =
      scalarJetPartial L (jetProlongation 1 φ t) 0 -
        deriv (fun s ↦ scalarJetPartial L (jetProlongation 1 φ s) 1) t := by
  rw [scalarHigherEulerLagrange_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, Fin.val_one, pow_one,
    neg_one_mul, iteratedDeriv_one]
  ring

/-- Explicit three-term expansion of the second-order (`n = 2`) scalar Euler--Lagrange
expression. -/
theorem scalarHigherEulerLagrange_fin_three (L : (Fin 3 → ℝ) → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    scalarHigherEulerLagrange L φ t =
      scalarJetPartial L (jetProlongation 2 φ t) 0 -
        deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 1) t +
        iteratedDeriv 2 (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 2) t := by
  rw [scalarHigherEulerLagrange_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, Fin.val_one, pow_one,
    neg_one_mul, iteratedDeriv_one]
  have h2 : (2 : Fin 3).val = 2 := rfl
  rw [h2]
  norm_num
  ring

end EulerLagrangeOp

/-! ### Higher-Order Action, Integration by Parts, and Variational Principle -/

section Variational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The higher-order Lagrangian action $S[\phi] = \int_a^b L(j^n\phi(t))\,\mathrm{d}t$. -/
noncomputable def higherLagrangianAction {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (φ : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, L (jetProlongation n φ t)

/-- Unfolding `Dynamics.higherLagrangianAction`. -/
theorem higherLagrangianAction_def {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (φ : ℝ → E) (a b : ℝ) :
    higherLagrangianAction L φ a b = ∫ t in a..b, L (jetProlongation n φ t) :=
  (rfl)

private lemma integral_dual_deriv_eq_neg_of_boundary_zero {a b : ℝ}
    {f : ℝ → StrongDual ℝ E} {η : ℝ → E}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 f t)
    (hη : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 η t)
    (ha : η a = 0) (hb : η b = 0) :
    ∫ t in a..b, f t (deriv η t) = - ∫ t in a..b, deriv f t (η t) := by
  have hFTC : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ f s (η s)) (deriv f t (η t) + f t (deriv η t)) t := fun t ht ↦
    ((hf t ht).differentiableAt one_ne_zero).hasDerivAt.clm_apply
      ((hη t ht).differentiableAt one_ne_zero).hasDerivAt
  have hint₁ : IntervalIntegrable (fun t ↦ deriv f t (η t)) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      ((by rw [← iteratedDeriv_one]; exact (contDiffAt_iteratedDeriv_of_le (m := 0) (k := 1)
        (r := 1) (hf t ht) (by omega)).continuousAt : ContinuousAt (deriv f) t).clm_apply
        (hη t ht).continuousAt).continuousWithinAt
  have hint₂ : IntervalIntegrable (fun t ↦ f t (deriv η t)) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      ((hf t ht).continuousAt.clm_apply (by rw [← iteratedDeriv_one]; exact
        (contDiffAt_iteratedDeriv_of_le (m := 0) (k := 1) (r := 1) (hη t ht)
          (by omega)).continuousAt : ContinuousAt (deriv η) t)).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC (hint₁.add hint₂)
  rw [intervalIntegral.integral_add hint₁ hint₂, ha, hb, map_zero, map_zero, sub_zero] at h
  linarith

/-- **$k$-fold integration by parts with vanishing boundary jets.** If $\eta$ and all its
derivatives of order $j < k$ vanish at $a$ and $b$, then
$\int_a^b \langle f(t), \eta^{(k)}(t) \rangle\,\mathrm{d}t =
(-1)^k \int_a^b \langle f^{(k)}(t), \eta(t) \rangle\,\mathrm{d}t$. -/
theorem integral_mul_iteratedDeriv_eq_of_boundary_zero {k : ℕ} {a b : ℝ}
    {f : ℝ → StrongDual ℝ E} {η : ℝ → E}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ k f t)
    (hη : ∀ t ∈ uIcc a b, ContDiffAt ℝ k η t)
    (hbdry : ∀ j < k, iteratedDeriv j η a = 0 ∧ iteratedDeriv j η b = 0) :
    ∫ t in a..b, f t (iteratedDeriv k η t) =
      (-1 : ℝ) ^ k * ∫ t in a..b, iteratedDeriv k f t (η t) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hstep := integral_dual_deriv_eq_neg_of_boundary_zero
      (fun t ht ↦ (hf t ht).of_le (by exact_mod_cast Nat.succ_pos k))
      (fun t ht ↦ contDiffAt_iteratedDeriv_of_le (m := 1) (k := k) (r := k + 1)
        (hη t ht) (by omega))
      (hbdry k (Nat.lt_succ_self k)).1 (hbdry k (Nat.lt_succ_self k)).2
    rw [iteratedDeriv_succ, hstep]
    have hfk : ∀ t ∈ uIcc a b, ContDiffAt ℝ k (deriv f) t := fun t ht ↦ by
      rw [← iteratedDeriv_one]
      exact contDiffAt_iteratedDeriv_of_le (m := k) (k := 1) (r := k + 1) (hf t ht) (by omega)
    rw [ih hfk (fun t ht ↦ (hη t ht).of_le (by exact_mod_cast Nat.le_succ k))
      (fun j hj ↦ hbdry j (Nat.lt_succ_of_lt hj)), ← iteratedDeriv_succ', pow_succ]
    ring

/-- Scalar corollary of $k$-fold integration by parts: if $\eta^{(j)}(a) = \eta^{(j)}(b) = 0$
for all $j < k$, then
$\int_a^b f(t)\,\eta^{(k)}(t)\,\mathrm{d}t = (-1)^k \int_a^b f^{(k)}(t)\,\eta(t)\,\mathrm{d}t$. -/
theorem integral_mul_iteratedDeriv_real_eq_of_boundary_zero {k : ℕ} {a b : ℝ}
    {f η : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ k f t)
    (hη : ∀ t ∈ uIcc a b, ContDiffAt ℝ k η t)
    (hbdry : ∀ j < k, iteratedDeriv j η a = 0 ∧ iteratedDeriv j η b = 0) :
    ∫ t in a..b, f t * iteratedDeriv k η t =
      (-1 : ℝ) ^ k * ∫ t in a..b, iteratedDeriv k f t * η t := by
  let fCLM : ℝ → StrongDual ℝ ℝ := fun s ↦ strongDualRealEquiv.symm (f s)
  have h := integral_mul_iteratedDeriv_eq_of_boundary_zero (f := fCLM)
    (fun t ht ↦ strongDualRealEquiv.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
      (hf t ht)) hη hbdry
  rw [show (fun t ↦ fCLM t (iteratedDeriv k η t)) = fun t ↦ f t * iteratedDeriv k η t from
      funext fun t ↦ strongDualRealEquiv_symm_apply (f t) (iteratedDeriv k η t),
    show (fun t ↦ iteratedDeriv k fCLM t (η t)) = fun t ↦ iteratedDeriv k f t * η t from
      funext fun t ↦ by
        change (iteratedDeriv k (fun s ↦ strongDualRealEquiv.symm (f s)) t) (η t) = _
        rw [iteratedDeriv_comp_continuousLinearEquiv strongDualRealEquiv.symm f k t]
        exact strongDualRealEquiv_symm_apply (iteratedDeriv k f t) (η t)] at h
  exact h

private lemma jetProlongation_add_smul {n : ℕ} {φ η : ℝ → E} {t : ℝ}
    (hφ : ContDiffAt ℝ (2 * n) φ t) (hη : ContDiffAt ℝ n η t) (ε : ℝ) :
    jetProlongation n (fun s ↦ φ s + ε • η s) t =
      jetProlongation n φ t + ε • jetProlongation n η t := by
  ext k
  have hkφ : ContDiffAt ℝ k.val φ t :=
    hφ.of_le (by exact_mod_cast (by omega : k.val ≤ 2 * n))
  have hkη : ContDiffAt ℝ k.val η t :=
    hη.of_le (by exact_mod_cast (by omega : k.val ≤ n))
  have hsmul : ContDiffAt ℝ k.val (fun s ↦ ε • η s) t := contDiffAt_const.smul hkη
  simp only [jetProlongation_apply, Pi.add_apply, Pi.smul_apply]
  rw [iteratedDeriv_fun_add hkφ hsmul, iteratedDeriv_fun_const_smul_field]

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have hint_i := h i (Finset.mem_insert_self i s)
    have hfun : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t :=
      funext fun t ↦ Finset.sum_insert hi
    refine ⟨hfun ▸ hint_i.add hint_s, ?_⟩
    rw [hfun, intervalIntegral.integral_add hint_i hint_s, heq_s, Finset.sum_insert hi]

private lemma exists_tube_contDiffAt {n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {φ η : ℝ → E} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ_cont : ContinuousOn (jetProlongation n φ) (uIcc a b))
    (hη_cont : ContinuousOn (jetProlongation n η) (uIcc a b)) :
    ∃ u : Set ℝ, IsOpen u ∧ (0 : ℝ) ∈ u ∧
      ∀ p ∈ u ×ˢ uIcc a b, ContDiffAt ℝ (n + 1) L
        (jetProlongation n φ p.2 + p.1 • jetProlongation n η p.2) := by
  have hWo : IsOpen {j | ContDiffAt ℝ (n + 1) L j} :=
    isOpen_iff_mem_nhds.2 fun _ hj ↦ hj.eventually (by simp)
  obtain ⟨δ, hδ_pos, hball⟩ := (isCompact_uIcc.image_of_continuousOn hφ_cont
    ).exists_thickening_subset_open hWo (by rintro _ ⟨t, ht, rfl⟩; exact hL t ht)
  obtain ⟨M₀, hM₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn hη_cont
  let M : ℝ := max M₀ 0
  let r : ℝ := δ / (M + 1)
  have hr_pos : 0 < r := div_pos hδ_pos (by linarith [le_max_right M₀ 0])
  refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, fun p hp ↦ ?_⟩
  have hp1 : ‖p.1‖ < r := by simpa [Real.norm_eq_abs] using hp.1
  have hdist : dist (jetProlongation n φ p.2 + p.1 • jetProlongation n η p.2)
      (jetProlongation n φ p.2) < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖p.1‖ * ‖jetProlongation n η p.2‖
        ≤ ‖p.1‖ * M := mul_le_mul_of_nonneg_left ((hM₀ p.2 hp.2).trans (le_max_left _ _))
          (norm_nonneg _)
      _ ≤ ‖p.1‖ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < r * (M + 1) := mul_lt_mul_of_pos_right hp1 (by linarith [le_max_right M₀ 0])
      _ = δ := div_mul_cancel₀ δ (by linarith [le_max_right M₀ 0])
  exact hball (Metric.mem_thickening_iff.2
    ⟨jetProlongation n φ p.2, mem_image_of_mem _ hp.2, hdist⟩)

/-- **First variation formula for higher-order Lagrangians.** For $L \in C^{n+1}$,
$\phi \in C^{2n}$, and a variation $\eta \in C^n$ whose derivatives of order $j < n$ vanish at $a$
and $b$, the derivative at $\varepsilon = 0$ of $S[\phi + \varepsilon\eta]$ is
$\int_a^b \langle \mathcal{E}_n(L)(\phi)(t), \eta(t) \rangle\,\mathrm{d}t$. -/
theorem hasDerivAt_higherLagrangianAction {n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {φ η : ℝ → E} {a b : ℝ}
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ∀ t ∈ uIcc a b, ContDiffAt ℝ (2 * n) φ t)
    (hη : ∀ t ∈ uIcc a b, ContDiffAt ℝ n η t)
    (hbdry : ∀ j < n, iteratedDeriv j η a = 0 ∧ iteratedDeriv j η b = 0) :
    HasDerivAt (fun ε : ℝ ↦ higherLagrangianAction L (fun t ↦ φ t + ε • η t) a b)
      (∫ t in a..b, higherEulerLagrange L φ t (η t)) 0 := by
  let g : ℝ × ℝ → Fin (n + 1) → E :=
    fun p ↦ jetProlongation n φ p.2 + p.1 • jetProlongation n η p.2
  have hφ_cont : ContinuousOn (jetProlongation n φ) (uIcc a b) := fun t ht ↦
    (contDiffAt_jetProlongation (hφ t ht)
      (by exact_mod_cast (by omega : 0 + n ≤ 2 * n))).continuousAt.continuousWithinAt
  have hη_cont : ContinuousOn (jetProlongation n η) (uIcc a b) := fun t ht ↦
    (contDiffAt_jetProlongation (hη t ht)
      (by exact_mod_cast (by omega : 0 + n ≤ n))).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (univ ×ˢ uIcc a b) :=
    (hφ_cont.comp continuousOn_snd fun _ hp ↦ (Set.mem_prod.mp hp).2).add
      (continuousOn_fst.smul (hη_cont.comp continuousOn_snd fun _ hp ↦ (Set.mem_prod.mp hp).2))
  obtain ⟨u, hu_open, h0u, huV⟩ := exists_tube_contDiffAt hL hφ_cont hη_cont
  let F : ℝ → ℝ → ℝ := fun ε t ↦ L (g (ε, t))
  have hF_diff : ∀ t ∈ uIcc a b, ∀ ε ∈ u,
      HasDerivAt (fun x ↦ F x t) (fderiv ℝ L (g (ε, t)) (jetProlongation n η t)) ε := by
    intro t ht ε hε
    have hLε : ContDiffAt ℝ (n + 1) L (g (ε, t)) := huV (ε, t) ⟨hε, ht⟩
    have hline : HasDerivAt (fun x : ℝ ↦ g (x, t)) (jetProlongation n η t) ε := by
      simpa [g] using ((hasDerivAt_id ε).smul_const (jetProlongation n η t)).const_add
        (jetProlongation n φ t)
    exact (hLε.differentiableAt (by exact_mod_cast Nat.succ_ne_zero n)).hasFDerivAt.comp_hasDerivAt
      ε hline
  have hF₁ : ContinuousOn F.uncurry (u ×ˢ uIcc a b) := by
    intro p hp
    have hLp : ContinuousAt L (g p) := (huV p hp).continuousAt
    exact hLp.comp_continuousWithinAt
      ((hg_cont p ⟨trivial, hp.2⟩).mono (Set.prod_mono_left (Set.subset_univ u)))
  have hF₂ : ∀ t ∈ uIcc a b, DifferentiableOn ℝ (fun x ↦ F x t) u :=
    fun t ht ε hε ↦ (hF_diff t ht ε hε).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) (u ×ˢ uIcc a b) := by
    have hcont_rhs : ContinuousOn
        (fun p : ℝ × ℝ ↦ strongDualRealEquiv.symm (fderiv ℝ L (g p) (jetProlongation n η p.2)))
        (u ×ˢ uIcc a b) := fun p hp ↦ by
      have hdf : ContinuousAt (fderiv ℝ L) (g p) :=
        ((huV p hp).fderiv_right (m := 0) (by simp)).continuousAt
      have hcomp_df : ContinuousWithinAt (fun q : ℝ × ℝ ↦ fderiv ℝ L (g q)) (u ×ˢ uIcc a b) p :=
        hdf.comp_continuousWithinAt
          ((hg_cont p ⟨trivial, hp.2⟩).mono (Set.prod_mono_left (Set.subset_univ u)))
      have hsnd : ContinuousWithinAt (fun q : ℝ × ℝ ↦ jetProlongation n η q.2)
          (u ×ˢ uIcc a b) p :=
        (hη_cont p.2 hp.2).comp continuousWithinAt_snd fun _ h ↦ (Set.mem_prod.mp h).2
      exact strongDualRealEquiv.symm.continuous.continuousAt.comp_continuousWithinAt
        (hcomp_df.clm_apply hsnd)
    refine hcont_rhs.congr fun p hp ↦ ?_
    rw [← strongDualRealEquiv.symm_apply_apply (fderiv ℝ (fun y ↦ F y p.2) p.1)]
    exact congrArg strongDualRealEquiv.symm (hF_diff p.2 hp.2 p.1 hp.1).deriv
  have hparam := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hu_open.mem_nhds h0u) hF₁ hF₂ hF₃).hasDerivAt
  have hact_eq : (fun ε : ℝ ↦ higherLagrangianAction L (fun t ↦ φ t + ε • η t) a b) =
      fun ε ↦ ∫ t in a..b, F ε t := funext fun ε ↦ intervalIntegral.integral_congr fun t ht ↦ by
    simp [F, g, jetProlongation_add_smul (hφ t ht) (hη t ht) ε]
  rw [hact_eq]
  refine hparam.congr_deriv ?_
  have hint_deriv : IntervalIntegrable (fun t ↦ fderiv ℝ (fun x ↦ F x t) 0) volume a b :=
    ContinuousOn.intervalIntegrable (μ := volume)
      (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨h0u, ht⟩)
  change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ t in a..b, fderiv ℝ (fun x ↦ F x t) 0) = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_deriv]
  have hstep1 : ∫ t in a..b, (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (fderiv ℝ (fun x ↦ F x t) 0) =
      ∫ t in a..b, ∑ k : Fin (n + 1),
        jetSlotDeriv L (jetProlongation n φ t) k (iteratedDeriv k.val η t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have h0 : fderiv ℝ (fun x ↦ F x t) 0 1 = fderiv ℝ L (g (0, t)) (jetProlongation n η t) :=
      (hF_diff t ht 0 h0u).deriv
    have hg0 : g (0, t) = jetProlongation n φ t := by simp [g]
    change fderiv ℝ (fun x ↦ F x t) 0 1 = _
    rw [h0, hg0, fderiv_jet_apply ((hL t ht).differentiableAt
      (by exact_mod_cast Nat.succ_ne_zero n))]
    rfl
  rw [hstep1]
  have hslot_int : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      IntervalIntegrable (fun t ↦
        jetSlotDeriv L (jetProlongation n φ t) k (iteratedDeriv k.val η t))
        volume a b := fun k _ ↦ ContinuousOn.intervalIntegrable (μ := volume) fun t ht ↦
    ((contDiffAt_jetSlotDeriv_jetProlongation (hL t ht) (hφ t ht) k).continuousAt.clm_apply
      (contDiffAt_iteratedDeriv_of_le (m := 0) (k := k.val) (r := n)
        (hη t ht) (by omega)).continuousAt).continuousWithinAt
  rw [(intervalIntegral_sum Finset.univ hslot_int).2]
  have hel_int : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      IntervalIntegrable (fun t ↦ (-1 : ℝ) ^ k.val *
        iteratedDeriv k.val (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) t (η t))
        volume a b := fun k _ ↦ ContinuousOn.intervalIntegrable (μ := volume) fun t ht ↦
    (continuousAt_const.mul ((contDiffAt_iteratedDeriv_of_le (m := 0) (k := k.val) (r := n)
      (contDiffAt_jetSlotDeriv_jetProlongation (hL t ht) (hφ t ht) k)
      (by omega)).continuousAt.clm_apply (hη t ht).continuousAt)).continuousWithinAt
  have hsum_eq : ∑ k : Fin (n + 1),
      ∫ t in a..b, jetSlotDeriv L (jetProlongation n φ t) k (iteratedDeriv k.val η t) =
      ∑ k : Fin (n + 1), ∫ t in a..b, (-1 : ℝ) ^ k.val *
        iteratedDeriv k.val (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) t (η t) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk : ∀ t ∈ uIcc a b,
        ContDiffAt ℝ k.val (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) k) t :=
      fun t ht ↦ (contDiffAt_jetSlotDeriv_jetProlongation (hL t ht) (hφ t ht) k).of_le
        (by exact_mod_cast (by omega : k.val ≤ n))
    have hηk : ∀ t ∈ uIcc a b, ContDiffAt ℝ k.val η t :=
      fun t ht ↦ (hη t ht).of_le (by exact_mod_cast (by omega : k.val ≤ n))
    rw [integral_mul_iteratedDeriv_eq_of_boundary_zero hfk hηk
      (fun j hj ↦ hbdry j (lt_of_lt_of_le hj (by omega))),
      ← intervalIntegral.integral_const_mul]
  rw [hsum_eq, ← (intervalIntegral_sum Finset.univ hel_int).2]
  exact intervalIntegral.integral_congr fun t _ ↦ (higherEulerLagrange_apply L φ t (η t)).symm

/-- **Du Bois--Reymond stationarity theorem for higher-order Lagrangians.** If $a < b$,
$L \in C^{n+1}$, $\phi \in C^{2n}$, and the action $S[\phi]$ is stationary at $\phi$ with respect
to all compactly supported smooth variations supported in $(a, b)$, then
$\mathcal{E}_n(L)(\phi)(t) = 0$ for every $t \in (a, b)$. -/
theorem higherEulerLagrange_eq_zero_of_isStationary {n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {φ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hL : ∀ t ∈ Icc a b, ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ∀ t ∈ Icc a b, ContDiffAt ℝ (2 * n) φ t)
    (hstat : ∀ η : ℝ → E, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
      HasDerivAt (fun ε : ℝ ↦ higherLagrangianAction L (fun t ↦ φ t + ε • η t) a b) 0 0) :
    ∀ t ∈ Ioo a b, higherEulerLagrange L φ t = 0 := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hLu : ∀ t ∈ uIcc a b, ContDiffAt ℝ (n + 1) L (jetProlongation n φ t) :=
    fun t ht ↦ hL t (huIcc ▸ ht)
  have hφu : ∀ t ∈ uIcc a b, ContDiffAt ℝ (2 * n) φ t :=
    fun t ht ↦ hφ t (huIcc ▸ ht)
  intro t₀ ht₀
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [zero_apply]
  let g : ℝ → ℝ := fun t ↦ higherEulerLagrange L φ t v
  have hgcont : ContinuousOn g (Ioo a b) := by
    have hgeq : g = fun s ↦ ∑ k : Fin (n + 1), (-1 : ℝ) ^ k.val *
        iteratedDeriv k.val (fun r ↦ jetSlotDeriv L (jetProlongation n φ r) k) s v :=
      funext fun s ↦ higherEulerLagrange_apply L φ s v
    rw [hgeq]
    refine continuousOn_sum Finset.univ fun k _ t ht ↦ ?_
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hc1 : ContinuousAt
        (iteratedDeriv k.val (fun r ↦ jetSlotDeriv L (jetProlongation n φ r) k)) t :=
      (contDiffAt_iteratedDeriv_of_le (m := 0) (k := k.val) (r := n)
        (contDiffAt_jetSlotDeriv_jetProlongation (hL t htIcc) (hφ t htIcc) k)
        (by omega)).continuousAt
    exact (continuousAt_const.mul (hc1.clm_apply continuousAt_const)).continuousWithinAt
  have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      ∫ t, ψ t • g t = 0 := by
    intro ψ hψ hψ_supp hψ_tsupp
    let η : ℝ → E := fun t ↦ ψ t • v
    have hη_smooth : ContDiff ℝ ∞ η := hψ.smul contDiff_const
    have hsupp_sub : support η ⊆ support ψ := fun x hx hnx ↦ hx (by simp [η, hnx])
    have hη_tsupp : tsupport η ⊆ Ioo a b := (closure_mono hsupp_sub).trans hψ_tsupp
    have hη_zero_nhds : ∀ x ∉ Ioo a b, η =ᶠ[𝓝 x] 0 := by
      intro x hx
      filter_upwards [((isClosed_tsupport (f := η)).isOpen_compl).mem_nhds
        fun h ↦ hx (hη_tsupp h)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hbdry : ∀ j < n, iteratedDeriv j η a = 0 ∧ iteratedDeriv j η b = 0 := fun j _ ↦
      ⟨by rw [(hη_zero_nhds a fun h ↦ lt_irrefl a h.1).iteratedDeriv_eq j,
          iteratedDeriv_const_zero],
       by rw [(hη_zero_nhds b fun h ↦ lt_irrefl b h.2).iteratedDeriv_eq j,
          iteratedDeriv_const_zero]⟩
    have hη_cn : ∀ t ∈ uIcc a b, ContDiffAt ℝ n η t := fun t _ ↦
      (hη_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hzero := (hasDerivAt_higherLagrangianAction hLu hφu hη_cn hbdry).unique
      (hstat η hη_smooth (hψ_supp.mono hsupp_sub) hη_tsupp)
    have h₁ : ∫ t in a..b, ψ t • g t = 0 := by
      rw [← hzero]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp [g, η, map_smul, smul_eq_mul]
    have h₂ := intervalIntegral.abs_integral_eq_abs_integral_uIoc (fun t ↦ ψ t • g t)
      (a := a) (b := b) (μ := volume)
    rw [h₁, abs_zero, eq_comm, abs_eq_zero, uIoc_of_le hab.le] at h₂
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_, h₂]
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (Ioo_subset_Ioc_self (hψ_tsupp h)), zero_smul]
  have hae := (isOpen_Ioo : IsOpen (Ioo a b)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hgcont.locallyIntegrableOn measurableSet_Ioo) htest
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr hae)
    isOpen_Ioo hgcont continuousOn_const ht₀

end Variational

/-! ### Ostrogradsky Conjugate Momenta and Conservation -/

section Momenta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $k$-th Ostrogradsky conjugate momentum
$P_k(t) = \sum_{m=0}^{n-1-k} (-1)^m \frac{\mathrm{d}^m}{\mathrm{d}t^m}
D_{k+m+1} L(j^n\phi(t)) \in E^*$ for $0 \le k < n$. -/
noncomputable def ostrogradskyMomentum {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (φ : ℝ → E) (k : Fin n) (t : ℝ) : StrongDual ℝ E :=
  ∑ m : Fin (n - k.val), (-1 : ℝ) ^ m.val •
    iteratedDeriv m.val (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) ⟨k.val + m.val +
      1, by omega⟩) t

/-- Unfolding `Dynamics.ostrogradskyMomentum`. -/
theorem ostrogradskyMomentum_def {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (φ : ℝ → E) (k : Fin n) (t : ℝ) :
    ostrogradskyMomentum L φ k t =
      ∑ m : Fin (n - k.val), (-1 : ℝ) ^ m.val •
        iteratedDeriv m.val
          (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) ⟨k.val + m.val + 1, by omega⟩) t :=
  (rfl)

@[simp, grind =]
theorem ostrogradskyMomentum_apply {n : ℕ} (L : (Fin (n + 1) → E) → ℝ)
    (φ : ℝ → E) (k : Fin n) (t : ℝ) (v : E) :
    ostrogradskyMomentum L φ k t v =
      ∑ m : Fin (n - k.val), (-1 : ℝ) ^ m.val *
        iteratedDeriv m.val
          (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) ⟨k.val + m.val + 1, by omega⟩) t v := by
  simp [ostrogradskyMomentum]

/-- For an $(m + 1)$-st order Lagrangian, the top Ostrogradsky momentum $P_m(t)$ equals the
partial Fr\'echet derivative $D_{m+1} L(j^{m+1}\phi(t))$ with respect to the highest-order jet. -/
theorem ostrogradskyMomentum_last {m : ℕ} (L : (Fin (m + 2) → E) → ℝ) (φ : ℝ → E) (t : ℝ) :
    ostrogradskyMomentum L φ (Fin.last m) t =
      jetSlotDeriv L (jetProlongation (m + 1) φ t) (Fin.last (m + 1)) := by
  have hsub : (m + 1) - (Fin.last m).val = 1 := by simp [Fin.val_last]
  rw [ostrogradskyMomentum_def, ← (finCongr hsub.symm).sum_comp, Fin.sum_univ_one]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, pow_zero, one_smul, iteratedDeriv_zero]
  exact congrArg (jetSlotDeriv L (jetProlongation (m + 1) φ t)) (Fin.ext (by simp [Fin.val_last]))

/-- Downward Ostrogradsky momentum recurrence: for $k + 1 < n$,
$\frac{\mathrm{d}}{\mathrm{d}t} P_{k+1}(t) = D_{k+1} L(j^n\phi(t)) - P_k(t)$. -/
theorem hasDerivAt_ostrogradskyMomentum_succ {n : ℕ} {L : (Fin (n + 1) → E) → ℝ}
    {φ : ℝ → E} {k : Fin n} {t : ℝ} (hk : k.val + 1 < n)
    (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) :
    HasDerivAt (fun s ↦ ostrogradskyMomentum L φ ⟨k.val + 1, hk⟩ s)
      (jetSlotDeriv L (jetProlongation n φ t) k.succ - ostrogradskyMomentum L φ k t) t := by
  have hd_each : ∀ j : Fin (n - (k.val + 1)), HasDerivAt
      (fun s ↦ (-1 : ℝ) ^ j.val • iteratedDeriv j.val (fun r ↦
        jetSlotDeriv L (jetProlongation n φ r) ⟨(k.val + 1) + j.val + 1, by omega⟩) s)
      ((-1 : ℝ) ^ j.val • iteratedDeriv (j.val + 1) (fun r ↦
        jetSlotDeriv L (jetProlongation n φ r) ⟨(k.val + 1) + j.val + 1, by omega⟩) t) t := fun j ↦
    (hasDerivAt_iteratedDeriv_of_lt
      (contDiffAt_jetSlotDeriv_jetProlongation hL hφ ⟨(k.val + 1) + j.val + 1, by omega⟩)
      (by omega)).const_smul ((-1 : ℝ) ^ j.val)
  refine (hasDerivAt_finset_sum Finset.univ fun j _ ↦ hd_each j).congr_deriv ?_
  have hr : n - k.val = (n - (k.val + 1)) + 1 := by omega
  rw [ostrogradskyMomentum, ← (finCongr hr.symm).sum_comp, Fin.sum_univ_succ]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, pow_zero, one_smul, iteratedDeriv_zero,
    Fin.val_succ]
  rw [show (⟨k.val + 0 + 1, by omega⟩ : Fin (n + 1)) = k.succ from Fin.ext (by simp),
    sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (⟨k.val + (j.val + 1) + 1, by omega⟩ : Fin (n + 1)) =
      ⟨(k.val + 1) + j.val + 1, by omega⟩ from Fin.ext (by dsimp only; omega),
    pow_succ, mul_comm ((-1 : ℝ) ^ j.val) (-1), mul_smul, neg_one_smul, neg_neg]

/-- Zeroth Ostrogradsky momentum identity: for $n \ge 1$,
$\frac{\mathrm{d}}{\mathrm{d}t} P_0(t) = D_0 L(j^n\phi(t)) - \mathcal{E}_n(L)(\phi)(t)$. -/
theorem hasDerivAt_ostrogradskyMomentum_zero {n : ℕ} [NeZero n]
    {L : (Fin (n + 1) → E) → ℝ} {φ : ℝ → E} {t : ℝ}
    (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) :
    HasDerivAt (fun s ↦ ostrogradskyMomentum L φ 0 s)
      (jetSlotDeriv L (jetProlongation n φ t) 0 - higherEulerLagrange L φ t) t := by
  have hsub : n - (0 : Fin n).val = n := by simp
  have hd_each : ∀ m : Fin n, HasDerivAt
      (fun s ↦ (-1 : ℝ) ^ m.val •
        iteratedDeriv m.val (fun r ↦ jetSlotDeriv L (jetProlongation n φ r) m.succ) s)
      ((-1 : ℝ) ^ m.val •
        iteratedDeriv (m.val + 1) (fun r ↦ jetSlotDeriv L (jetProlongation n φ r) m.succ) t) t :=
    fun m ↦ (hasDerivAt_iteratedDeriv_of_lt
      (contDiffAt_jetSlotDeriv_jetProlongation hL hφ m.succ) m.isLt).const_smul ((-1 : ℝ) ^ m.val)
  rw [show (fun s ↦ ostrogradskyMomentum L φ 0 s) =
      fun s ↦ ∑ m : Fin n, (-1 : ℝ) ^ m.val •
        iteratedDeriv m.val (fun r ↦ jetSlotDeriv L (jetProlongation n φ r) m.succ) s from
    funext fun s ↦ by
      rw [ostrogradskyMomentum, ← (finCongr hsub.symm).sum_comp]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [finCongr_apply, Fin.val_cast]
      rw [show (⟨(0 : Fin n).val + m.val + 1, by omega⟩ : Fin (n + 1)) = m.succ from
        Fin.ext (by simp)] ]
  refine (hasDerivAt_finset_sum Finset.univ fun m _ ↦ hd_each m).congr_deriv ?_
  rw [higherEulerLagrange, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, iteratedDeriv_zero, Fin.val_succ]
  rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pow_succ, mul_comm ((-1 : ℝ) ^ m.val) (-1), mul_smul, neg_one_smul, neg_neg]

/-- **Conservation of physical Ostrogradsky momentum.** Whenever $\mathcal{E}_n(L)(\phi)(t) = 0$
and $D_0 L(j^n\phi(t)) = 0$ (shift invariance in the base configuration variable), the physical
momentum $P_0(t)$ has vanishing time derivative at $t$. -/
theorem hasDerivAt_ostrogradskyMomentum_zero_eq_zero {n : ℕ} [NeZero n]
    {L : (Fin (n + 1) → E) → ℝ} {φ : ℝ → E} {t : ℝ}
    (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t)
    (hEL : higherEulerLagrange L φ t = 0)
    (hshift : jetSlotDeriv L (jetProlongation n φ t) 0 = 0) :
    HasDerivAt (fun s ↦ ostrogradskyMomentum L φ 0 s) 0 t := by
  simpa [hEL, hshift] using hasDerivAt_ostrogradskyMomentum_zero hL hφ

/-- The scalar $k$-th Ostrogradsky conjugate momentum
$P_k(t) = \sum_{m=0}^{n-1-k} (-1)^m \frac{\mathrm{d}^m}{\mathrm{d}t^m}
\partial_{k+m+1} L(j^n\phi(t)) \in \mathbb{R}$ for $0 \le k < n$. -/
noncomputable def scalarOstrogradskyMomentum {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (φ : ℝ → ℝ) (k : Fin n) (t : ℝ) : ℝ :=
  ∑ m : Fin (n - k.val), (-1 : ℝ) ^ m.val *
    iteratedDeriv m.val
      (fun s ↦ scalarJetPartial L (jetProlongation n φ s) ⟨k.val + m.val + 1, by omega⟩) t

/-- Unfolding `Dynamics.scalarOstrogradskyMomentum`. -/
theorem scalarOstrogradskyMomentum_def {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (φ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    scalarOstrogradskyMomentum L φ k t =
      ∑ m : Fin (n - k.val), (-1 : ℝ) ^ m.val *
        iteratedDeriv m.val
          (fun s ↦ scalarJetPartial L (jetProlongation n φ s) ⟨k.val + m.val + 1, by omega⟩) t :=
  (rfl)

/-- Evaluating `Dynamics.ostrogradskyMomentum` at `1 : ℝ` recovers
`Dynamics.scalarOstrogradskyMomentum`. -/
theorem ostrogradskyMomentum_real_apply_one {n : ℕ} (L : (Fin (n + 1) → ℝ) → ℝ)
    (φ : ℝ → ℝ) (k : Fin n) (t : ℝ) :
    ostrogradskyMomentum L φ k t 1 = scalarOstrogradskyMomentum L φ k t := by
  rw [ostrogradskyMomentum_apply, scalarOstrogradskyMomentum_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
  exact (iteratedDeriv_comp_continuousLinearEquiv strongDualRealEquiv
    (fun s ↦ jetSlotDeriv L (jetProlongation n φ s) ⟨k.val + m.val + 1, by omega⟩) m.val t).symm

/-- For an $(m + 1)$-st order scalar Lagrangian, the top Ostrogradsky momentum $P_m(t)$ equals
$\partial_{m+1} L(j^{m+1}\phi(t))$. -/
theorem scalarOstrogradskyMomentum_last {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (φ : ℝ → ℝ) (t : ℝ) :
    scalarOstrogradskyMomentum L φ (Fin.last m) t =
      scalarJetPartial L (jetProlongation (m + 1) φ t) (Fin.last (m + 1)) := by
  rw [← ostrogradskyMomentum_real_apply_one, ostrogradskyMomentum_last, jetSlotDeriv_real_apply_one]

/-- Downward recurrence for scalar Ostrogradsky momenta: for $k + 1 < n$,
$\frac{\mathrm{d}}{\mathrm{d}t} P_{k+1}(t) = \partial_{k+1} L(j^n\phi(t)) - P_k(t)$. -/
theorem hasDerivAt_scalarOstrogradskyMomentum_succ {n : ℕ} {L : (Fin (n + 1) → ℝ) → ℝ}
    {φ : ℝ → ℝ} {k : Fin n} {t : ℝ} (hk : k.val + 1 < n)
    (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) :
    HasDerivAt (fun s ↦ scalarOstrogradskyMomentum L φ ⟨k.val + 1, hk⟩ s)
      (scalarJetPartial L (jetProlongation n φ t) k.succ -
        scalarOstrogradskyMomentum L φ k t) t := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_ostrogradskyMomentum_succ hk hL hφ)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ostrogradskyMomentum_real_apply_one, sub_apply, jetSlotDeriv_real_apply_one] using h

/-- Zeroth scalar Ostrogradsky momentum identity: for $n \ge 1$,
$\frac{\mathrm{d}}{\mathrm{d}t} P_0(t) = \partial_0 L(j^n\phi(t)) - \mathcal{E}_n(L)(\phi)(t)$. -/
theorem hasDerivAt_scalarOstrogradskyMomentum_zero {n : ℕ} [NeZero n]
    {L : (Fin (n + 1) → ℝ) → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ (n + 1) L (jetProlongation n φ t))
    (hφ : ContDiffAt ℝ (2 * n) φ t) :
    HasDerivAt (fun s ↦ scalarOstrogradskyMomentum L φ 0 s)
      (scalarJetPartial L (jetProlongation n φ t) 0 - scalarHigherEulerLagrange L φ t) t := by
  have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_ostrogradskyMomentum_zero hL hφ)
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ostrogradskyMomentum_real_apply_one, sub_apply, jetSlotDeriv_real_apply_one,
    higherEulerLagrange_real_apply_one] using h

private lemma scalarOstrogradskyMomentum_castSucc_last {m' : ℕ}
    (L : (Fin (m' + 3) → ℝ) → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    scalarOstrogradskyMomentum L φ (Fin.last m').castSucc t =
      scalarJetPartial L (jetProlongation (m' + 2) φ t) (Fin.last (m' + 1)).castSucc -
        deriv (fun s ↦ scalarJetPartial L (jetProlongation (m' + 2) φ s)
          (Fin.last (m' + 2))) t := by
  have hsub : (m' + 1 + 1) - (Fin.last m').castSucc.val = 2 := by
    simp only [Fin.val_castSucc, Fin.val_last]; omega
  rw [scalarOstrogradskyMomentum, ← (finCongr hsub.symm).sum_comp, Fin.sum_univ_two]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero,
    Fin.val_one, pow_one, neg_one_mul, iteratedDeriv_one]
  rw [show (⟨(Fin.last m').castSucc.val + 0 + 1, by omega⟩ : Fin (m' + 3)) =
      (Fin.last (m' + 1)).castSucc from Fin.ext (by simp [Fin.val_castSucc, Fin.val_last]),
    show (⟨(Fin.last m').castSucc.val + 1 + 1, by omega⟩ : Fin (m' + 3)) =
      Fin.last (m' + 2) from Fin.ext (by simp [Fin.val_castSucc, Fin.val_last])]
  ring

private lemma scalarOstrogradskyMomentum_castSucc_succ_deriv {m' : ℕ}
    {L : (Fin (m' + 3) → ℝ) → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ ((m' + 2) + 1) L (jetProlongation (m' + 2) φ t))
    (hφ : ContDiffAt ℝ (2 * (m' + 2)) φ t)
    (k : Fin (m' + 1)) (hk : k.val + 1 < m' + 1) :
    deriv (fun s ↦ scalarOstrogradskyMomentum L φ
        (⟨k.val + 1, hk⟩ : Fin (m' + 1)).castSucc s) t =
      scalarJetPartial L (jetProlongation (m' + 2) φ t) k.succ.castSucc -
        scalarOstrogradskyMomentum L φ k.castSucc t := by
  have hk' : k.castSucc.val + 1 < m' + 2 := by simp [Fin.val_castSucc]; omega
  have hd := hasDerivAt_scalarOstrogradskyMomentum_succ (n := m' + 2) (k := k.castSucc) hk' hL hφ
  rw [show (fun s ↦ scalarOstrogradskyMomentum L φ ⟨k.castSucc.val + 1, hk'⟩ s) =
      fun s ↦ scalarOstrogradskyMomentum L φ (⟨k.val + 1, hk⟩ : Fin (m' + 1)).castSucc s from
    funext fun s ↦ congrArg (fun idx ↦ scalarOstrogradskyMomentum L φ idx s)
      (Fin.ext (by simp [Fin.val_castSucc])),
    show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl] at hd
  exact hd.deriv

end Momenta

/-! ### First-Order Lagrange-Multiplier Equivalence -/

section LagrangeMultiplier

/-- The first-order augmented Lagrangian
$\widetilde{L}((x, \lambda), (\dot{x}, \dot{\lambda})) = L(x_0, \dots, x_m, \dot{x}_m) +
\sum_{k=0}^{m-1} \lambda_k (\dot{x}_k - x_{k+1})$
associated to an $(m + 1)$-st order scalar Lagrangian $L \colon \mathbb{R}^{m+2} \to \mathbb{R}$. -/
noncomputable def scalarLagrangeMultiplierLagrangian {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (z : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) × ((Fin (m + 1) → ℝ) × (Fin m → ℝ))) : ℝ :=
  L (Fin.snoc z.1.1 (z.2.1 (Fin.last m))) +
    ∑ k : Fin m, z.1.2 k * (z.2.1 k.castSucc - z.1.1 k.succ)

/-- Unfolding `Dynamics.scalarLagrangeMultiplierLagrangian`. -/
theorem scalarLagrangeMultiplierLagrangian_def {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (z : ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) × ((Fin (m + 1) → ℝ) × (Fin m → ℝ))) :
    scalarLagrangeMultiplierLagrangian L z =
      L (Fin.snoc z.1.1 (z.2.1 (Fin.last m))) +
        ∑ k : Fin m, z.1.2 k * (z.2.1 k.castSucc - z.1.1 k.succ) :=
  (rfl)

private noncomputable def augVelProj {m : ℕ} (r : Fin (m + 1)) :
    ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) (Fin m → ℝ))

private noncomputable def augMultProj {m : ℕ} (k : Fin m) :
    ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) (Fin m → ℝ))

private lemma fderiv_augLagrangian_vel {m : ℕ} {L : (Fin (m + 2) → ℝ) → ℝ}
    {x v_x : Fin (m + 1) → ℝ} {μ v_μ : Fin m → ℝ}
    (hL : DifferentiableAt ℝ L (Fin.snoc x (v_x (Fin.last m)))) :
    fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x, μ), v)) (v_x, v_μ) =
      scalarJetPartial L (Fin.snoc x (v_x (Fin.last m))) (Fin.last (m + 1)) •
          augVelProj (Fin.last m) +
        ∑ k : Fin m, μ k • augVelProj k.castSucc := by
  let V := (Fin (m + 1) → ℝ) × (Fin m → ℝ)
  let j : Fin (m + 2) → ℝ := Fin.snoc x (v_x (Fin.last m))
  let T : V →L[ℝ] Fin (m + 2) → ℝ :=
    ContinuousLinearMap.pi fun i ↦ Fin.lastCases (augVelProj (Fin.last m)) (fun _ ↦ 0) i
  have hsnoc_eq : (fun v : V ↦ Fin.snoc x (v.1 (Fin.last m))) = fun v : V ↦ Fin.snoc x 0 + T v := by
    ext v i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Pi.add_apply, Fin.snoc_last, zero_add, ContinuousLinearMap.pi_apply,
        Fin.lastCases_last]; rfl
    | cast r => simp [T]
  have hT_deriv : HasFDerivAt (fun v : V ↦ L (Fin.snoc x (v.1 (Fin.last m))))
      ((fderiv ℝ L j).comp T) (v_x, v_μ) := by
    change HasFDerivAt (L ∘ fun v : V ↦ Fin.snoc x (v.1 (Fin.last m))) _ (v_x, v_μ)
    rw [hsnoc_eq]
    have hL' : HasFDerivAt L (fderiv ℝ L j) (Fin.snoc x 0 + T (v_x, v_μ)) := by
      rw [show Fin.snoc x 0 + T (v_x, v_μ) = j from by rw [← congrFun hsnoc_eq (v_x, v_μ)] ]
      exact hL.hasFDerivAt
    exact hL'.comp (v_x, v_μ) (T.hasFDerivAt.const_add (Fin.snoc x 0))
  have hT_clm : (fderiv ℝ L j).comp T =
      scalarJetPartial L j (Fin.last (m + 1)) • augVelProj (Fin.last m) := by
    refine ContinuousLinearMap.ext fun δv ↦ ?_
    have hTδ : T δv = Pi.single (Fin.last (m + 1)) (δv.1 (Fin.last m)) := by
      ext i
      cases i using Fin.lastCases with
      | last => rw [ContinuousLinearMap.pi_apply, Fin.lastCases_last, Pi.single_eq_same]; rfl
      | cast r => rw [ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc, zero_apply,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last r)]
    rw [ContinuousLinearMap.comp_apply, hTδ, fderiv_jet_single hL, jetSlotDeriv_real_apply]; rfl
  have hsum_deriv : HasFDerivAt
      (fun v : V ↦ ∑ k : Fin m, μ k * (v.1 k.castSucc - x k.succ))
      (∑ k : Fin m, μ k • augVelProj k.castSucc) (v_x, v_μ) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        HasFDerivAt (fun v : V ↦ μ k * (v.1 k.castSucc - x k.succ))
          (μ k • augVelProj k.castSucc) (v_x, v_μ) := fun k _ ↦ by
      rw [show (fun v : V ↦ μ k * (v.1 k.castSucc - x k.succ)) =
          fun v : V ↦ (- (μ k * x k.succ)) + (μ k • augVelProj k.castSucc) v from
        funext fun v ↦ by
          change μ k * (v.1 k.castSucc - x k.succ) = -(μ k * x k.succ) + μ k * v.1 k.castSucc
          ring]
      exact (μ k • augVelProj k.castSucc).hasFDerivAt.const_add _
    convert HasFDerivAt.sum hterm using 1; ext v; simp
  exact (hT_clm ▸ (hT_deriv.add hsum_deriv)).fderiv

private lemma fderiv_augLagrangian_pos {m : ℕ} {L : (Fin (m + 2) → ℝ) → ℝ}
    {x v_x : Fin (m + 1) → ℝ} {μ v_μ : Fin m → ℝ}
    (hL : DifferentiableAt ℝ L (Fin.snoc x (v_x (Fin.last m)))) :
    fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L (y, (v_x, v_μ))) (x, μ) =
      (∑ r : Fin (m + 1), scalarJetPartial L (Fin.snoc x (v_x (Fin.last m))) r.castSucc •
          augVelProj r) +
        ∑ k : Fin m, ((v_x k.castSucc - x k.succ) • augMultProj k - μ k • augVelProj k.succ) := by
  let V := (Fin (m + 1) → ℝ) × (Fin m → ℝ)
  let j : Fin (m + 2) → ℝ := Fin.snoc x (v_x (Fin.last m))
  let U : V →L[ℝ] Fin (m + 2) → ℝ :=
    ContinuousLinearMap.pi fun i ↦ Fin.lastCases 0 (fun r ↦ augVelProj r) i
  have hsnoc_eq : (fun y : V ↦ Fin.snoc y.1 (v_x (Fin.last m))) =
      fun y : V ↦ Fin.snoc 0 (v_x (Fin.last m)) + U y := by
    ext y i
    cases i using Fin.lastCases with
    | last => simp [U]
    | cast r => rw [Fin.snoc_castSucc, Pi.add_apply, Fin.snoc_castSucc, Pi.zero_apply, zero_add,
        ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc]; rfl
  have hU_deriv : HasFDerivAt (fun y : V ↦ L (Fin.snoc y.1 (v_x (Fin.last m))))
      ((fderiv ℝ L j).comp U) (x, μ) := by
    change HasFDerivAt (L ∘ fun y : V ↦ Fin.snoc y.1 (v_x (Fin.last m))) _ (x, μ)
    rw [hsnoc_eq]
    have hL' : HasFDerivAt L (fderiv ℝ L j) (Fin.snoc 0 (v_x (Fin.last m)) + U (x, μ)) := by
      have h0 : Fin.snoc 0 (v_x (Fin.last m)) + U (x, μ) = j := by
        rw [← congrFun hsnoc_eq (x, μ)]
      rw [h0]; exact hL.hasFDerivAt
    exact hL'.comp (x, μ) (U.hasFDerivAt.const_add _)
  have hU_clm : (fderiv ℝ L j).comp U =
      ∑ r : Fin (m + 1), scalarJetPartial L j r.castSucc • augVelProj r := by
    refine ContinuousLinearMap.ext fun δy ↦ ?_
    have hUδ : U δy = ∑ r : Fin (m + 1), Pi.single r.castSucc (δy.1 r) := by
      ext i
      rw [ContinuousLinearMap.pi_apply, Finset.sum_apply]
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last, zero_apply, Finset.sum_eq_zero]
        exact fun r _ ↦ Pi.single_eq_of_ne (Fin.castSucc_ne_last r).symm _
      | cast r =>
        rw [Fin.lastCases_castSucc, Finset.sum_eq_single r]
        · rw [Pi.single_eq_same]; rfl
        · exact fun r' _ hr' ↦
            Pi.single_eq_of_ne ((Fin.castSucc_injective (m + 1)).ne (Ne.symm hr')) _
        · exact fun hr ↦ absurd (Finset.mem_univ r) hr
    rw [ContinuousLinearMap.comp_apply, hUδ, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fderiv_jet_single hL, jetSlotDeriv_real_apply]; rfl
  have hsum_deriv : HasFDerivAt
      (fun y : V ↦ ∑ k : Fin m, y.2 k * (v_x k.castSucc - y.1 k.succ))
      (∑ k : Fin m, ((v_x k.castSucc - x k.succ) • augMultProj k - μ k • augVelProj k.succ))
      (x, μ) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        HasFDerivAt (fun y : V ↦ y.2 k * (v_x k.castSucc - y.1 k.succ))
          ((v_x k.castSucc - x k.succ) • augMultProj k - μ k • augVelProj k.succ) (x, μ) := by
      intro k _
      have h1 : HasFDerivAt (fun y : V ↦ y.2 k) (augMultProj k) (x, μ) :=
        (augMultProj k).hasFDerivAt
      have heq2 : (fun y : V ↦ v_x k.castSucc - y.1 k.succ) =
          fun y : V ↦ v_x k.castSucc + (- augVelProj k.succ) y :=
        funext fun y ↦ by simp [augVelProj, sub_eq_add_neg]
      have h2 : HasFDerivAt (fun y : V ↦ v_x k.castSucc - y.1 k.succ)
          (- augVelProj k.succ) (x, μ) := by
        rw [heq2]; exact (- augVelProj k.succ).hasFDerivAt.const_add _
      convert h1.mul h2 using 1
      refine ContinuousLinearMap.ext fun δy ↦ ?_
      change (v_x k.castSucc - x k.succ) * δy.2 k - μ k * δy.1 k.succ =
        μ k * (- δy.1 k.succ) + (v_x k.castSucc - x k.succ) * δy.2 k
      ring
    convert HasFDerivAt.sum hterm using 1; ext y; simp
  have htot := hU_deriv.add hsum_deriv
  rw [hU_clm] at htot; exact htot.fderiv

private lemma hasDerivAt_proj_apply {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (i : Fin n) :
    HasDerivAt (fun s ↦ x s i) (deriv x t i) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
    t hx.hasDerivAt

private lemma deriv_prod_apply {m : ℕ} {x : ℝ → (Fin (m + 1) → ℝ)} {μ : ℝ → (Fin m → ℝ)} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hμ : DifferentiableAt ℝ μ t) :
    deriv (fun s ↦ (x s, μ s)) t = (deriv x t, deriv μ t) :=
  (hx.hasDerivAt.prodMk hμ.hasDerivAt).deriv

private lemma fin_val_lt_of_ne_last {m : ℕ} {r : Fin (m + 1)} (hr : r ≠ Fin.last m) :
    r.val < m := by
  have hne : r.val ≠ m := fun h ↦ hr (Fin.ext (h.trans (Fin.val_last m).symm))
  have hlt := r.isLt
  omega

private lemma aug_clm_eq_iff {m : ℕ} (a_last : ℝ) (a_cast : Fin m → ℝ)
    (b_r : Fin (m + 1) → ℝ) (b_mult : Fin m → ℝ) (b_succ : Fin m → ℝ) :
    a_last • augVelProj (Fin.last m) + ∑ k : Fin m, a_cast k • augVelProj k.castSucc =
      (∑ r : Fin (m + 1), b_r r • augVelProj r) +
        ∑ k : Fin m, (b_mult k • augMultProj k - b_succ k • augVelProj k.succ) ↔
    (∀ k : Fin m, b_mult k = 0) ∧
      (∀ r : Fin (m + 1),
        (if h : r = Fin.last m then a_last else a_cast ⟨r.val, fin_val_lt_of_ne_last h⟩) =
          b_r r - if h0 : 0 < r.val then b_succ ⟨r.val - 1, by have := r.isLt; omega⟩ else 0) := by
  have heval : ∀ (δx : Fin (m + 1) → ℝ) (δμ : Fin m → ℝ),
      (a_last • augVelProj (Fin.last m) +
        ∑ k : Fin m, a_cast k • augVelProj k.castSucc) (δx, δμ) =
        ∑ r : Fin (m + 1),
          (if h : r = Fin.last m then a_last else a_cast ⟨r.val, fin_val_lt_of_ne_last h⟩) *
            δx r := fun δx δμ ↦ by
    rw [add_apply, sum_apply, Fin.sum_univ_castSucc, dite_eq_left rfl, add_comm]
    refine congrArg (· + a_last * δx (Fin.last m)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [dite_eq_right (Fin.castSucc_ne_last k)]; rfl
  have heval_rhs : ∀ (δx : Fin (m + 1) → ℝ) (δμ : Fin m → ℝ),
      ((∑ r : Fin (m + 1), b_r r • augVelProj r) +
        ∑ k : Fin m, (b_mult k • augMultProj k - b_succ k • augVelProj k.succ)) (δx, δμ) =
        (∑ r : Fin (m + 1),
          (b_r r - if h0 : 0 < r.val then
            b_succ ⟨r.val - 1, by have := r.isLt; omega⟩ else 0) * δx r) +
          ∑ k : Fin m, b_mult k * δμ k := fun δx δμ ↦ by
    rw [add_apply, sum_apply, sum_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [dite_eq_right (by simp : ¬ (0 < (0 : Fin (m + 1)).val)), sub_zero]
    simp_rw [fun k : Fin m ↦ show
        (b_r k.succ - if h0 : 0 < k.succ.val then
          b_succ ⟨k.succ.val - 1, by have := k.succ.isLt; omega⟩ else 0) * δx k.succ =
          (b_r k.succ - b_succ k) * δx k.succ from by
      rw [dite_eq_left (by simp [Fin.val_succ])]; rfl]
    rw [show ∑ k : Fin m,
        (b_mult k • augMultProj k - b_succ k • augVelProj k.succ) (δx, δμ) =
        (∑ k : Fin m, b_mult k * δμ k) - ∑ k : Fin m, b_succ k * δx k.succ from by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ rfl,
      Fin.sum_univ_succ]
    simp only [sub_mul, Finset.sum_sub_distrib]
    change b_r 0 * δx 0 + ∑ x : Fin m, b_r x.succ * δx x.succ +
        ((∑ k : Fin m, b_mult k * δμ k) - ∑ k : Fin m, b_succ k * δx k.succ) =
      b_r 0 * δx 0 + ((∑ x : Fin m, b_r x.succ * δx x.succ) -
        ∑ x : Fin m, b_succ x * δx x.succ) + ∑ k : Fin m, b_mult k * δμ k
    ring
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun r ↦ ?_⟩
    · have hk := congrArg (fun L' ↦ L' (0, Pi.single k 1)) h
      rw [heval, heval_rhs, Finset.sum_eq_single k] at hk
      · simpa using hk.symm
      · exact fun k' _ hk' ↦ by simp [Pi.single_eq_of_ne hk']
      · exact fun hk' ↦ absurd (Finset.mem_univ k) hk'
    · have hr := congrArg (fun L' ↦ L' (Pi.single r 1, 0)) h
      rw [heval, heval_rhs, Finset.sum_eq_single r, Finset.sum_eq_single r] at hr
      · simpa using hr
      · exact fun r' _ hr' ↦ by simp [Pi.single_eq_of_ne hr']
      · exact fun hr' ↦ absurd (Finset.mem_univ r) hr'
      · exact fun r' _ hr' ↦ by simp [Pi.single_eq_of_ne hr']
      · exact fun hr' ↦ absurd (Finset.mem_univ r) hr'
  · rintro ⟨hmult, hr⟩
    refine ContinuousLinearMap.ext fun ⟨δx, δμ⟩ ↦ ?_
    rw [heval, heval_rhs]
    simp only [hmult, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hr r]

private lemma aug_el_eq_iff {m : ℕ} {L : (Fin (m + 2) → ℝ) → ℝ} (hL : ContDiff ℝ (m + 2) L)
    {x : ℝ → (Fin (m + 1) → ℝ)} {μ : ℝ → (Fin m → ℝ)} (hx : ContDiff ℝ 2 x) (hμ : ContDiff ℝ 1 μ) :
    (∀ t : ℝ,
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, μ s), v))
          (deriv (fun r ↦ (x r, μ r)) s))
        (fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
          (y, deriv (fun r ↦ (x r, μ r)) t)) (x t, μ t)) t) ↔
    ∀ t : ℝ,
      (∀ k : Fin m, deriv x t k.castSucc - x t k.succ = 0) ∧
      (∀ r : Fin (m + 1),
        (if h : r = Fin.last m then
          deriv (fun s ↦ scalarJetPartial L (Fin.snoc (α := fun _ ↦ ℝ) (x s)
            (deriv x s (Fin.last m))) (Fin.last (m + 1))) t
        else deriv (fun s ↦ μ s ⟨r.val, fin_val_lt_of_ne_last h⟩) t) =
          scalarJetPartial L (Fin.snoc (α := fun _ ↦ ℝ) (x t) (deriv x t (Fin.last m)))
            r.castSucc -
            if h0 : 0 < r.val then μ t ⟨r.val - 1, by have := r.isLt; omega⟩ else 0) := by
  have hL_diff : ∀ j : Fin (m + 2) → ℝ, DifferentiableAt ℝ L j :=
    fun j ↦ (hL.contDiffAt (x := j)).differentiableAt (by exact_mod_cast Nat.succ_ne_zero (m + 1))
  have hx_diff : ∀ s, DifferentiableAt ℝ x s :=
    fun s ↦ hx.contDiffAt.differentiableAt (by norm_num)
  have hμ_diff : ∀ s, DifferentiableAt ℝ μ s :=
    fun s ↦ hμ.contDiffAt.differentiableAt one_ne_zero
  have hdx_cd : ContDiff ℝ 1 (deriv x) := by
    rw [← iteratedDeriv_one]
    exact contDiff_iff_contDiffAt.2 fun s ↦
      contDiffAt_iteratedDeriv_of_le (r := 2) hx.contDiffAt (by norm_num)
  have hsnoc_cd : ContDiff ℝ 1
      (fun s ↦ (Fin.snoc (α := fun _ ↦ ℝ) (x s) (deriv x s (Fin.last m)) : Fin (m + 2) → ℝ)) := by
    rw [contDiff_pi]; intro i
    cases i using Fin.lastCases with
    | last =>
      rw [show (fun s ↦ (Fin.snoc (α := fun _ ↦ ℝ) (x s)
          (deriv x s (Fin.last m)) : Fin (m + 2) → ℝ) (Fin.last (m + 1))) =
          (fun v : Fin (m + 1) → ℝ ↦ v (Fin.last m)) ∘ deriv x from
        funext fun s ↦ Fin.snoc_last _ _]
      exact (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).comp hdx_cd
    | cast r =>
      rw [show (fun s ↦ (Fin.snoc (α := fun _ ↦ ℝ) (x s)
          (deriv x s (Fin.last m)) : Fin (m + 2) → ℝ) r.castSucc) =
          (fun v : Fin (m + 1) → ℝ ↦ v r) ∘ x from funext fun s ↦ Fin.snoc_castSucc _ _ _]
      exact (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) r).comp (hx.of_le one_le_two)
  have hpart_cd : ContDiff ℝ 1 (fun s ↦ scalarJetPartial L
      (Fin.snoc (α := fun _ ↦ ℝ) (x s) (deriv x s (Fin.last m))) (Fin.last (m + 1))) := by
    rw [contDiff_iff_contDiffAt]; intro s
    have hcdL := contDiffAt_jetSlotDeriv (m := m + 1) (n := m + 1)
      (j := (Fin.snoc (α := fun _ ↦ ℝ) (x s) (deriv x s (Fin.last m)) : Fin (m + 2) → ℝ))
      hL.contDiffAt (Fin.last (m + 1))
    exact ((strongDualRealEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hcdL).of_le
      (by exact_mod_cast Nat.le_add_left 1 m)).comp s hsnoc_cd.contDiffAt
  refine forall_congr' fun t ↦ ?_
  rw [show (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, μ s), v))
      (deriv (fun r ↦ (x r, μ r)) s)) =
      fun s ↦ scalarJetPartial L (Fin.snoc (x s) (deriv x s (Fin.last m)))
        (Fin.last (m + 1)) • augVelProj (Fin.last m) +
        ∑ k : Fin m, μ s k • augVelProj k.castSucc from
      funext fun s ↦ by rw [deriv_prod_apply (hx_diff s) (hμ_diff s),
        fderiv_augLagrangian_vel (hL_diff _)],
    show fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
      (y, deriv (fun r ↦ (x r, μ r)) t)) (x t, μ t) =
      (∑ r : Fin (m + 1), scalarJetPartial L (Fin.snoc (x t)
        (deriv x t (Fin.last m))) r.castSucc • augVelProj r) +
        ∑ k : Fin m, ((deriv x t k.castSucc - x t k.succ) • augMultProj k -
          μ t k • augVelProj k.succ) from by
      rw [deriv_prod_apply (hx_diff t) (hμ_diff t), fderiv_augLagrangian_pos (hL_diff _)] ]
  have hderiv_p := ((hpart_cd.contDiffAt (x := t)).differentiableAt one_ne_zero
    |>.hasDerivAt.smul_const (augVelProj (Fin.last m))).add
    (hasDerivAt_finset_sum Finset.univ fun k _ ↦
      (hasDerivAt_proj_apply (hμ_diff t) k).smul_const (augVelProj k.castSucc))
  have hμ_coord : ∀ k : Fin m, deriv μ t k = deriv (fun s ↦ μ s k) t :=
    fun k ↦ (hasDerivAt_proj_apply (hμ_diff t) k).deriv.symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (aug_clm_eq_iff _ (deriv μ t) _ _ _).1 (hderiv_p.unique h)
    simpa only [hμ_coord] using h'
  · exact ((aug_clm_eq_iff _ (deriv μ t) _ _ _).2 (by simpa only [hμ_coord] using h)) ▸ hderiv_p

private lemma lagrangeMultiplier_solution_props {m : ℕ} {L : (Fin (m + 2) → ℝ) → ℝ}
    {φ : ℝ → ℝ} (hL : ContDiff ℝ (m + 2) L) (hφ : ContDiff ℝ (2 * (m + 1)) φ)
    {x : ℝ → (Fin (m + 1) → ℝ)} {μ : ℝ → (Fin m → ℝ)}
    (hx_cd : ContDiff ℝ 2 x) (hμ_cd : ContDiff ℝ 1 μ) (hx0 : ∀ t : ℝ, x t 0 = φ t)
    (hEL_aug : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, μ s), v))
          (deriv (fun r ↦ (x r, μ r)) s))
        (fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
          (y, deriv (fun r ↦ (x r, μ r)) t)) (x t, μ t)) t) :
    (∀ t : ℝ, scalarHigherEulerLagrange L φ t = 0) ∧
      (∀ t : ℝ, x t = jetProlongation m φ t) ∧
      (∀ t : ℝ, ∀ k : Fin m, μ t k = scalarOstrogradskyMomentum L φ k.castSucc t) := by
  have hL_cd₁ : ∀ t : ℝ, ContDiffAt ℝ ((m + 1) + 1) L (jetProlongation (m + 1) φ t) :=
    fun _ ↦ hL.contDiffAt
  have hφ_cd : ∀ t : ℝ, ContDiffAt ℝ (2 * (m + 1) : ℕ) φ t :=
    fun _ ↦ by simpa using hφ.contDiffAt
  have hchar := (aug_el_eq_iff hL hx_cd hμ_cd).1 hEL_aug
  have hx_diff : ∀ s, DifferentiableAt ℝ x s :=
    fun s ↦ hx_cd.contDiffAt.differentiableAt (by norm_num)
  have hvel_eq : ∀ s (k : Fin m), deriv x s k.castSucc = x s k.succ :=
    fun s k ↦ sub_eq_zero.mp ((hchar s).1 k)
  have hx_jet : ∀ (i : ℕ) (hi : i < m + 1) (s : ℝ), x s ⟨i, hi⟩ = iteratedDeriv i φ s := by
    intro i
    induction i with
    | zero => intro hi s; rw [iteratedDeriv_zero]; exact hx0 s
    | succ i ih =>
      intro hi s
      have hi_m : i < m := by omega
      have hi_m1 : i < m + 1 := by omega
      have hstep := hvel_eq s ⟨i, hi_m⟩
      rw [show (⟨i, hi_m⟩ : Fin m).castSucc = ⟨i, hi_m1⟩ from Fin.ext rfl,
        show (⟨i, hi_m⟩ : Fin m).succ = ⟨i + 1, hi⟩ from Fin.ext rfl] at hstep
      rw [← hstep, iteratedDeriv_succ]
      have hd_proj := hasDerivAt_proj_apply (hx_diff s) ⟨i, hi_m1⟩
      rw [show (fun r ↦ x r ⟨i, hi_m1⟩) = iteratedDeriv i φ from funext (ih hi_m1)] at hd_proj
      exact hd_proj.deriv.symm
  have hx_eq : ∀ t : ℝ, x t = jetProlongation m φ t :=
    fun t ↦ funext fun r ↦ hx_jet r.val r.isLt t
  have hsnoc_jet : ∀ s,
      Fin.snoc (x s) (deriv x s (Fin.last m)) = jetProlongation (m + 1) φ s := fun s ↦ by
    ext i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, jetProlongation_apply, Fin.val_last]
      have hd_proj := hasDerivAt_proj_apply (hx_diff s) (Fin.last m)
      rw [show (fun r ↦ x r (Fin.last m)) = iteratedDeriv m φ from
        funext fun r ↦ hx_jet m (Nat.lt_succ_self m) r] at hd_proj
      rw [← hd_proj.deriv, ← iteratedDeriv_succ]
    | cast r =>
      rw [Fin.snoc_castSucc, jetProlongation_apply, Fin.val_castSucc]; exact hx_jet r.val r.isLt s
  have hcoord : ∀ s (r : Fin (m + 1)),
      (if h : r = Fin.last m then
        deriv (fun u ↦ scalarJetPartial L (jetProlongation (m + 1) φ u)
          (Fin.last (m + 1))) s
      else deriv (fun u ↦ μ u ⟨r.val, fin_val_lt_of_ne_last h⟩) s) =
        scalarJetPartial L (jetProlongation (m + 1) φ s) r.castSucc -
          if h0 : 0 < r.val then μ s ⟨r.val - 1, by have := r.isLt; omega⟩ else 0 := fun s r ↦ by
    have hr := (hchar s).2 r; simp_rw [hsnoc_jet] at hr; exact hr
  cases m with
  | zero =>
    refine ⟨fun t ↦ ?_, hx_eq, fun _ k ↦ Fin.elim0 k⟩
    have ht := hcoord t (Fin.last 0)
    rw [dite_eq_left rfl, dite_eq_right (by simp),
      show (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show Fin.last (0 + 1) = (1 : Fin 2) from rfl] at ht
    rw [scalarHigherEulerLagrange_fin_two]; linarith
  | succ m' =>
    have hμ_mom : ∀ (d : ℕ) (k : Fin (m' + 1)) (hd : m' - k.val = d) (s : ℝ),
        μ s k = scalarOstrogradskyMomentum L φ k.castSucc s := by
      intro d
      induction d with
      | zero =>
        intro k hd s
        have hk_last : k = Fin.last m' := Fin.ext (by simp [Fin.val_last]; omega)
        subst hk_last
        have ht := hcoord s (Fin.last (m' + 1))
        rw [dite_eq_left rfl, dite_eq_left (by simp [Fin.val_last]),
          show (⟨(Fin.last (m' + 1)).val - 1, by simp [Fin.val_last]⟩ : Fin (m' + 1)) =
            Fin.last m' from Fin.ext (by simp [Fin.val_last])] at ht
        rw [scalarOstrogradskyMomentum_castSucc_last]; linarith
      | succ d ih =>
        intro k hd s
        have hk_lt : k.val + 1 < m' + 1 := by omega
        have hne_last : k.succ ≠ Fin.last (m' + 1) := fun heq ↦ by
          have := congrArg Fin.val heq; simp at this; omega
        have ht := hcoord s k.succ
        rw [dite_eq_right hne_last, dite_eq_left (by simp [Fin.val_succ]),
          show (⟨k.succ.val, fin_val_lt_of_ne_last hne_last⟩ : Fin (m' + 1)) =
            ⟨k.val + 1, hk_lt⟩ from Fin.ext rfl,
          show (⟨k.succ.val - 1, by have := k.succ.isLt; omega⟩ : Fin (m' + 1)) = k from
            Fin.ext rfl] at ht
        have hd_mom := scalarOstrogradskyMomentum_castSucc_succ_deriv (hL_cd₁ s) (hφ_cd s) k hk_lt
        rw [← show (fun r ↦ μ r ⟨k.val + 1, hk_lt⟩) = fun r ↦ scalarOstrogradskyMomentum L φ
          (⟨k.val + 1, hk_lt⟩ : Fin (m' + 1)).castSucc r from
          funext fun r ↦ ih ⟨k.val + 1, hk_lt⟩ (by simp; omega) r] at hd_mom
        linarith
    refine ⟨fun t ↦ ?_, hx_eq, fun t k ↦ hμ_mom (m' - k.val) k rfl t⟩
    have ht := hcoord t 0
    have h0_ne_last : (0 : Fin (m' + 2)) ≠ Fin.last (m' + 1) := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this
    rw [dite_eq_right h0_ne_last, dite_eq_right (by simp : ¬ (0 < (0 : Fin (m' + 2)).val)),
      Fin.castSucc_zero, sub_zero,
      show (⟨(0 : Fin (m' + 2)).val, fin_val_lt_of_ne_last h0_ne_last⟩ : Fin (m' + 1)) = 0 from
        Fin.ext (by simp)] at ht
    have hd0 := hasDerivAt_scalarOstrogradskyMomentum_zero (n := m' + 2) (hL_cd₁ t) (hφ_cd t)
    rw [show (fun r ↦ scalarOstrogradskyMomentum L φ 0 r) = fun r ↦ μ r 0 from
      funext fun r ↦ (hμ_mom (m' - (0 : Fin (m' + 1)).val) 0 rfl r).symm] at hd0
    have hd0' := hd0.deriv; linarith

/-- **First-order Lagrange-multiplier equivalence.** Let $m \in \mathbb{N}$,
$L \in C^{m+2}(\mathbb{R}^{m+2}, \mathbb{R})$, and $\phi \in C^{2(m+1)}(\mathbb{R}, \mathbb{R})$.
Then $\phi$ solves the $(m + 1)$-st order Euler--Lagrange equation
$\mathcal{E}_{m+1}(L)(\phi)(t) = 0$ for all $t \in \mathbb{R}$ if and only if there exist curves
$x \in C^2(\mathbb{R}, \mathbb{R}^{m+1})$ with $x_0 = \phi$ and
$\lambda \in C^1(\mathbb{R}, \mathbb{R}^m)$ solving the first-order Euler--Lagrange equations of
the augmented Lagrangian `Dynamics.scalarLagrangeMultiplierLagrangian L`. -/
theorem scalarHigherEulerLagrange_eq_zero_iff_lagrangeMultiplier {m : ℕ}
    {L : (Fin (m + 2) → ℝ) → ℝ} {φ : ℝ → ℝ}
    (hL : ContDiff ℝ (m + 2) L) (hφ : ContDiff ℝ (2 * (m + 1)) φ) :
    (∀ t : ℝ, scalarHigherEulerLagrange L φ t = 0) ↔
      ∃ (x : ℝ → (Fin (m + 1) → ℝ)) (μ : ℝ → (Fin m → ℝ)),
        ContDiff ℝ 2 x ∧ ContDiff ℝ 1 μ ∧ (∀ t : ℝ, x t 0 = φ t) ∧
        ∀ t : ℝ,
          HasDerivAt
            (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, μ s), v))
              (deriv (fun r ↦ (x r, μ r)) s))
            (fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
              (y, deriv (fun r ↦ (x r, μ r)) t)) (x t, μ t)) t := by
  have hL_cd₁ : ∀ t, ContDiffAt ℝ ((m + 1) + 1) L (jetProlongation (m + 1) φ t) :=
    fun _ ↦ hL.contDiffAt
  have hφ_cd : ∀ t, ContDiffAt ℝ (2 * (m + 1) : ℕ) φ t := fun _ ↦ by simpa using hφ.contDiffAt
  refine ⟨fun hEL ↦ ?_, fun ⟨x, μ, hx_cd, hμ_cd, hx0, hEL_aug⟩ ↦
    (lagrangeMultiplier_solution_props hL hφ hx_cd hμ_cd hx0 hEL_aug).1⟩
  · let x : ℝ → (Fin (m + 1) → ℝ) := fun t ↦ jetProlongation m φ t
    let μ : ℝ → (Fin m → ℝ) := fun t k ↦ scalarOstrogradskyMomentum L φ k.castSucc t
    have hx_cd : ContDiff ℝ 2 x := contDiff_pi.2 fun r ↦ contDiff_iff_contDiffAt.2 fun t ↦
      contDiffAt_iteratedDeriv_of_le (hφ_cd t) (by simp only [Nat.mul_add]; omega)
    have hμ_cd : ContDiff ℝ 1 μ := contDiff_pi.2 fun k ↦
      contDiff_iff_contDiffAt.2 fun t ↦ ContDiffAt.sum fun i _ ↦ by
        have hi1 : i.val < (m + 1) - k.val := lt_of_lt_of_eq i.isLt (by rw [Fin.val_castSucc])
        have hk_bound : k.castSucc.val + i.val + 1 < (m + 1) + 1 := by
          change k.val + i.val + 1 < (m + 1) + 1; omega
        exact contDiffAt_const.mul (contDiffAt_iteratedDeriv_of_le (m := 1) (k := i.val) (r :=
          m + 1)
          (contDiffAt_scalarJetPartial_jetProlongation (hL_cd₁ t) (hφ_cd t)
            ⟨k.castSucc.val + i.val + 1, hk_bound⟩) (by omega))
    have hdx_apply : ∀ s (r : Fin (m + 1)), deriv x s r = iteratedDeriv (r.val + 1) φ s := fun s r ↦
      (hasDerivAt_proj_apply (hx_cd.contDiffAt.differentiableAt (by norm_num)) r).unique
        (hasDerivAt_iteratedDeriv_of_lt (hφ_cd s) (k := r.val) (by omega))
    have hsnoc_jet : ∀ s,
        Fin.snoc (x s) (deriv x s (Fin.last m)) = jetProlongation (m + 1) φ s := fun s ↦ by
      ext i; cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last, hdx_apply, Fin.val_last, jetProlongation_apply, Fin.val_last]
      | cast r =>
        dsimp only [x]
        rw [Fin.snoc_castSucc, jetProlongation_apply, jetProlongation_apply, Fin.val_castSucc]
    refine ⟨x, μ, hx_cd, hμ_cd, fun t ↦ jetProlongation_zero m φ t,
      (aug_el_eq_iff hL hx_cd hμ_cd).2 fun t ↦ ⟨fun k ↦ ?_, fun r ↦ ?_⟩⟩
    · dsimp only [x]
      rw [hdx_apply, jetProlongation_apply, Fin.val_castSucc, Fin.val_succ, sub_self]
    · simp_rw [hsnoc_jet]
      cases m with
      | zero =>
        have hr0 : r = Fin.last 0 := Fin.ext (by have := r.isLt; omega); subst hr0
        rw [dite_eq_left rfl, dite_eq_right (by simp),
          show (Fin.last 0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
          show Fin.last (0 + 1) = (1 : Fin 2) from rfl]
        have hel0 := hEL t; rw [scalarHigherEulerLagrange_fin_two] at hel0; linarith
      | succ m' =>
        by_cases hrlast : r = Fin.last (m' + 1)
        · subst hrlast
          rw [dite_eq_left rfl, dite_eq_left (by simp [Fin.val_last]),
            show (⟨(Fin.last (m' + 1)).val - 1, by simp [Fin.val_last]⟩ : Fin (m' + 1)) =
              Fin.last m' from Fin.ext (by simp [Fin.val_last])]
          have hlast_mom := scalarOstrogradskyMomentum_castSucc_last L φ t
          change _ = _ - μ t (Fin.last m'); dsimp only [μ]; linarith
        · rw [dite_eq_right hrlast]
          have hr_lt : r.val < m' + 1 := fin_val_lt_of_ne_last hrlast
          by_cases hr0 : 0 < r.val
          · rw [dite_eq_left hr0]
            let k : Fin (m' + 1) := ⟨r.val - 1, by omega⟩
            have hk_lt : k.val + 1 < m' + 1 := by simp [k]; omega
            rw [show (⟨r.val, hr_lt⟩ : Fin (m' + 1)) = ⟨k.val + 1, hk_lt⟩ from
                Fin.ext (by simp [k]; omega),
              show r.castSucc = k.succ.castSucc from
                Fin.ext (by simp [k, Fin.val_castSucc]; omega)]
            exact scalarOstrogradskyMomentum_castSucc_succ_deriv (hL_cd₁ t) (hφ_cd t) k hk_lt
          · rw [dite_eq_right hr0]
            have hr_zero : r = 0 :=
              Fin.ext ((Nat.eq_zero_of_not_pos hr0).trans (Fin.val_zero _).symm)
            subst hr_zero
            rw [show (⟨(0 : Fin (m' + 2)).val, hr_lt⟩ : Fin (m' + 1)) = 0 from Fin.ext (by simp),
              Fin.castSucc_zero, sub_zero]
            have hd := hasDerivAt_scalarOstrogradskyMomentum_zero (n := m' + 2)
              (hL_cd₁ t) (hφ_cd t)
            rw [show (fun s ↦ scalarOstrogradskyMomentum L φ 0 s) = fun s ↦ μ s 0 from
              funext fun s ↦ congrArg (fun idx ↦ scalarOstrogradskyMomentum L φ idx s)
                Fin.castSucc_zero.symm, hEL t, sub_zero] at hd; exact hd.deriv

/-- Any solution $(x, \lambda)$ of the first-order augmented Euler--Lagrange equations for
`Dynamics.scalarLagrangeMultiplierLagrangian L` with $x_0 = \phi$ automatically satisfies
$x(t) = j^m\phi(t)$ and $\lambda_k(t) = P_k(t)$ for all $t \in \mathbb{R}$ and $0 \le k < m$. -/
theorem lagrangeMultiplier_solution_eq_jetProlongation_momentum {m : ℕ}
    {L : (Fin (m + 2) → ℝ) → ℝ} {φ : ℝ → ℝ}
    (hL : ContDiff ℝ (m + 2) L) (hφ : ContDiff ℝ (2 * (m + 1)) φ)
    {x : ℝ → (Fin (m + 1) → ℝ)} {μ : ℝ → (Fin m → ℝ)}
    (hx_cd : ContDiff ℝ 2 x) (hμ_cd : ContDiff ℝ 1 μ) (hx0 : ∀ t : ℝ, x t 0 = φ t)
    (hEL_aug : ∀ t : ℝ,
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun v ↦ scalarLagrangeMultiplierLagrangian L ((x s, μ s), v))
          (deriv (fun r ↦ (x r, μ r)) s))
        (fderiv ℝ (fun y ↦ scalarLagrangeMultiplierLagrangian L
          (y, deriv (fun r ↦ (x r, μ r)) t)) (x t, μ t)) t) :
    (∀ t : ℝ, x t = jetProlongation m φ t) ∧
      (∀ t : ℝ, ∀ k : Fin m, μ t k = scalarOstrogradskyMomentum L φ k.castSucc t) :=
  (lagrangeMultiplier_solution_props hL hφ hx_cd hμ_cd hx0 hEL_aug).2

end LagrangeMultiplier

end Dynamics
