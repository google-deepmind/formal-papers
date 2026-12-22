module

public import PaperLib.Dynamics.Hamiltonian.HigherEulerLagrange
public import PaperLib.Dynamics.Hamiltonian.DegenerateLagrangian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Ostrogradsky Hamiltonian Formulation and Instability Theorem

This module develops the canonical Ostrogradsky Hamiltonian formalism for higher-order
Lagrangian systems on a real normed space `E`, establishing the cancellation of inverse-map
derivatives in the total Fr\'echet differential, the exact equivalence between the
$(m + 1)$-st order Euler--Lagrange equation and Hamilton's canonical equations, energy
conservation along Hamiltonian trajectories, the parametric inverse function theorem
construction of local Ostrogradsky Hamiltonians under invertible top-order Legendre derivative
(and invertible highest-order Hessian matrix on $\mathbb{R}^d$), and the Ostrogradsky
instability theorem showing unboundedness from below on every momentum-translation-invariant
domain containing a non-static state.

## Main declarations

- **Ostrogradsky Hamiltonian & momentum-shift law**: `Dynamics.ostrogradskyHamiltonian`,
  `Dynamics.ostrogradskyHamiltonian_def`, `Dynamics.ostrogradskyHamiltonian_apply`,
  `Dynamics.ostrogradskyHamiltonian_update_zero`.
- **Differential, canonical equivalence & energy conservation**:
  `Dynamics.ostrogradskyHamiltonianFDeriv`, `Dynamics.ostrogradskyHamiltonianFDeriv_def`,
  `Dynamics.ostrogradskyHamiltonianFDeriv_apply`, `Dynamics.hasFDerivAt_ostrogradskyHamiltonian`,
  `Dynamics.hasFDerivAt_ostrogradskyHamiltonian_pos`,
  `Dynamics.fderiv_ostrogradskyHamiltonian_pos`,
  `Dynamics.fderiv_ostrogradskyHamiltonian_pos_zero`,
  `Dynamics.fderiv_ostrogradskyHamiltonian_pos_succ`,
  `Dynamics.hasFDerivAt_ostrogradskyHamiltonian_mom_castSucc`,
  `Dynamics.fderiv_ostrogradskyHamiltonian_mom_castSucc`,
  `Dynamics.hasFDerivAt_ostrogradskyHamiltonian_mom_last`,
  `Dynamics.fderiv_ostrogradskyHamiltonian_mom_last`,
  `Dynamics.higherEulerLagrange_eq_zero_iff_ostrogradsky_hamilton_eqs`,
  `Dynamics.hasDerivAt_ostrogradskyHamiltonian_eq_zero`.
- **Ostrogradsky instability & parametric inverse function theorem**:
  `Dynamics.ostrogradskyHamiltonian_not_bddBelow_of_translationInvariant`,
  `Dynamics.exists_local_ostrogradskyInverse_of_isInvertible`,
  `Dynamics.exists_local_ostrogradskyHamiltonian_not_bddBelow`,
  `Dynamics.highestJetHessianMatrix`, `Dynamics.highestJetHessianMatrix_def`,
  `Dynamics.highestJetHessianMatrix_apply`,
  `Dynamics.exists_local_ostrogradskyInverse_of_det_ne_zero`,
  `Dynamics.exists_local_ostrogradskyHamiltonian_not_bddBelow_of_det_ne_zero`.
- **Scalar specializations, degenerate bridge & concrete quadratic witness**:
  `Dynamics.scalarOstrogradskyHamiltonian`, `Dynamics.scalarOstrogradskyHamiltonian_def`,
  `Dynamics.scalarOstrogradskyHamiltonian_apply`,
  `Dynamics.ostrogradskyHamiltonian_real_eq_scalarOstrogradskyHamiltonian`,
  `Dynamics.scalarOstrogradskyHamiltonian_update_zero`,
  `Dynamics.exists_local_scalarOstrogradskyInverse_of_deriv_ne_zero`,
  `Dynamics.exists_local_scalarOstrogradskyHamiltonian_not_bddBelow`,
  `Dynamics.scalarOstrogradskyHamiltonian_zero_eq_legendre`,
  `Dynamics.quadraticSecondOrderLagrangian`, `Dynamics.quadraticSecondOrderInverse`,
  `Dynamics.quadraticSecondOrder_global_inverse`,
  `Dynamics.scalarOstrogradskyHamiltonian_quadraticSecondOrder`,
  `Dynamics.scalarOstrogradskyHamiltonian_quadraticSecondOrder_not_bddBelow`.

## References

* Eleonora Svanberg, *Theories with higher-order time derivatives and the Ostrogradsky ghost*,
  arXiv:2211.14319 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function Set Topology
open scoped ContDiff Matrix

/-! ### Ostrogradsky Hamiltonian Definition and Momentum-Shift Law -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Ostrogradsky Hamiltonian associated to an $(m + 1)$-st order Lagrangian
$L \colon E^{m+2} \to \mathbb{R}$ and a fiber Legendre inverse
$A \colon E^{m+1} \times E^* \to E$, defined on $(Q, P) \in E^{m+1} \times (E^*)^{m+1}$ by
$H_{\mathrm{Ostro}}(Q, P) = \sum_{k=0}^{m-1} \langle P_k, Q_{k+1} \rangle +
\langle P_m, A(Q, P_m) \rangle - L(Q, A(Q, P_m))$. -/
noncomputable def ostrogradskyHamiltonian {m : ℕ} (L : (Fin (m + 2) → E) → ℝ)
    (A : (Fin (m + 1) → E) → StrongDual ℝ E → E)
    (z : (Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)) : ℝ :=
  (∑ k : Fin m, z.2 k.castSucc (z.1 k.succ)) +
    z.2 (Fin.last m) (A z.1 (z.2 (Fin.last m))) -
    L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m))))

/-- Unfolding `Dynamics.ostrogradskyHamiltonian`. -/
theorem ostrogradskyHamiltonian_def {m : ℕ} (L : (Fin (m + 2) → E) → ℝ)
    (A : (Fin (m + 1) → E) → StrongDual ℝ E → E)
    (z : (Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)) :
    ostrogradskyHamiltonian L A z =
      (∑ k : Fin m, z.2 k.castSucc (z.1 k.succ)) +
        z.2 (Fin.last m) (A z.1 (z.2 (Fin.last m))) -
        L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m)))) :=
  (rfl)

/-- Evaluation formula for `Dynamics.ostrogradskyHamiltonian`. -/
@[simp, grind =]
theorem ostrogradskyHamiltonian_apply {m : ℕ} (L : (Fin (m + 2) → E) → ℝ)
    (A : (Fin (m + 1) → E) → StrongDual ℝ E → E)
    (z : (Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)) :
    ostrogradskyHamiltonian L A z =
      (∑ k : Fin m, z.2 k.castSucc (z.1 k.succ)) +
        z.2 (Fin.last m) (A z.1 (z.2 (Fin.last m))) -
        L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m)))) :=
  (rfl)

/-- Affine-linear shift identity in the lowest conjugate momentum $P_0$: for $m = m' + 1$,
translating $P_0 \mapsto P_0 + \ell$ adds $\langle \ell, Q_1 \rangle$ to
`Dynamics.ostrogradskyHamiltonian`. -/
theorem ostrogradskyHamiltonian_update_zero {m' : ℕ} (L : (Fin ((m' + 1) + 2) → E) → ℝ)
    (A : (Fin (m' + 2) → E) → StrongDual ℝ E → E)
    (z : (Fin (m' + 2) → E) × (Fin (m' + 2) → StrongDual ℝ E)) (ℓ : StrongDual ℝ E) :
    ostrogradskyHamiltonian L A (z.1, Function.update z.2 0 (z.2 0 + ℓ)) =
      ostrogradskyHamiltonian L A z + ℓ (z.1 ⟨1, by omega⟩) := by
  have hlast_ne : (Fin.last (m' + 1) : Fin (m' + 2)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp [Fin.val_last] at hv
  have hlast : Function.update z.2 0 (z.2 0 + ℓ) (Fin.last (m' + 1)) = z.2 (Fin.last (m' + 1)) :=
    Function.update_of_ne hlast_ne _ _
  have hsum :
      (∑ k : Fin (m' + 1), Function.update z.2 0 (z.2 0 + ℓ) k.castSucc (z.1 k.succ)) =
        (∑ k : Fin (m' + 1), z.2 k.castSucc (z.1 k.succ)) + ℓ (z.1 ⟨1, by omega⟩) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Function.update_self, add_apply]
    have htail :
        (∑ x : Fin m', Function.update z.2 0 (z.2 0 + ℓ) x.succ.castSucc (z.1 x.succ.succ)) =
          ∑ x : Fin m', z.2 x.succ.castSucc (z.1 x.succ.succ) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_ne : x.succ.castSucc ≠ (0 : Fin (m' + 2)) := by
        intro h; have hv := congrArg Fin.val h; simp [Fin.val_castSucc, Fin.val_succ] at hv
      rw [Function.update_of_ne hx_ne]
    rw [htail, show (0 : Fin (m' + 1)).succ = ⟨1, by omega⟩ from Fin.ext rfl]
    ring
  simp only [ostrogradskyHamiltonian_apply, hlast, hsum]
  ring

end Definition

/-! ### Canonical Differential, Hamilton's Equations, and Energy Conservation -/

section CanonicalEquivalence

private def nextSlot {α : Type*} {m : ℕ} (Q : Fin (m + 1) → α) (v_top : α)
    (r : Fin (m + 1)) : α :=
  if h : r = Fin.last m then v_top
  else Q ⟨r.val + 1, by
    have hr1 : r.val ≠ m := fun heq ↦ h (Fin.ext (heq.trans (Fin.val_last m).symm))
    have hr2 := r.isLt; omega⟩

private lemma nextSlot_last {α : Type*} {m : ℕ} (Q : Fin (m + 1) → α) (v_top : α) :
    nextSlot Q v_top (Fin.last m) = v_top :=
  dite_eq_left rfl

private lemma nextSlot_castSucc {α : Type*} {m : ℕ} (Q : Fin (m + 1) → α) (v_top : α)
    (k : Fin m) : nextSlot Q v_top k.castSucc = Q k.succ := by
  dsimp only [nextSlot]; rw [dite_eq_right (Fin.castSucc_ne_last k)]; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def projQ {m : ℕ} (r : Fin (m + 1)) :
    ((Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)) →L[ℝ] E :=
  (ContinuousLinearMap.proj r).comp
    (ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E))

private noncomputable def projP {m : ℕ} (r : Fin (m + 1)) :
    ((Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)) →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.proj r).comp
    (ContinuousLinearMap.snd ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E))

private noncomputable def snocCLM {m : ℕ} :
    ((Fin (m + 1) → E) × E) →L[ℝ] (Fin (m + 2) → E) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.lastCases (ContinuousLinearMap.snd ℝ (Fin (m + 1) → E) E)
      (fun r ↦ (ContinuousLinearMap.proj r).comp
        (ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) E)) i

private lemma snocCLM_apply {m : ℕ} (Q : Fin (m + 1) → E) (v : E) :
    snocCLM (Q, v) = Fin.snoc Q v := by
  ext i; cases i using Fin.lastCases with | last => simp [snocCLM] | cast r => simp [snocCLM]

private lemma fderiv_snoc_apply {m : ℕ} {L : (Fin (m + 2) → E) → ℝ}
    {Q : Fin (m + 1) → E} {v₀ : E} (hL : DifferentiableAt ℝ L (Fin.snoc Q v₀))
    (δQ : Fin (m + 1) → E) (δv : E) :
    fderiv ℝ L (Fin.snoc Q v₀) (Fin.snoc δQ δv) =
      (∑ r : Fin (m + 1), jetSlotDeriv L (Fin.snoc Q v₀) r.castSucc (δQ r)) +
        jetSlotDeriv L (Fin.snoc Q v₀) (Fin.last (m + 1)) δv := by
  rw [fderiv_jet_apply hL, Fin.sum_univ_castSucc]; simp

/-- The canonical Fr\'echet differential $DH_{\mathrm{Ostro}}(Q, P)$ of the Ostrogradsky
Hamiltonian at $(Q, P)$ when $D_{m+1} L(Q, A(Q, P_m)) = P_m$, in which all partial derivatives of
the fiber inverse $A$ cancel identically. -/
noncomputable def ostrogradskyHamiltonianFDeriv {m : ℕ} (L : (Fin (m + 2) → E) → ℝ)
    (A : (Fin (m + 1) → E) → StrongDual ℝ E → E)
    (Q : Fin (m + 1) → E) (P : Fin (m + 1) → StrongDual ℝ E) :
    ((Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)) →L[ℝ] ℝ :=
  (∑ k : Fin m, (ContinuousLinearMap.apply ℝ ℝ (Q k.succ)).comp
    ((ContinuousLinearMap.proj k.castSucc).comp
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E)))) +
    (ContinuousLinearMap.apply ℝ ℝ (A Q (P (Fin.last m)))).comp
      ((ContinuousLinearMap.proj (Fin.last m)).comp
        (ContinuousLinearMap.snd ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E))) +
    (∑ k : Fin m, (P k.castSucc).comp
      ((ContinuousLinearMap.proj k.succ).comp
        (ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E)))) -
    ∑ r : Fin (m + 1),
      (jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) r.castSucc).comp
        ((ContinuousLinearMap.proj r).comp
          (ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E)))

/-- Unfolding `Dynamics.ostrogradskyHamiltonianFDeriv`. -/
theorem ostrogradskyHamiltonianFDeriv_def {m : ℕ} (L : (Fin (m + 2) → E) → ℝ)
    (A : (Fin (m + 1) → E) → StrongDual ℝ E → E)
    (Q : Fin (m + 1) → E) (P : Fin (m + 1) → StrongDual ℝ E) :
    ostrogradskyHamiltonianFDeriv L A Q P =
      (∑ k : Fin m, (ContinuousLinearMap.apply ℝ ℝ (Q k.succ)).comp
        ((ContinuousLinearMap.proj k.castSucc).comp
          (ContinuousLinearMap.snd ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E)))) +
        (ContinuousLinearMap.apply ℝ ℝ (A Q (P (Fin.last m)))).comp
          ((ContinuousLinearMap.proj (Fin.last m)).comp
            (ContinuousLinearMap.snd ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E))) +
        (∑ k : Fin m, (P k.castSucc).comp
          ((ContinuousLinearMap.proj k.succ).comp
            (ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E)))) -
        ∑ r : Fin (m + 1),
          (jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) r.castSucc).comp
            ((ContinuousLinearMap.proj r).comp
              (ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E))) :=
  (rfl)

/-- Evaluation formula for `Dynamics.ostrogradskyHamiltonianFDeriv`. -/
@[simp, grind =]
theorem ostrogradskyHamiltonianFDeriv_apply {m : ℕ} (L : (Fin (m + 2) → E) → ℝ)
    (A : (Fin (m + 1) → E) → StrongDual ℝ E → E)
    (Q : Fin (m + 1) → E) (P : Fin (m + 1) → StrongDual ℝ E)
    (δz : (Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)) :
    ostrogradskyHamiltonianFDeriv L A Q P δz =
      (∑ k : Fin m, δz.2 k.castSucc (Q k.succ)) +
        δz.2 (Fin.last m) (A Q (P (Fin.last m))) +
        (∑ k : Fin m, P k.castSucc (δz.1 k.succ)) -
        ∑ r : Fin (m + 1),
          jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) r.castSucc (δz.1 r) := by
  simp [ostrogradskyHamiltonianFDeriv]

section Pointwise

variable {m : ℕ} {L : (Fin (m + 2) → E) → ℝ}
  {A : (Fin (m + 1) → E) → StrongDual ℝ E → E}
  {Q : Fin (m + 1) → E} {P : Fin (m + 1) → StrongDual ℝ E}
  (hL : DifferentiableAt ℝ L (Fin.snoc Q (A Q (P (Fin.last m)))))
  (hA : DifferentiableAt ℝ (Function.uncurry A) (Q, P (Fin.last m)))
  (hinv : ∀ᶠ p in 𝓝 (Q, P (Fin.last m)),
    jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m + 1)) = p.2)

include hL hA hinv

/-- **Total Fr\'echet derivative of the Ostrogradsky Hamiltonian and cancellation of $DA$.**
When $L$ is differentiable at $(Q, A(Q, P_m))$, $A$ is differentiable at $(Q, P_m)$, and
$D_{m+1} L(Q', A(Q', P'_m)) = P'_m$ near $(Q, P_m)$, all derivatives of $A$ cancel from the
Fr\'echet differential of `Dynamics.ostrogradskyHamiltonian L A` at $(Q, P)$. -/
theorem hasFDerivAt_ostrogradskyHamiltonian :
    HasFDerivAt (ostrogradskyHamiltonian L A) (ostrogradskyHamiltonianFDeriv L A Q P) (Q, P) := by
  let Z := (Fin (m + 1) → E) × (Fin (m + 1) → StrongDual ℝ E)
  let fstQ : Z →L[ℝ] (Fin (m + 1) → E) :=
    ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) (Fin (m + 1) → StrongDual ℝ E)
  let DA : Z →L[ℝ] E :=
    (fderiv ℝ (Function.uncurry A) (Q, P (Fin.last m))).comp (fstQ.prod (projP (Fin.last m)))
  have hAlift : HasFDerivAt (fun z : Z ↦ A z.1 (z.2 (Fin.last m))) DA (Q, P) := by
    change HasFDerivAt
      ((Function.uncurry A) ∘ fun z : Z ↦ (fstQ z, projP (Fin.last m) z)) DA (Q, P)
    exact hA.hasFDerivAt.comp (Q, P)
      (HasFDerivAt.prodMk (fstQ.hasFDerivAt (x := (Q, P)))
        ((projP (Fin.last m)).hasFDerivAt (x := (Q, P))))
  have hsum : HasFDerivAt (fun z : Z ↦ ∑ k : Fin m, z.2 k.castSucc (z.1 k.succ))
      (∑ k : Fin m, ((P k.castSucc).comp (projQ k.succ) +
        (projP k.castSucc).flip (Q k.succ))) (Q, P) := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
        HasFDerivAt (fun z : Z ↦ z.2 k.castSucc (z.1 k.succ))
          ((P k.castSucc).comp (projQ k.succ) + (projP k.castSucc).flip (Q k.succ)) (Q, P) :=
      fun k _ ↦ HasFDerivAt.clm_apply ((projP k.castSucc).hasFDerivAt (x := (Q, P)))
        ((projQ k.succ).hasFDerivAt (x := (Q, P)))
    convert HasFDerivAt.sum hterm using 1; ext z; simp
  have htop : HasFDerivAt (fun z : Z ↦ z.2 (Fin.last m) (A z.1 (z.2 (Fin.last m))))
      ((P (Fin.last m)).comp DA + (projP (Fin.last m)).flip (A Q (P (Fin.last m)))) (Q, P) :=
    HasFDerivAt.clm_apply ((projP (Fin.last m)).hasFDerivAt (x := (Q, P))) hAlift
  have hLcomp : HasFDerivAt (fun z : Z ↦ L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m)))))
      ((fderiv ℝ L (Fin.snoc Q (A Q (P (Fin.last m))))).comp
        (snocCLM.comp (fstQ.prod DA))) (Q, P) := by
    have hL' : HasFDerivAt L (fderiv ℝ L (Fin.snoc Q (A Q (P (Fin.last m)))))
        (snocCLM (Q, A Q (P (Fin.last m)))) := by rw [snocCLM_apply]; exact hL.hasFDerivAt
    have hfun_L : (L ∘ (snocCLM ∘ fun z : Z ↦ (z.1, A z.1 (z.2 (Fin.last m))))) =
        fun z : Z ↦ L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m)))) :=
      funext fun z ↦ congrArg L (snocCLM_apply z.1 (A z.1 (z.2 (Fin.last m))))
    rw [← hfun_L]
    exact hL'.comp (Q, P)
      (snocCLM.hasFDerivAt.comp (Q, P)
        (HasFDerivAt.prodMk (fstQ.hasFDerivAt (x := (Q, P))) hAlift))
  have hfun : ostrogradskyHamiltonian L A =
      fun z : Z ↦ ((∑ k : Fin m, z.2 k.castSucc (z.1 k.succ)) +
        z.2 (Fin.last m) (A z.1 (z.2 (Fin.last m)))) -
        L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m)))) := rfl
  rw [hfun]
  exact ((hsum.add htop).sub hLcomp).congr_fderiv (ContinuousLinearMap.ext fun δz ↦ by
    have hcancel : jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) (Fin.last (m + 1)) =
        P (Fin.last m) := hinv.self_of_nhds
    simp only [sub_apply, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, snocCLM_apply, projQ, projP,
      fstQ, ContinuousLinearMap.proj_apply]
    change (∑ i : Fin m, (P i.castSucc (δz.1 i.succ) + δz.2 i.castSucc (Q i.succ))) +
      (P (Fin.last m) (DA δz) + δz.2 (Fin.last m) (A Q (P (Fin.last m)))) -
      fderiv ℝ L (Fin.snoc Q (A Q (P (Fin.last m)))) (Fin.snoc δz.1 (DA δz)) = _
    rw [ostrogradskyHamiltonianFDeriv_apply, fderiv_snoc_apply hL δz.1 (DA δz), hcancel,
      Finset.sum_add_distrib]
    ring)

/-- Partial Fr\'echet derivative of `Dynamics.ostrogradskyHamiltonian L A` with respect to the
$r$-th position coordinate $Q_r$ ($0 \le r \le m$). -/
theorem hasFDerivAt_ostrogradskyHamiltonian_pos (r : Fin (m + 1)) :
    HasFDerivAt (fun v : E ↦ ostrogradskyHamiltonian L A (Function.update Q r v, P))
      ((if h : 0 < r.val then P ⟨r.val - 1, by omega⟩ else 0) -
        jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) r.castSucc) (Q r) := by
  have hH : HasFDerivAt (ostrogradskyHamiltonian L A)
      (ostrogradskyHamiltonianFDeriv L A Q P) (Function.update Q r (Q r), P) := by
    rw [Function.update_eq_self]; exact hasFDerivAt_ostrogradskyHamiltonian hL hA hinv
  have hslice :=
    HasFDerivAt.prodMk (hasFDerivAt_update (𝕜 := ℝ) Q (i := r) (Q r)) (hasFDerivAt_const P (Q r))
  refine (hH.comp (Q r) hslice).congr_fderiv (ContinuousLinearMap.ext fun δv ↦ ?_)
  have hsingle : (ContinuousLinearMap.pi
      (Pi.single (M := fun _ ↦ E →L[ℝ] E) r (ContinuousLinearMap.id ℝ E))) δv =
      Pi.single (M := fun _ ↦ E) r δv := by
    ext i; rw [ContinuousLinearMap.pi_apply]
    rcases eq_or_ne i r with rfl | hir
    · simp
    · simp [hir]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]
  rw [hsingle, ostrogradskyHamiltonianFDeriv_apply]
  have hsumP : (∑ k : Fin m, P k.castSucc (Pi.single (M := fun _ ↦ E) r δv k.succ)) =
      (if h : 0 < r.val then P ⟨r.val - 1, by omega⟩ else 0) δv := by
    cases r using Fin.cases with
    | zero =>
      rw [dite_eq_right (by simp), zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ ↦ E) (Fin.succ_ne_zero k), map_zero]
    | succ j =>
      rw [dite_eq_left (by simp [Fin.val_succ]), Finset.sum_eq_single j]
      · simp; rfl
      · exact fun k _ hkj ↦ by
          rw [Pi.single_eq_of_ne (M := fun _ ↦ E) ((Fin.succ_injective m).ne hkj), map_zero]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hsumL : (∑ i : Fin (m + 1),
      jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) i.castSucc
        (Pi.single (M := fun _ ↦ E) r δv i)) =
      jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) r.castSucc δv := by
    rw [Finset.sum_eq_single r]
    · simp
    · exact fun i _ hir ↦ by rw [Pi.single_eq_of_ne (M := fun _ ↦ E) hir, map_zero]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr
  rw [hsumP, hsumL]
  simp only [Pi.zero_apply, zero_apply, Finset.sum_const_zero, zero_add, sub_apply]

/-- `fderiv` evaluation of `Dynamics.hasFDerivAt_ostrogradskyHamiltonian_pos`. -/
theorem fderiv_ostrogradskyHamiltonian_pos (r : Fin (m + 1)) :
    fderiv ℝ (fun v : E ↦ ostrogradskyHamiltonian L A (Function.update Q r v, P)) (Q r) =
      (if h : 0 < r.val then P ⟨r.val - 1, by omega⟩ else 0) -
        jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) r.castSucc :=
  (hasFDerivAt_ostrogradskyHamiltonian_pos hL hA hinv r).fderiv

/-- Partial Fr\'echet derivative with respect to $Q_0$:
$\partial H_{\mathrm{Ostro}} / \partial Q_0 = -D_0 L(Q, A(Q, P_m))$. -/
theorem fderiv_ostrogradskyHamiltonian_pos_zero :
    fderiv ℝ (fun v : E ↦ ostrogradskyHamiltonian L A (Function.update Q 0 v, P)) (Q 0) =
      -jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) 0 := by
  rw [fderiv_ostrogradskyHamiltonian_pos hL hA hinv 0, dite_eq_right (by simp), zero_sub,
    Fin.castSucc_zero]

/-- Partial Fr\'echet derivative with respect to $Q_{k+1}$ ($0 \le k < m$):
$\partial H_{\mathrm{Ostro}} / \partial Q_{k+1} = P_k - D_{k+1} L(Q, A(Q, P_m))$. -/
theorem fderiv_ostrogradskyHamiltonian_pos_succ (k : Fin m) :
    fderiv ℝ (fun v : E ↦ ostrogradskyHamiltonian L A (Function.update Q k.succ v, P))
      (Q k.succ) =
      P k.castSucc - jetSlotDeriv L (Fin.snoc Q (A Q (P (Fin.last m)))) k.succ.castSucc := by
  rw [fderiv_ostrogradskyHamiltonian_pos hL hA hinv k.succ,
    dite_eq_left (by simp [Fin.val_succ])]; rfl

private lemma hasFDerivAt_ostrogradskyHamiltonian_mom_aux (r : Fin (m + 1)) :
    HasFDerivAt (fun ℓ : StrongDual ℝ E ↦ ostrogradskyHamiltonian L A (Q, Function.update P r ℓ))
      (ContinuousLinearMap.apply ℝ ℝ (nextSlot Q (A Q (P (Fin.last m))) r)) (P r) := by
  have hH : HasFDerivAt (ostrogradskyHamiltonian L A)
      (ostrogradskyHamiltonianFDeriv L A Q P) (Q, Function.update P r (P r)) := by
    rw [Function.update_eq_self]; exact hasFDerivAt_ostrogradskyHamiltonian hL hA hinv
  have hslice :=
    HasFDerivAt.prodMk (hasFDerivAt_const Q (P r)) (hasFDerivAt_update (𝕜 := ℝ) P (i := r) (P r))
  refine (hH.comp (P r) hslice).congr_fderiv (ContinuousLinearMap.ext fun δℓ ↦ ?_)
  have hsingle : (ContinuousLinearMap.pi
      (Pi.single (M := fun _ ↦ StrongDual ℝ E →L[ℝ] StrongDual ℝ E) r
        (ContinuousLinearMap.id ℝ (StrongDual ℝ E)))) δℓ =
      Pi.single (M := fun _ ↦ StrongDual ℝ E) r δℓ := by
    ext i; rw [ContinuousLinearMap.pi_apply]
    rcases eq_or_ne i r with rfl | hir
    · simp
    · simp [hir]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]
  rw [hsingle, ostrogradskyHamiltonianFDeriv_apply]
  simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero, sub_zero,
    ContinuousLinearMap.apply_apply]
  cases r using Fin.lastCases with
  | last =>
    rw [nextSlot_last, Pi.single_eq_same, Finset.sum_eq_zero, zero_add]
    exact fun k _ ↦ by
      rw [Pi.single_eq_of_ne (M := fun _ ↦ StrongDual ℝ E) (Fin.castSucc_ne_last k), zero_apply]
  | cast k =>
    rw [nextSlot_castSucc,
      Pi.single_eq_of_ne (M := fun _ ↦ StrongDual ℝ E) (Fin.castSucc_ne_last k).symm,
      zero_apply, add_zero, Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · exact fun k' _ hkk' ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ ↦ StrongDual ℝ E)
          ((Fin.castSucc_injective m).ne hkk'), zero_apply]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- Partial Fr\'echet derivative with respect to $P_k$ ($0 \le k < m$):
$\partial H_{\mathrm{Ostro}} / \partial P_k = Q_{k+1}$. -/
theorem hasFDerivAt_ostrogradskyHamiltonian_mom_castSucc (k : Fin m) :
    HasFDerivAt
      (fun ℓ : StrongDual ℝ E ↦ ostrogradskyHamiltonian L A (Q, Function.update P k.castSucc ℓ))
      (ContinuousLinearMap.apply ℝ ℝ (Q k.succ)) (P k.castSucc) := by
  simpa only [nextSlot_castSucc] using
    hasFDerivAt_ostrogradskyHamiltonian_mom_aux hL hA hinv k.castSucc

/-- `fderiv` evaluation of `Dynamics.hasFDerivAt_ostrogradskyHamiltonian_mom_castSucc`. -/
theorem fderiv_ostrogradskyHamiltonian_mom_castSucc (k : Fin m) :
    fderiv ℝ
      (fun ℓ : StrongDual ℝ E ↦ ostrogradskyHamiltonian L A (Q, Function.update P k.castSucc ℓ))
      (P k.castSucc) = ContinuousLinearMap.apply ℝ ℝ (Q k.succ) :=
  (hasFDerivAt_ostrogradskyHamiltonian_mom_castSucc hL hA hinv k).fderiv

/-- Partial Fr\'echet derivative with respect to the top momentum $P_m$:
$\partial H_{\mathrm{Ostro}} / \partial P_m = A(Q, P_m)$. -/
theorem hasFDerivAt_ostrogradskyHamiltonian_mom_last :
    HasFDerivAt
      (fun ℓ : StrongDual ℝ E ↦
        ostrogradskyHamiltonian L A (Q, Function.update P (Fin.last m) ℓ))
      (ContinuousLinearMap.apply ℝ ℝ (A Q (P (Fin.last m)))) (P (Fin.last m)) := by
  simpa only [nextSlot_last] using
    hasFDerivAt_ostrogradskyHamiltonian_mom_aux hL hA hinv (Fin.last m)

/-- `fderiv` evaluation of `Dynamics.hasFDerivAt_ostrogradskyHamiltonian_mom_last`. -/
theorem fderiv_ostrogradskyHamiltonian_mom_last :
    fderiv ℝ
      (fun ℓ : StrongDual ℝ E ↦
        ostrogradskyHamiltonian L A (Q, Function.update P (Fin.last m) ℓ))
      (P (Fin.last m)) = ContinuousLinearMap.apply ℝ ℝ (A Q (P (Fin.last m))) :=
  (hasFDerivAt_ostrogradskyHamiltonian_mom_last hL hA hinv).fderiv

end Pointwise

private lemma snoc_jetProlongation_eq {m : ℕ} (φ : ℝ → E) (t : ℝ) :
    Fin.snoc (jetProlongation m φ t) (iteratedDeriv (m + 1) φ t) =
      jetProlongation (m + 1) φ t := by
  ext i; cases i using Fin.lastCases with
  | last => simp [jetProlongation_apply]
  | cast r => simp [jetProlongation_apply]

/-- **Canonical Hamilton equivalence for higher-order Euler--Lagrange equations.**
Along a $C^{2(m+1)}$ curve $\phi \colon \mathbb{R} \to E$ whose Ostrogradsky lift
$(Q(t), P(t)) = (j^m\phi(t), P_0(t), \dots, P_m(t))$ satisfies
$A(Q(t), P_m(t)) = \phi^{(m+1)}(t)$ in the chart domain, $\mathcal{E}_{m+1}(L)(\phi)(t) = 0$
holds if and only if $(Q, P)$ solves Hamilton's canonical equations for
`Dynamics.ostrogradskyHamiltonian L A` at $t$. -/
theorem higherEulerLagrange_eq_zero_iff_ostrogradsky_hamilton_eqs {m : ℕ}
    {L : (Fin (m + 2) → E) → ℝ}
    {A : (Fin (m + 1) → E) → StrongDual ℝ E → E} {φ : ℝ → E} {t : ℝ}
    (hL : ContDiffAt ℝ (m + 2) L (jetProlongation (m + 1) φ t))
    (hφ : ContDiffAt ℝ (2 * (m + 1)) φ t)
    (hA : DifferentiableAt ℝ (Function.uncurry A)
      (jetProlongation m φ t, ostrogradskyMomentum L φ (Fin.last m) t))
    (hinv : ∀ᶠ p in 𝓝 (jetProlongation m φ t, ostrogradskyMomentum L φ (Fin.last m) t),
      jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m + 1)) = p.2)
    (hA_eq : A (jetProlongation m φ t) (ostrogradskyMomentum L φ (Fin.last m) t) =
      iteratedDeriv (m + 1) φ t) :
    higherEulerLagrange L φ t = 0 ↔
      (∀ r : Fin (m + 1),
        ∃ v : E, HasDerivAt (fun s ↦ jetProlongation m φ s r) v t ∧
          fderiv ℝ (fun ℓ : StrongDual ℝ E ↦
            ostrogradskyHamiltonian L A (jetProlongation m φ t,
              Function.update (fun k ↦ ostrogradskyMomentum L φ k t) r ℓ))
            (ostrogradskyMomentum L φ r t) = ContinuousLinearMap.apply ℝ ℝ v) ∧
      (∀ r : Fin (m + 1),
        HasDerivAt (fun s ↦ ostrogradskyMomentum L φ r s)
          (-fderiv ℝ (fun v : E ↦
            ostrogradskyHamiltonian L A
              (Function.update (jetProlongation m φ t) r v,
                fun k ↦ ostrogradskyMomentum L φ k t))
            (jetProlongation m φ t r)) t) := by
  let Q : ℝ → Fin (m + 1) → E := jetProlongation m φ
  let P : ℝ → Fin (m + 1) → StrongDual ℝ E := fun s k ↦ ostrogradskyMomentum L φ k s
  have hsnoc : Fin.snoc (Q t) (A (Q t) (P t (Fin.last m))) = jetProlongation (m + 1) φ t := by
    dsimp only [Q, P]; rw [hA_eq, snoc_jetProlongation_eq]
  have hL_diff : DifferentiableAt ℝ L (Fin.snoc (Q t) (A (Q t) (P t (Fin.last m)))) := by
    rw [hsnoc]; exact hL.differentiableAt (by exact_mod_cast Nat.succ_ne_zero (m + 1))
  have hL_cd : ContDiffAt ℝ ((m + 1) + 1) L (jetProlongation (m + 1) φ t) := hL
  have hφ_nat : ContDiffAt ℝ (2 * (m + 1) : ℕ) φ t := by simpa using hφ
  constructor
  · intro hEL
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · refine ⟨iteratedDeriv (r.val + 1) φ t, ?_, ?_⟩
      · simpa only [Q, jetProlongation_apply] using
          hasDerivAt_iteratedDeriv_of_lt hφ_nat (k := r.val) (by omega)
      · rw [(hasFDerivAt_ostrogradskyHamiltonian_mom_aux hL_diff hA hinv r).fderiv]
        congr 1
        cases r using Fin.lastCases with
        | last => rw [nextSlot_last, Fin.val_last]; exact hA_eq
        | cast k => rw [nextSlot_castSucc]; simp [Q, jetProlongation_apply]
    · rw [fderiv_ostrogradskyHamiltonian_pos hL_diff hA hinv r, hsnoc]
      cases r using Fin.cases with
      | zero =>
        rw [dite_eq_right (by simp), zero_sub, neg_neg, Fin.castSucc_zero]
        simpa only [P, hEL, sub_zero] using
          hasDerivAt_ostrogradskyMomentum_zero (n := m + 1) hL_cd hφ
      | succ k =>
        rw [dite_eq_left (by simp [Fin.val_succ]), neg_sub]
        have hk : k.castSucc.val + 1 < m + 1 := by simp [Fin.val_castSucc]
        have hds := hasDerivAt_ostrogradskyMomentum_succ (n := m + 1) (k := k.castSucc) hk hL_cd hφ
        rw [show (⟨k.castSucc.val + 1, hk⟩ : Fin (m + 1)) = k.succ from
          Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ])] at hds
        exact hds
  · rintro ⟨_, hP⟩
    have hP0 := hP 0
    rw [fderiv_ostrogradskyHamiltonian_pos_zero hL_diff hA hinv, neg_neg, hsnoc] at hP0
    exact sub_eq_self.mp ((hasDerivAt_ostrogradskyMomentum_zero (n := m + 1) hL_cd hφ).unique hP0)

/-- **Energy conservation along solutions of Hamilton's equations.**
Along any curve $(Q, P) \colon \mathbb{R} \to E^{m+1} \times (E^*)^{m+1}$ solving Hamilton's
canonical equations for `Dynamics.ostrogradskyHamiltonian L A` at $t$, the Ostrogradsky
Hamiltonian $t \mapsto H_{\mathrm{Ostro}}(Q(t), P(t))$ has vanishing time derivative at $t$. -/
theorem hasDerivAt_ostrogradskyHamiltonian_eq_zero {m : ℕ}
    {L : (Fin (m + 2) → E) → ℝ}
    {A : (Fin (m + 1) → E) → StrongDual ℝ E → E}
    {Q : ℝ → Fin (m + 1) → E} {P : ℝ → Fin (m + 1) → StrongDual ℝ E} {t : ℝ}
    (hL : DifferentiableAt ℝ L (Fin.snoc (Q t) (A (Q t) (P t (Fin.last m)))))
    (hA : DifferentiableAt ℝ (Function.uncurry A) (Q t, P t (Fin.last m)))
    (hinv : ∀ᶠ p in 𝓝 (Q t, P t (Fin.last m)),
      jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m + 1)) = p.2)
    (hQ : ∀ r : Fin (m + 1),
      ∃ v : E, HasDerivAt (fun s ↦ Q s r) v t ∧
        fderiv ℝ (fun ℓ : StrongDual ℝ E ↦
          ostrogradskyHamiltonian L A (Q t, Function.update (P t) r ℓ)) (P t r) =
          ContinuousLinearMap.apply ℝ ℝ v)
    (hP : ∀ r : Fin (m + 1),
      HasDerivAt (fun s ↦ P s r)
        (-fderiv ℝ (fun v : E ↦
          ostrogradskyHamiltonian L A (Function.update (Q t) r v, P t)) (Q t r)) t) :
    HasDerivAt (fun s ↦ ostrogradskyHamiltonian L A (Q s, P s)) 0 t := by
  let w : Fin (m + 1) → E := nextSlot (Q t) (A (Q t) (P t (Fin.last m)))
  let vQ : Fin (m + 1) → E := fun r ↦ (hQ r).choose
  let vP : Fin (m + 1) → StrongDual ℝ E := fun r ↦
    -fderiv ℝ (fun v : E ↦ ostrogradskyHamiltonian L A (Function.update (Q t) r v, P t)) (Q t r)
  have hQ_deriv : HasDerivAt Q vQ t := hasDerivAt_pi.mpr fun r ↦ (hQ r).choose_spec.1
  have hP_deriv : HasDerivAt P vP t := hasDerivAt_pi.mpr hP
  have hcomp : HasDerivAt (fun s ↦ ostrogradskyHamiltonian L A (Q s, P s))
      (ostrogradskyHamiltonianFDeriv L A (Q t) (P t) (vQ, vP)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hasFDerivAt_ostrogradskyHamiltonian hL hA hinv).comp_hasDerivAt t (hQ_deriv.prodMk hP_deriv)
  refine hcomp.congr_deriv ?_
  rw [ostrogradskyHamiltonianFDeriv_apply]
  have hvQ_eval : ∀ (r : Fin (m + 1)) (ℓ : StrongDual ℝ E), ℓ (vQ r) = ℓ (w r) := fun r ℓ ↦ by
    have hfd := (hQ r).choose_spec.2.symm.trans
      (hasFDerivAt_ostrogradskyHamiltonian_mom_aux hL hA hinv r).fderiv
    exact DFunLike.congr_fun hfd ℓ
  have hvP_zero : vP 0 = jetSlotDeriv L (Fin.snoc (Q t) (A (Q t) (P t (Fin.last m)))) 0 := by
    simp only [vP, fderiv_ostrogradskyHamiltonian_pos_zero hL hA hinv, neg_neg]
  have hvP_succ : ∀ k : Fin m,
      vP k.succ = jetSlotDeriv L (Fin.snoc (Q t) (A (Q t) (P t (Fin.last m)))) k.succ.castSucc -
        P t k.castSucc := fun k ↦ by
    simp only [vP, fderiv_ostrogradskyHamiltonian_pos_succ hL hA hinv k, neg_sub]
  have hsum1 : (∑ k : Fin m, vP k.castSucc (Q t k.succ)) +
      vP (Fin.last m) (A (Q t) (P t (Fin.last m))) = ∑ r : Fin (m + 1), vP r (w r) := by
    rw [Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; rw [nextSlot_castSucc])
      (by dsimp only [w]; rw [nextSlot_last])
  have hsum2 : (∑ k : Fin m, P t k.castSucc (vQ k.succ)) =
      ∑ k : Fin m, P t k.castSucc (w k.succ) :=
    Finset.sum_congr rfl fun k _ ↦ hvQ_eval k.succ (P t k.castSucc)
  rw [hsum1, hsum2, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hvP_zero, hvP_succ, Fin.castSucc_zero, sub_apply]
  have htail :
      (∑ x : Fin m,
        (jetSlotDeriv L (Fin.snoc (Q t) (A (Q t) (P t (Fin.last m)))) x.succ.castSucc (w x.succ) -
          P t x.castSucc (w x.succ))) =
      (∑ x : Fin m,
        jetSlotDeriv L (Fin.snoc (Q t) (A (Q t) (P t (Fin.last m)))) x.succ.castSucc
          (vQ x.succ)) -
      (∑ x : Fin m, P t x.castSucc (w x.succ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hvQ_eval x.succ]
  rw [htail, hvQ_eval 0]; ring

end CanonicalEquivalence

/-! ### Ostrogradsky Instability Theorem and Parametric Inverse Function Theorem -/

section Instability

private lemma chartLift_props {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [Add β]
    {m' : ℕ} {W : Set ((Fin (m' + 2) → α) × β)} (hW : IsOpen W)
    {Q₀ : Fin (m' + 2) → α} {p_top : β} (hp₀ : (Q₀, p_top) ∈ W) :
    let Ω : Set ((Fin (m' + 2) → α) × (Fin (m' + 2) → β)) :=
      {z | (z.1, z.2 (Fin.last (m' + 1))) ∈ W}
    IsOpen Ω ∧
    (∀ P₀ : Fin (m' + 2) → β, P₀ (Fin.last (m' + 1)) = p_top → (Q₀, P₀) ∈ Ω) ∧
    (∀ z ∈ Ω, ∀ δ : β, (z.1, Function.update z.2 0 (z.2 0 + δ)) ∈ Ω) := by
  refine ⟨hW.preimage (continuous_fst.prodMk
      ((continuous_apply (Fin.last (m' + 1))).comp continuous_snd)),
    fun P₀ hP₀ ↦ ?_, fun z hz δ ↦ ?_⟩
  · change (Q₀, P₀ (Fin.last (m' + 1))) ∈ W; rw [hP₀]; exact hp₀
  · have hlast_ne : (Fin.last (m' + 1) : Fin (m' + 2)) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; simp [Fin.val_last] at hv
    change (z.1, Function.update z.2 0 (z.2 0 + δ) (Fin.last (m' + 1))) ∈ W
    rw [Function.update_of_ne hlast_ne]; exact hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Ostrogradsky instability on momentum-translation-invariant domains.**
For an $(m' + 2)$-nd order Lagrangian ($m = m' + 1 \ge 1$), if a phase-space subset
$U \subseteq E^{m+1} \times (E^*)^{m+1}$ is invariant under translations $P_0 \mapsto P_0 + \ell$
for all $\ell \in E^*$ and contains a state $(Q_0, P_0)$ with $(Q_0)_1 \neq 0$, then
`Dynamics.ostrogradskyHamiltonian L A` takes arbitrarily negative values on $U$ and is not
bounded below on $U$. -/
theorem ostrogradskyHamiltonian_not_bddBelow_of_translationInvariant {m' : ℕ}
    (L : (Fin ((m' + 1) + 2) → E) → ℝ)
    (A : (Fin (m' + 2) → E) → StrongDual ℝ E → E)
    {U : Set ((Fin (m' + 2) → E) × (Fin (m' + 2) → StrongDual ℝ E))}
    (hinv : ∀ z ∈ U, ∀ ℓ : StrongDual ℝ E, (z.1, Function.update z.2 0 (z.2 0 + ℓ)) ∈ U)
    {Q₀ : Fin (m' + 2) → E} {P₀ : Fin (m' + 2) → StrongDual ℝ E}
    (hz₀ : (Q₀, P₀) ∈ U) (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    (∀ B : ℝ, ∃ z ∈ U, ostrogradskyHamiltonian L A z < B) ∧
      ¬ BddBelow (ostrogradskyHamiltonian L A '' U) := by
  have hnorm_ne : ‖Q₀ ⟨1, by omega⟩‖ ≠ 0 := norm_ne_zero_iff.mpr hQ₁
  obtain ⟨g, _, hg_apply⟩ := exists_dual_vector ℝ (Q₀ ⟨1, by omega⟩) hnorm_ne
  have hunbdd : ∀ B : ℝ, ∃ z ∈ U, ostrogradskyHamiltonian L A z < B := by
    intro B
    let H₀ := ostrogradskyHamiltonian L A (Q₀, P₀)
    let s : ℝ := (|H₀ - B| + 1) / ‖Q₀ ⟨1, by omega⟩‖
    let ℓ : StrongDual ℝ E := (-s) • g
    refine ⟨(Q₀, Function.update P₀ 0 (P₀ 0 + ℓ)), hinv (Q₀, P₀) hz₀ ℓ, ?_⟩
    rw [ostrogradskyHamiltonian_update_zero L A (Q₀, P₀) ℓ]
    have hval : ℓ (Q₀ ⟨1, by omega⟩) = -(|H₀ - B| + 1) := by
      dsimp only [ℓ, s]
      rw [smul_apply, smul_eq_mul, hg_apply, neg_mul]
      exact congrArg Neg.neg (div_mul_cancel₀ _ hnorm_ne)
    rw [hval]
    have hle : H₀ - B ≤ |H₀ - B| := le_abs_self (H₀ - B)
    linarith
  refine ⟨hunbdd, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨z, hzU, hz_lt⟩ := hunbdd (B - 1)
  have hz_ge : B ≤ ostrogradskyHamiltonian L A z := hB (mem_image_of_mem _ hzU)
  linarith

private lemma contDiff_snoc_const {m : ℕ} (Q₀ : Fin (m + 1) → E) :
    ContDiff ℝ ⊤ (fun v : E ↦ (Fin.snoc Q₀ v : Fin (m + 2) → E)) := by
  rw [contDiff_pi]; intro i
  cases i using Fin.lastCases with
  | last => simpa [Function.id_def] using contDiff_id
  | cast k => simpa using contDiff_const

private noncomputable def blockTriangularEquiv {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D₁ : F →L[ℝ] H) (M : G ≃L[ℝ] H) : (F × G) ≃L[ℝ] (F × H) where
  toFun p := (p.1, D₁ p.1 + M p.2)
  map_add' p q := by ext <;> simp [add_add_add_comm]
  map_smul' c p := by ext <;> simp [smul_add]
  invFun q := (q.1, M.symm (q.2 - D₁ q.1))
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk ((D₁.continuous.comp continuous_fst).add
    (M.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk (M.symm.continuous.comp
    (continuous_snd.sub (D₁.continuous.comp continuous_fst)))

/-- **Parametric inverse function theorem for the highest-order Legendre map.**
Let `E` be a real Banach space (`[CompleteSpace E]`), $1 \le r$, and
$L \in C^{r+1}$ near $(Q_0, v_0)$. If the partial Fr\'echet derivative of
$v \mapsto D_{m+1} L(Q_0, v)$ at $v_0$ is a continuous linear equivalence
$M \colon E \simeq_L E^*$, then there exist an open neighborhood
$W \subseteq E^{m+1} \times E^*$ of $(Q_0, D_{m+1} L(Q_0, v_0))$ and a map
$A \colon E^{m+1} \to E^* \to E$ of class $C^r$ on $W$ such that
$D_{m+1} L(Q, A(Q, P_m)) = P_m$ for all $(Q, P_m) \in W$ and
$A(Q_0, D_{m+1} L(Q_0, v_0)) = v_0$. -/
theorem exists_local_ostrogradskyInverse_of_isInvertible [CompleteSpace E] {m r : ℕ}
    (hr : 1 ≤ r) {L : (Fin (m + 2) → E) → ℝ}
    {Q₀ : Fin (m + 1) → E} {v₀ : E}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (M : E ≃L[ℝ] StrongDual ℝ E)
    (hM : HasFDerivAt (fun v ↦ jetSlotDeriv L (Fin.snoc Q₀ v) (Fin.last (m + 1)))
      (M : E →L[ℝ] StrongDual ℝ E) v₀) :
    ∃ (W : Set ((Fin (m + 1) → E) × StrongDual ℝ E))
      (A : (Fin (m + 1) → E) → StrongDual ℝ E → E),
      IsOpen W ∧
      (Q₀, jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W, jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m + 1)) = p.2) ∧
      A Q₀ (jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) = v₀ := by
  let X := (Fin (m + 1) → E) × E
  let Y := (Fin (m + 1) → E) × StrongDual ℝ E
  let g : X → StrongDual ℝ E :=
    fun p ↦ jetSlotDeriv L (Fin.snoc p.1 p.2 : Fin (m + 2) → E) (Fin.last (m + 1))
  let Φ : X → Y := fun p ↦ (p.1, g p)
  have hsnoc_cd : ContDiff ℝ ⊤ (fun p : X ↦ (Fin.snoc p.1 p.2 : Fin (m + 2) → E)) := by
    rw [contDiff_pi]; intro i
    cases i using Fin.lastCases with
    | last => simpa using contDiff_snd (𝕜 := ℝ) (E := Fin (m + 1) → E) (F := E)
    | cast r =>
      have hfun : (fun x : X ↦ (Fin.snoc x.1 x.2 : Fin (m + 2) → E) r.castSucc) =
          (fun f : Fin (m + 1) → E ↦ f r) ∘ Prod.fst :=
        funext fun x ↦ by simp
      rw [hfun]
      exact (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ E) r).comp contDiff_fst
  have hg_cd : ContDiffAt ℝ r g (Q₀, v₀) :=
    (contDiffAt_jetSlotDeriv (m := r) (n := m + 1) hL (Fin.last (m + 1))).comp (Q₀, v₀)
      (hsnoc_cd.of_le le_top).contDiffAt
  have hΦ_cd : ContDiffAt ℝ r Φ (Q₀, v₀) := contDiffAt_fst.prodMk hg_cd
  have hg_diff : DifferentiableAt ℝ g (Q₀, v₀) :=
    hg_cd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0))
  let Dg : X →L[ℝ] StrongDual ℝ E := fderiv ℝ g (Q₀, v₀)
  let D₁ : (Fin (m + 1) → E) →L[ℝ] StrongDual ℝ E :=
    Dg.comp (ContinuousLinearMap.inl ℝ (Fin (m + 1) → E) E)
  have hDg_inr : Dg.comp (ContinuousLinearMap.inr ℝ (Fin (m + 1) → E) E) =
      (M : E →L[ℝ] StrongDual ℝ E) := by
    have hinr : HasFDerivAt (fun v : E ↦ (Q₀, v))
        (ContinuousLinearMap.inr ℝ (Fin (m + 1) → E) E) v₀ :=
      (hasFDerivAt_const Q₀ v₀).prodMk (hasFDerivAt_id v₀)
    exact (hg_diff.hasFDerivAt.comp v₀ hinr).unique hM
  let DΦ : X ≃L[ℝ] Y := blockTriangularEquiv D₁ M
  have hΦ_deriv : HasFDerivAt Φ (DΦ : X →L[ℝ] Y) (Q₀, v₀) := by
    have hfst : HasFDerivAt (fun p : X ↦ p.1)
        (ContinuousLinearMap.fst ℝ (Fin (m + 1) → E) E) (Q₀, v₀) := hasFDerivAt_fst
    exact (hfst.prodMk hg_diff.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun p ↦ by
      have hp : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero p.1).symm (zero_add p.2).symm
      have h2 : Dg (0, p.2) = M p.2 := DFunLike.congr_fun hDg_inr p.2
      refine Prod.ext rfl ?_
      change Dg p = Dg (p.1, 0) + M p.2
      conv_lhs => rw [hp, map_add, h2])
  have hr_ne : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  let e : OpenPartialHomeomorph X Y := hΦ_cd.toOpenPartialHomeomorph Φ hΦ_deriv hr_ne
  have hL_ev : ∀ᶠ j in 𝓝 (Fin.snoc Q₀ v₀), ContDiffAt ℝ (r + 1) L j := hL.eventually (by simp)
  have hΦ_ev : ∀ᶠ q in 𝓝 (Q₀, v₀), ContDiffAt ℝ r Φ q := by
    have hcont : ContinuousAt (fun q : X ↦ (Fin.snoc q.1 q.2 : Fin (m + 2) → E)) (Q₀, v₀) :=
      hsnoc_cd.continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds hL_ev] with q hq
    exact contDiffAt_fst.prodMk
      ((contDiffAt_jetSlotDeriv (m := r) (n := m + 1) hq (Fin.last (m + 1))).comp q
        (hsnoc_cd.of_le le_top).contDiffAt)
  have hinv_ev : ∀ᶠ q in 𝓝 (Q₀, v₀), ∃ eqv : X ≃L[ℝ] Y, ↑eqv = fderiv ℝ Φ q := by
    have hcont_df : ContinuousAt (fderiv ℝ Φ) (Q₀, v₀) :=
      (hΦ_cd.fderiv_right (m := 0) (by exact_mod_cast hr)).continuousAt
    have hnhds : range ((↑) : (X ≃L[ℝ] Y) → X →L[ℝ] Y) ∈ 𝓝 (fderiv ℝ Φ (Q₀, v₀)) := by
      rw [hΦ_deriv.fderiv]; exact DΦ.nhds
    exact hcont_df.preimage_mem_nhds hnhds
  obtain ⟨U₁, hU₁_sub, hU₁_open, hq₀_U₁⟩ := mem_nhds_iff.mp (hΦ_ev.and hinv_ev)
  let W : Set Y := e.target ∩ e.symm ⁻¹' U₁
  let A : (Fin (m + 1) → E) → StrongDual ℝ E → E := fun Q P_m ↦ (e.symm (Q, P_m)).2
  have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hU₁_open
  have hp₀_target : Φ (Q₀, v₀) ∈ e.target :=
    hΦ_cd.image_mem_toOpenPartialHomeomorph_target hΦ_deriv hr_ne
  have hsymm_p₀ : e.symm (Φ (Q₀, v₀)) = (Q₀, v₀) :=
    hΦ_cd.localInverse_apply_image hΦ_deriv hr_ne
  have hp₀_W : (Q₀, jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) ∈ W := by
    refine ⟨hp₀_target, ?_⟩
    change e.symm (Φ (Q₀, v₀)) ∈ U₁; rw [hsymm_p₀]; exact hq₀_U₁
  have hA_cd : ContDiffOn ℝ r (Function.uncurry A) W := by
    rw [hW_open.contDiffOn_iff]; intro p hp
    obtain ⟨hΦ_at, eqv, heqv⟩ := hU₁_sub hp.2
    have hderiv_at : HasFDerivAt Φ (eqv : X →L[ℝ] Y) (e.symm p) := by
      rw [heqv]; exact (hΦ_at.differentiableAt hr_ne).hasFDerivAt
    exact contDiffAt_snd.comp p (e.contDiffAt_symm hp.1 hderiv_at hΦ_at)
  refine ⟨W, A, hW_open, hp₀_W, hA_cd, fun p hp ↦ ?_, congrArg Prod.snd hsymm_p₀⟩
  have hright : Φ (e.symm p) = p := e.right_inv hp.1
  change jetSlotDeriv L (Fin.snoc p.1 (e.symm p).2 : Fin (m + 2) → E) (Fin.last (m + 1)) = p.2
  rw [← congrArg Prod.fst hright]
  exact congrArg Prod.snd hright

/-- **Local Ostrogradsky instability theorem.**
Under the hypotheses of `Dynamics.exists_local_ostrogradskyInverse_of_isInvertible` with
$m = m' + 1 \ge 1$ and $(Q_0)_1 \neq 0$, there exist an open set $W \subseteq E^{m+1} \times E^*$,
a $C^r$ local inverse $A$ on $W$, and an open phase-space neighborhood
$\Omega = \{(Q, P) \mid (Q, P_m) \in W\}$ containing every lift $(Q_0, P_0)$ with
$(P_0)_m = D_{m+1} L(Q_0, v_0)$ on which `Dynamics.ostrogradskyHamiltonian L A` is unbounded
from below. -/
theorem exists_local_ostrogradskyHamiltonian_not_bddBelow [CompleteSpace E] {m' r : ℕ}
    (hr : 1 ≤ r) {L : (Fin ((m' + 1) + 2) → E) → ℝ}
    {Q₀ : Fin (m' + 2) → E} {v₀ : E}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (M : E ≃L[ℝ] StrongDual ℝ E)
    (hM : HasFDerivAt (fun v ↦ jetSlotDeriv L (Fin.snoc Q₀ v) (Fin.last ((m' + 1) + 1)))
      (M : E →L[ℝ] StrongDual ℝ E) v₀)
    (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    ∃ (W : Set ((Fin (m' + 2) → E) × StrongDual ℝ E))
      (A : (Fin (m' + 2) → E) → StrongDual ℝ E → E),
      IsOpen W ∧
      (Q₀, jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W, jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last ((m' + 1) + 1)) = p.2) ∧
      A Q₀ (jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) = v₀ ∧
      let Ω : Set ((Fin (m' + 2) → E) × (Fin (m' + 2) → StrongDual ℝ E)) :=
        {z | (z.1, z.2 (Fin.last (m' + 1))) ∈ W}
      IsOpen Ω ∧
      (∀ P₀ : Fin (m' + 2) → StrongDual ℝ E,
        P₀ (Fin.last (m' + 1)) = jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1)) →
          (Q₀, P₀) ∈ Ω) ∧
      (∀ B : ℝ, ∃ z ∈ Ω, ostrogradskyHamiltonian L A z < B) ∧
      ¬ BddBelow (ostrogradskyHamiltonian L A '' Ω) := by
  obtain ⟨W, A, hW_open, hp₀_W, hA_cd, hA_inv, hA_base⟩ :=
    exists_local_ostrogradskyInverse_of_isInvertible hr hL M hM
  obtain ⟨hΩ_open, hΩ_mem, hΩ_inv⟩ := chartLift_props hW_open hp₀_W
  let P₀ : Fin (m' + 2) → StrongDual ℝ E :=
    Function.update 0 (Fin.last (m' + 1))
      (jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1)))
  obtain ⟨hunbdd, hnot_bdd⟩ := ostrogradskyHamiltonian_not_bddBelow_of_translationInvariant
    L A hΩ_inv (hΩ_mem P₀ (Function.update_self _ _ _)) hQ₁
  exact ⟨W, A, hW_open, hp₀_W, hA_cd, hA_inv, hA_base, hΩ_open, hΩ_mem, hunbdd, hnot_bdd⟩

/-! #### Multi-DOF Matrix Hessian Criterion on `Fin d → ℝ` -/

/-- The $d \times d$ highest-order kinetic Hessian matrix
$H_{ij}(Q, v) = \frac{\partial^2 L}{\partial v_i \partial v_j}(Q, v)$ for a higher-order
Lagrangian $L \colon (\mathrm{Fin}(m + 2) \to \mathbb{R}^d) \to \mathbb{R}$. -/
noncomputable def highestJetHessianMatrix {m d : ℕ}
    (L : (Fin (m + 2) → (Fin d → ℝ)) → ℝ)
    (Q : Fin (m + 1) → (Fin d → ℝ)) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ deriv (fun s : ℝ ↦
    jetSlotDeriv L (Fin.snoc Q (Function.update v j s)) (Fin.last (m + 1))
      (Pi.single i 1)) (v j)

/-- Unfolding `Dynamics.highestJetHessianMatrix`. -/
theorem highestJetHessianMatrix_def {m d : ℕ}
    (L : (Fin (m + 2) → (Fin d → ℝ)) → ℝ)
    (Q : Fin (m + 1) → (Fin d → ℝ)) (v : Fin d → ℝ) :
    highestJetHessianMatrix L Q v =
      fun i j ↦ deriv (fun s : ℝ ↦
        jetSlotDeriv L (Fin.snoc Q (Function.update v j s)) (Fin.last (m + 1))
          (Pi.single i 1)) (v j) :=
  (rfl)

/-- Entrywise evaluation formula for `Dynamics.highestJetHessianMatrix`. -/
@[simp, grind =]
theorem highestJetHessianMatrix_apply {m d : ℕ}
    (L : (Fin (m + 2) → (Fin d → ℝ)) → ℝ)
    (Q : Fin (m + 1) → (Fin d → ℝ)) (v : Fin d → ℝ) (i j : Fin d) :
    highestJetHessianMatrix L Q v i j =
      deriv (fun s : ℝ ↦
        jetSlotDeriv L (Fin.snoc Q (Function.update v j s)) (Fin.last (m + 1))
          (Pi.single i 1)) (v j) :=
  (rfl)

private noncomputable def toDualCLM {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] StrongDual ℝ (Fin d → ℝ) :=
  ∑ i : Fin d, ∑ j : Fin d,
    H i j • (ContinuousLinearMap.proj j).smulRight (ContinuousLinearMap.proj i)

private noncomputable def fromDualCLM {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    StrongDual ℝ (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin d ↦
    ∑ i : Fin d, B j i • ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

private lemma toDualCLM_apply {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (u w : Fin d → ℝ) :
    toDualCLM H u w = dotProduct (H.mulVec u) w := by
  simp only [toDualCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toDualCLM_single {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (i : Fin d) :
    toDualCLM H u (Pi.single i 1) = H.mulVec u i := by
  rw [toDualCLM_apply, dotProduct, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro x _ hxi; rw [Pi.single_eq_of_ne hxi, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma fromDualCLM_apply {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (ℓ : StrongDual ℝ (Fin d → ℝ)) :
    fromDualCLM B ℓ = B.mulVec (fun i ↦ ℓ (Pi.single i 1)) := by
  ext j; simp [fromDualCLM, Matrix.mulVec, dotProduct]

private noncomputable def matrixToDualEquiv {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (hdet : H.det ≠ 0) : (Fin d → ℝ) ≃L[ℝ] StrongDual ℝ (Fin d → ℝ) :=
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet
  { toFun := toDualCLM H, map_add' := (toDualCLM H).map_add,
    map_smul' := (toDualCLM H).map_smul, invFun := fromDualCLM H⁻¹
    left_inv := fun u ↦ by
      rw [fromDualCLM_apply, show (fun i ↦ toDualCLM H u (Pi.single i 1)) = H.mulVec u from
        funext (toDualCLM_single H u), Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hu,
        Matrix.one_mulVec]
    right_inv := fun ℓ ↦ by
      ext w
      rw [toDualCLM_apply, fromDualCLM_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hu,
        Matrix.one_mulVec]
      have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
        ext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
        · simp
        · exact fun i _ hir ↦ by simp [Pi.single_eq_of_ne hir.symm]
        · exact fun hr ↦ absurd (Finset.mem_univ r) hr
      conv_rhs => rw [hw, map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    continuous_toFun := (toDualCLM H).continuous
    continuous_invFun := (fromDualCLM H⁻¹).continuous }

private lemma hasFDerivAt_jetSlotDeriv_of_det_ne_zero {m d r : ℕ} (hr : 1 ≤ r)
    {L : (Fin (m + 2) → (Fin d → ℝ)) → ℝ}
    {Q₀ : Fin (m + 1) → (Fin d → ℝ)} {v₀ : Fin d → ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hdet : (highestJetHessianMatrix L Q₀ v₀).det ≠ 0) :
    HasFDerivAt (fun v ↦ jetSlotDeriv L (Fin.snoc Q₀ v) (Fin.last (m + 1)))
      ((matrixToDualEquiv (highestJetHessianMatrix L Q₀ v₀) hdet :
        (Fin d → ℝ) ≃L[ℝ] StrongDual ℝ (Fin d → ℝ)) :
        (Fin d → ℝ) →L[ℝ] StrongDual ℝ (Fin d → ℝ)) v₀ := by
  let F : (Fin d → ℝ) → StrongDual ℝ (Fin d → ℝ) :=
    fun v ↦ jetSlotDeriv L (Fin.snoc Q₀ v : Fin (m + 2) → (Fin d → ℝ)) (Fin.last (m + 1))
  have hF_diff : DifferentiableAt ℝ F v₀ :=
    ((contDiffAt_jetSlotDeriv (m := r) (n := m + 1) hL (Fin.last (m + 1))).comp v₀
      ((contDiff_snoc_const Q₀).of_le le_top).contDiffAt).differentiableAt
      (by exact_mod_cast (by omega : r ≠ 0))
  have hHeq : ∀ i j : Fin d,
      highestJetHessianMatrix L Q₀ v₀ i j = fderiv ℝ F v₀ (Pi.single j 1) (Pi.single i 1) := by
    intro i j
    have hupd : HasDerivAt (fun s : ℝ ↦ Function.update v₀ j s) (Pi.single j 1) (v₀ j) := by
      convert (hasFDerivAt_update v₀ (i := j) (v₀ j)).hasDerivAt using 1
      ext i
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    have hF' : HasFDerivAt F (fderiv ℝ F v₀) (Function.update v₀ j (v₀ j)) := by
      rw [Function.update_eq_self]; exact hF_diff.hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp_hasDerivAt
      (v₀ j) (hF'.comp_hasDerivAt (v₀ j) hupd)).deriv
  exact hF_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext
    fun w ↦ by
      have hu : u = ∑ j : Fin d, u j • Pi.single j (1 : ℝ) := by
        ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · exact fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk.symm]
        · exact fun hk ↦ absurd (Finset.mem_univ k) hk
      have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
        ext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · exact fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik.symm]
        · exact fun hk ↦ absurd (Finset.mem_univ k) hk
      have hM_eval : (matrixToDualEquiv (highestJetHessianMatrix L Q₀ v₀) hdet :
          (Fin d → ℝ) →L[ℝ] StrongDual ℝ (Fin d → ℝ)) u w =
          ∑ i : Fin d, ∑ j : Fin d, highestJetHessianMatrix L Q₀ v₀ i j * u j * w i := by
        change toDualCLM (highestJetHessianMatrix L Q₀ v₀) u w = _
        rw [toDualCLM_apply]
        simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
      rw [hM_eval]
      conv_lhs => rw [hu, map_sum]
      rw [sum_apply]
      conv_lhs =>
        arg 2; ext j
        rw [map_smul, smul_apply, smul_eq_mul, hw, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, hHeq i j]
      ring)

/-- **Matrix-Hessian local inverse theorem.** For a multi-degree-of-freedom Lagrangian
$L \colon (\mathrm{Fin}(m + 2) \to \mathbb{R}^d) \to \mathbb{R}$ of class $C^{r+1}$ ($1 \le r$)
near $(Q_0, v_0)$ whose highest-order kinetic Hessian matrix
$H_{ij} = \partial^2 L / (\partial v_i \partial v_j)(Q_0, v_0)$ satisfies $\det H \neq 0$, there
exist an open neighborhood $W$ of $(Q_0, D_{m+1} L(Q_0, v_0))$ and a $C^r$ local inverse $A$ on $W$
with $D_{m+1} L(Q, A(Q, P_m)) = P_m$ and $A(Q_0, D_{m+1} L(Q_0, v_0)) = v_0$. -/
theorem exists_local_ostrogradskyInverse_of_det_ne_zero {m d r : ℕ} (hr : 1 ≤ r)
    {L : (Fin (m + 2) → (Fin d → ℝ)) → ℝ}
    {Q₀ : Fin (m + 1) → (Fin d → ℝ)} {v₀ : Fin d → ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hdet : (highestJetHessianMatrix L Q₀ v₀).det ≠ 0) :
    ∃ (W : Set ((Fin (m + 1) → (Fin d → ℝ)) × StrongDual ℝ (Fin d → ℝ)))
      (A : (Fin (m + 1) → (Fin d → ℝ)) → StrongDual ℝ (Fin d → ℝ) → (Fin d → ℝ)),
      IsOpen W ∧
      (Q₀, jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W, jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m + 1)) = p.2) ∧
      A Q₀ (jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) = v₀ :=
  exists_local_ostrogradskyInverse_of_isInvertible hr hL
    (matrixToDualEquiv (highestJetHessianMatrix L Q₀ v₀) hdet)
    (hasFDerivAt_jetSlotDeriv_of_det_ne_zero hr hL hdet)

/-- **Multi-DOF Ostrogradsky instability theorem under non-degenerate highest-order Hessian.**
If $m = m' + 1 \ge 1$, $L \in C^{r+1}$ ($1 \le r$) near $(Q_0, v_0)$ with $(Q_0)_1 \neq 0$, and
$\det(\partial^2 L / \partial v_i \partial v_j)(Q_0, v_0) \neq 0$, then a local $C^r$ Ostrogradsky
Hamiltonian exists on an open neighborhood $\Omega$ of the lift of $(Q_0, v_0)$ and is unbounded
from below on $\Omega$. -/
theorem exists_local_ostrogradskyHamiltonian_not_bddBelow_of_det_ne_zero {m' d r : ℕ}
    (hr : 1 ≤ r) {L : (Fin ((m' + 1) + 2) → (Fin d → ℝ)) → ℝ}
    {Q₀ : Fin (m' + 2) → (Fin d → ℝ)} {v₀ : Fin d → ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hdet : (highestJetHessianMatrix L Q₀ v₀).det ≠ 0)
    (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    ∃ (W : Set ((Fin (m' + 2) → (Fin d → ℝ)) × StrongDual ℝ (Fin d → ℝ)))
      (A : (Fin (m' + 2) → (Fin d → ℝ)) → StrongDual ℝ (Fin d → ℝ) → (Fin d → ℝ)),
      IsOpen W ∧
      (Q₀, jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W,
        jetSlotDeriv L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last ((m' + 1) + 1)) = p.2) ∧
      A Q₀ (jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) = v₀ ∧
      let Ω : Set ((Fin (m' + 2) → (Fin d → ℝ)) ×
          (Fin (m' + 2) → StrongDual ℝ (Fin d → ℝ))) :=
        {z | (z.1, z.2 (Fin.last (m' + 1))) ∈ W}
      IsOpen Ω ∧
      (∀ P₀ : Fin (m' + 2) → StrongDual ℝ (Fin d → ℝ),
        P₀ (Fin.last (m' + 1)) =
          jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1)) →
          (Q₀, P₀) ∈ Ω) ∧
      (∀ B : ℝ, ∃ z ∈ Ω, ostrogradskyHamiltonian L A z < B) ∧
      ¬ BddBelow (ostrogradskyHamiltonian L A '' Ω) :=
  exists_local_ostrogradskyHamiltonian_not_bddBelow hr hL
    (matrixToDualEquiv (highestJetHessianMatrix L Q₀ v₀) hdet)
    (hasFDerivAt_jetSlotDeriv_of_det_ne_zero hr hL hdet) hQ₁

end Instability

/-! ### Scalar Specializations, Degenerate Bridge, and Concrete Quadratic Witness -/

section Scalar

/-- The scalar Ostrogradsky Hamiltonian on $\mathbb{R}^{m+1} \times \mathbb{R}^{m+1}$:
$H_{\mathrm{Ostro}}(Q, P) = \sum_{k=0}^{m-1} P_k Q_{k+1} + P_m A(Q, P_m) - L(Q, A(Q, P_m))$. -/
noncomputable def scalarOstrogradskyHamiltonian {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (A : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) : ℝ :=
  (∑ k : Fin m, z.2 k.castSucc * z.1 k.succ) +
    z.2 (Fin.last m) * A z.1 (z.2 (Fin.last m)) -
    L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m))))

/-- Unfolding `Dynamics.scalarOstrogradskyHamiltonian`. -/
theorem scalarOstrogradskyHamiltonian_def {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (A : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    scalarOstrogradskyHamiltonian L A z =
      (∑ k : Fin m, z.2 k.castSucc * z.1 k.succ) +
        z.2 (Fin.last m) * A z.1 (z.2 (Fin.last m)) -
        L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m)))) :=
  (rfl)

/-- Evaluation formula for `Dynamics.scalarOstrogradskyHamiltonian`. -/
@[simp, grind =]
theorem scalarOstrogradskyHamiltonian_apply {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (A : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (z : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    scalarOstrogradskyHamiltonian L A z =
      (∑ k : Fin m, z.2 k.castSucc * z.1 k.succ) +
        z.2 (Fin.last m) * A z.1 (z.2 (Fin.last m)) -
        L (Fin.snoc z.1 (A z.1 (z.2 (Fin.last m)))) :=
  (rfl)

/-- Identification of `Dynamics.ostrogradskyHamiltonian` over `E = ℝ` with
`Dynamics.scalarOstrogradskyHamiltonian`. -/
theorem ostrogradskyHamiltonian_real_eq_scalarOstrogradskyHamiltonian {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (A : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (Q P : Fin (m + 1) → ℝ) :
    ostrogradskyHamiltonian L (fun Q' ℓ ↦ A Q' (ℓ 1))
      (Q, fun k ↦ P k • ContinuousLinearMap.id ℝ ℝ) =
      scalarOstrogradskyHamiltonian L A (Q, P) := by
  simp only [ostrogradskyHamiltonian_apply, scalarOstrogradskyHamiltonian_apply,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- Scalar momentum-shift identity: translating $P_0 \mapsto P_0 + c$ adds $c \, Q_1$ to
`Dynamics.scalarOstrogradskyHamiltonian`. -/
theorem scalarOstrogradskyHamiltonian_update_zero {m' : ℕ}
    (L : (Fin ((m' + 1) + 2) → ℝ) → ℝ)
    (A : (Fin (m' + 2) → ℝ) → ℝ → ℝ)
    (z : (Fin (m' + 2) → ℝ) × (Fin (m' + 2) → ℝ)) (c : ℝ) :
    scalarOstrogradskyHamiltonian L A (z.1, Function.update z.2 0 (z.2 0 + c)) =
      scalarOstrogradskyHamiltonian L A z + c * z.1 ⟨1, by omega⟩ := by
  have h1 := ostrogradskyHamiltonian_real_eq_scalarOstrogradskyHamiltonian L A z.1
    (Function.update z.2 0 (z.2 0 + c))
  have h2 := ostrogradskyHamiltonian_real_eq_scalarOstrogradskyHamiltonian L A z.1 z.2
  have hupd : (fun k : Fin (m' + 2) ↦
      Function.update z.2 0 (z.2 0 + c) k • ContinuousLinearMap.id ℝ ℝ) =
      Function.update (fun k ↦ z.2 k • ContinuousLinearMap.id ℝ ℝ) 0
        ((fun k ↦ z.2 k • ContinuousLinearMap.id ℝ ℝ) 0 + (c • ContinuousLinearMap.id ℝ ℝ)) := by
    ext k; rcases eq_or_ne k 0 with rfl | hk
    · simp [add_smul]
    · simp [hk]
  have hsh := ostrogradskyHamiltonian_update_zero L (fun Q' ℓ ↦ A Q' (ℓ 1))
    (z.1, fun k ↦ z.2 k • ContinuousLinearMap.id ℝ ℝ) (c • ContinuousLinearMap.id ℝ ℝ)
  rw [← h1, ← h2, hupd, hsh]
  simp

private lemma scalarOstrogradskyHamiltonian_not_bddBelow_aux {m' : ℕ}
    (L : (Fin ((m' + 1) + 2) → ℝ) → ℝ)
    (A : (Fin (m' + 2) → ℝ) → ℝ → ℝ)
    {U : Set ((Fin (m' + 2) → ℝ) × (Fin (m' + 2) → ℝ))}
    (hinv : ∀ z ∈ U, ∀ c : ℝ, (z.1, Function.update z.2 0 (z.2 0 + c)) ∈ U)
    {Q₀ P₀ : Fin (m' + 2) → ℝ} (hz₀ : (Q₀, P₀) ∈ U) (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    (∀ B : ℝ, ∃ z ∈ U, scalarOstrogradskyHamiltonian L A z < B) ∧
      ¬ BddBelow (scalarOstrogradskyHamiltonian L A '' U) := by
  have hunbdd : ∀ B : ℝ, ∃ z ∈ U, scalarOstrogradskyHamiltonian L A z < B := by
    intro B
    let H₀ := scalarOstrogradskyHamiltonian L A (Q₀, P₀)
    let c : ℝ := (B - H₀ - 1) / Q₀ ⟨1, by omega⟩
    refine ⟨(Q₀, Function.update P₀ 0 (P₀ 0 + c)), hinv (Q₀, P₀) hz₀ c, ?_⟩
    rw [scalarOstrogradskyHamiltonian_update_zero L A (Q₀, P₀) c]
    have hmul : c * Q₀ ⟨1, by omega⟩ = B - H₀ - 1 := div_mul_cancel₀ _ hQ₁
    dsimp only [H₀] at hmul ⊢
    linarith
  refine ⟨hunbdd, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨z, hzU, hz_lt⟩ := hunbdd (B - 1)
  have hz_ge : B ≤ scalarOstrogradskyHamiltonian L A z := hB (mem_image_of_mem _ hzU)
  linarith

/-- Scalar parametric inverse function theorem: when $L \in C^{r+1}$ ($1 \le r$) near
$(Q_0, v_0)$ and $\partial^2 L / \partial v^2(Q_0, v_0) \neq 0$, there exist an open
neighborhood $W \subseteq \mathbb{R}^{m+1} \times \mathbb{R}$ of
$(Q_0, \partial_{m+1} L(Q_0, v_0))$ and a $C^r$ local inverse $A$ on $W$. -/
theorem exists_local_scalarOstrogradskyInverse_of_deriv_ne_zero {m r : ℕ} (hr : 1 ≤ r)
    {L : (Fin (m + 2) → ℝ) → ℝ} {Q₀ : Fin (m + 1) → ℝ} {v₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hderiv : deriv (fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v) (Fin.last (m + 1))) v₀ ≠ 0) :
    ∃ (W : Set ((Fin (m + 1) → ℝ) × ℝ)) (A : (Fin (m + 1) → ℝ) → ℝ → ℝ),
      IsOpen W ∧
      (Q₀, scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W, scalarJetPartial L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last (m + 1)) = p.2) ∧
      A Q₀ (scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) = v₀ := by
  let c : ℝ := deriv (fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v) (Fin.last (m + 1))) v₀
  let toDual : ℝ ≃L[ℝ] StrongDual ℝ ℝ :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toContinuousLinearEquiv
  have hjet_cd : ContDiffAt ℝ r
      (fun v : ℝ ↦ jetSlotDeriv L (Fin.snoc Q₀ v) (Fin.last (m + 1))) v₀ :=
    (contDiffAt_jetSlotDeriv (m := r) (n := m + 1) hL (Fin.last (m + 1))).comp v₀
      ((contDiff_snoc_const Q₀).of_le le_top).contDiffAt
  have hpart_eq : (fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v) (Fin.last (m + 1))) =
      toDual.symm ∘
        fun v : ℝ ↦ jetSlotDeriv L (Fin.snoc Q₀ v) (Fin.last (m + 1)) :=
    funext fun v ↦ (jetSlotDeriv_real_apply_one L (Fin.snoc Q₀ v) (Fin.last (m + 1))).symm
  have hpart_diff : DifferentiableAt ℝ
      (fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v) (Fin.last (m + 1))) v₀ := by
    rw [hpart_eq]
    exact toDual.symm.differentiableAt.comp v₀
      (hjet_cd.differentiableAt (by exact_mod_cast (by omega : r ≠ 0)))
  let scale : ℝ ≃L[ℝ] ℝ :=
    { toFun := (c * ·), invFun := (c⁻¹ * ·),
      left_inv := fun x ↦ inv_mul_cancel_left₀ hderiv x,
      right_inv := fun x ↦ mul_inv_cancel_left₀ hderiv x,
      map_add' := mul_add c, map_smul' := fun a x ↦ by dsimp; ring,
      continuous_toFun := continuous_const.mul continuous_id,
      continuous_invFun := continuous_const.mul continuous_id }
  let M : ℝ ≃L[ℝ] StrongDual ℝ ℝ := scale.trans toDual
  have hsymm_eq : ∀ p : ℝ, toDual p = p • ContinuousLinearMap.id ℝ ℝ := fun p ↦
    ContinuousLinearMap.ext fun y ↦ by simp [toDual, mul_comm]
  have hsymm_part : ∀ j : Fin (m + 2) → ℝ,
      toDual (scalarJetPartial L j (Fin.last (m + 1))) =
        jetSlotDeriv L j (Fin.last (m + 1)) := fun j ↦ by
    rw [← jetSlotDeriv_real_apply_one]
    exact toDual.apply_symm_apply (jetSlotDeriv L j (Fin.last (m + 1)))
  have hM : HasFDerivAt (fun v : ℝ ↦ jetSlotDeriv L (Fin.snoc Q₀ v) (Fin.last (m + 1)))
      (M : ℝ →L[ℝ] StrongDual ℝ ℝ) v₀ := by
    have hcomp := (toDual.hasFDerivAt.comp_hasDerivAt v₀ hpart_diff.hasDerivAt).hasFDerivAt
    have hfun_eq : (⇑toDual ∘
        fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v) (Fin.last (m + 1))) =
        fun v : ℝ ↦ jetSlotDeriv L (Fin.snoc Q₀ v) (Fin.last (m + 1)) :=
      funext fun v ↦ hsymm_part (Fin.snoc Q₀ v)
    rw [hfun_eq] at hcomp
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by
      change x • toDual c = toDual (c * x)
      rw [← map_smul, smul_eq_mul, mul_comm])
  obtain ⟨W_d, A_d, hWd_open, hp₀_Wd, hAd_cd, hAd_inv, hAd_base⟩ :=
    exists_local_ostrogradskyInverse_of_isInvertible hr hL M hM
  let lift : (Fin (m + 1) → ℝ) × ℝ → (Fin (m + 1) → ℝ) × StrongDual ℝ ℝ :=
    fun p ↦ (p.1, toDual p.2)
  have hlift_cd : ContDiff ℝ ⊤ lift :=
    contDiff_fst.prodMk (toDual.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  let W : Set ((Fin (m + 1) → ℝ) × ℝ) := lift ⁻¹' W_d
  let A : (Fin (m + 1) → ℝ) → ℝ → ℝ := fun Q p ↦ A_d Q (toDual p)
  have hp₀_eq : lift (Q₀, scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) =
      (Q₀, jetSlotDeriv L (Fin.snoc Q₀ v₀) (Fin.last (m + 1))) :=
    Prod.ext rfl (hsymm_part (Fin.snoc Q₀ v₀))
  refine ⟨W, A, hWd_open.preimage hlift_cd.continuous, ?_,
    hAd_cd.comp (hlift_cd.of_le le_top).contDiffOn (mapsTo_preimage lift W_d),
    fun p hp ↦ ?_, ?_⟩
  · change lift _ ∈ W_d; rw [hp₀_eq]; exact hp₀_Wd
  · rw [← jetSlotDeriv_real_apply_one]
    have hinv_p := congrArg (fun ℓ : StrongDual ℝ ℝ ↦ ℓ 1) (hAd_inv (lift p) hp)
    simpa [lift, A, hsymm_eq] using hinv_p
  · change A_d Q₀ (toDual (scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last (m + 1)))) = v₀
    rw [hsymm_part]
    exact hAd_base

/-- **Scalar local Ostrogradsky instability theorem.**
For $m = m' + 1 \ge 1$, if $L \in C^{r+1}$ ($1 \le r$) near $(Q_0, v_0)$ with $(Q_0)_1 \neq 0$
and $\partial^2 L / \partial v^2(Q_0, v_0) \neq 0$, then a local $C^r$ scalar Ostrogradsky
Hamiltonian exists on an open neighborhood
$\Omega \subseteq \mathbb{R}^{m+2} \times \mathbb{R}^{m+2}$ containing every lift $(Q_0, P_0)$
with $(P_0)_m = \partial_{m+1} L(Q_0, v_0)$ and is unbounded from below on $\Omega$. -/
theorem exists_local_scalarOstrogradskyHamiltonian_not_bddBelow {m' r : ℕ} (hr : 1 ≤ r)
    {L : (Fin ((m' + 1) + 2) → ℝ) → ℝ} {Q₀ : Fin (m' + 2) → ℝ} {v₀ : ℝ}
    (hL : ContDiffAt ℝ (r + 1) L (Fin.snoc Q₀ v₀))
    (hderiv : deriv (fun v : ℝ ↦ scalarJetPartial L (Fin.snoc Q₀ v)
      (Fin.last ((m' + 1) + 1))) v₀ ≠ 0)
    (hQ₁ : Q₀ ⟨1, by omega⟩ ≠ 0) :
    ∃ (W : Set ((Fin (m' + 2) → ℝ) × ℝ)) (A : (Fin (m' + 2) → ℝ) → ℝ → ℝ),
      IsOpen W ∧
      (Q₀, scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) ∈ W ∧
      ContDiffOn ℝ r (Function.uncurry A) W ∧
      (∀ p ∈ W,
        scalarJetPartial L (Fin.snoc p.1 (A p.1 p.2)) (Fin.last ((m' + 1) + 1)) = p.2) ∧
      A Q₀ (scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1))) = v₀ ∧
      let Ω : Set ((Fin (m' + 2) → ℝ) × (Fin (m' + 2) → ℝ)) :=
        {z | (z.1, z.2 (Fin.last (m' + 1))) ∈ W}
      IsOpen Ω ∧
      (∀ P₀ : Fin (m' + 2) → ℝ,
        P₀ (Fin.last (m' + 1)) =
          scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1)) →
          (Q₀, P₀) ∈ Ω) ∧
      (∀ B : ℝ, ∃ z ∈ Ω, scalarOstrogradskyHamiltonian L A z < B) ∧
      ¬ BddBelow (scalarOstrogradskyHamiltonian L A '' Ω) := by
  obtain ⟨W, A, hW_open, hp₀_W, hA_cd, hA_inv, hA_base⟩ :=
    exists_local_scalarOstrogradskyInverse_of_deriv_ne_zero hr hL hderiv
  obtain ⟨hΩ_open, hΩ_mem, hΩ_inv⟩ := chartLift_props hW_open hp₀_W
  let P₀ : Fin (m' + 2) → ℝ :=
    Function.update 0 (Fin.last (m' + 1))
      (scalarJetPartial L (Fin.snoc Q₀ v₀) (Fin.last ((m' + 1) + 1)))
  obtain ⟨hunbdd, hnot_bdd⟩ := scalarOstrogradskyHamiltonian_not_bddBelow_aux
    L A hΩ_inv (hΩ_mem P₀ (Function.update_self _ _ _)) hQ₁
  exact ⟨W, A, hW_open, hp₀_W, hA_cd, hA_inv, hA_base, hΩ_open, hΩ_mem, hunbdd, hnot_bdd⟩

/-- Bridge to first-order degenerate Lagrangian mechanics (`Dynamics.canonicalMomenta`): for a
first-order scalar Lagrangian ($m = 0$), the canonical momentum of $(q, v) \mapsto L(q_0, v_0)$
coincides with $\partial_1 L(q_0, v_0)$ and `Dynamics.scalarOstrogradskyHamiltonian` reduces to
the standard Legendre transform $p_0 A(q, p_0) - L(q_0, A(q, p_0))$. -/
theorem scalarOstrogradskyHamiltonian_zero_eq_legendre (L : (Fin 2 → ℝ) → ℝ)
    (A : (Fin 1 → ℝ) → ℝ → ℝ) (q p : Fin 1 → ℝ) :
    canonicalMomenta (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ L (Fin.snoc w.1 (w.2 0)))
        (q, fun _ ↦ A q (p 0)) 0 =
      scalarJetPartial L (Fin.snoc q (A q (p 0))) (Fin.last 1) ∧
    scalarOstrogradskyHamiltonian L A (q, p) =
      dotProduct p (fun _ ↦ A q (p 0)) - L (Fin.snoc q (A q (p 0))) := by
  refine ⟨?_, ?_⟩
  · rw [canonicalMomenta_apply, coordVelPartial_apply, scalarJetPartial_apply]
    have hfun : (fun s : ℝ ↦ L (Fin.snoc q (Function.update (fun _ : Fin 1 ↦ A q (p 0)) 0 s 0))) =
        fun s : ℝ ↦ L (Function.update (Fin.snoc q (A q (p 0))) (Fin.last 1) s) := by
      ext s; congr 1; ext i
      cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last, Function.update_self, Function.update_self]
      | cast r => fin_cases r; simp
    have hval : (Fin.snoc q (A q (p 0)) : Fin 2 → ℝ) (Fin.last 1) = A q (p 0) :=
      Fin.snoc_last _ _
    rw [hfun, hval]
  · simp [scalarOstrogradskyHamiltonian_apply, dotProduct]

/-! #### Concrete Quadratic Second-Order Benchmark Witness -/

/-- Benchmark second-order Lagrangian $L(q, \dot{q}, \ddot{q}) = \frac{1}{2} \ddot{q}^2$ on
`Fin 3 → ℝ`. -/
noncomputable def quadraticSecondOrderLagrangian (j : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (j 2) ^ 2

/-- Unfolding `Dynamics.quadraticSecondOrderLagrangian`. -/
theorem quadraticSecondOrderLagrangian_def (j : Fin 3 → ℝ) :
    quadraticSecondOrderLagrangian j = (1 / 2 : ℝ) * (j 2) ^ 2 :=
  (rfl)

/-- Evaluation formula for `Dynamics.quadraticSecondOrderLagrangian`. -/
@[simp, grind =]
theorem quadraticSecondOrderLagrangian_apply (j : Fin 3 → ℝ) :
    quadraticSecondOrderLagrangian j = (1 / 2 : ℝ) * (j 2) ^ 2 :=
  (rfl)

/-- Global inverse $A(Q, p) = p$ for the top-order derivative $\partial_2 L(Q, v) = v$ of
`Dynamics.quadraticSecondOrderLagrangian`. -/
def quadraticSecondOrderInverse (_ : Fin 2 → ℝ) (p : ℝ) : ℝ := p

/-- Unfolding `Dynamics.quadraticSecondOrderInverse`. -/
theorem quadraticSecondOrderInverse_def (Q : Fin 2 → ℝ) (p : ℝ) :
    quadraticSecondOrderInverse Q p = p :=
  (rfl)

/-- Evaluation formula for `Dynamics.quadraticSecondOrderInverse`. -/
@[simp, grind =]
theorem quadraticSecondOrderInverse_apply (Q : Fin 2 → ℝ) (p : ℝ) :
    quadraticSecondOrderInverse Q p = p :=
  (rfl)

/-- Top-order jet partial derivative $\partial_2 L(j) = j_2$ for
`Dynamics.quadraticSecondOrderLagrangian`. -/
theorem scalarJetPartial_quadraticSecondOrderLagrangian_last (j : Fin 3 → ℝ) :
    scalarJetPartial quadraticSecondOrderLagrangian j (Fin.last 2) = j 2 := by
  rw [scalarJetPartial_apply]
  have hfun : (fun v : ℝ ↦ quadraticSecondOrderLagrangian (Function.update j (Fin.last 2) v)) =
      fun v : ℝ ↦ (1 / 2 : ℝ) * (v * v) := by
    ext v; simp only [quadraticSecondOrderLagrangian_apply]
    have h2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [h2, Function.update_self]; ring
  rw [hfun]
  have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (v * v)) ((1 / 2 : ℝ) * (1 * j 2 + j 2 * 1))
      (j (Fin.last 2)) :=
    ((hasDerivAt_id (j (Fin.last 2))).fun_mul (hasDerivAt_id (j (Fin.last 2)))).const_mul (1 / 2)
  rw [hd.deriv]
  change (1 / 2 : ℝ) * (1 * j 2 + j 2 * 1) = j 2
  ring

/-- Global invertibility of the top-order Legendre map for
`Dynamics.quadraticSecondOrderLagrangian`: $\partial_2 L(Q, A(Q, p)) = p$,
$A(Q, \partial_2 L(Q, v)) = v$, and $\partial^2 L / \partial v^2 = 1 \neq 0$ everywhere. -/
theorem quadraticSecondOrder_global_inverse (Q : Fin 2 → ℝ) (p v : ℝ) :
    scalarJetPartial quadraticSecondOrderLagrangian
        (Fin.snoc Q (quadraticSecondOrderInverse Q p)) (Fin.last 2) = p ∧
      quadraticSecondOrderInverse Q
        (scalarJetPartial quadraticSecondOrderLagrangian (Fin.snoc Q v) (Fin.last 2)) = v ∧
      deriv (fun u : ℝ ↦ scalarJetPartial quadraticSecondOrderLagrangian
        (Fin.snoc Q u) (Fin.last 2)) v = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [scalarJetPartial_quadraticSecondOrderLagrangian_last]; rfl
  · rw [quadraticSecondOrderInverse_apply, scalarJetPartial_quadraticSecondOrderLagrangian_last]
    rfl
  · have hfun : (fun u : ℝ ↦ scalarJetPartial quadraticSecondOrderLagrangian
        (Fin.snoc Q u) (Fin.last 2)) = id := by
      ext u; rw [scalarJetPartial_quadraticSecondOrderLagrangian_last]; rfl
    rw [hfun, deriv_id]

/-- Explicit closed form $H_{\mathrm{Ostro}}(Q, P) = P_0 Q_1 + \frac{1}{2} P_1^2$ of the
Ostrogradsky Hamiltonian for `Dynamics.quadraticSecondOrderLagrangian`. -/
theorem scalarOstrogradskyHamiltonian_quadraticSecondOrder
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    scalarOstrogradskyHamiltonian quadraticSecondOrderLagrangian
        quadraticSecondOrderInverse z =
      z.2 0 * z.1 1 + (1 / 2 : ℝ) * (z.2 1) ^ 2 := by
  simp only [scalarOstrogradskyHamiltonian_apply, Fin.sum_univ_one, Fin.castSucc_zero,
    Fin.succ_zero_eq_one, quadraticSecondOrderInverse_apply, quadraticSecondOrderLagrangian_apply]
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  have hsnoc : (Fin.snoc z.1 (z.2 1) : Fin 3 → ℝ) 2 = z.2 1 := rfl
  rw [hlast, hsnoc]
  ring

/-- Global Ostrogradsky instability of the benchmark quadratic second-order Hamiltonian:
$H_{\mathrm{Ostro}}(Q, P) = P_0 Q_1 + \frac{1}{2} P_1^2$ is unbounded from below on
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem scalarOstrogradskyHamiltonian_quadraticSecondOrder_not_bddBelow :
    (∀ B : ℝ, ∃ z : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      scalarOstrogradskyHamiltonian quadraticSecondOrderLagrangian
        quadraticSecondOrderInverse z < B) ∧
    ¬ BddBelow (Set.range (scalarOstrogradskyHamiltonian quadraticSecondOrderLagrangian
      quadraticSecondOrderInverse)) := by
  obtain ⟨hunbdd, hnot_bdd⟩ := scalarOstrogradskyHamiltonian_not_bddBelow_aux
    (m' := 0) quadraticSecondOrderLagrangian quadraticSecondOrderInverse
    (U := Set.univ) (fun _ _ _ ↦ trivial)
    (Q₀ := ![0, 1]) (P₀ := 0) trivial (by norm_num)
  refine ⟨fun B ↦ ?_, fun hbdd ↦ hnot_bdd ?_⟩
  · obtain ⟨z, _, hzB⟩ := hunbdd B
    exact ⟨z, hzB⟩
  · simpa only [Set.image_univ] using hbdd

end Scalar

end Dynamics
