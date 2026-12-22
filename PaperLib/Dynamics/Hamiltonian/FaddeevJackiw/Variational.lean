module

public import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# First-Order Faddeev–Jackiw Variational Systems and Symplectic Matrices

Variational and differential-algebraic theory under standard Lean axioms for finite-dimensional
second-order Lagrangians, first-order Faddeev–Jackiw Lagrangians on `Fin n → ℝ`, exterior-curl
symplectic two-form matrices, Hamilton's principle of stationary action, symplectic potential
conservation, and regular versus singular planar velocity Hessians.

## Main declarations

- **Second-order Legendre pairing & velocity Hessian**:
  `Dynamics.linearLegendreMap_snd_apply_eq_dotProduct_lagrangianMomentum`,
  `Dynamics.velocityHessianMatrix_transpose_of_contDiffAt`,
  `Dynamics.lagrangianMomentum_faddeevJackiwLagrangian`,
  `Dynamics.velocityHessianMatrix_faddeevJackiwLagrangian`,
  `Dynamics.isSingularLagrangian_faddeevJackiwLagrangian`.
- **Jacobian representation, skew-symmetry & Bianchi closure**:
  `Dynamics.faddeevJackiwMatrix_eq_transpose_sub_coordJacobianMatrix`,
  `Dynamics.faddeevJackiwMatrix_transpose`, `Dynamics.faddeevJackiwMatrix_diag`,
  `Dynamics.isSkewSymmetricOperatorField_faddeevJackiwMatrix`,
  `Dynamics.faddeevJackiwMatrix_cyclic_partialDeriv_eq_zero`.
- **Variational principle, Euler–Lagrange equivalence & energy conservation**:
  `Dynamics.fderiv_faddeevJackiwLagrangian_vel`,
  `Dynamics.fderiv_faddeevJackiwLagrangian_pos`,
  `Dynamics.eulerLagrange_faddeevJackiwLagrangian_iff`,
  `Dynamics.isActionStationary_faddeevJackiwLagrangian_iff`,
  `Dynamics.hasDerivAt_potential_eq_zero_of_faddeevJackiw`,
  `Dynamics.potential_eq_of_faddeevJackiw`.
- **Regular vs. singular second-order Lagrangian witnesses**:
  `Dynamics.planarKineticLagrangian`, `Dynamics.not_isSingularLagrangian_planarKineticLagrangian`,
  `Dynamics.coupledVelocityLagrangian`, `Dynamics.isSingularLagrangian_coupledVelocityLagrangian`.

## References

* Jorge Mauricio Paulin Fuentes, Carlos Manuel López Arellano, Jaime Manuel Cabrera, *Singular
  Lagrangians and the Faddeev-Jackiw Formalism in Classical Mechanics*, arXiv:2311.09407 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Dynamics

namespace Dynamics

/-! ### 1. Second-order Legendre pairing and velocity Hessian symmetry -/

section SecondOrder

variable {d : ℕ}

/-- The dual-space momentum component of `TauCeti.linearLegendreMap L (q, v)` evaluated on a
velocity vector `w : Fin d → ℝ` equals the standard dot product with
`lagrangianMomentum L q v`. -/
theorem linearLegendreMap_snd_apply_eq_dotProduct_lagrangianMomentum
    (L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) (q v w : Fin d → ℝ) :
    (TauCeti.linearLegendreMap L (q, v)).2 w = dotProduct (lagrangianMomentum L q v) w := by
  rw [TauCeti.linearLegendreMap_snd, fderiv_apply_eq_dotProduct_grad, ← lagrangianMomentum_def]

/-- Clairaut–Schwarz symmetry of the coordinate velocity Hessian matrix: if `u ↦ L (q, u)` is
`C^2` at `v`, then `velocityHessianMatrix L q v` is symmetric. -/
theorem velocityHessianMatrix_transpose_of_contDiffAt {L : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    {q v : Fin d → ℝ} (hL : ContDiffAt ℝ 2 (fun u ↦ L (q, u)) v) :
    (velocityHessianMatrix L q v).transpose = velocityHessianMatrix L q v := by
  ext i j
  rw [Matrix.transpose_apply, velocityHessianMatrix_apply, velocityHessianMatrix_apply]
  exact partialDeriv_comm hL j i

/-- The coordinate conjugate momentum of a first-order Faddeev–Jackiw Lagrangian
`faddeevJackiwLagrangian a V` at `(ξ, v)` equals the canonical one-form vector `a ξ`. -/
@[simp]
theorem lagrangianMomentum_faddeevJackiwLagrangian (a : (Fin d → ℝ) → Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (ξ v : Fin d → ℝ) :
    lagrangianMomentum (faddeevJackiwLagrangian a V) ξ v = a ξ := by
  ext i
  have hfn : (fun u ↦ faddeevJackiwLagrangian a V (ξ, u)) =
      fun u ↦ (∑ j : Fin d, a ξ j * u j) - V ξ :=
    funext fun u ↦ faddeevJackiwLagrangian_mk a V ξ u
  have hcoord : ∀ j : Fin d, DifferentiableAt ℝ (fun u : Fin d → ℝ ↦ a ξ j * u j) v :=
    fun j ↦ (differentiableAt_apply (𝕜 := ℝ) j v).const_mul (a ξ j)
  have hsum_diff : DifferentiableAt ℝ (fun u : Fin d → ℝ ↦ ∑ j : Fin d, a ξ j * u j) v :=
    DifferentiableAt.fun_sum fun j _ ↦ hcoord j
  rw [lagrangianMomentum_apply, hfn, partialDeriv_sub i hsum_diff (differentiableAt_const (V ξ)),
    partialDeriv_const, sub_zero, partialDeriv_finset_sum Finset.univ i fun j _ ↦ hcoord j]
  have hterm : ∀ j : Fin d, partialDeriv i (fun u : Fin d → ℝ ↦ a ξ j * u j) v =
      if i = j then a ξ j else 0 := fun j ↦ by
    rw [partialDeriv_const_mul]
    by_cases hij : i = j
    · subst hij; rw [partialDeriv_coord_self, mul_one]; simp
    · rw [partialDeriv_coord_of_ne hij, mul_zero]; simp [hij]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq]
  simp

/-- The velocity Hessian matrix of any first-order Faddeev–Jackiw Lagrangian vanishes identically,
since `faddeevJackiwLagrangian a V (ξ, v)` is affine in the velocity `v`. -/
@[simp]
theorem velocityHessianMatrix_faddeevJackiwLagrangian (a : (Fin d → ℝ) → Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (ξ v : Fin d → ℝ) :
    velocityHessianMatrix (faddeevJackiwLagrangian a V) ξ v = 0 := by
  ext i j
  rw [velocityHessianMatrix_def, Matrix.of_apply, Matrix.zero_apply]
  have hconst : (fun u ↦ lagrangianMomentum (faddeevJackiwLagrangian a V) ξ u j) =
      fun _ ↦ a ξ j :=
    funext fun u ↦ congrFun (lagrangianMomentum_faddeevJackiwLagrangian a V ξ u) j
  rw [hconst, partialDeriv_const]

/-- In positive dimension `d ≥ 1`, every first-order Faddeev–Jackiw Lagrangian is a singular
Lagrangian when viewed on tangent space `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem isSingularLagrangian_faddeevJackiwLagrangian [NeZero d]
    (a : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) :
    IsSingularLagrangian (faddeevJackiwLagrangian a V) := by
  rw [isSingularLagrangian_iff]
  intro q v
  rw [velocityHessianMatrix_faddeevJackiwLagrangian, Matrix.det_zero]

end SecondOrder

/-! ### 2. Jacobian representation, skew-symmetry, and Bianchi closure -/

section SymplecticMatrix

variable {n : ℕ}

/-- Coordinate Jacobian representation of the Faddeev–Jackiw symplectic matrix:
$f_a(\xi) = (\mathrm{J}a(\xi))^\top - \mathrm{J}a(\xi)$. -/
theorem faddeevJackiwMatrix_eq_transpose_sub_coordJacobianMatrix
    (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    faddeevJackiwMatrix a ξ = (coordJacobianMatrix a ξ).transpose - coordJacobianMatrix a ξ := by
  ext i j
  rw [faddeevJackiwMatrix_apply, Matrix.sub_apply, Matrix.transpose_apply,
    coordJacobianMatrix_apply, coordJacobianMatrix_apply]

/-- Every Faddeev–Jackiw matrix is skew-symmetric: $f_a(\xi)^\top = -f_a(\xi)$. -/
theorem faddeevJackiwMatrix_transpose (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) :
    (faddeevJackiwMatrix a ξ).transpose = -faddeevJackiwMatrix a ξ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, faddeevJackiwMatrix_apply,
    faddeevJackiwMatrix_apply, neg_sub]

/-- Every diagonal entry of `faddeevJackiwMatrix a ξ` vanishes. -/
@[simp high]
theorem faddeevJackiwMatrix_diag (a : (Fin n → ℝ) → Fin n → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    faddeevJackiwMatrix a ξ i i = 0 := by
  rw [faddeevJackiwMatrix_apply, sub_self]

/-- For any canonical one-form field `a`, `faddeevJackiwMatrix a` is a skew-symmetric operator
field on `Fin n → ℝ`. -/
theorem isSkewSymmetricOperatorField_faddeevJackiwMatrix (a : (Fin n → ℝ) → Fin n → ℝ) :
    IsSkewSymmetricOperatorField (faddeevJackiwMatrix a) := by
  rw [isSkewSymmetricOperatorField_iff]
  exact faddeevJackiwMatrix_transpose a

/-- Exterior closure (Bianchi identity) of the Faddeev–Jackiw two-form matrix: if every component
`y ↦ a y m` is `C^2` at `ξ`, then the cyclic sum of partial derivatives of `faddeevJackiwMatrix`
vanishes for all `i j k : Fin n`. -/
theorem faddeevJackiwMatrix_cyclic_partialDeriv_eq_zero {a : (Fin n → ℝ) → Fin n → ℝ}
    {ξ : Fin n → ℝ} (ha : ∀ m : Fin n, ContDiffAt ℝ 2 (fun y ↦ a y m) ξ) (i j k : Fin n) :
    partialDeriv i (fun y ↦ faddeevJackiwMatrix a y j k) ξ +
      partialDeriv j (fun y ↦ faddeevJackiwMatrix a y k i) ξ +
      partialDeriv k (fun y ↦ faddeevJackiwMatrix a y i j) ξ = 0 := by
  have hpd : ∀ p q r : Fin n, partialDeriv p (fun y ↦ faddeevJackiwMatrix a y q r) ξ =
      partialDeriv p (partialDeriv q (fun z ↦ a z r)) ξ -
        partialDeriv p (partialDeriv r (fun z ↦ a z q)) ξ := fun p q r ↦ by
    have hfn : (fun y ↦ faddeevJackiwMatrix a y q r) =
        fun y ↦ partialDeriv q (fun z ↦ a z r) y - partialDeriv r (fun z ↦ a z q) y :=
      funext fun y ↦ faddeevJackiwMatrix_apply a y q r
    rw [hfn, partialDeriv_sub p (differentiableAt_partialDeriv (ha r) q)
      (differentiableAt_partialDeriv (ha q) r)]
  rw [hpd i j k, hpd j k i, hpd k i j, partialDeriv_comm (ha k) i j,
    partialDeriv_comm (ha j) i k, partialDeriv_comm (ha i) j k]
  ring

end SymplecticMatrix

/-! ### 3. Variational principle, Euler–Lagrange equivalence, and energy conservation -/

section Variational

variable {n : ℕ}

private noncomputable def dotProductCLM :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)

private lemma dotProductCLM_apply (p w : Fin n → ℝ) :
    dotProductCLM p w = dotProduct p w := by
  simp only [dotProductCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

private lemma dotProductCLM_injective : Function.Injective (dotProductCLM (n := n)) := by
  intro p q hpq
  ext i
  have hi := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hpq
  simpa only [dotProductCLM_apply, dotProduct_single, mul_one] using hi

/-- Unconditional velocity Fréchet derivative of `faddeevJackiwLagrangian`: for any `a`, `V`,
and `(ξ, v)`, the derivative of `u ↦ faddeevJackiwLagrangian a V (ξ, u)` at `v` evaluated on `w`
is `dotProduct (a ξ) w`. -/
theorem fderiv_faddeevJackiwLagrangian_vel (a : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (ξ v w : Fin n → ℝ) :
    fderiv ℝ (fun u ↦ faddeevJackiwLagrangian a V (ξ, u)) v w = dotProduct (a ξ) w := by
  rw [fderiv_apply_eq_dotProduct_grad, ← lagrangianMomentum_def,
    lagrangianMomentum_faddeevJackiwLagrangian]

/-- Configuration Fréchet derivative of `faddeevJackiwLagrangian`: if `a` and `V` are
differentiable at `ξ`, then the derivative of `y ↦ faddeevJackiwLagrangian a V (y, v)` at `ξ`
evaluated on `w` is `dotProduct (∑ j, v j • grad (fun y ↦ a y j) ξ - grad V ξ) w`. -/
theorem fderiv_faddeevJackiwLagrangian_pos {a : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ}
    {ξ : Fin n → ℝ} (ha : DifferentiableAt ℝ a ξ) (hV : DifferentiableAt ℝ V ξ)
    (v w : Fin n → ℝ) :
    fderiv ℝ (fun y ↦ faddeevJackiwLagrangian a V (y, v)) ξ w =
      dotProduct (∑ j : Fin n, v j • grad (fun y ↦ a y j) ξ - grad V ξ) w := by
  rw [fderiv_apply_eq_dotProduct_grad]
  suffices hgrad : grad (fun y ↦ faddeevJackiwLagrangian a V (y, v)) ξ =
      ∑ j : Fin n, v j • grad (fun y ↦ a y j) ξ - grad V ξ by rw [hgrad]
  ext i
  have hfn : (fun y ↦ faddeevJackiwLagrangian a V (y, v)) =
      fun y ↦ (∑ j : Fin n, v j * a y j) - V y := funext fun y ↦ by
    rw [faddeevJackiwLagrangian_mk, dotProduct_comm]; rfl
  have haj : ∀ j : Fin n, DifferentiableAt ℝ (fun y ↦ v j * a y j) ξ :=
    fun j ↦ (differentiableAt_pi.mp ha j).const_mul (v j)
  rw [grad_apply, hfn, partialDeriv_sub i (DifferentiableAt.fun_sum fun j _ ↦ haj j) hV,
    partialDeriv_finset_sum Finset.univ i fun j _ ↦ haj j, Pi.sub_apply, Finset.sum_apply,
    grad_apply]
  refine congrArg (· - partialDeriv i V ξ) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [partialDeriv_const_mul, Pi.smul_apply, grad_apply, smul_eq_mul]

private lemma hasDerivAt_comp_vec_mulVec_coordJacobian {a : (Fin n → ℝ) → Fin n → ℝ}
    {ξ : ℝ → Fin n → ℝ} {t : ℝ} (hξ : DifferentiableAt ℝ ξ t)
    (ha : DifferentiableAt ℝ a (ξ t)) :
    HasDerivAt (fun s ↦ a (ξ s)) ((coordJacobianMatrix a (ξ t)).mulVec (deriv ξ t)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hai : DifferentiableAt ℝ (fun y ↦ a y i) (ξ t) := differentiableAt_pi.mp ha i
  have hc := hai.hasFDerivAt.comp_hasDerivAt t hξ.hasDerivAt
  refine hc.congr_deriv ?_
  simp only [fderiv_apply_eq_dotProduct_grad, Matrix.mulVec, dotProduct, grad_apply,
    coordJacobianMatrix_apply]

/-- Pointwise equivalence between the Euler–Lagrange equation of `faddeevJackiwLagrangian a V`
at time `t` and the first-order Faddeev–Jackiw equation
`(faddeevJackiwMatrix a (ξ t)).mulVec (deriv ξ t) = grad V (ξ t)`. -/
theorem eulerLagrange_faddeevJackiwLagrangian_iff {a : (Fin n → ℝ) → Fin n → ℝ}
    {V : (Fin n → ℝ) → ℝ} {ξ : ℝ → Fin n → ℝ} {t : ℝ}
    (hξ : DifferentiableAt ℝ ξ t) (ha : DifferentiableAt ℝ a (ξ t))
    (hV : DifferentiableAt ℝ V (ξ t)) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ faddeevJackiwLagrangian a V (ξ s, u)) (deriv ξ s))
        (fderiv ℝ (fun y ↦ faddeevJackiwLagrangian a V (y, deriv ξ t)) (ξ t)) t ↔
      (faddeevJackiwMatrix a (ξ t)).mulVec (deriv ξ t) = grad V (ξ t) := by
  have hvel : (fun s ↦ fderiv ℝ (fun u ↦ faddeevJackiwLagrangian a V (ξ s, u)) (deriv ξ s)) =
      fun s ↦ dotProductCLM (a (ξ s)) := funext fun s ↦ ContinuousLinearMap.ext fun w ↦ by
    rw [fderiv_faddeevJackiwLagrangian_vel, dotProductCLM_apply]
  have hpos : fderiv ℝ (fun y ↦ faddeevJackiwLagrangian a V (y, deriv ξ t)) (ξ t) =
      dotProductCLM (∑ j : Fin n, deriv ξ t j • grad (fun y ↦ a y j) (ξ t) - grad V (ξ t)) :=
    ContinuousLinearMap.ext fun w ↦ by
      rw [fderiv_faddeevJackiwLagrangian_pos ha hV, dotProductCLM_apply]
  have hda : HasDerivAt (fun s ↦ dotProductCLM (a (ξ s)))
      (dotProductCLM ((coordJacobianMatrix a (ξ t)).mulVec (deriv ξ t))) t :=
    dotProductCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_comp_vec_mulVec_coordJacobian hξ ha)
  rw [hvel, hpos]
  have hsum : (∑ j : Fin n, deriv ξ t j • grad (fun y ↦ a y j) (ξ t)) =
      (coordJacobianMatrix a (ξ t)).transpose.mulVec (deriv ξ t) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, grad_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, coordJacobianMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hsum]
  constructor
  · intro hEL
    have heq := dotProductCLM_injective (hda.unique hEL)
    rw [faddeevJackiwMatrix_eq_transpose_sub_coordJacobianMatrix, Matrix.sub_mulVec, heq,
      sub_sub_cancel]
  · intro heom
    refine hda.congr_deriv (congrArg dotProductCLM ?_)
    rw [faddeevJackiwMatrix_eq_transpose_sub_coordJacobianMatrix, Matrix.sub_mulVec] at heom
    rw [← heom, sub_sub_cancel]

private lemma contDiff_uncurry_faddeevJackiwLagrangian {a : (Fin n → ℝ) → Fin n → ℝ}
    {V : (Fin n → ℝ) → ℝ} (ha : ContDiff ℝ 2 a) (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (Function.uncurry fun _ : ℝ ↦ faddeevJackiwLagrangian a V) := by
  have hfn : (Function.uncurry fun _ : ℝ ↦ faddeevJackiwLagrangian a V) =
      fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        (∑ i : Fin n, a z.2.1 i * z.2.2 i) - V z.2.1 :=
    funext fun z ↦ faddeevJackiwLagrangian_mk a V z.2.1 z.2.2
  rw [hfn]
  have hp1 : ContDiff ℝ 2 (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp2 : ContDiff ℝ 2 (fun z : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ z.2.2) :=
    contDiff_snd.comp contDiff_snd
  refine (ContDiff.sum fun i _ ↦ ?_).sub (hV.comp hp1)
  exact (((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp ha).comp hp1).mul
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp hp2)

/-- Hamilton's stationary-action principle for first-order Faddeev–Jackiw Lagrangians: for a `C^2`
curve `ξ` on `Set.uIcc t₀ t₁` and `C^2` fields `a` and `V`, `ξ` is stationary for the action among
`C^2` fixed-endpoint variations if and only if it satisfies the Faddeev–Jackiw equation of motion
on the open interval `Set.uIoo t₀ t₁`. -/
theorem isActionStationary_faddeevJackiwLagrangian_iff {a : (Fin n → ℝ) → Fin n → ℝ}
    {V : (Fin n → ℝ) → ℝ} {ξ : ℝ → Fin n → ℝ} {t₀ t₁ : ℝ}
    (hξ : ∀ t ∈ Set.uIcc t₀ t₁, ContDiffAt ℝ 2 ξ t) (ha : ContDiff ℝ 2 a)
    (hV : ContDiff ℝ 2 V) :
    TauCeti.IsActionStationary 2 (fun _ ↦ faddeevJackiwLagrangian a V) ξ t₀ t₁ ↔
      ∀ t ∈ Set.uIoo t₀ t₁,
        (faddeevJackiwMatrix a (ξ t)).mulVec (deriv ξ t) = grad V (ξ t) := by
  have hL := contDiff_uncurry_faddeevJackiwLagrangian ha hV
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hξ
    (fun t _ ↦ hL.contDiffAt)]
  refine forall₂_congr fun t ht ↦ ?_
  have ht' : t ∈ Set.uIcc t₀ t₁ := Set.uIoo_subset_uIcc_self ht
  exact eulerLagrange_faddeevJackiwLagrangian_iff
    ((hξ t ht').differentiableAt (by simp))
    (ha.contDiffAt.differentiableAt (by simp))
    (hV.contDiffAt.differentiableAt (by simp))

/-- Instantaneous conservation of the symplectic potential `V` along a curve `ξ` solving the
Faddeev–Jackiw equation at time `t`. -/
theorem hasDerivAt_potential_eq_zero_of_faddeevJackiw {a : (Fin n → ℝ) → Fin n → ℝ}
    {V : (Fin n → ℝ) → ℝ} {ξ : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ v t) (heom : (faddeevJackiwMatrix a (ξ t)).mulVec v = grad V (ξ t))
    (hV : DifferentiableAt ℝ V (ξ t)) :
    HasDerivAt (V ∘ ξ) 0 t := by
  refine (hV.hasFDerivAt.comp_hasDerivAt t hξ).congr_deriv ?_
  rw [fderiv_apply_eq_dotProduct_grad, dotProduct_comm, ← heom]
  exact dotProduct_mulVec_self_of_transpose_eq_neg (faddeevJackiwMatrix_transpose a (ξ t)) v

/-- Global conservation of the symplectic potential `V`: if `ξ` solves the Faddeev–Jackiw equation
at all times `t : ℝ` with `V` differentiable along `ξ`, then `V (ξ s) = V (ξ t)` for all `s t`. -/
theorem potential_eq_of_faddeevJackiw {a : (Fin n → ℝ) → Fin n → ℝ}
    {V : (Fin n → ℝ) → ℝ} {ξ v : ℝ → Fin n → ℝ}
    (hξ : ∀ t, HasDerivAt ξ (v t) t)
    (heom : ∀ t, (faddeevJackiwMatrix a (ξ t)).mulVec (v t) = grad V (ξ t))
    (hV : ∀ t, DifferentiableAt ℝ V (ξ t)) (s t : ℝ) :
    V (ξ s) = V (ξ t) := by
  have hderiv : ∀ r, HasDerivAt (V ∘ ξ) 0 r :=
    fun r ↦ hasDerivAt_potential_eq_zero_of_faddeevJackiw (hξ r) (heom r) (hV r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) s t

end Variational

/-! ### 4. Regular versus singular second-order Lagrangian witnesses -/

section Witnesses

/-- Free planar kinetic Lagrangian $L_{\mathrm{reg}}(q, v) = \frac{1}{2}(v_0^2 + v_1^2)$ on
`(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
noncomputable def planarKineticLagrangian (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (x.2 0 ^ 2 + x.2 1 ^ 2) / 2

theorem planarKineticLagrangian_def (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    planarKineticLagrangian x = (x.2 0 ^ 2 + x.2 1 ^ 2) / 2 := (rfl)

@[simp, grind =]
theorem planarKineticLagrangian_mk (q v : Fin 2 → ℝ) :
    planarKineticLagrangian (q, v) = (v 0 ^ 2 + v 1 ^ 2) / 2 := (rfl)

private lemma velocityHessianMatrix_planarKineticLagrangian (q v : Fin 2 → ℝ) :
    velocityHessianMatrix planarKineticLagrangian q v = 1 := by
  have hm0 : ∀ u : Fin 2 → ℝ, partialDeriv 0 (fun w ↦ planarKineticLagrangian (q, w)) u = u 0 :=
    fun u ↦ by
      have hfn : (fun w : Fin 2 → ℝ ↦ planarKineticLagrangian (q, w)) =
          fun w ↦ (2⁻¹ : ℝ) * (w 0 * w 0 + w 1 * w 1) := funext fun w ↦ by
        rw [planarKineticLagrangian_mk]; ring
      have hd0 := differentiableAt_apply (𝕜 := ℝ) (0 : Fin 2) u
      have hd1 := differentiableAt_apply (𝕜 := ℝ) (1 : Fin 2) u
      rw [hfn, partialDeriv_const_mul, partialDeriv_add 0 (hd0.fun_mul hd0) (hd1.fun_mul hd1),
        partialDeriv_mul 0 hd0 hd0, partialDeriv_mul 0 hd1 hd1, partialDeriv_coord_self,
        partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
  have hm1 : ∀ u : Fin 2 → ℝ, partialDeriv 1 (fun w ↦ planarKineticLagrangian (q, w)) u = u 1 :=
    fun u ↦ by
      have hfn : (fun w : Fin 2 → ℝ ↦ planarKineticLagrangian (q, w)) =
          fun w ↦ (2⁻¹ : ℝ) * (w 0 * w 0 + w 1 * w 1) := funext fun w ↦ by
        rw [planarKineticLagrangian_mk]; ring
      have hd0 := differentiableAt_apply (𝕜 := ℝ) (0 : Fin 2) u
      have hd1 := differentiableAt_apply (𝕜 := ℝ) (1 : Fin 2) u
      rw [hfn, partialDeriv_const_mul, partialDeriv_add 1 (hd0.fun_mul hd0) (hd1.fun_mul hd1),
        partialDeriv_mul 1 hd0 hd0, partialDeriv_mul 1 hd1 hd1, partialDeriv_coord_self,
        partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      ring
  ext i j
  rw [velocityHessianMatrix_apply]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.one_apply_eq, funext hm0, partialDeriv_coord_self]
  · simp only [Fin.zero_eta, Fin.mk_one, funext hm1]
    rw [partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  · simp only [Fin.mk_one, Fin.zero_eta, funext hm0]
    rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  · simp only [Fin.mk_one, Matrix.one_apply_eq, funext hm1, partialDeriv_coord_self]

/-- Non-tautology witness: the free planar kinetic Lagrangian `(q, v) ↦ (v 0 ^ 2 + v 1 ^ 2) / 2`
is not singular. -/
theorem not_isSingularLagrangian_planarKineticLagrangian :
    ¬IsSingularLagrangian planarKineticLagrangian := by
  rw [isSingularLagrangian_iff]
  intro h
  have h0 := h 0 0
  rw [velocityHessianMatrix_planarKineticLagrangian, Matrix.det_one] at h0
  exact one_ne_zero h0

/-- Coupled-velocity planar Lagrangian $L_{\mathrm{sing}}(q, v) = \frac{1}{2}(v_0 + v_1)^2$ on
`(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
noncomputable def coupledVelocityLagrangian (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (x.2 0 + x.2 1) ^ 2 / 2

theorem coupledVelocityLagrangian_def (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coupledVelocityLagrangian x = (x.2 0 + x.2 1) ^ 2 / 2 := (rfl)

@[simp, grind =]
theorem coupledVelocityLagrangian_mk (q v : Fin 2 → ℝ) :
    coupledVelocityLagrangian (q, v) = (v 0 + v 1) ^ 2 / 2 := (rfl)

private lemma velocityHessianMatrix_coupledVelocityLagrangian (q v : Fin 2 → ℝ) :
    velocityHessianMatrix coupledVelocityLagrangian q v = Matrix.of fun _ _ ↦ 1 := by
  have hsum : ∀ (j : Fin 2) (u : Fin 2 → ℝ),
      partialDeriv j (fun w : Fin 2 → ℝ ↦ w 0 + w 1) u = 1 := fun j u ↦ by
    rw [partialDeriv_add j (differentiableAt_apply (𝕜 := ℝ) 0 u)
      (differentiableAt_apply (𝕜 := ℝ) 1 u)]
    fin_cases j
    · simp only [Fin.zero_eta, partialDeriv_coord_self]
      rw [partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
    · simp only [Fin.mk_one, partialDeriv_coord_self]
      rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
  have hm : ∀ (j : Fin 2) (u : Fin 2 → ℝ),
      partialDeriv j (fun w ↦ coupledVelocityLagrangian (q, w)) u = u 0 + u 1 := fun j u ↦ by
    have hfn : (fun w : Fin 2 → ℝ ↦ coupledVelocityLagrangian (q, w)) =
        fun w ↦ (2⁻¹ : ℝ) * ((w 0 + w 1) * (w 0 + w 1)) := funext fun w ↦ by
      rw [coupledVelocityLagrangian_mk]; ring
    have hds : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ w 0 + w 1) u :=
      (differentiableAt_apply (𝕜 := ℝ) 0 u).fun_add (differentiableAt_apply (𝕜 := ℝ) 1 u)
    rw [hfn, partialDeriv_const_mul, partialDeriv_mul j hds hds, hsum j u]
    ring
  ext i j
  rw [velocityHessianMatrix_apply, Matrix.of_apply, funext (hm j), hsum i v]

/-- Positive witness: the coupled-velocity Lagrangian `(q, v) ↦ (v 0 + v 1) ^ 2 / 2` is singular
everywhere on `(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
theorem isSingularLagrangian_coupledVelocityLagrangian :
    IsSingularLagrangian coupledVelocityLagrangian := by
  rw [isSingularLagrangian_iff]
  intro q v
  rw [velocityHessianMatrix_coupledVelocityLagrangian, Matrix.det_fin_two]
  simp

end Witnesses

end Dynamics
