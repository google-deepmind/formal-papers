module

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Reversible Hénon Steps and Four-Fold Symplectic Hénon Layers

Reversible Hénon steps `H_{V, η}(x, y) = (y + η, x + ∇V(y))`, four-fold symplectic Hénon layers
`H_{V, η}^[4]`, exact analytical inverses, anti-symplecticity of single steps vs. exact
symplecticity of four-fold layers, exact bounded-ball realization of smooth potential shears and
phase-space translations by compactly supported smooth four-fold Hénon layers, and uniform
`C¹`-gradient perturbation stability of finite Hénon compositions.

## Main declarations

- `Dynamics.henonStep`, `Dynamics.henonStepInv`, `Dynamics.henonLayer`, `Dynamics.henonLayerInv`,
  `Dynamics.henonComp`, `Dynamics.henonCompInv`, `Dynamics.henonStepEquiv`,
  `Dynamics.henonLayerEquiv`, `Dynamics.henonCompEquiv`: reversible Hénon steps, four-fold Hénon
  layers, finite compositions, and exact analytical inverses.
- `Dynamics.euclidJacobian_henonStep`,
  `Dynamics.transpose_euclidJacobian_henonStep_mul_poissonMatrix`,
  `Dynamics.not_isSymplecticMap_henonStep`, `Dynamics.isSymplecticMap_henonLayer`,
  `Dynamics.isSymplecticMap_henonComp`: anti-symplecticity of single reversible Hénon steps and
  exact symplecticity of four-fold Hénon layers and their compositions.
- `Dynamics.upperPotentialShear`, `Dynamics.lowerPotentialShear`,
  `Dynamics.exists_henonLayer_eq_shear_pair_on_closedBall`,
  `Dynamics.exists_henonLayer_eq_upperPotentialShear_on_closedBall`,
  `Dynamics.exists_henonLayer_eq_lowerPotentialShear_on_closedBall`,
  `Dynamics.exists_henonLayer_eq_add_const_on_closedBall`: exact bounded-ball realization of
  potential shear pairs, individual shears, and phase-space translations by compactly supported
  smooth four-fold Hénon layers.
- `Dynamics.exists_henonComp_sub_lt_of_gradient_sub_lt`: uniform perturbation stability of finite
  four-fold Hénon compositions under `C¹`-small gradient perturbations on compact sets.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology


/-! ### Reversible Hénon steps, four-fold layers, and compositions -/

section HenonDefs

variable {n : ℕ}

/-- The reversible Hénon step `H_{V, η}(x, y) = (y + η, x + ∇V(y))` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def henonStep (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (phaseP z + η) (phaseQ z + gradient V (phaseP z))

/-- The exact analytical inverse `H_{V, η}⁻¹(X, Y) = (Y - ∇V(X - η), X - η)` of `henonStep V η`. -/
noncomputable def henonStepInv (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (phaseP z - gradient V (phaseQ z - η)) (phaseQ z - η)

/-- The four-fold symplectic Hénon layer `(henonStep V η)^[4]`. -/
noncomputable def henonLayer (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) := (henonStep V η)^[4]

/-- The exact analytical inverse `(henonStepInv V η)^[4]` of `henonLayer V η`. -/
noncomputable def henonLayerInv (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) := (henonStepInv V η)^[4]

/-- Ordered composition of four-fold Hénon layers, applying the head of the list first:
`henonComp [(V₁, η₁), ..., (V_M, η_M)] = H_{V_M, η_M} ∘ ... ∘ H_{V₁, η₁}`. -/
noncomputable def henonComp :
    List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)
  | [] => id
  | (V, η) :: rest => henonComp rest ∘ henonLayer V η

/-- Analytical inverse of `henonComp`, reversing layer order:
`henonCompInv [(V₁, η₁), ..., (V_M, η_M)] = H_{V₁, η₁}⁻¹ ∘ ... ∘ H_{V_M, η_M}⁻¹`. -/
noncomputable def henonCompInv :
    List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)
  | [] => id
  | (V, η) :: rest => henonLayerInv V η ∘ henonCompInv rest

section StepLayerAPI

variable (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n))
  (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))

theorem henonStep_def :
    henonStep V η z = phasePair (phaseP z + η) (phaseQ z + gradient V (phaseP z)) := by rfl

theorem henonStepInv_def :
    henonStepInv V η z = phasePair (phaseP z - gradient V (phaseQ z - η)) (phaseQ z - η) := by rfl

theorem henonLayer_def : henonLayer V η = (henonStep V η)^[4] := by rfl

theorem henonLayerInv_def : henonLayerInv V η = (henonStepInv V η)^[4] := by rfl

theorem henonLayer_apply :
    henonLayer V η z = henonStep V η (henonStep V η (henonStep V η (henonStep V η z))) := by rfl

theorem henonLayerInv_apply :
    henonLayerInv V η z =
      henonStepInv V η (henonStepInv V η (henonStepInv V η (henonStepInv V η z))) := by rfl

@[simp, grind =] theorem phaseQ_henonStep : phaseQ (henonStep V η z) = phaseP z + η :=
  phaseQ_phasePair _ _

@[simp, grind =] theorem phaseP_henonStep :
    phaseP (henonStep V η z) = phaseQ z + gradient V (phaseP z) := phaseP_phasePair _ _

theorem henonStep_phasePair (x y : EuclideanSpace ℝ (Fin n)) :
    henonStep V η (phasePair x y) = phasePair (y + η) (x + gradient V y) := by simp [henonStep]

@[simp, grind =] theorem phaseQ_henonStepInv :
    phaseQ (henonStepInv V η z) = phaseP z - gradient V (phaseQ z - η) := phaseQ_phasePair _ _

@[simp, grind =] theorem phaseP_henonStepInv : phaseP (henonStepInv V η z) = phaseQ z - η :=
  phaseP_phasePair _ _

/-- Exact left-inverse identity `H_{V, η}⁻¹(H_{V, η}(z)) = z`. -/
@[simp, grind =] theorem henonStepInv_henonStep : henonStepInv V η (henonStep V η z) = z := by
  simp [henonStepInv, henonStep]

/-- Exact right-inverse identity `H_{V, η}(H_{V, η}⁻¹(z)) = z`. -/
@[simp, grind =] theorem henonStep_henonStepInv : henonStep V η (henonStepInv V η z) = z := by
  simp [henonStep, henonStepInv]

/-- Exact left-inverse identity for four-fold Hénon layers. -/
@[simp, grind =] theorem henonLayerInv_henonLayer : henonLayerInv V η (henonLayer V η z) = z := by
  simp [henonLayerInv_apply, henonLayer_apply]

/-- Exact right-inverse identity for four-fold Hénon layers. -/
@[simp, grind =] theorem henonLayer_henonLayerInv : henonLayer V η (henonLayerInv V η z) = z := by
  simp [henonLayer_apply, henonLayerInv_apply]

/-- Bundled permutation of phase space induced by a reversible Hénon step. -/
noncomputable def henonStepEquiv : Equiv.Perm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) where
  toFun := henonStep V η
  invFun := henonStepInv V η
  left_inv := henonStepInv_henonStep V η
  right_inv := henonStep_henonStepInv V η

@[simp, grind =] theorem henonStepEquiv_apply : henonStepEquiv V η z = henonStep V η z := by rfl

@[simp, grind =] theorem henonStepEquiv_symm_apply :
    (henonStepEquiv V η).symm z = henonStepInv V η z := by rfl

/-- Bundled permutation of phase space induced by a four-fold Hénon layer. -/
noncomputable def henonLayerEquiv : Equiv.Perm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) where
  toFun := henonLayer V η
  invFun := henonLayerInv V η
  left_inv := henonLayerInv_henonLayer V η
  right_inv := henonLayer_henonLayerInv V η

@[simp, grind =] theorem henonLayerEquiv_apply : henonLayerEquiv V η z = henonLayer V η z := by rfl

@[simp, grind =] theorem henonLayerEquiv_symm_apply :
    (henonLayerEquiv V η).symm z = henonLayerInv V η z := by rfl

end StepLayerAPI

section CompAPI

variable (layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n)))
  (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))

@[simp, grind =] theorem henonComp_nil :
    henonComp ([] : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))) = id := by
  rfl

@[simp, grind =]
theorem henonComp_cons (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    henonComp ((V, η) :: layers) = henonComp layers ∘ henonLayer V η := by rfl

theorem henonComp_singleton (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    henonComp [(V, η)] = henonLayer V η := by rfl

@[simp, grind =] theorem henonComp_append
    (l₁ l₂ : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))) :
    henonComp (l₁ ++ l₂) = henonComp l₂ ∘ henonComp l₁ := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨V, η⟩; simp [ih, Function.comp_assoc]

@[simp, grind =] theorem henonCompInv_nil :
    henonCompInv ([] : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))) = id := by
  rfl

@[simp, grind =]
theorem henonCompInv_cons (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    henonCompInv ((V, η) :: layers) = henonLayerInv V η ∘ henonCompInv layers := by rfl

theorem henonCompInv_singleton (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    henonCompInv [(V, η)] = henonLayerInv V η := by rfl

@[simp, grind =] theorem henonCompInv_append
    (l₁ l₂ : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))) :
    henonCompInv (l₁ ++ l₂) = henonCompInv l₁ ∘ henonCompInv l₂ := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨V, η⟩; simp [ih, Function.comp_assoc]

/-- Exact left-inverse identity for finite compositions of four-fold Hénon layers. -/
@[simp, grind =] theorem henonCompInv_henonComp : henonCompInv layers (henonComp layers z) = z := by
  induction layers generalizing z with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨V, η⟩; simp [ih]

/-- Exact right-inverse identity for finite compositions of four-fold Hénon layers. -/
@[simp, grind =] theorem henonComp_henonCompInv : henonComp layers (henonCompInv layers z) = z := by
  induction layers generalizing z with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨V, η⟩; simp [ih]

/-- Bundled permutation of phase space induced by a finite composition of four-fold Hénon layers. -/
noncomputable def henonCompEquiv : Equiv.Perm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) where
  toFun := henonComp layers
  invFun := henonCompInv layers
  left_inv := henonCompInv_henonComp layers
  right_inv := henonComp_henonCompInv layers

@[simp, grind =] theorem henonCompEquiv_apply : henonCompEquiv layers z = henonComp layers z := by
  rfl

@[simp, grind =] theorem henonCompEquiv_symm_apply :
    (henonCompEquiv layers).symm z = henonCompInv layers z := by rfl

end CompAPI

/-! ### Hessian symmetry, anti-symplecticity, and four-fold symplecticity -/

/-- Symmetry of the Euclidean Hessian matrix `euclidJacobian (gradient V) y` of any `C²` potential
`V` on `EuclideanSpace ℝ ι`. -/
theorem isSymm_euclidJacobian_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : EuclideanSpace ℝ ι → ℝ} (hV : ContDiff ℝ 2 V) (y : EuclideanSpace ℝ ι) :
    (euclidJacobian (gradient V) y).IsSymm := by
  have hdiff : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ V w :=
    Eventually.of_forall (hV.differentiable (by decide))
  have hgrad : DifferentiableAt ℝ (gradient V) y :=
    ((hV.gradient_right (m := 1) le_rfl).differentiable one_ne_zero) y
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff hgrad.hasFDerivAt
  have heq : ∀ a b : ι,
      ⟪(fderiv ℝ (gradient V) y) (EuclideanSpace.single a 1), EuclideanSpace.single b 1⟫_ℝ =
        euclidJacobian (gradient V) y b a := fun a b ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_single_left, map_one, one_mul, euclidJacobian_apply]
  ext i j
  have hij : ⟪(fderiv ℝ (gradient V) y) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ =
      ⟪EuclideanSpace.single i 1, (fderiv ℝ (gradient V) y) (EuclideanSpace.single j 1)⟫_ℝ :=
    hsym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [Matrix.transpose_apply, ← heq i j, hij, real_inner_comm, heq j i]

/-- Block formula for the Euclidean Jacobian of `henonStep V η` when `V` is `C²`. -/
theorem euclidJacobian_henonStep {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    euclidJacobian (henonStep V η) z =
      Matrix.fromBlocks 0 1 1 (euclidJacobian (gradient V) (phaseP z)) := by
  have hfst : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1) (phaseQ z, phaseP z) :=
    differentiableAt_fst
  have hsnd : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.2) (phaseQ z, phaseP z) :=
    differentiableAt_snd
  have hgrad : Differentiable ℝ (gradient V) :=
    (hV.gradient_right (m := 1) le_rfl).differentiable one_ne_zero
  have hF : DifferentiableAt ℝ
      (Function.uncurry fun _ p : EuclideanSpace ℝ (Fin n) ↦ p + η) (phaseQ z, phaseP z) :=
    hsnd.add (differentiableAt_const η)
  have hG : DifferentiableAt ℝ
      (Function.uncurry fun q p : EuclideanSpace ℝ (Fin n) ↦ q + gradient V p)
      (phaseQ z, phaseP z) := hfst.add
    (DifferentiableAt.comp (g := gradient V) (f := fun w ↦ w.2)
      (phaseQ z, phaseP z) (hgrad (phaseP z)) hsnd)
  have h22 : euclidJacobian (fun p ↦ phaseQ z + gradient V p) (phaseP z) =
      euclidJacobian (gradient V) (phaseP z) := by
    have hcomm : (fun p ↦ phaseQ z + gradient V p) = fun p ↦ gradient V p + phaseQ z := by
      ext p; exact add_comm _ _
    rw [hcomm, euclidJacobian_add_const]
  have hstep : henonStep V η =
      fun w ↦ phasePair (phaseP w + η) (phaseQ w + gradient V (phaseP w)) := rfl
  rw [hstep]; simpa [h22] using euclidJacobian_phasePair hF hG

/-- Every reversible Hénon step of a `C²` potential is anti-symplectic:
`(DH_{V, η}(z))ᵀ J_{2n} DH_{V, η}(z) = -J_{2n}`. -/
theorem transpose_euclidJacobian_henonStep_mul_poissonMatrix {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 2 V) (η : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (euclidJacobian (henonStep V η) z)ᵀ * poissonMatrix n * euclidJacobian (henonStep V η) z =
      -poissonMatrix n := by
  rw [euclidJacobian_henonStep hV, poissonMatrix_eq_fromBlocks, Matrix.fromBlocks_transpose,
    (isSymm_euclidJacobian_gradient hV (phaseP z)).eq]
  simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

/-- In positive dimension `n ≥ 1`, no reversible Hénon step of a `C²` potential is symplectic. -/
theorem not_isSymplecticMap_henonStep (hn : 1 ≤ n) {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ 2 V) (η : EuclideanSpace ℝ (Fin n)) :
    ¬ IsSymplecticMap (henonStep V η) := by
  intro hsymp
  have h0 : -poissonMatrix n = poissonMatrix n :=
    (transpose_euclidJacobian_henonStep_mul_poissonMatrix hV η 0).symm.trans
      (isSymplecticMap_iff.mp hsymp 0).2
  have hentry := congrFun (congrFun h0 (Sum.inl ⟨0, hn⟩)) (Sum.inr ⟨0, hn⟩)
  simp [poissonMatrix_eq_fromBlocks] at hentry; linarith

/-- A `C^{k+1}` scalar potential `V` induces a `C^k` reversible Hénon step. -/
theorem contDiff_henonStep {k : WithTop ℕ∞} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (k + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (henonStep V η) :=
  contDiff_phasePair (phaseP.contDiff.add contDiff_const)
    (phaseQ.contDiff.add ((hV.gradient_right le_rfl).comp phaseP.contDiff))

/-- A `C^{k+1}` scalar potential `V` induces a `C^k` inverse Hénon step. -/
theorem contDiff_henonStepInv {k : WithTop ℕ∞} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (k + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (henonStepInv V η) :=
  contDiff_phasePair
    (phaseP.contDiff.sub ((hV.gradient_right le_rfl).comp (phaseQ.contDiff.sub contDiff_const)))
    (phaseQ.contDiff.sub contDiff_const)

/-- A `C^{k+1}` scalar potential `V` induces a `C^k` four-fold Hénon layer. -/
theorem contDiff_henonLayer {k : WithTop ℕ∞} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (k + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (henonLayer V η) :=
  let hs := contDiff_henonStep hV η; hs.comp (hs.comp (hs.comp hs))

/-- A `C^{k+1}` scalar potential `V` induces a `C^k` inverse four-fold Hénon layer. -/
theorem contDiff_henonLayerInv {k : WithTop ℕ∞} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : ContDiff ℝ (k + 1) V) (η : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ k (henonLayerInv V η) :=
  let hs := contDiff_henonStepInv hV η; hs.comp (hs.comp (hs.comp hs))

/-- A finite list of `C^{k+1}` potentials induces a `C^k` four-fold Hénon composition. -/
theorem contDiff_henonComp {k : WithTop ℕ∞}
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ (k + 1) p.1) : ContDiff ℝ k (henonComp layers) := by
  induction layers with
  | nil => exact contDiff_id
  | cons p rest ih =>
    rcases p with ⟨V, η⟩
    exact (ih fun q hq ↦ hlayers q (List.mem_cons_of_mem _ hq)).comp
      (contDiff_henonLayer (hlayers (V, η) List.mem_cons_self) η)

theorem contDiff_infty_henonComp
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ ∞ p.1) : ContDiff ℝ ∞ (henonComp layers) :=
  contDiff_henonComp (k := ∞) hlayers

/-- A finite list of `C^{k+1}` potentials induces a `C^k` inverse four-fold Hénon composition. -/
theorem contDiff_henonCompInv {k : WithTop ℕ∞}
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ (k + 1) p.1) : ContDiff ℝ k (henonCompInv layers) := by
  induction layers with
  | nil => exact contDiff_id
  | cons p rest ih =>
    rcases p with ⟨V, η⟩
    exact (contDiff_henonLayerInv (hlayers (V, η) List.mem_cons_self) η).comp
      (ih fun q hq ↦ hlayers q (List.mem_cons_of_mem _ hq))

theorem contDiff_infty_henonCompInv
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ ∞ p.1) : ContDiff ℝ ∞ (henonCompInv layers) :=
  contDiff_henonCompInv (k := ∞) hlayers

private lemma isSymplecticMap_comp_antisymplectic
    {Ψ Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΨd : Differentiable ℝ Ψ) (hΦd : Differentiable ℝ Φ)
    (hΨ : ∀ w, (euclidJacobian Ψ w)ᵀ * poissonMatrix n * euclidJacobian Ψ w = -poissonMatrix n)
    (hΦ : ∀ z, (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = -poissonMatrix n) :
    IsSymplecticMap (Ψ ∘ Φ) := by
  rw [isSymplecticMap_iff]
  intro z
  refine ⟨(hΨd (Φ z)).comp z (hΦd z), ?_⟩
  rw [euclidJacobian_comp (hΨd (Φ z)) (hΦd z), Matrix.transpose_mul]
  calc (euclidJacobian Φ z)ᵀ * (euclidJacobian Ψ (Φ z))ᵀ * poissonMatrix n *
        (euclidJacobian Ψ (Φ z) * euclidJacobian Φ z)
      = (euclidJacobian Φ z)ᵀ *
          ((euclidJacobian Ψ (Φ z))ᵀ * poissonMatrix n * euclidJacobian Ψ (Φ z)) *
          euclidJacobian Φ z := by simp only [Matrix.mul_assoc]
    _ = -((euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z) := by
        rw [hΨ (Φ z), Matrix.mul_neg, Matrix.neg_mul]
    _ = poissonMatrix n := by rw [hΦ z, neg_neg]

/-- Every four-fold Hénon layer `henonLayer V η` of a `C²` potential `V` is globally symplectic. -/
theorem isSymplecticMap_henonLayer {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) : IsSymplecticMap (henonLayer V η) := by
  have hd : Differentiable ℝ (henonStep V η) :=
    (contDiff_henonStep (k := 1) (by simpa only [one_add_one_eq_two] using hV) η).differentiable
      one_ne_zero
  have hanti := transpose_euclidJacobian_henonStep_mul_poissonMatrix hV η
  have htwo := isSymplecticMap_comp_antisymplectic hd hd hanti hanti
  exact htwo.comp htwo

/-- The inverse four-fold Hénon layer `henonLayerInv V η` of a `C²` potential `V` is globally
symplectic. -/
theorem isSymplecticMap_henonLayerInv {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 2 V)
    (η : EuclideanSpace ℝ (Fin n)) : IsSymplecticMap (henonLayerInv V η) := by
  have hL := isSymplecticMap_henonLayer hV η
  have hdInv : Differentiable ℝ (henonLayerInv V η) :=
    (contDiff_henonLayerInv (k := 1) (by simpa only [one_add_one_eq_two] using hV) η).differentiable
      one_ne_zero
  rw [isSymplecticMap_iff]
  intro z
  refine ⟨hdInv z, ?_⟩
  have hcomp : henonLayer V η ∘ henonLayerInv V η = id := funext (henonLayer_henonLayerInv V η)
  have hmul : euclidJacobian (henonLayer V η) (henonLayerInv V η z) *
      euclidJacobian (henonLayerInv V η) z = 1 := by
    rw [← euclidJacobian_comp (hL.differentiable _) (hdInv z), hcomp, euclidJacobian_id]
  calc (euclidJacobian (henonLayerInv V η) z)ᵀ * poissonMatrix n *
        euclidJacobian (henonLayerInv V η) z
      = (euclidJacobian (henonLayerInv V η) z)ᵀ *
          ((euclidJacobian (henonLayer V η) (henonLayerInv V η z))ᵀ * poissonMatrix n *
            euclidJacobian (henonLayer V η) (henonLayerInv V η z)) *
          euclidJacobian (henonLayerInv V η) z := by rw [(isSymplecticMap_iff.mp hL _).2]
    _ = (euclidJacobian (henonLayer V η) (henonLayerInv V η z) *
          euclidJacobian (henonLayerInv V η) z)ᵀ * poissonMatrix n *
          (euclidJacobian (henonLayer V η) (henonLayerInv V η z) *
            euclidJacobian (henonLayerInv V η) z) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = poissonMatrix n := by simp [hmul]

/-- Any finite composition of four-fold Hénon layers with `C²` potentials is globally symplectic. -/
theorem isSymplecticMap_henonComp
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1) : IsSymplecticMap (henonComp layers) := by
  induction layers with
  | nil => exact IsSymplecticMap.id
  | cons p rest ih =>
    rcases p with ⟨V, η⟩
    exact (ih fun q hq ↦ hlayers q (List.mem_cons_of_mem _ hq)).comp
      (isSymplecticMap_henonLayer (hlayers (V, η) List.mem_cons_self) η)

/-- Any finite inverse composition of four-fold Hénon layers with `C²` potentials is globally
symplectic. -/
theorem isSymplecticMap_henonCompInv
    {layers : List ((EuclideanSpace ℝ (Fin n) → ℝ) × EuclideanSpace ℝ (Fin n))}
    (hlayers : ∀ p ∈ layers, ContDiff ℝ 2 p.1) : IsSymplecticMap (henonCompInv layers) := by
  induction layers with
  | nil => exact IsSymplecticMap.id
  | cons p rest ih =>
    rcases p with ⟨V, η⟩
    exact (isSymplecticMap_henonLayerInv (hlayers (V, η) List.mem_cons_self) η).comp
      (ih fun q hq ↦ hlayers q (List.mem_cons_of_mem _ hq))

end HenonDefs

/-! ### Exact bounded-ball realization of potential shears and translations -/

section ShearRealization

variable {n : ℕ}

/-- The upper potential shear `(q, p) ↦ (q + ∇W(p), p)` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def upperPotentialShear (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (phaseQ z + gradient W (phaseP z)) (phaseP z)

/-- The lower potential shear `(q, p) ↦ (q, p + ∇W(q))` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def lowerPotentialShear (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  phasePair (phaseQ z) (phaseP z + gradient W (phaseQ z))

theorem upperPotentialShear_def (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    upperPotentialShear W z = phasePair (phaseQ z + gradient W (phaseP z)) (phaseP z) := by rfl

theorem lowerPotentialShear_def (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    lowerPotentialShear W z = phasePair (phaseQ z) (phaseP z + gradient W (phaseQ z)) := by rfl

@[simp, grind =] theorem phaseQ_upperPotentialShear (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseQ (upperPotentialShear W z) = phaseQ z + gradient W (phaseP z) := phaseQ_phasePair _ _

@[simp, grind =] theorem phaseP_upperPotentialShear (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseP (upperPotentialShear W z) = phaseP z := phaseP_phasePair _ _

@[simp, grind =] theorem phaseQ_lowerPotentialShear (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseQ (lowerPotentialShear W z) = phaseQ z := phaseQ_phasePair _ _

@[simp, grind =] theorem phaseP_lowerPotentialShear (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseP (lowerPotentialShear W z) = phaseP z + gradient W (phaseQ z) := phaseP_phasePair _ _

theorem contDiff_upperPotentialShear {k : WithTop ℕ∞} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ContDiff ℝ (k + 1) W) : ContDiff ℝ k (upperPotentialShear W) :=
  contDiff_phasePair (phaseQ.contDiff.add ((hW.gradient_right le_rfl).comp phaseP.contDiff))
    phaseP.contDiff

theorem contDiff_lowerPotentialShear {k : WithTop ℕ∞} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ContDiff ℝ (k + 1) W) : ContDiff ℝ k (lowerPotentialShear W) :=
  contDiff_phasePair phaseQ.contDiff
    (phaseP.contDiff.add ((hW.gradient_right le_rfl).comp phaseQ.contDiff))

private lemma gradient_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    gradient f x = gradient g x := by rw [_root_.gradient, _root_.gradient, h.fderiv_eq]

private lemma gradient_inner_const_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (a x : E) :
    gradient (fun u : E ↦ ⟪a, u⟫_ℝ) x = a := by
  have h : (fun u : E ↦ ⟪a, u⟫_ℝ) = innerSL ℝ a := rfl
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, h, ContinuousLinearMap.fderiv]; rfl

private lemma gradient_comp_sub_add_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {W : E → ℝ} (hW : Differentiable ℝ W) (c a x : E) :
    gradient (fun u : E ↦ W (u - c) + ⟪a, u⟫_ℝ) x = gradient W (x - c) + a := by
  have hdW : HasFDerivAt (W ∘ fun u : E ↦ u - c)
      ((fderiv ℝ W (x - c)).comp (ContinuousLinearMap.id ℝ E)) x :=
    (hW (x - c)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  have hdI : DifferentiableAt ℝ (fun u : E ↦ ⟪a, u⟫_ℝ) x := (innerSL ℝ a).differentiableAt
  change gradient ((W ∘ fun u : E ↦ u - c) + fun u : E ↦ ⟪a, u⟫_ℝ) x = _
  rw [TauCeti.gradient_add hdW.differentiableAt hdI, gradient_inner_const_left]
  congr 1; apply (toDual ℝ E).injective
  rw [toDual_gradient, hdW.fderiv, ContinuousLinearMap.comp_id, toDual_gradient]

private lemma ball_smul_disjoint {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E} {L a b r₁ r₂ : ℝ} (hη : ‖η‖ = L) (hab : 1 ≤ |a - b|) (hr : r₁ + r₂ < L) :
    Disjoint (Metric.ball (a • η) r₁) (Metric.ball (b • η) r₂) := by
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hη]
  have hL : 0 ≤ L := hη ▸ norm_nonneg η; nlinarith

/-- **Exact bounded-ball shear-pair realization**: for every `R ≥ 0` and smooth potentials
`W₁, W₂ ∈ C^∞(ℝⁿ, ℝ)`, there exist a smooth compactly supported potential `V ∈ C_c^∞(ℝⁿ)` and a
shift `η ∈ ℝⁿ` such that `henonLayer V η` coincides identically on `closedBall 0 R` with
`(x, y) ↦ (x + ∇W₂(y + ∇W₁(x)), y + ∇W₁(x))`. -/
theorem exists_henonLayer_eq_shear_pair_on_closedBall {R : ℝ} (hR : 0 ≤ R)
    {W₁ W₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hW₁ : ContDiff ℝ ∞ W₁) (hW₂ : ContDiff ℝ ∞ W₂) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
          henonLayer V η z =
            phasePair (phaseQ z + gradient W₂ (phaseP z + gradient W₁ (phaseQ z)))
              (phaseP z + gradient W₁ (phaseQ z)) := by
  cases n with
  | zero =>
    refine ⟨0, 0, contDiff_const, HasCompactSupport.zero, fun _ _ ↦ ?_⟩
    ext x; exact isEmptyElim x
  | succ m =>
    let e₁ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single]
    obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R
      |>.exists_bound_of_continuousOn (hW₁.continuous_gradient (by simp)).continuousOn)
    set M₁ : ℝ := R + max 0 B₁
    have hM₁_nonneg : 0 ≤ M₁ := by positivity
    obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) M₁
      |>.exists_bound_of_continuousOn (hW₂.continuous_gradient (by simp)).continuousOn)
    set M₂ : ℝ := R + max 0 B₂
    have hM₂_nonneg : 0 ≤ M₂ := by positivity
    set L : ℝ := 2 * (R + M₁ + M₂ + 1)
    set η : EuclideanSpace ℝ (Fin (m + 1)) := L • e₁
    have hη_norm : ‖η‖ = L := by rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg (by positivity)]
    let c : Fin 4 → ℝ := ![0, 4, 8, -1]
    let rad : Fin 4 → ℝ := ![R, R, M₁, M₂]
    have hrad_sum : ∀ i j, (rad i + 1 / 2) + (rad j + 1 / 2) < L := fun i j ↦ by
      have hi : rad i ≤ R + M₁ + M₂ := by fin_cases i <;> simp [rad] <;> linarith
      have hj : rad j ≤ R + M₁ + M₂ := by fin_cases j <;> simp [rad] <;> linarith
      linarith
    have hc_sep : ∀ i j, i ≠ j → 1 ≤ |c i - c j| := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [c] <;> norm_num
    have hdisj : ∀ i j, i ≠ j → Disjoint (Metric.ball (c i • η) (rad i + 1 / 2))
        (Metric.ball (c j • η) (rad j + 1 / 2)) :=
      fun i j hij ↦ ball_smul_disjoint hη_norm (hc_sep i j hij) (hrad_sum i j)
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    choose χ hχ_smooth _ hχ_one hχ_cpt hχ_tsupp using fun i : Fin 4 ↦
      (isCompact_closedBall (c i • η) (rad i)).exists_contDiff_cutoff_eventuallyEq_one
        isOpen_ball (closedBall_subset_ball (lt_add_of_pos_right (rad i) hhalf))
    have hχ_zero : ∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (c i • η) (rad i),
        χ j =ᶠ[𝓝 x] 0 := fun i j hij x hx ↦
      notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ Set.disjoint_left.mp (hdisj i j hij)
        (closedBall_subset_ball (lt_add_of_pos_right (rad i) hhalf) hx) (hχ_tsupp j hmem)
    let g : Fin 4 → EuclideanSpace ℝ (Fin (m + 1)) → ℝ
      | 0 => fun u ↦ ⟪(4 : ℝ) • η, u⟫_ℝ
      | 1 => fun u ↦ W₁ (u - (4 : ℝ) • η) + ⟪(7 : ℝ) • η, u⟫_ℝ
      | 2 => fun u ↦ W₂ (u - (8 : ℝ) • η) + ⟪-((6 : ℝ) • η), u⟫_ℝ
      | 3 => fun u ↦ -⟪(9 : ℝ) • η, u⟫_ℝ
    have hg_smooth : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦ by
      fin_cases i
      · exact contDiff_const.inner ℝ contDiff_id
      · exact (hW₁.comp (contDiff_id.sub contDiff_const)).add (contDiff_const.inner ℝ contDiff_id)
      · exact (hW₂.comp (contDiff_id.sub contDiff_const)).add (contDiff_const.inner ℝ contDiff_id)
      · exact (contDiff_const.inner ℝ contDiff_id).neg
    let V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun u ↦ ∑ i : Fin 4, χ i u * g i u
    have hV_smooth : ContDiff ℝ ∞ V := ContDiff.sum fun i _ ↦ (hχ_smooth i).mul (hg_smooth i)
    have hV_cpt : HasCompactSupport V := by
      have hterm : ∀ i : Fin 4, HasCompactSupport (fun u ↦ χ i u * g i u) :=
        fun i ↦ (hχ_cpt i).mul_right
      have hV_add : V = (((fun u ↦ χ 0 u * g 0 u) + fun u ↦ χ 1 u * g 1 u) +
          fun u ↦ χ 2 u * g 2 u) + fun u ↦ χ 3 u * g 3 u := by ext u; simp [V, Fin.sum_univ_four]
      rw [hV_add]; exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)
    have hV_eq : ∀ (k : Fin 4) {x : EuclideanSpace ℝ (Fin (m + 1))},
        x ∈ Metric.closedBall (c k • η) (rad k) → gradient V x = gradient (g k) x := by
      intro k x hx; refine gradient_congr_of_eventuallyEq ?_
      have hev : ∀ i : Fin 4, (fun u ↦ χ i u * g i u) =ᶠ[𝓝 x]
          fun u ↦ if i = k then g k u else 0 := fun i ↦ by
        by_cases hik : i = k
        · subst hik; filter_upwards [hχ_one i x hx] with u hu; simp [hu]
        · filter_upwards [hχ_zero k i (Ne.symm hik) x hx] with u hu
          change χ i u = 0 at hu; simp [hik, hu]
      filter_upwards [hev 0, hev 1, hev 2, hev 3] with u h0 h1 h2 h3
      fin_cases k <;> simp [V, Fin.sum_univ_four, h0, h1, h2, h3]
    have hW₁_diff : Differentiable ℝ W₁ := hW₁.differentiable (by decide)
    have hW₂_diff : Differentiable ℝ W₂ := hW₂.differentiable (by decide)
    refine ⟨V, η, hV_smooth, hV_cpt, fun z hz ↦ ?_⟩
    set x := phaseQ z; set y := phaseP z
    have hnorm_z : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
    have hxR : ‖x‖ ≤ R := (norm_phaseQ_le z).trans hnorm_z
    have hyR : ‖y‖ ≤ R := (norm_phaseP_le z).trans hnorm_z
    have hy0_mem : y ∈ Metric.closedBall (c 0 • η) (rad 0) := by
      simpa [c, rad, mem_closedBall_zero_iff] using hyR
    have hgrad0 : gradient V y = (4 : ℝ) • η :=
      (hV_eq 0 hy0_mem).trans (gradient_inner_const_left _ _)
    set y₁ := x + (4 : ℝ) • η
    have hy1_mem : y₁ ∈ Metric.closedBall (c 1 • η) (rad 1) := by
      simpa [y₁, c, rad, mem_closedBall, dist_eq_norm] using hxR
    have hgrad1 : gradient V y₁ = gradient W₁ x + (7 : ℝ) • η := by
      rw [hV_eq 1 hy1_mem]
      simpa [g, y₁] using gradient_comp_sub_add_inner hW₁_diff ((4 : ℝ) • η) ((7 : ℝ) • η) y₁
    set u₁ := y + gradient W₁ x
    have hu₁M : ‖u₁‖ ≤ M₁ := (norm_add_le _ _).trans (add_le_add hyR
      ((hB₁ x (by simpa [mem_closedBall_zero_iff] using hxR)).trans (le_max_right 0 B₁)))
    set y₂ := u₁ + (8 : ℝ) • η
    have hy2_mem : y₂ ∈ Metric.closedBall (c 2 • η) (rad 2) := by
      simpa [y₂, c, rad, mem_closedBall, dist_eq_norm] using hu₁M
    have hgrad2 : gradient V y₂ = gradient W₂ u₁ - (6 : ℝ) • η := by
      rw [hV_eq 2 hy2_mem]
      simpa [g, y₂, sub_eq_add_neg] using
        gradient_comp_sub_add_inner hW₂_diff ((8 : ℝ) • η) (-((6 : ℝ) • η)) y₂
    set u₂ := x + gradient W₂ u₁
    have hu₂M : ‖u₂‖ ≤ M₂ := (norm_add_le _ _).trans (add_le_add hxR
      ((hB₂ u₁ (by simpa [mem_closedBall_zero_iff] using hu₁M)).trans (le_max_right 0 B₂)))
    set y₃ := u₂ - η
    have hy3_mem : y₃ ∈ Metric.closedBall (c 3 • η) (rad 3) := by
      simpa [y₃, c, rad, mem_closedBall, dist_eq_norm, sub_eq_add_neg] using hu₂M
    have hgrad3 : gradient V y₃ = -(9 : ℝ) • η := by
      rw [hV_eq 3 hy3_mem]
      change gradient (-(fun u ↦ ⟪(9 : ℝ) • η, u⟫_ℝ)) y₃ = _
      rw [TauCeti.gradient_neg, gradient_inner_const_left, neg_smul]
    have hstep1 : henonStep V η z = phasePair (y + η) y₁ := by
      conv_lhs => rw [← phasePair_phaseQ_phaseP z]; rw [henonStep_phasePair, hgrad0]
    have hstep2 : henonStep V η (phasePair (y + η) y₁) = phasePair (x + (5 : ℝ) • η) y₂ := by
      rw [henonStep_phasePair, hgrad1]; congr 1 <;> [simp [y₁]; simp [y₂, u₁]] <;> module
    have hstep3 : henonStep V η (phasePair (x + (5 : ℝ) • η) y₂) =
        phasePair (u₁ + (9 : ℝ) • η) y₃ := by
      rw [henonStep_phasePair, hgrad2]; congr 1 <;> [simp [y₂]; simp [y₃, u₂]] <;> module
    have hstep4 : henonStep V η (phasePair (u₁ + (9 : ℝ) • η) y₃) = phasePair u₂ u₁ := by
      rw [henonStep_phasePair, hgrad3]; refine phasePair_inj.mpr ⟨by simp [y₃], by module⟩
    rw [henonLayer_apply, hstep1, hstep2, hstep3, hstep4]

/-- Every smooth upper potential shear `upperPotentialShear W` is realized identically on
`closedBall 0 R` by a single smooth compactly supported four-fold Hénon layer. -/
theorem exists_henonLayer_eq_upperPotentialShear_on_closedBall {R : ℝ} (hR : 0 ≤ R)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : ContDiff ℝ ∞ W) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
          henonLayer V η z = upperPotentialShear W z := by
  obtain ⟨V, η, hVs, hVc, hVz⟩ :=
    exists_henonLayer_eq_shear_pair_on_closedBall hR (W₁ := 0) contDiff_const hW
  exact ⟨V, η, hVs, hVc, fun z hz ↦ by simpa [upperPotentialShear] using hVz z hz⟩

/-- Every smooth lower potential shear `lowerPotentialShear W` is realized identically on
`closedBall 0 R` by a single smooth compactly supported four-fold Hénon layer. -/
theorem exists_henonLayer_eq_lowerPotentialShear_on_closedBall {R : ℝ} (hR : 0 ≤ R)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hW : ContDiff ℝ ∞ W) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
          henonLayer V η z = lowerPotentialShear W z := by
  obtain ⟨V, η, hVs, hVc, hVz⟩ :=
    exists_henonLayer_eq_shear_pair_on_closedBall hR hW (W₂ := 0) contDiff_const
  exact ⟨V, η, hVs, hVc, fun z hz ↦ by simpa [lowerPotentialShear] using hVz z hz⟩

/-- Every constant phase-space translation `z ↦ z + c` is realized identically on `closedBall 0 R`
by a single smooth compactly supported four-fold Hénon layer. -/
theorem exists_henonLayer_eq_add_const_on_closedBall {R : ℝ} (hR : 0 ≤ R)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ∃ (V : EuclideanSpace ℝ (Fin n) → ℝ) (η : EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
        ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) R,
          henonLayer V η z = z + c := by
  obtain ⟨V, η, hVs, hVc, hVz⟩ := exists_henonLayer_eq_shear_pair_on_closedBall hR
    (W₁ := fun u ↦ ⟪phaseP c, u⟫_ℝ) (W₂ := fun u ↦ ⟪phaseQ c, u⟫_ℝ)
    (contDiff_const.inner ℝ contDiff_id) (contDiff_const.inner ℝ contDiff_id)
  refine ⟨V, η, hVs, hVc, fun z hz ↦ ?_⟩
  rw [hVz z hz, gradient_inner_const_left, gradient_inner_const_left, ← phasePair_add,
    phasePair_phaseQ_phaseP, phasePair_phaseQ_phaseP]

end ShearRealization

/-! ### Uniform `C¹`-gradient perturbation stability of finite Hénon compositions -/

section PerturbationStability

variable {n : ℕ}

private lemma norm_henonStep_sub_henonStep (V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖henonStep V₁ η z - henonStep V₂ η z‖ =
      ‖gradient V₁ (phaseP z) - gradient V₂ (phaseP z)‖ := by
  rw [henonStep_def, henonStep_def, phasePair_sub, sub_self, add_sub_add_left_eq_sub,
    norm_phasePair_zero_left]

private lemma exists_comp_perturbation_bound
    {F G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hF : Continuous F) (hG : Continuous G)
    {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K' : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (δ₁ : ℝ),
      IsCompact K' ∧ 0 < δ₁ ∧
        ∀ F' G' : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n),
          (∀ z ∈ K, ‖F' z - F z‖ < δ₁) → (∀ w ∈ K', ‖G' w - G w‖ < ε / 2) →
          ∀ z ∈ K, ‖G' (F' z) - G (F z)‖ < ε := by
  obtain ⟨B, hB⟩ := (hK.image hF).isBounded.subset_closedBall 0
  set R₁ := max 0 B
  have hFK : ∀ z ∈ K, ‖F z‖ ≤ R₁ := fun z hz ↦ by
    have hBz : ‖F z‖ ≤ B := by simpa [mem_closedBall_zero_iff] using hB (mem_image_of_mem F hz)
    exact hBz.trans (le_max_right 0 B)
  let K' := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (R₁ + 1)
  have hK' : IsCompact K' := isCompact_closedBall 0 (R₁ + 1)
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK'.uniformContinuousOn_of_continuous hG.continuousOn) (ε / 2) (half_pos hε)
  refine ⟨K', min 1 δ_uc, hK', lt_min one_pos hδ_uc_pos, fun F' G' hF' hG' z hz ↦ ?_⟩
  have hFz_mem : F z ∈ K' := by rw [mem_closedBall_zero_iff]; linarith [hFK z hz]
  have hF'z_lt : ‖F' z - F z‖ < min 1 δ_uc := hF' z hz
  have hF'z_mem : F' z ∈ K' := by
    rw [mem_closedBall_zero_iff]
    calc ‖F' z‖ = ‖F z + (F' z - F z)‖ := by abel_nf
      _ ≤ ‖F z‖ + ‖F' z - F z‖ := norm_add_le _ _
      _ ≤ R₁ + 1 := by linarith [hFK z hz, hF'z_lt.trans_le (min_le_left 1 δ_uc)]
  have hG_diff : ‖G (F' z) - G (F z)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ_uc (F' z) hF'z_mem (F z) hFz_mem
      (by simpa [dist_eq_norm] using hF'z_lt.trans_le (min_le_right 1 δ_uc))
  calc ‖G' (F' z) - G (F z)‖ = ‖(G' (F' z) - G (F' z)) + (G (F' z) - G (F z))‖ := by abel_nf
    _ ≤ ‖G' (F' z) - G (F' z)‖ + ‖G (F' z) - G (F z)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hG' (F' z) hF'z_mem) hG_diff
    _ = ε := add_halves ε

private lemma exists_henonStep_iterate_sub_lt :
    ∀ (r : ℕ) {V : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 2 V →
      ∀ (η : EuclideanSpace ℝ (Fin n)) {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))},
        IsCompact K → ∀ {ε : ℝ}, 0 < ε →
        ∃ R₀ > 0, ∃ δ > 0, ∀ Vtilde : EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀,
            ‖gradient Vtilde u - gradient V u‖ < δ) →
          ∀ z ∈ K, ‖(henonStep Vtilde η)^[r] z - (henonStep V η)^[r] z‖ < ε
  | 0, _, _, _, _, _, _, hε => ⟨1, one_pos, 1, one_pos, fun _ _ _ _ ↦ by simpa using hε⟩
  | r + 1, V, hV, η, K, hK, ε, hε => by
    have hS_cont : Continuous (henonStep V η) :=
      (contDiff_henonStep (k := 1) (by simpa only [one_add_one_eq_two] using hV) η).continuous
    obtain ⟨K', δ₁, hK', hδ₁, hcomb⟩ :=
      exists_comp_perturbation_bound (hS_cont.iterate r) hS_cont hK hε
    obtain ⟨R₁, hR₁, δ_r, hδ_r, hih⟩ := exists_henonStep_iterate_sub_lt r hV η hK hδ₁
    obtain ⟨B, hB⟩ := hK'.isBounded.subset_closedBall 0
    refine ⟨max R₁ (max 1 B), lt_of_lt_of_le hR₁ (le_max_left _ _),
      min δ_r (ε / 2), lt_min hδ_r (half_pos hε), fun Vtilde hVtilde z hz ↦ ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hcomb ((henonStep Vtilde η)^[r]) (henonStep Vtilde η) ?_ ?_ z hz
    · exact hih Vtilde fun u hu ↦ (hVtilde u
        (closedBall_subset_closedBall (le_max_left _ _) hu)).trans_le (min_le_left _ _)
    · intro w hw
      have hwB : ‖w‖ ≤ B := by simpa [mem_closedBall_zero_iff] using hB hw
      have hw_norm := (norm_phaseP_le w).trans (hwB.trans (le_max_right 1 B))
      rw [norm_henonStep_sub_henonStep]
      exact (hVtilde (phaseP w) (mem_closedBall_zero_iff.mpr
        (hw_norm.trans (le_max_right R₁ _)))).trans_le (min_le_right _ _)

/-- **Uniform perturbation stability of finite Hénon compositions**: for any `M : ℕ`, `C²`
potentials `V : Fin M → EuclideanSpace ℝ (Fin n) → ℝ`, shifts
`η : Fin M → EuclideanSpace ℝ (Fin n)`, compact set `K ⊆ EuclideanSpace ℝ (Fin n ⊕ Fin n)`, and
`ε > 0`, there exist `R₀ > 0` and `δ > 0` such that uniformly `δ`-approximating every gradient
`∇(V j)` on `closedBall 0 R₀` perturbs the composite four-fold Hénon map on `K` by less than `ε`. -/
theorem exists_henonComp_sub_lt_of_gradient_sub_lt :
    ∀ {M : ℕ} {V : Fin M → EuclideanSpace ℝ (Fin n) → ℝ}, (∀ j, ContDiff ℝ 2 (V j)) →
      ∀ (η : Fin M → EuclideanSpace ℝ (Fin n))
        {K : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}, IsCompact K → ∀ {ε : ℝ}, 0 < ε →
      ∃ R₀ > 0, ∃ δ > 0, ∀ Vtilde : Fin M → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ j, ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀,
          ‖gradient (Vtilde j) u - gradient (V j) u‖ < δ) →
        ∀ z ∈ K, ‖henonComp (List.ofFn fun j ↦ (Vtilde j, η j)) z -
          henonComp (List.ofFn fun j ↦ (V j, η j)) z‖ < ε
  | 0, _, _, _, _, _, _, hε => ⟨1, one_pos, 1, one_pos, fun _ _ _ _ ↦ by simpa using hε⟩
  | M + 1, V, hV, η, K, hK, ε, hε => by
    have hH0_cont : Continuous (henonLayer (V 0) (η 0)) := (contDiff_henonLayer (k := 1)
      (by simpa only [one_add_one_eq_two] using hV 0) (η 0)).continuous
    have hrest_cont : Continuous (henonComp (List.ofFn fun j : Fin M ↦ (V j.succ, η j.succ))) :=
      (contDiff_henonComp (k := 1) fun p hp ↦ by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
        simpa only [one_add_one_eq_two] using hV j.succ).continuous
    obtain ⟨K', δ₁, hK', hδ₁, hcomb⟩ := exists_comp_perturbation_bound hH0_cont hrest_cont hK hε
    obtain ⟨R₁, hR₁, δ_head, hδ_head, hhead⟩ :=
      exists_henonStep_iterate_sub_lt 4 (hV 0) (η 0) hK hδ₁
    obtain ⟨R₂, hR₂, δ_rest, hδ_rest, hrest⟩ := exists_henonComp_sub_lt_of_gradient_sub_lt
      (fun j : Fin M ↦ hV j.succ) (fun j : Fin M ↦ η j.succ) hK' (half_pos hε)
    refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left R₁ R₂),
      min δ_head δ_rest, lt_min hδ_head hδ_rest, fun Vtilde hVtilde z hz ↦ ?_⟩
    simp only [List.ofFn_succ, henonComp_cons, Function.comp_apply]
    refine hcomb (henonLayer (Vtilde 0) (η 0))
      (henonComp (List.ofFn fun j : Fin M ↦ (Vtilde j.succ, η j.succ))) ?_ ?_ z hz
    · exact hhead (Vtilde 0) fun u hu ↦ (hVtilde 0 u
        (closedBall_subset_closedBall (le_max_left R₁ R₂) hu)).trans_le (min_le_left _ _)
    · exact hrest (fun j ↦ Vtilde j.succ) fun j u hu ↦ (hVtilde j.succ u
        (closedBall_subset_closedBall (le_max_right R₁ R₂) hu)).trans_le (min_le_right _ _)

end PerturbationStability

end Dynamics
