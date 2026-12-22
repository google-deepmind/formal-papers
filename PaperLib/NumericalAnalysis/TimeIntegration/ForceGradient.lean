module

public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Force-Gradient and Hessian-Free Symplectic Integrators

Developed under standard Lean axioms, fourth-order force-gradient and Chin–Omelyan Hessian-free
splitting integrators for $H(q, p) = \frac{1}{2}\langle p, M p\rangle + V(q)$ on real normed and
inner-product spaces: Lie brackets $[P, [K, P]]$, self-adjoint reversibility, $\mathcal{O}(h^5)$
agreement, Fréchet symplecticity and 2D cubic counterexamples, and `IsVolumePreservingMap`.

## Main declarations
- Vector fields (`NumericalAnalysis`): `kineticVectorField`, `potentialVectorField`,
  `forceGradientVectorField`, `lieBracket_kinetic_potential`, `forceGradientVectorField_eq`,
  `coordGrad`, `coordHess`, `coordGrad_effectivePotential`.
- Steps & schemes: `positionUpdate`, `momentumUpdate`, `forceGradientStep`, `hessianFreeStep`,
  `ForceGradientStage`, `forceGradientIntegrator`, `hessianFreeIntegrator`, `IsConsistentStages`,
  `IsVelocitySymmetric`, `IsPositionSymmetric`, `IsSelfAdjointStages`,
  `IsSelfAdjointStages.forceGradientIntegrator_neg_cancel`,
  `IsSelfAdjointStages.hessianFreeIntegrator_neg_cancel`.
- Accuracy, symplecticity & volume: `norm_hessianFreeStep_sub_forceGradientStep_le`,
  `hessianFreeStep_sub_forceGradientStep_isBigO`, `hessianFreeStep_eq_forceGradientStep_of_linear`,
  `isSymplecticFDerivAt_forceGradientIntegrator`, `isSymplecticFDerivAt_hessianFreeStep_of_commute`,
  `isVolumePreservingMap_forceGradientIntegrator`, `isVolumePreservingMap_hessianFreeIntegrator`,
  `not_isSymplecticFDerivAt_hessianFreeStep_euclid2Cubic`,
  `not_coordSymplectic_hessianFreeStep_fin2`.

## References

* Kevin Schäfers, Jacob Finkenrath, Michael Günther, Francesco Knechtli, *Numerical stability of
  force-gradient integrators and their Hessian-free variants in lattice QCD simulations*,
  arXiv:2506.08813 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology InnerProductSpace Matrix

namespace NumericalAnalysis

/-! ### 1. Separable Hamiltonian Vector Fields and Iterated Lie Bracket -/

section PotentialVectorField
variable {E : Type*} [Zero E] [Neg E]
/-- Potential Hamiltonian vector field $P(q, p) = (0, -\nabla V(q))$ on `E × E`. -/
def potentialVectorField (gradV : E → E) (z : E × E) : E × E := (0, -gradV z.1)
lemma potentialVectorField_def (gradV : E → E) (z : E × E) :
    potentialVectorField gradV z = (0, -gradV z.1) := rfl
@[simp, grind =] lemma potentialVectorField_fst (gradV : E → E) (z : E × E) :
    (potentialVectorField gradV z).1 = 0 := rfl
@[simp, grind =] lemma potentialVectorField_snd (gradV : E → E) (z : E × E) :
    (potentialVectorField gradV z).2 = -gradV z.1 := rfl
end PotentialVectorField

section VectorFields
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Kinetic Hamiltonian vector field $K(q, p) = (M p, 0)$ on `E × E`. -/
def kineticVectorField (M : E →L[ℝ] E) (z : E × E) : E × E := (M z.2, 0)
lemma kineticVectorField_def (M : E →L[ℝ] E) (z : E × E) :
    kineticVectorField M z = (M z.2, 0) := rfl
@[simp, grind =] lemma kineticVectorField_fst (M : E →L[ℝ] E) (z : E × E) :
    (kineticVectorField M z).1 = M z.2 := rfl
@[simp, grind =] lemma kineticVectorField_snd (M : E →L[ℝ] E) (z : E × E) :
    (kineticVectorField M z).2 = 0 := rfl
/-- Iterated force-gradient vector field $[P, [K, P]]$ on `E × E`. -/
noncomputable def forceGradientVectorField (M : E →L[ℝ] E) (gradV : E → E) : E × E → E × E :=
  VectorField.lieBracket ℝ (potentialVectorField gradV)
    (VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV))
lemma forceGradientVectorField_def (M : E →L[ℝ] E) (gradV : E → E) :
    forceGradientVectorField M gradV = VectorField.lieBracket ℝ (potentialVectorField gradV)
      (VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV)) := rfl
private lemma hasFDerivAt_potentialVectorField {gradV : E → E} {L : E →L[ℝ] E} {z : E × E}
    (hgrad : HasFDerivAt gradV L z.1) :
    HasFDerivAt (potentialVectorField gradV)
      ((0 : (E × E) →L[ℝ] E).prod (-(L.comp (ContinuousLinearMap.fst ℝ E E)))) z := by
  convert (hasFDerivAt_const (0 : E) z).prodMk (hgrad.comp z hasFDerivAt_fst).neg using 1; rfl
/-- First Lie bracket $[K, P](q, p) = (M \nabla V(q), -D(\nabla V)(q)(M p))$ at a differentiable
point `z.1`. -/
theorem lieBracket_kinetic_potential (M : E →L[ℝ] E) (gradV : E → E) {z : E × E}
    (hgrad : DifferentiableAt ℝ gradV z.1) :
    VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV) z =
      (M (gradV z.1), -fderiv ℝ gradV z.1 (M z.2)) := by
  have hK : HasFDerivAt (kineticVectorField M)
      ((M.comp (ContinuousLinearMap.snd ℝ E E)).prod (0 : (E × E) →L[ℝ] E)) z :=
    (M.hasFDerivAt.comp z hasFDerivAt_snd).prodMk (hasFDerivAt_const (0 : E) z)
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [(hasFDerivAt_potentialVectorField hgrad.hasFDerivAt).fderiv, hK.fderiv]
  ext <;> simp [kineticVectorField_def, potentialVectorField_def]
/-- First Lie bracket $[K, P](q, p) = (M \nabla V(q), -D(\nabla V)(q)(M p))$ for $C^1$ `gradV`. -/
theorem lieBracket_kinetic_potential_of_contDiff (M : E →L[ℝ] E) {gradV : E → E}
    (hgrad : ContDiff ℝ 1 gradV) (z : E × E) :
    VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV) z =
      (M (gradV z.1), -fderiv ℝ gradV z.1 (M z.2)) :=
  lieBracket_kinetic_potential M gradV (hgrad.differentiable one_ne_zero z.1)
/-- Second iterated Lie bracket $[P, [K, P]](q, p) = (0, 2 \, D(\nabla V)(q)(M \nabla V(q)))$ for
$C^2$ `gradV`. -/
theorem forceGradientVectorField_eq (M : E →L[ℝ] E) {gradV : E → E}
    (hgrad : ContDiff ℝ 2 gradV) (z : E × E) :
    forceGradientVectorField M gradV z =
      (0, (2 : ℝ) • fderiv ℝ gradV z.1 (M (gradV z.1))) := by
  have hdiff_grad : Differentiable ℝ gradV := (hgrad.of_le one_le_two).differentiable one_ne_zero
  let W := VectorField.lieBracket ℝ (kineticVectorField M) (potentialVectorField gradV)
  have hW_eq : W = fun w : E × E ↦ (M (gradV w.1), -fderiv ℝ gradV w.1 (M w.2)) :=
    funext fun w ↦ lieBracket_kinetic_potential M gradV (hdiff_grad w.1)
  let L_apply : (E × E) →L[ℝ] E :=
    (fderiv ℝ gradV z.1).comp (M.comp (ContinuousLinearMap.snd ℝ E E)) +
      ((fderiv ℝ (fderiv ℝ gradV) z.1).comp (ContinuousLinearMap.fst ℝ E E)).flip (M z.2)
  have hW_fderiv : HasFDerivAt W
      ((M.comp ((fderiv ℝ gradV z.1).comp (ContinuousLinearMap.fst ℝ E E))).prod (-L_apply)) z := by
    rw [hW_eq]
    exact (M.hasFDerivAt.comp z ((hdiff_grad z.1).hasFDerivAt.comp z hasFDerivAt_fst)).prodMk
      ((((hgrad.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero z.1).hasFDerivAt.comp z
        hasFDerivAt_fst).clm_apply (M.hasFDerivAt.comp z hasFDerivAt_snd)).neg
  rw [forceGradientVectorField_def]
  change VectorField.lieBracket ℝ (potentialVectorField gradV) W z = _
  rw [VectorField.lieBracket_eq]; dsimp only
  rw [hW_fderiv.fderiv, (hasFDerivAt_potentialVectorField (hdiff_grad z.1).hasFDerivAt).fderiv,
    show W z = _ by rw [hW_eq]]
  ext <;> simp [potentialVectorField_def, L_apply, sub_neg_eq_add, two_smul]
end VectorFields

section Coordinates
variable {d : ℕ}
/-- Coordinate gradient $(\nabla V(q))_i = \partial_{q_i} V(q)$ on `Fin d → ℝ`. -/
noncomputable def coordGrad (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) (i : Fin d) : ℝ :=
  fderiv ℝ V q (Pi.single i 1)
lemma coordGrad_def (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) (i : Fin d) :
    coordGrad V q i = fderiv ℝ V q (Pi.single i 1) := rfl
/-- Coordinate Hessian entry $(\nabla^2 V(q))_{i, j} = \partial_{q_j} (\nabla V)_i(q)$ on
`Fin d → ℝ`. -/
noncomputable def coordHess (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) (i j : Fin d) : ℝ :=
  fderiv ℝ (fun x ↦ coordGrad V x i) q (Pi.single j 1)
lemma coordHess_def (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) (i j : Fin d) :
    coordHess V q i j = fderiv ℝ (fun x ↦ coordGrad V x i) q (Pi.single j 1) := rfl
/-- Smoothness transfer from $V \in C^{n+1}(\mathbb{R}^d, \mathbb{R})$ to `coordGrad V`. -/
theorem contDiff_coordGrad {n : ℕ} {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ (n + 1) V) :
    ContDiff ℝ n (coordGrad V) :=
  contDiff_pi.mpr fun _ ↦
    ContDiff.fderiv_apply (hV.comp contDiff_snd) contDiff_id contDiff_const (le_refl _)
/-- Symmetry of mixed partial derivatives `coordHess V q i j = coordHess V q j i` for $C^2$ `V`. -/
theorem coordHess_comm {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) (q : Fin d → ℝ) (i j : Fin d) :
    coordHess V q i j = coordHess V q j i := by
  have hclm : ∀ k : Fin d, fderiv ℝ (fun x ↦ fderiv ℝ V x (Pi.single k 1)) q =
      fderiv ℝ V q ∘SL 0 + (fderiv ℝ (fderiv ℝ V) q).flip (Pi.single k 1) := fun k ↦
    (((hV.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero q).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single k (1 : ℝ)) q)).fderiv
  rw [coordHess_def, coordHess_def]
  change fderiv ℝ (fun x ↦ fderiv ℝ V x (Pi.single i 1)) q (Pi.single j 1) =
    fderiv ℝ (fun x ↦ fderiv ℝ V x (Pi.single j 1)) q (Pi.single i 1)
  rw [hclm i, hclm j]; simpa using (hV.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
    (Pi.single j 1) (Pi.single i 1)
/-- Coordinate formula for the second component of `forceGradientVectorField` on `Fin d → ℝ`. -/
theorem forceGradientVectorField_snd_apply_coords {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    (M : Matrix (Fin d) (Fin d) ℝ) (q p : Fin d → ℝ) (i : Fin d) :
    (forceGradientVectorField (Matrix.toLin' M).toContinuousLinearMap
      (coordGrad V) (q, p)).2 i =
      2 * ∑ j : Fin d, ∑ k : Fin d, coordGrad V q k * M j k * coordHess V q i j := by
  have hgradV : ContDiff ℝ 2 (coordGrad V) := contDiff_coordGrad (n := 2) hV
  rw [forceGradientVectorField_eq (Matrix.toLin' M).toContinuousLinearMap hgradV (q, p)]
  simp only [Pi.smul_apply, smul_eq_mul]; congr 1
  let v : Fin d → ℝ := (Matrix.toLin' M).toContinuousLinearMap (coordGrad V q)
  have hL_apply : fderiv ℝ (coordGrad V) q v =
      ∑ j : Fin d, v j • fderiv ℝ (coordGrad V) q (Pi.single j 1) := by
    conv_lhs => rw [show v = ∑ j : Fin d, v j • Pi.single j 1 by
      ext r; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  rw [hL_apply, Finset.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hf_pi : fderiv ℝ (coordGrad V) q (Pi.single j 1) i = coordHess V q i j := by
    change (fderiv ℝ (fun x r ↦ coordGrad V x r) q (Pi.single j 1)) i = _
    rw [fderiv_pi (fun r ↦ differentiableAt_pi.mp
      ((hgradV.of_le one_le_two).differentiable one_ne_zero q) r),
      ContinuousLinearMap.pi_apply, coordHess_def]
  have hvj : v j = ∑ k : Fin d, coordGrad V q k * M j k := by
    change (M *ᵥ coordGrad V q) j = _; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [Pi.smul_apply, smul_eq_mul, hf_pi, hvj, Finset.sum_mul]
/-- Gradient of $\mathcal{C}(q) = \frac{1}{2} \sum_{j,k} \partial_j V(q) M_{jk} \partial_k V(q)$ for
symmetric $M$. -/
theorem coordGrad_effectivePotential {V : (Fin d → ℝ) → ℝ} (hV : ContDiff ℝ 3 V)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (q : Fin d → ℝ) (i : Fin d) :
    coordGrad (fun x ↦ (1 / 2 : ℝ) *
      ∑ j : Fin d, ∑ k : Fin d, coordGrad V x j * M j k * coordGrad V x k) q i =
      ∑ j : Fin d, ∑ k : Fin d, coordGrad V q k * M j k * coordHess V q i j := by
  have hdiff_comp : ∀ r : Fin d, DifferentiableAt ℝ (fun x ↦ coordGrad V x r) q := fun r ↦
    differentiableAt_pi.mp (((contDiff_coordGrad (n := 2) hV).of_le one_le_two).differentiable
      one_ne_zero q) r
  have hterm_diff : ∀ j k : Fin d,
      DifferentiableAt ℝ (fun x ↦ coordGrad V x j * M j k * coordGrad V x k) q :=
    fun j k ↦ ((hdiff_comp j).mul_const (M j k)).mul (hdiff_comp k)
  have hinner_diff : ∀ j : Fin d,
      DifferentiableAt ℝ (fun x ↦ ∑ k : Fin d, coordGrad V x j * M j k * coordGrad V x k) q :=
    fun j ↦ DifferentiableAt.fun_sum fun k _ ↦ hterm_diff j k
  rw [coordGrad_def, ((DifferentiableAt.fun_sum fun j _ ↦
      hinner_diff j).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv,
    (HasFDerivAt.fun_sum fun j _ ↦ (hinner_diff j).hasFDerivAt).fderiv,
    smul_apply, smul_eq_mul, sum_apply,
    show (∑ j : Fin d, fderiv ℝ
        (fun x ↦ ∑ k : Fin d, coordGrad V x j * M j k * coordGrad V x k) q (Pi.single i 1)) =
        ∑ j : Fin d, ∑ k : Fin d, (coordHess V q j i * M j k * coordGrad V q k +
          coordGrad V q j * M j k * coordHess V q k i) by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(HasFDerivAt.fun_sum fun k _ ↦ (hterm_diff j k).hasFDerivAt).fderiv, sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hd := (((hdiff_comp j).hasFDerivAt.mul_const (M j k)).mul
        (hdiff_comp k).hasFDerivAt).fderiv
      change fderiv ℝ ((fun x ↦ coordGrad V x j * M j k) * (fun x ↦ coordGrad V x k)) q
        (Pi.single i 1) = _
      rw [hd]; simp only [add_apply, smul_apply, smul_eq_mul, coordHess_def]; ring]
  simp_rw [Finset.sum_add_distrib]; rw [mul_add,
    show (∑ j : Fin d, ∑ k : Fin d, coordHess V q j i * M j k * coordGrad V q k) =
      ∑ j : Fin d, ∑ k : Fin d, coordGrad V q k * M j k * coordHess V q i j from
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [coordHess_comm (hV.of_le (by decide)) q j i]; ring,
    show (∑ j : Fin d, ∑ k : Fin d, coordGrad V q j * M j k * coordHess V q k i) =
      ∑ j : Fin d, ∑ k : Fin d, coordGrad V q k * M j k * coordHess V q i j by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show M k j = M j k by simpa [Matrix.transpose_apply] using congrFun (congrFun hM j) k,
        coordHess_comm (hV.of_le (by decide)) q j i]]
  linarith
end Coordinates

/-! ### 2. Subsystem Flows, Force-Gradient Steps, and Hessian-Free Steps -/

section Steps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Exact position drift update $(q, p) \mapsto (q + t M p, p)$ for `kineticVectorField`. -/
def positionUpdate (M : E →L[ℝ] E) (t : ℝ) (z : E × E) : E × E := (z.1 + t • M z.2, z.2)
lemma positionUpdate_def (M : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    positionUpdate M t z = (z.1 + t • M z.2, z.2) := rfl
@[simp, grind =] lemma positionUpdate_fst (M : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    (positionUpdate M t z).1 = z.1 + t • M z.2 := rfl
@[simp, grind =] lemma positionUpdate_snd (M : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    (positionUpdate M t z).2 = z.2 := rfl
/-- Exact momentum kick update $(q, p) \mapsto (q, p - t \nabla V(q))$. -/
def momentumUpdate (gradV : E → E) (t : ℝ) (z : E × E) : E × E := (z.1, z.2 - t • gradV z.1)
lemma momentumUpdate_def (gradV : E → E) (t : ℝ) (z : E × E) :
    momentumUpdate gradV t z = (z.1, z.2 - t • gradV z.1) := rfl
@[simp, grind =] lemma momentumUpdate_fst (gradV : E → E) (t : ℝ) (z : E × E) :
    (momentumUpdate gradV t z).1 = z.1 := rfl
@[simp, grind =] lemma momentumUpdate_snd (gradV : E → E) (t : ℝ) (z : E × E) :
    (momentumUpdate gradV t z).2 = z.2 - t • gradV z.1 := rfl
/-- Time-derivative identity for `positionUpdate` along `kineticVectorField`. -/
theorem hasDerivAt_positionUpdate (M : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    HasDerivAt (fun s : ℝ ↦ positionUpdate M s z) (kineticVectorField M (positionUpdate M t z)) t :=
  (by simpa using ((hasDerivAt_id t).smul_const (M z.2)).const_add z.1 :
    HasDerivAt (fun s : ℝ ↦ z.1 + s • M z.2) (M z.2) t).prodMk (hasDerivAt_const t z.2)
/-- Time-derivative identity for `momentumUpdate` along `potentialVectorField`. -/
theorem hasDerivAt_momentumUpdate (gradV : E → E) (t : ℝ) (z : E × E) :
    HasDerivAt (fun s : ℝ ↦ momentumUpdate gradV s z)
      (potentialVectorField gradV (momentumUpdate gradV t z)) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ z.2 - s • gradV z.1) (0 - (1 : ℝ) • gradV z.1) t :=
    (hasDerivAt_const t z.2).sub ((hasDerivAt_id t).smul_const (gradV z.1))
  rw [zero_sub, one_smul] at h2; exact (hasDerivAt_const t z.1).prodMk h2
@[simp, grind =] theorem positionUpdate_zero (M : E →L[ℝ] E) (z : E × E) :
    positionUpdate M 0 z = z := by ext <;> simp
theorem positionUpdate_add (M : E →L[ℝ] E) (s t : ℝ) (z : E × E) :
    positionUpdate M s (positionUpdate M t z) = positionUpdate M (s + t) z := by
  ext <;> [simp [add_smul]; rfl]; abel
@[simp, grind =] theorem positionUpdate_neg_cancel (M : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    positionUpdate M (-t) (positionUpdate M t z) = z := by
  rw [positionUpdate_add, neg_add_cancel, positionUpdate_zero]
@[simp, grind =] theorem positionUpdate_cancel_neg (M : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    positionUpdate M t (positionUpdate M (-t) z) = z := by
  rw [positionUpdate_add, add_neg_cancel, positionUpdate_zero]
@[simp, grind =] theorem momentumUpdate_zero (gradV : E → E) (z : E × E) :
    momentumUpdate gradV 0 z = z := by ext <;> simp
theorem momentumUpdate_add (gradV : E → E) (s t : ℝ) (z : E × E) :
    momentumUpdate gradV s (momentumUpdate gradV t z) = momentumUpdate gradV (s + t) z := by
  ext <;> [rfl; (simp [add_smul]; abel)]
@[simp, grind =] theorem momentumUpdate_neg_cancel (gradV : E → E) (t : ℝ) (z : E × E) :
    momentumUpdate gradV (-t) (momentumUpdate gradV t z) = z := by
  rw [momentumUpdate_add, neg_add_cancel, momentumUpdate_zero]
@[simp, grind =] theorem momentumUpdate_cancel_neg (gradV : E → E) (t : ℝ) (z : E × E) :
    momentumUpdate gradV t (momentumUpdate gradV (-t) z) = z := by
  rw [momentumUpdate_add, add_neg_cancel, momentumUpdate_zero]
/-- Bridge between `positionUpdate` and `SeparableSplitting.kickStep`. -/
theorem positionUpdate_eq_kickStep (M : E →L[ℝ] E) (t : ℝ) (z : E × E) :
    positionUpdate M t z = SeparableSplitting.kickStep (fun p ↦ M p) t z := rfl
/-- Bridge between `momentumUpdate` and `SeparableSplitting.driftStep`. -/
theorem momentumUpdate_eq_driftStep (gradV : E → E) (t : ℝ) (z : E × E) :
    momentumUpdate gradV t z = SeparableSplitting.driftStep (fun q ↦ -gradV q) t z := by
  ext <;> [rfl;
    simp [momentumUpdate_snd, SeparableSplitting.driftStep_snd, sub_eq_add_neg, smul_neg]]
/-- Exact force-gradient step
$(q, p) \mapsto (q, p - b h \nabla V(q) + 2 c h^3 D(\nabla V)(q)(M\nabla V(q)))$. -/
noncomputable def forceGradientStep (M : E →L[ℝ] E) (gradV : E → E) (b c h : ℝ)
    (z : E × E) : E × E :=
  (z.1, z.2 - (b * h) • gradV z.1 + (2 * c * h ^ 3) • fderiv ℝ gradV z.1 (M (gradV z.1)))
lemma forceGradientStep_def (M : E →L[ℝ] E) (gradV : E → E) (b c h : ℝ) (z : E × E) :
    forceGradientStep M gradV b c h z = (z.1, z.2 - (b * h) • gradV z.1 +
      (2 * c * h ^ 3) • fderiv ℝ gradV z.1 (M (gradV z.1))) := rfl
@[simp, grind =] lemma forceGradientStep_fst (M : E →L[ℝ] E) (gradV : E → E) (b c h : ℝ)
    (z : E × E) : (forceGradientStep M gradV b c h z).1 = z.1 := rfl
@[simp, grind =] lemma forceGradientStep_snd (M : E →L[ℝ] E) (gradV : E → E) (b c h : ℝ)
    (z : E × E) : (forceGradientStep M gradV b c h z).2 =
      z.2 - (b * h) • gradV z.1 + (2 * c * h ^ 3) • fderiv ℝ gradV z.1 (M (gradV z.1)) := rfl
/-- Chin–Omelyan Hessian-free force-gradient momentum step using shifted gradient evaluation. -/
noncomputable def hessianFreeStep (M : E →L[ℝ] E) (gradV : E → E) (b c h : ℝ)
    (z : E × E) : E × E :=
  if b = 0 then z
  else (z.1, z.2 - (b * h) • gradV (z.1 - ((2 * c * h ^ 2) / b) • M (gradV z.1)))
lemma hessianFreeStep_def (M : E →L[ℝ] E) (gradV : E → E) (b c h : ℝ) (z : E × E) :
    hessianFreeStep M gradV b c h z = if b = 0 then z
      else (z.1, z.2 - (b * h) • gradV (z.1 - ((2 * c * h ^ 2) / b) • M (gradV z.1))) := rfl
@[simp, grind =] lemma hessianFreeStep_fst (M : E →L[ℝ] E) (gradV : E → E) (b c h : ℝ)
    (z : E × E) : (hessianFreeStep M gradV b c h z).1 = z.1 := by
  rw [hessianFreeStep_def]; split_ifs <;> rfl
lemma hessianFreeStep_of_ne_zero (M : E →L[ℝ] E) (gradV : E → E) {b : ℝ} (hb : b ≠ 0)
    (c h : ℝ) (z : E × E) : hessianFreeStep M gradV b c h z =
      (z.1, z.2 - (b * h) • gradV (z.1 - ((2 * c * h ^ 2) / b) • M (gradV z.1))) := by
  rw [hessianFreeStep_def]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hb
@[simp, grind =] lemma hessianFreeStep_zero_weight (M : E →L[ℝ] E) (gradV : E → E)
    (c h : ℝ) (z : E × E) : hessianFreeStep M gradV 0 c h z = z := by
  rw [hessianFreeStep_def]; exact ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0
@[simp, grind =] theorem forceGradientStep_c_zero (M : E →L[ℝ] E) (gradV : E → E)
    (b h : ℝ) (z : E × E) : forceGradientStep M gradV b 0 h z = momentumUpdate gradV (b * h) z := by
  ext <;> simp [forceGradientStep_def, momentumUpdate_def]
@[simp, grind =] theorem hessianFreeStep_c_zero (M : E →L[ℝ] E) (gradV : E → E)
    (b h : ℝ) (z : E × E) : hessianFreeStep M gradV b 0 h z = momentumUpdate gradV (b * h) z := by
  rw [hessianFreeStep_def]; split_ifs with hb
  · subst hb; simp
  · ext <;> simp [momentumUpdate_def]
theorem hessianFreeStep_c_zero_eq_forceGradientStep (M : E →L[ℝ] E) (gradV : E → E)
    (b h : ℝ) (z : E × E) :
    hessianFreeStep M gradV b 0 h z = forceGradientStep M gradV b 0 h z := by
  rw [hessianFreeStep_c_zero, forceGradientStep_c_zero]
@[simp, grind =] theorem forceGradientStep_zero_step (M : E →L[ℝ] E) (gradV : E → E)
    (b c : ℝ) (z : E × E) : forceGradientStep M gradV b c 0 z = z := by
  ext <;> simp [forceGradientStep_def]
@[simp, grind =] theorem hessianFreeStep_zero_step (M : E →L[ℝ] E) (gradV : E → E)
    (b c : ℝ) (z : E × E) : hessianFreeStep M gradV b c 0 z = z := by
  rw [hessianFreeStep_def]; split_ifs <;> [rfl; ext <;> simp]
/-- Exact step-negation reversibility of `forceGradientStep` for any `gradV`. -/
@[simp, grind =] theorem forceGradientStep_neg_cancel (M : E →L[ℝ] E) (gradV : E → E)
    (b c h : ℝ) (z : E × E) :
    forceGradientStep M gradV b c (-h) (forceGradientStep M gradV b c h z) = z := by
  ext <;> [rfl;
    (simp only [forceGradientStep_snd, forceGradientStep_fst, mul_neg, neg_smul];
     rw [show 2 * c * (-h) ^ 3 = -(2 * c * h ^ 3) by ring, neg_smul]; abel)]
@[simp, grind =] theorem forceGradientStep_cancel_neg (M : E →L[ℝ] E) (gradV : E → E)
    (b c h : ℝ) (z : E × E) :
    forceGradientStep M gradV b c h (forceGradientStep M gradV b c (-h) z) = z :=
  by simpa using forceGradientStep_neg_cancel M gradV b c (-h) z
/-- Exact step-negation reversibility of `hessianFreeStep` for any `gradV`. -/
@[simp, grind =] theorem hessianFreeStep_neg_cancel (M : E →L[ℝ] E) (gradV : E → E)
    (b c h : ℝ) (z : E × E) :
    hessianFreeStep M gradV b c (-h) (hessianFreeStep M gradV b c h z) = z := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [hessianFreeStep_of_ne_zero M gradV hb c h z, hessianFreeStep_of_ne_zero M gradV hb c (-h)]
    ext <;> [rfl; (simp only [mul_neg, neg_sq, neg_smul, sub_neg_eq_add]; abel)]
@[simp, grind =] theorem hessianFreeStep_cancel_neg (M : E →L[ℝ] E) (gradV : E → E)
    (b c h : ℝ) (z : E × E) :
    hessianFreeStep M gradV b c h (hessianFreeStep M gradV b c (-h) z) = z :=
  by simpa using hessianFreeStep_neg_cancel M gradV b c (-h) z
end Steps

/-! ### 3. Multi-Stage Integrators, Consistency, and Self-Adjoint Reversibility -/

section MultiStage

/-- Single stage $(a, b, c)$ of a force-gradient splitting integrator: position drift weight $a$,
momentum kick weight $b$, and force-gradient commutator weight $c$. -/
@[ext]
structure ForceGradientStage where
  /-- Position drift coefficient $a$. -/
  a : ℝ
  /-- Momentum kick coefficient $b$. -/
  b : ℝ
  /-- Force-gradient correction coefficient $c$. -/
  c : ℝ
/-- Converts a `ForceGradientStage` into `(a, b, c) : ℝ × ℝ × ℝ`. -/
def ForceGradientStage.toTriple (st : ForceGradientStage) : ℝ × ℝ × ℝ := (st.a, st.b, st.c)
lemma ForceGradientStage.toTriple_def (st : ForceGradientStage) :
    st.toTriple = (st.a, st.b, st.c) := rfl
@[simp, grind =] lemma ForceGradientStage.toTriple_fst (st : ForceGradientStage) :
    st.toTriple.1 = st.a := rfl
@[simp, grind =] lemma ForceGradientStage.toTriple_snd_fst (st : ForceGradientStage) :
    st.toTriple.2.1 = st.b := rfl
@[simp, grind =] lemma ForceGradientStage.toTriple_snd_snd (st : ForceGradientStage) :
    st.toTriple.2.2 = st.c := rfl

section IntegratorDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Multi-stage force-gradient integrator folding `stages` left-to-right. -/
noncomputable def forceGradientIntegrator (M : E →L[ℝ] E) (gradV : E → E)
    (stages : List ForceGradientStage) (h : ℝ) (z : E × E) : E × E :=
  stages.foldl
    (fun w st ↦ forceGradientStep M gradV st.b st.c h (positionUpdate M (st.a * h) w)) z
lemma forceGradientIntegrator_def (M : E →L[ℝ] E) (gradV : E → E)
    (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV stages h z = stages.foldl
      (fun w st ↦ forceGradientStep M gradV st.b st.c h (positionUpdate M (st.a * h) w)) z := rfl
@[simp, grind =] lemma forceGradientIntegrator_nil (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ)
    (z : E × E) : forceGradientIntegrator M gradV [] h z = z := rfl
@[simp, grind =] lemma forceGradientIntegrator_cons (M : E →L[ℝ] E) (gradV : E → E)
    (st : ForceGradientStage) (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (st :: stages) h z = forceGradientIntegrator M gradV stages h
      (forceGradientStep M gradV st.b st.c h (positionUpdate M (st.a * h) z)) := rfl
theorem forceGradientIntegrator_append (M : E →L[ℝ] E) (gradV : E → E)
    (s₁ s₂ : List ForceGradientStage) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV (s₁ ++ s₂) h z =
      forceGradientIntegrator M gradV s₂ h (forceGradientIntegrator M gradV s₁ h z) := by
  simp [forceGradientIntegrator_def, List.foldl_append]
@[simp, grind =] theorem forceGradientIntegrator_zero_step (M : E →L[ℝ] E) (gradV : E → E)
    (stages : List ForceGradientStage) (z : E × E) :
    forceGradientIntegrator M gradV stages 0 z = z := by
  induction stages generalizing z with | nil => rfl | cons _ _ ih => simp [ih]
/-- Multi-stage Hessian-free integrator folding `stages` left-to-right. -/
noncomputable def hessianFreeIntegrator (M : E →L[ℝ] E) (gradV : E → E)
    (stages : List ForceGradientStage) (h : ℝ) (z : E × E) : E × E :=
  stages.foldl
    (fun w st ↦ hessianFreeStep M gradV st.b st.c h (positionUpdate M (st.a * h) w)) z
lemma hessianFreeIntegrator_def (M : E →L[ℝ] E) (gradV : E → E)
    (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M gradV stages h z = stages.foldl
      (fun w st ↦ hessianFreeStep M gradV st.b st.c h (positionUpdate M (st.a * h) w)) z := rfl
@[simp, grind =] lemma hessianFreeIntegrator_nil (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ)
    (z : E × E) : hessianFreeIntegrator M gradV [] h z = z := rfl
@[simp, grind =] lemma hessianFreeIntegrator_cons (M : E →L[ℝ] E) (gradV : E → E)
    (st : ForceGradientStage) (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M gradV (st :: stages) h z = hessianFreeIntegrator M gradV stages h
      (hessianFreeStep M gradV st.b st.c h (positionUpdate M (st.a * h) z)) := rfl
theorem hessianFreeIntegrator_append (M : E →L[ℝ] E) (gradV : E → E)
    (s₁ s₂ : List ForceGradientStage) (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M gradV (s₁ ++ s₂) h z =
      hessianFreeIntegrator M gradV s₂ h (hessianFreeIntegrator M gradV s₁ h z) := by
  simp [hessianFreeIntegrator_def, List.foldl_append]
@[simp, grind =] theorem hessianFreeIntegrator_zero_step (M : E →L[ℝ] E) (gradV : E → E)
    (stages : List ForceGradientStage) (z : E × E) :
    hessianFreeIntegrator M gradV stages 0 z = z := by
  induction stages generalizing z with | nil => rfl | cons _ _ ih => simp [ih]
end IntegratorDefs

/-- First-order consistency of `stages`: $\sum_i a_i = 1$ and $\sum_i b_i = 1$. -/
def IsConsistentStages (stages : List ForceGradientStage) : Prop :=
  (stages.map (·.a)).sum = 1 ∧ (stages.map (·.b)).sum = 1
lemma isConsistentStages_def (stages : List ForceGradientStage) :
    IsConsistentStages stages = ((stages.map (·.a)).sum = 1 ∧ (stages.map (·.b)).sum = 1) := rfl
@[simp, grind =] lemma isConsistentStages_iff {stages : List ForceGradientStage} :
    IsConsistentStages stages ↔ (stages.map (·.a)).sum = 1 ∧ (stages.map (·.b)).sum = 1 := Iff.rfl
/-- Velocity-symmetric (kick-first / kick-last) palindromic condition on `stages`. -/
def IsVelocitySymmetric (stages : List ForceGradientStage) : Prop :=
  (∀ h0 : 0 < stages.length, stages[0].a = 0) ∧
    (∀ (i : ℕ) (hi : i + 1 < stages.length), stages[i + 1].a = stages[stages.length - 1 - i].a) ∧
    (∀ i : Fin stages.length, stages[i].b = stages[stages.length - 1 - i.val].b ∧
      stages[i].c = stages[stages.length - 1 - i.val].c)
lemma isVelocitySymmetric_def (stages : List ForceGradientStage) :
    IsVelocitySymmetric stages = ((∀ h0 : 0 < stages.length, stages[0].a = 0) ∧
      (∀ (i : ℕ) (hi : i + 1 < stages.length), stages[i + 1].a = stages[stages.length - 1 - i].a) ∧
      (∀ i : Fin stages.length, stages[i].b = stages[stages.length - 1 - i.val].b ∧
        stages[i].c = stages[stages.length - 1 - i.val].c)) := rfl
@[simp, grind =] lemma isVelocitySymmetric_iff {stages : List ForceGradientStage} :
    IsVelocitySymmetric stages ↔ (∀ h0 : 0 < stages.length, stages[0].a = 0) ∧
      (∀ (i : ℕ) (hi : i + 1 < stages.length), stages[i + 1].a = stages[stages.length - 1 - i].a) ∧
      (∀ i : Fin stages.length, stages[i].b = stages[stages.length - 1 - i.val].b ∧
        stages[i].c = stages[stages.length - 1 - i.val].c) := Iff.rfl
/-- Position-symmetric (drift-first / drift-last) palindromic condition on `stages`. -/
def IsPositionSymmetric (stages : List ForceGradientStage) : Prop :=
  (∀ h0 : 0 < stages.length, stages[stages.length - 1].b = 0 ∧ stages[stages.length - 1].c = 0) ∧
    (∀ i : Fin stages.length, stages[i].a = stages[stages.length - 1 - i.val].a) ∧
    (∀ (i : ℕ) (hi : i + 1 < stages.length),
      stages[i].b = stages[stages.length - 2 - i].b ∧
        stages[i].c = stages[stages.length - 2 - i].c)
lemma isPositionSymmetric_def (stages : List ForceGradientStage) :
    IsPositionSymmetric stages = ((∀ h0 : 0 < stages.length,
      stages[stages.length - 1].b = 0 ∧ stages[stages.length - 1].c = 0) ∧
      (∀ i : Fin stages.length, stages[i].a = stages[stages.length - 1 - i.val].a) ∧
      (∀ (i : ℕ) (hi : i + 1 < stages.length), stages[i].b = stages[stages.length - 2 - i].b ∧
        stages[i].c = stages[stages.length - 2 - i].c)) := rfl
@[simp, grind =] lemma isPositionSymmetric_iff {stages : List ForceGradientStage} :
    IsPositionSymmetric stages ↔ (∀ h0 : 0 < stages.length,
      stages[stages.length - 1].b = 0 ∧ stages[stages.length - 1].c = 0) ∧
      (∀ i : Fin stages.length, stages[i].a = stages[stages.length - 1 - i.val].a) ∧
      (∀ (i : ℕ) (hi : i + 1 < stages.length), stages[i].b = stages[stages.length - 2 - i].b ∧
        stages[i].c = stages[stages.length - 2 - i].c) := Iff.rfl
/-- Self-adjoint (time-symmetric) force-gradient stage list: velocity- or position-symmetric. -/
def IsSelfAdjointStages (stages : List ForceGradientStage) : Prop :=
  IsVelocitySymmetric stages ∨ IsPositionSymmetric stages
lemma isSelfAdjointStages_def (stages : List ForceGradientStage) :
    IsSelfAdjointStages stages = (IsVelocitySymmetric stages ∨ IsPositionSymmetric stages) := rfl
@[simp, grind =] lemma isSelfAdjointStages_iff {stages : List ForceGradientStage} :
    IsSelfAdjointStages stages ↔ IsVelocitySymmetric stages ∨ IsPositionSymmetric stages := Iff.rfl
theorem IsVelocitySymmetric.isSelfAdjointStages {stages : List ForceGradientStage}
    (h : IsVelocitySymmetric stages) : IsSelfAdjointStages stages := Or.inl h
theorem IsPositionSymmetric.isSelfAdjointStages {stages : List ForceGradientStage}
    (h : IsPositionSymmetric stages) : IsSelfAdjointStages stages := Or.inr h

section ElementaryStageReduction
private def elemFGList (stages : List ForceGradientStage) : List (ℝ ⊕ (ℝ × ℝ)) :=
  stages.flatMap (fun st ↦ [Sum.inl st.a, Sum.inr (st.b, st.c)])
private lemma elemFGList_length (stages : List ForceGradientStage) :
    (elemFGList stages).length = 2 * stages.length := by
  induction stages with
  | nil => rfl
  | cons _ _ ih => simp only [elemFGList] at ih ⊢; simp; omega
private lemma elemFGList_getElem_even (stages : List ForceGradientStage) (i : ℕ)
    (hi : i < stages.length) :
    (elemFGList stages)[2 * i]'(by rw [elemFGList_length]; omega) = Sum.inl (stages[i]'hi).a := by
  induction stages generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)
private lemma elemFGList_getElem_odd (stages : List ForceGradientStage) (i : ℕ)
    (hi : i < stages.length) :
    (elemFGList stages)[2 * i + 1]'(by rw [elemFGList_length]; omega) =
      Sum.inr ((stages[i]'hi).b, (stages[i]'hi).c) := by
  induction stages generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)
private def evalElemStages {E : Type*} (stepA : ℝ → E × E → E × E)
    (stepB : ℝ → ℝ → ℝ → E × E → E × E) (ws : List (ℝ ⊕ (ℝ × ℝ))) (h : ℝ) (z : E × E) : E × E :=
  ws.foldl (fun w st ↦ match st with
    | Sum.inl a => stepA (a * h) w | Sum.inr (b, c) => stepB b c h w) z
private lemma evalElemStages_append {E : Type*} (stepA : ℝ → E × E → E × E)
    (stepB : ℝ → ℝ → ℝ → E × E → E × E) (w₁ w₂ : List (ℝ ⊕ (ℝ × ℝ))) (h : ℝ) (z : E × E) :
    evalElemStages stepA stepB (w₁ ++ w₂) h z =
      evalElemStages stepA stepB w₂ h (evalElemStages stepA stepB w₁ h z) := by
  simp [evalElemStages, List.foldl_append]
private lemma foldl_stages_eq_evalElemStages {E : Type*} (stepA : ℝ → E × E → E × E)
    (stepB : ℝ → ℝ → ℝ → E × E → E × E) (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    stages.foldl (fun w st ↦ stepB st.b st.c h (stepA (st.a * h) w)) z =
      evalElemStages stepA stepB (elemFGList stages) h z := by
  induction stages generalizing z with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons, elemFGList, List.flatMap_cons,
      List.cons_append, List.nil_append, evalElemStages]; exact ih _
private lemma evalElemStages_reverse_neg {E : Type*} (stepA : ℝ → E × E → E × E)
    (stepB : ℝ → ℝ → ℝ → E × E → E × E)
    (hA_neg : ∀ t z, stepA (-t) (stepA t z) = z)
    (hB_neg : ∀ b c h z, stepB b c (-h) (stepB b c h z) = z)
    (ws : List (ℝ ⊕ (ℝ × ℝ))) (h : ℝ) (z : E × E) :
    evalElemStages stepA stepB ws.reverse (-h) (evalElemStages stepA stepB ws h z) = z := by
  induction ws generalizing z with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.reverse_cons, evalElemStages_append]
    change evalElemStages stepA stepB [st] (-h) (evalElemStages stepA stepB rest.reverse (-h)
      (evalElemStages stepA stepB rest h (evalElemStages stepA stepB [st] h z))) = z
    rw [ih]; cases st with
    | inl a =>
      simp only [evalElemStages, List.foldl_cons, List.foldl_nil, mul_neg]; exact hA_neg _ z
    | inr bc =>
      rcases bc with ⟨b, c⟩; simp only [evalElemStages, List.foldl_cons, List.foldl_nil]
      exact hB_neg b c h z
private lemma list_reverse_eq_of_even_odd {α : Type*} (l : List α) (m : ℕ)
    (hlen : l.length = 2 * m + 1)
    (heven : ∀ (i : ℕ) (h1 : 2 * i < l.length) (h2 : 2 * (m - i) < l.length),
      l[2 * i]'h1 = l[2 * (m - i)]'h2)
    (hodd : ∀ (i : ℕ) (h1 : 2 * i + 1 < l.length) (h2 : 2 * (m - 1 - i) + 1 < l.length),
      l[2 * i + 1]'h1 = l[2 * (m - 1 - i) + 1]'h2) : l.reverse = l := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_reverse]; have hk : k < 2 * m + 1 := hlen ▸ hk₂
  rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
  · have h := heven (k / 2) (by omega) (by omega)
    simp only [show 2 * (k / 2) = k by omega,
      show 2 * (m - k / 2) = l.length - 1 - k by omega] at h; exact h.symm
  · have h := hodd (k / 2) (by omega) (by omega)
    simp only [show 2 * (k / 2) + 1 = k by omega,
      show 2 * (m - 1 - k / 2) + 1 = l.length - 1 - k by omega] at h; exact h.symm
private lemma velocitySymmetric_core_reverse {st₀ : ForceGradientStage}
    {rest : List ForceGradientStage} (hsym : IsVelocitySymmetric (st₀ :: rest)) :
    (Sum.inr (st₀.b, st₀.c) :: elemFGList rest).reverse =
      Sum.inr (st₀.b, st₀.c) :: elemFGList rest := by
  have hlen_ef : (elemFGList rest).length = 2 * rest.length := elemFGList_length rest
  have heven_val : ∀ (i : ℕ) (hi : i < (st₀ :: rest).length)
      (hk : 2 * i < (Sum.inr (st₀.b, st₀.c) :: elemFGList rest).length),
      (Sum.inr (st₀.b, st₀.c) :: elemFGList rest)[2 * i]'hk =
        Sum.inr (((st₀ :: rest)[i]'hi).b, ((st₀ :: rest)[i]'hi).c) := fun i hi hk ↦ by
    cases i with
    | zero => rfl
    | succ j => exact elemFGList_getElem_odd rest j (Nat.lt_of_succ_lt_succ hi)
  refine list_reverse_eq_of_even_odd _ rest.length (by rw [List.length_cons, hlen_ef])
    (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ ?_)
  · have hi : i < (st₀ :: rest).length := by simp [hlen_ef] at h1; simp; omega
    rw [heven_val i hi h1, heven_val (rest.length - i) (by simp) h2]
    obtain ⟨hb, hc⟩ := hsym.2.2 ⟨i, hi⟩
    simp only [Fin.getElem_fin, List.length_cons, Nat.add_sub_cancel] at hb hc; rw [hb, hc]
  · have hi : i + 1 < (st₀ :: rest).length := by simp [hlen_ef] at h1; simp; omega
    have hlt : i < rest.length := by rw [List.length_cons] at hi; omega
    change (elemFGList rest)[2 * i]'(by omega) =
      (elemFGList rest)[2 * (rest.length - 1 - i)]'(by omega)
    rw [elemFGList_getElem_even rest i hlt,
      elemFGList_getElem_even rest (rest.length - 1 - i) (by omega)]
    have ha := hsym.2.1 i hi
    simp only [show (st₀ :: rest).length - 1 - i = (rest.length - 1 - i) + 1 by
      rw [List.length_cons]; omega] at ha; exact congrArg Sum.inl ha
private lemma positionSymmetric_core_reverse {front : List ForceGradientStage}
    {stLast : ForceGradientStage} (hsym : IsPositionSymmetric (front ++ [stLast])) :
    (elemFGList front ++ [Sum.inl stLast.a]).reverse =
      elemFGList front ++ [Sum.inl stLast.a] := by
  have hlen_ef : (elemFGList front).length = 2 * front.length := elemFGList_length front
  have heven_val : ∀ (i : ℕ) (hi : i < (front ++ [stLast]).length)
      (hk : 2 * i < (elemFGList front ++ [Sum.inl stLast.a]).length),
      (elemFGList front ++ [Sum.inl stLast.a])[2 * i]'hk =
        Sum.inl ((front ++ [stLast])[i]'hi).a := fun i hi hk ↦ by
    by_cases hlt : i < front.length
    · rw [List.getElem_append_left (by omega), elemFGList_getElem_even front i hlt,
        List.getElem_append_left hlt]
    · obtain rfl : i = front.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl front.length)]
      simp [show 2 * front.length - (elemFGList front).length = 0 by omega]
  refine list_reverse_eq_of_even_odd _ front.length
    (by rw [List.length_append, List.length_singleton, hlen_ef])
    (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ ?_)
  · have hi : i < (front ++ [stLast]).length := by simp [hlen_ef] at h1; simp; omega
    rw [heven_val i hi h1, heven_val (front.length - i) (by simp) h2]
    have ha := hsym.2.1 ⟨i, hi⟩
    simp only [Fin.getElem_fin, List.length_append, List.length_singleton,
      Nat.add_sub_cancel] at ha; rw [ha]
  · have hi : i + 1 < (front ++ [stLast]).length := by simp [hlen_ef] at h1; simp; omega
    have hlt : i < front.length := by simp at hi; omega
    have hlt' : front.length - 1 - i < front.length := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      elemFGList_getElem_odd front i hlt, elemFGList_getElem_odd front (front.length - 1 - i) hlt']
    obtain ⟨hb, hc⟩ := hsym.2.2 i hi
    simp only [List.getElem_append_left hlt, List.getElem_append_left hlt',
      show (front ++ [stLast]).length - 2 - i = front.length - 1 - i by simp] at hb hc
    rw [hb, hc]
private lemma selfAdjoint_evalElemStages_neg_cancel {E : Type*} (stepA : ℝ → E × E → E × E)
    (stepB : ℝ → ℝ → ℝ → E × E → E × E)
    (hA_zero : ∀ z, stepA 0 z = z) (hA_neg : ∀ t z, stepA (-t) (stepA t z) = z)
    (hB_zero : ∀ h z, stepB 0 0 h z = z) (hB_neg : ∀ b c h z, stepB b c (-h) (stepB b c h z) = z)
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages) (h : ℝ) (z : E × E) :
    evalElemStages stepA stepB (elemFGList stages) (-h)
      (evalElemStages stepA stepB (elemFGList stages) h z) = z := by
  rcases hsym with hvel | hpos
  · cases stages with
    | nil => rfl
    | cons st₀ rest =>
      have ha0 : st₀.a = 0 := hvel.1 (by simp)
      have hstep : ∀ (t : ℝ) (w : E × E),
          evalElemStages stepA stepB (elemFGList (st₀ :: rest)) t w =
            evalElemStages stepA stepB (Sum.inr (st₀.b, st₀.c) :: elemFGList rest) t w :=
        fun t w ↦ by simp [elemFGList, evalElemStages, ha0, hA_zero]
      rw [hstep h z, hstep (-h)]
      conv_lhs => arg 3; rw [← velocitySymmetric_core_reverse hvel]
      exact evalElemStages_reverse_neg stepA stepB hA_neg hB_neg _ h z
  · rcases List.eq_nil_or_concat stages with rfl | ⟨front, stLast, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at hpos ⊢
      have hlast : stLast.b = 0 ∧ stLast.c = 0 := by simpa using hpos.1 (by simp)
      have hstep : ∀ (t : ℝ) (w : E × E),
          evalElemStages stepA stepB (elemFGList (front ++ [stLast])) t w =
            evalElemStages stepA stepB (elemFGList front ++ [Sum.inl stLast.a]) t w := by
        intro t w; simp only [elemFGList, List.flatMap_append, evalElemStages_append]
        simp [evalElemStages, hlast.1, hlast.2, hB_zero]
      rw [hstep h z, hstep (-h)]
      conv_lhs => arg 3; rw [← positionSymmetric_core_reverse hpos]
      exact evalElemStages_reverse_neg stepA stepB hA_neg hB_neg _ h z
end ElementaryStageReduction

section ReversibilityTheorems
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Exact time-reversibility of a self-adjoint `forceGradientIntegrator` for any `gradV`. -/
theorem IsSelfAdjointStages.forceGradientIntegrator_neg_cancel
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV stages (-h)
      (forceGradientIntegrator M gradV stages h z) = z := by
  simp only [forceGradientIntegrator_def, foldl_stages_eq_evalElemStages]
  exact selfAdjoint_evalElemStages_neg_cancel (positionUpdate M) (forceGradientStep M gradV)
    (positionUpdate_zero M) (positionUpdate_neg_cancel M)
    (fun h' z' ↦ by ext <;> simp [forceGradientStep_def])
    (forceGradientStep_neg_cancel M gradV) hsym h z
theorem IsSelfAdjointStages.forceGradientIntegrator_cancel_neg
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    forceGradientIntegrator M gradV stages h (forceGradientIntegrator M gradV stages (-h) z) = z :=
  by simpa using hsym.forceGradientIntegrator_neg_cancel M gradV (-h) z
/-- Exact time-reversibility of a self-adjoint `hessianFreeIntegrator` for any `gradV`. -/
theorem IsSelfAdjointStages.hessianFreeIntegrator_neg_cancel
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M gradV stages (-h) (hessianFreeIntegrator M gradV stages h z) = z := by
  simp only [hessianFreeIntegrator_def, foldl_stages_eq_evalElemStages]
  exact selfAdjoint_evalElemStages_neg_cancel (positionUpdate M) (hessianFreeStep M gradV)
    (positionUpdate_zero M) (positionUpdate_neg_cancel M)
    (fun h' z' ↦ hessianFreeStep_zero_weight M gradV 0 h' z')
    (hessianFreeStep_neg_cancel M gradV) hsym h z
theorem IsSelfAdjointStages.hessianFreeIntegrator_cancel_neg
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (M : E →L[ℝ] E) (gradV : E → E) (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M gradV stages h (hessianFreeIntegrator M gradV stages (-h) z) = z :=
  by simpa using hsym.hessianFreeIntegrator_neg_cancel M gradV (-h) z
end ReversibilityTheorems

end MultiStage

/-! ### 4. Fifth-Order Local Equivalence and Quadratic Exactness -/

section AccuracyAndLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_range_succ_nat (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma norm_sub_sub_fderiv_le_of_fderiv_lipschitz {f : E → E} {q y : E} {K r : ℝ}
    (hK : 0 ≤ K) (hy : ‖y‖ ≤ r)
    (hf : ∀ x ∈ Metric.closedBall q r, DifferentiableAt ℝ f x)
    (hLip : ∀ x ∈ Metric.closedBall q r, ‖fderiv ℝ f x - fderiv ℝ f q‖ ≤ K * ‖x - q‖) :
    ‖f (q + y) - f q - fderiv ℝ f q y‖ ≤ (K / 2) * ‖y‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ f (q + t • y) - f q - t • fderiv ℝ f q y
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, q + t • y ∈ Metric.closedBall q r := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans hy
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt γ ((fderiv ℝ f (q + t • y) - fderiv ℝ f q) y) t := fun t ht ↦ by
    have hg : HasDerivAt (fun s : ℝ ↦ q + s • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add q
    convert (((hf (q + t • y) (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hg).sub_const (f q)).sub
      (by simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f q y)) using 1
    funext s; rfl
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(fderiv ℝ f (q + t • y) - fderiv ℝ f q) y‖ ≤ t * (K * ‖y‖ ^ 2) := fun t ht ↦ by
    calc ‖(fderiv ℝ f (q + t • y) - fderiv ℝ f q) y‖
        ≤ ‖fderiv ℝ f (q + t • y) - fderiv ℝ f q‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖(q + t • y) - q‖) * ‖y‖ := by gcongr; exact hLip (q + t • y) (hmem t ht)
      _ = t * (K * ‖y‖ ^ 2) := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; ring
  have hN : ∀ N : ℕ, 1 ≤ N → ‖γ 1‖ ≤ (K / 2) * ‖y‖ ^ 2 + (K * ‖y‖ ^ 2) / (2 * (N : ℝ)) := by
    intro N hN1; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have htele : γ 1 = ∑ k ∈ Finset.range N, (γ (((k : ℝ) + 1) / N) - γ ((k : ℝ) / N)) := by
      simpa [div_self hNpos.ne', show γ 0 = 0 by simp [γ]] using
        (Finset.sum_range_sub (fun k : ℕ ↦ γ ((k : ℝ) / N)) N).symm
    have hstep : ∀ k ∈ Finset.range N, ‖γ (((k : ℝ) + 1) / N) - γ ((k : ℝ) / N)‖ ≤
        (((k : ℝ) + 1) / (N : ℝ) ^ 2) * (K * ‖y‖ ^ 2) := fun k hk ↦ by
      have hk_lt : k < N := Finset.mem_range.mp hk
      let a : ℝ := (k : ℝ) / N; let b : ℝ := ((k : ℝ) + 1) / N
      have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hNpos.le
      have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
        ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hNpos.le) ht.1,
          ht.2.trans (by rw [div_le_one hNpos]; exact_mod_cast Nat.succ_le_of_lt hk_lt)⟩
      refine (norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t ht ↦ (hderiv t (hsub ht)).hasDerivWithinAt)
        (fun t ht ↦ (hbound t (hsub (Set.Ico_subset_Icc_self ht))).trans
          (mul_le_mul_of_nonneg_right ht.2.le (by positivity)))
        b (Set.right_mem_Icc.mpr hab)).trans_eq ?_
      rw [show b - a = 1 / (N : ℝ) by dsimp [a, b]; ring]; dsimp [b]; ring
    calc ‖γ 1‖ = ‖∑ k ∈ Finset.range N, (γ (((k : ℝ) + 1) / N) - γ ((k : ℝ) / N))‖ := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range N, ‖γ (((k : ℝ) + 1) / N) - γ ((k : ℝ) / N)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (((k : ℝ) + 1) / (N : ℝ) ^ 2) * (K * ‖y‖ ^ 2) :=
        Finset.sum_le_sum hstep
      _ = ((∑ k ∈ Finset.range N, ((k : ℝ) + 1)) / (N : ℝ) ^ 2) * (K * ‖y‖ ^ 2) := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
      _ = (K / 2) * ‖y‖ ^ 2 + (K * ‖y‖ ^ 2) / (2 * (N : ℝ)) := by
        rw [sum_range_succ_nat]; field_simp
  by_contra hlt; push Not at hlt
  set ε : ℝ := ‖f (q + y) - f q - fderiv ℝ f q y‖ - (K / 2) * ‖y‖ ^ 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K * ‖y‖ ^ 2) / (2 * ε))
  let N : ℕ := max 1 N₀; have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1; have hε : 0 < ε := sub_pos.mpr hlt
  have hsmall : (K * ‖y‖ ^ 2) / (2 * (N : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity)).mp
      (hN₀.trans_le (Nat.cast_le.mpr (le_max_right 1 N₀)))
    linarith
  have hboundN := hN N hN1
  rw [show γ 1 = f (q + y) - f q - fderiv ℝ f q y by simp [γ]] at hboundN
  linarith [show (K / 2) * ‖y‖ ^ 2 + ε = ‖f (q + y) - f q - fderiv ℝ f q y‖ by simp [ε]]

/-- Explicit quantitative closed-ball error estimate between `hessianFreeStep` and
`forceGradientStep` under a local Lipschitz bound on `fderiv ℝ gradV` on
`Metric.closedBall z.1 r`. -/
theorem norm_hessianFreeStep_sub_forceGradientStep_le (M : E →L[ℝ] E) {gradV : E → E}
    {b c h K r : ℝ} (hb : b ≠ 0) (hK : 0 ≤ K) (z : E × E)
    (hf : ∀ x ∈ Metric.closedBall z.1 r, DifferentiableAt ℝ gradV x)
    (hLip : ∀ x ∈ Metric.closedBall z.1 r,
      ‖fderiv ℝ gradV x - fderiv ℝ gradV z.1‖ ≤ K * ‖x - z.1‖)
    (hstep : (2 * |c| * h ^ 2 / |b|) * ‖M (gradV z.1)‖ ≤ r) :
    ‖hessianFreeStep M gradV b c h z - forceGradientStep M gradV b c h z‖ ≤
      (2 * K * c ^ 2 * ‖M (gradV z.1)‖ ^ 2 / |b|) * |h| ^ 5 := by
  let δ : E := -(((2 * c * h ^ 2) / b) • M (gradV z.1))
  have hδ_norm : ‖δ‖ = (2 * |c| * h ^ 2 / |b|) * ‖M (gradV z.1)‖ := by
    simp only [δ, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_ofNat,
      abs_sq, mul_assoc]
  have hrem := norm_sub_sub_fderiv_le_of_fderiv_lipschitz hK (hδ_norm.trans_le hstep) hf hLip
  rw [show hessianFreeStep M gradV b c h z - forceGradientStep M gradV b c h z =
      (0, -(b * h) • (gradV (z.1 + δ) - gradV z.1 - fderiv ℝ gradV z.1 δ)) by
    rw [hessianFreeStep_of_ne_zero M gradV hb c h z, forceGradientStep_def]
    ext
    · simp
    · have hcoeff : (b * h) * (2 * c * h ^ 2 / b) = 2 * c * h ^ 3 := by field_simp
      simp only [Prod.snd_sub, δ, ← sub_eq_add_neg, map_neg, map_smul, sub_neg_eq_add]
      rw [smul_add, smul_smul, neg_mul, hcoeff]; module,
    Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
    abs_neg, abs_mul]
  calc |b| * |h| * ‖gradV (z.1 + δ) - gradV z.1 - fderiv ℝ gradV z.1 δ‖
      ≤ |b| * |h| * ((K / 2) * ‖δ‖ ^ 2) := by gcongr
    _ = (2 * K * c ^ 2 * ‖M (gradV z.1)‖ ^ 2 / |b|) * |h| ^ 5 := by
      rw [hδ_norm]; have habs_b : |b| ≠ 0 := abs_ne_zero.mpr hb
      have hpow_h : |h| ^ 5 = |h| * h ^ 4 := by
        calc |h| ^ 5 = |h| * (|h| ^ 2) ^ 2 := by ring
          _ = |h| * h ^ 4 := by rw [sq_abs]; ring
      rw [hpow_h]; field_simp; rw [sq_abs]; ring

/-- Asymptotic $\mathcal{O}(h^5)$ equivalence of `hessianFreeStep` and `forceGradientStep` as
$h \to 0$ for any $C^2$ force field `gradV` on a real normed space. -/
theorem hessianFreeStep_sub_forceGradientStep_isBigO (M : E →L[ℝ] E) {gradV : E → E}
    (hgrad : ContDiff ℝ 2 gradV) {b : ℝ} (hb : b ≠ 0) (c : ℝ) (z : E × E) :
    (fun h : ℝ ↦ hessianFreeStep M gradV b c h z - forceGradientStep M gradV b c h z)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ 5) := by
  let K : ℝ := ‖fderiv ℝ (fderiv ℝ gradV) z.1‖ + 1; have hK : 0 ≤ K := by positivity
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.eventually_nhds_iff.mp
    (((hgrad.fderiv_right (le_refl (1 + 1))).continuous_fderiv
      one_ne_zero).norm.continuousAt.eventually_lt tendsto_const_nhds (lt_add_one _))
  have hev_step : ∀ᶠ h : ℝ in 𝓝 0, (2 * |c| * h ^ 2 / |b|) * ‖M (gradV z.1)‖ ≤ r / 2 :=
    ((by fun_prop : Continuous fun h : ℝ ↦ (2 * |c| * h ^ 2 / |b|) *
      ‖M (gradV z.1)‖).continuousAt.eventually_lt tendsto_const_nhds
      (by simpa using half_pos hr_pos)).mono fun _ hh ↦ hh.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * K * c ^ 2 * ‖M (gradV z.1)‖ ^ 2 / |b|, hev_step.mono fun h hh ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_pow] using norm_hessianFreeStep_sub_forceGradientStep_le M hb hK z
    (fun x _ ↦ (hgrad.of_le one_le_two).differentiable one_ne_zero x)
    (fun x hx ↦ (convex_closedBall z.1 (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hgrad.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero y)
      (fun y hy ↦ (hr_bound (by rw [Metric.mem_closedBall] at hy; linarith)).le)
      (by rw [Metric.mem_closedBall, dist_self]; exact le_trans (by positivity) hh) hx) hh

/-- Exact equivalence of `hessianFreeStep` and `forceGradientStep` for all $h \in \mathbb{R}$
when $\nabla V = N$ is a continuous linear map and $b \ne 0$ or $c = 0$. -/
theorem hessianFreeStep_eq_forceGradientStep_of_linear (M N : E →L[ℝ] E) {b c : ℝ}
    (hbc : b ≠ 0 ∨ c = 0) (h : ℝ) (z : E × E) :
    hessianFreeStep M N b c h z = forceGradientStep M N b c h z := by
  rcases hbc with hb | rfl
  · rw [hessianFreeStep_of_ne_zero M N hb c h z, forceGradientStep_def, N.fderiv]
    ext
    · rfl
    · simp only [map_sub, map_smul, smul_sub, smul_smul, sub_sub_eq_add_sub]
      rw [show b * h * (2 * c * h ^ 2 / b) = 2 * c * h ^ 3 by field_simp]; abel
  · exact hessianFreeStep_c_zero_eq_forceGradientStep M N b h z

/-- Exact equivalence of multi-stage `hessianFreeIntegrator` and `forceGradientIntegrator` for all
$h \in \mathbb{R}$ when $\nabla V = N$ is a continuous linear map and every stage satisfies
$b_i \ne 0$ or $c_i = 0$. -/
theorem hessianFreeIntegrator_eq_forceGradientIntegrator_of_linear (M N : E →L[ℝ] E)
    {stages : List ForceGradientStage} (hstages : ∀ st ∈ stages, st.b ≠ 0 ∨ st.c = 0)
    (h : ℝ) (z : E × E) :
    hessianFreeIntegrator M N stages h z = forceGradientIntegrator M N stages h z := by
  induction stages generalizing z with
  | nil => rfl
  | cons st rest ih =>
    simp only [hessianFreeIntegrator_cons, forceGradientIntegrator_cons]
    rw [hessianFreeStep_eq_forceGradientStep_of_linear M N
      (hstages st List.mem_cons_self) h (positionUpdate M (st.a * h) z)]
    exact ih (fun s hs ↦ hstages s (List.mem_cons_of_mem st hs)) _
end AccuracyAndLinear

/-! ### 5. Fréchet Symplecticity and Volume Preservation -/

section Symplecticity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `positionUpdate M t` is Fréchet symplectic at every `z` whenever `M` is symmetric. -/
theorem isSymplecticFDerivAt_positionUpdate {M : E →L[ℝ] E}
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) (t : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (positionUpdate M t) z := by
  rw [show positionUpdate M t = SeparableSplitting.kickStep (fun p ↦ M p) t from
    funext (positionUpdate_eq_kickStep M t)]
  exact SeparableSplitting.isSymplecticFDerivAt_kickStep M.hasFDerivAt hsym_M t

/-- `forceGradientStep M gradV b c h` is Fréchet symplectic at `z` whenever `gradV` and
$q \mapsto D(\nabla V)(q)(M \nabla V(q))$ have symmetric Fréchet derivatives at `z.1`. -/
theorem isSymplecticFDerivAt_forceGradientStep (M : E →L[ℝ] E) {gradV : E → E}
    {L_V L_fg : E →L[ℝ] E} {z : E × E}
    (hL_V : HasFDerivAt gradV L_V z.1) (hsym_V : ∀ u v : E, ⟪L_V u, v⟫_ℝ = ⟪u, L_V v⟫_ℝ)
    (hL_fg : HasFDerivAt (fun q ↦ fderiv ℝ gradV q (M (gradV q))) L_fg z.1)
    (hsym_fg : ∀ u v : E, ⟪L_fg u, v⟫_ℝ = ⟪u, L_fg v⟫_ℝ) (b c h : ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt (forceGradientStep M gradV b c h) z := by
  let drift : E → E :=
    fun q ↦ (-(b * h)) • gradV q + (2 * c * h ^ 3) • fderiv ℝ gradV q (M (gradV q))
  rw [show forceGradientStep M gradV b c h = SeparableSplitting.driftStep drift (1 : ℝ) by
    funext w; ext <;> [rfl; simp only [forceGradientStep_snd, SeparableSplitting.driftStep_snd,
      drift, one_smul, neg_smul, sub_eq_add_neg, add_assoc]]]
  exact SeparableSplitting.isSymplecticFDerivAt_driftStep
    ((hL_V.const_smul (-(b * h))).add (hL_fg.const_smul (2 * c * h ^ 3)))
    (fun u v ↦ by simp only [add_apply, smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hsym_V u v, hsym_fg u v]) (1 : ℝ)

private lemma isSymm_fderiv_of_hasGradient_contDiff2 {C : E → ℝ} (hC : ContDiff ℝ 2 C) {G : E → E}
    (hG_diff : Differentiable ℝ G) (hgrad_eq : ∀ q u : E, fderiv ℝ C q u = ⟪G q, u⟫_ℝ)
    (q u v : E) : ⟪fderiv ℝ G q u, v⟫_ℝ = ⟪u, fderiv ℝ G q v⟫_ℝ := by
  have hfC : Differentiable ℝ (fderiv ℝ C) :=
    (hC.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero
  have h_inner : ∀ w₁ w₂ : E, ⟪fderiv ℝ G q w₁, w₂⟫_ℝ = fderiv ℝ (fderiv ℝ C) q w₁ w₂ := by
    intro w₁ w₂
    have h1 : fderiv ℝ (fun x ↦ fderiv ℝ C x w₂) q w₁ = fderiv ℝ (fderiv ℝ C) q w₁ w₂ := by
      rw [((hfC q).hasFDerivAt.clm_apply (hasFDerivAt_const w₂ q)).fderiv]; simp
    have h2 : fderiv ℝ (fun x ↦ ⟪G x, w₂⟫_ℝ) q w₁ = ⟪fderiv ℝ G q w₁, w₂⟫_ℝ := by
      rw [fderiv_inner_apply ℝ (hG_diff q) (differentiableAt_const w₂) w₁]; simp
    rw [← h2, ← h1, funext fun x ↦ hgrad_eq x w₂]
  rw [h_inner u v, hC.contDiffAt.isSymmSndFDerivAt (by simp) u v, ← h_inner v u, real_inner_comm]

/-- Symmetry of `fderiv ℝ gradV q` deduced from a $C^3$ scalar potential $V$. -/
theorem isSymm_fderiv_of_hasGradient {V : E → ℝ} (hV : ContDiff ℝ 3 V) {gradV : E → E}
    (hgrad_diff : Differentiable ℝ gradV)
    (hgrad_eq : ∀ q u : E, fderiv ℝ V q u = ⟪gradV q, u⟫_ℝ) (q u v : E) :
    ⟪fderiv ℝ gradV q u, v⟫_ℝ = ⟪u, fderiv ℝ gradV q v⟫_ℝ :=
  isSymm_fderiv_of_hasGradient_contDiff2 (hV.of_le (by decide)) hgrad_diff hgrad_eq q u v

/-- When $M$ is symmetric and $\nabla V \in C^2(E, E)$ has symmetric Fréchet derivative,
$G(q) = D(\nabla V)(q)(M \nabla V(q)) = \nabla \mathcal{C}(q)$ for
$\mathcal{C}(q) = \frac{1}{2}\langle \nabla V(q), M \nabla V(q)\rangle$, hence has symmetric
Fréchet derivative everywhere. -/
theorem isSymm_fderiv_forceGradientTerm {M : E →L[ℝ] E}
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) {gradV : E → E} (hgrad : ContDiff ℝ 2 gradV)
    (hsym_grad : ∀ q u v : E, ⟪fderiv ℝ gradV q u, v⟫_ℝ = ⟪u, fderiv ℝ gradV q v⟫_ℝ) (q : E) :
    DifferentiableAt ℝ (fun x ↦ fderiv ℝ gradV x (M (gradV x))) q ∧
      ∀ u v : E,
        ⟪fderiv ℝ (fun x ↦ fderiv ℝ gradV x (M (gradV x))) q u, v⟫_ℝ =
          ⟪u, fderiv ℝ (fun x ↦ fderiv ℝ gradV x (M (gradV x))) q v⟫_ℝ := by
  have hdiff_grad : Differentiable ℝ gradV := (hgrad.of_le one_le_two).differentiable one_ne_zero
  have hdiff_fderiv : Differentiable ℝ (fderiv ℝ gradV) :=
    (hgrad.fderiv_right (le_refl (1 + 1))).differentiable one_ne_zero
  let G : E → E := fun x ↦ fderiv ℝ gradV x (M (gradV x))
  have hG_diff : Differentiable ℝ G := fun x ↦
    (hdiff_fderiv x).clm_apply (M.differentiableAt.comp x (hdiff_grad x))
  have hC_grad : ∀ x w : E,
      fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * ⟪gradV y, M (gradV y)⟫_ℝ) x w = ⟪G x, w⟫_ℝ := fun x w ↦ by
    have hM_diff : DifferentiableAt ℝ (fun y ↦ M (gradV y)) x :=
      M.differentiableAt.comp x (hdiff_grad x)
    have hMf : fderiv ℝ (fun y ↦ M (gradV y)) x = M.comp (fderiv ℝ gradV x) :=
      (M.hasFDerivAt.comp x (hdiff_grad x).hasFDerivAt).fderiv
    rw [((DifferentiableAt.inner ℝ (hdiff_grad x) hM_diff).hasFDerivAt.const_mul
        (1 / 2 : ℝ)).fderiv,
      smul_apply, smul_eq_mul, fderiv_inner_apply ℝ (hdiff_grad x) hM_diff w, hMf,
      ContinuousLinearMap.comp_apply, ← hsym_M (gradV x) (fderiv ℝ gradV x w),
      real_inner_comm (fderiv ℝ gradV x w) (M (gradV x)),
      hsym_grad x w (M (gradV x)), real_inner_comm w (G x)]; ring
  exact ⟨hG_diff q, fun u v ↦ isSymm_fderiv_of_hasGradient_contDiff2
    (contDiff_const.mul (ContDiff.inner ℝ hgrad (M.contDiff.comp hgrad))) hG_diff hC_grad q u v⟩

/-- `forceGradientStep` is Fréchet symplectic everywhere when $M$ is symmetric and $\nabla V \in
C^2$ has symmetric Fréchet derivative everywhere. -/
theorem isSymplecticFDerivAt_forceGradientStep_of_contDiff {M : E →L[ℝ] E}
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) {gradV : E → E} (hgrad : ContDiff ℝ 2 gradV)
    (hsym_grad : ∀ q u v : E, ⟪fderiv ℝ gradV q u, v⟫_ℝ = ⟪u, fderiv ℝ gradV q v⟫_ℝ)
    (b c h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (forceGradientStep M gradV b c h) z := by
  obtain ⟨hfg_diff, hfg_sym⟩ := isSymm_fderiv_forceGradientTerm hsym_M hgrad hsym_grad z.1
  exact isSymplecticFDerivAt_forceGradientStep M
    ((hgrad.of_le one_le_two).differentiable one_ne_zero z.1).hasFDerivAt (hsym_grad z.1)
    hfg_diff.hasFDerivAt hfg_sym b c h

/-- `forceGradientStep` is Fréchet symplectic everywhere for a $C^3$ scalar potential $V$. -/
theorem isSymplecticFDerivAt_forceGradientStep_of_potential {M : E →L[ℝ] E}
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) {V : E → ℝ} (hV : ContDiff ℝ 3 V)
    {gradV : E → E} (hgrad : ContDiff ℝ 2 gradV)
    (hgrad_eq : ∀ q u : E, fderiv ℝ V q u = ⟪gradV q, u⟫_ℝ) (b c h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (forceGradientStep M gradV b c h) z :=
  isSymplecticFDerivAt_forceGradientStep_of_contDiff hsym_M hgrad
    (isSymm_fderiv_of_hasGradient hV ((hgrad.of_le one_le_two).differentiable one_ne_zero)
      hgrad_eq) b c h z

/-- Every multi-stage `forceGradientIntegrator` is Fréchet symplectic everywhere when $M$ is
symmetric and $\nabla V \in C^2$ has symmetric Fréchet derivative everywhere. -/
theorem isSymplecticFDerivAt_forceGradientIntegrator {M : E →L[ℝ] E}
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) {gradV : E → E} (hgrad : ContDiff ℝ 2 gradV)
    (hsym_grad : ∀ q u v : E, ⟪fderiv ℝ gradV q u, v⟫_ℝ = ⟪u, fderiv ℝ gradV q v⟫_ℝ)
    (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (forceGradientIntegrator M gradV stages h) z := by
  induction stages generalizing z with
  | nil => exact SeparableSplitting.isSymplecticFDerivAt_id z
  | cons st rest ih =>
    rw [show forceGradientIntegrator M gradV (st :: rest) h =
      forceGradientIntegrator M gradV rest h ∘
        (forceGradientStep M gradV st.b st.c h ∘ positionUpdate M (st.a * h)) from rfl]
    exact (ih _).comp ((isSymplecticFDerivAt_forceGradientStep_of_contDiff hsym_M hgrad
      hsym_grad st.b st.c h _).comp (isSymplecticFDerivAt_positionUpdate hsym_M (st.a * h) z))

/-- Multi-stage `forceGradientIntegrator` is Fréchet symplectic for a $C^3$ potential $V$. -/
theorem isSymplecticFDerivAt_forceGradientIntegrator_of_potential {M : E →L[ℝ] E}
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) {V : E → ℝ} (hV : ContDiff ℝ 3 V)
    {gradV : E → E} (hgrad : ContDiff ℝ 2 gradV)
    (hgrad_eq : ∀ q u : E, fderiv ℝ V q u = ⟪gradV q, u⟫_ℝ)
    (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (forceGradientIntegrator M gradV stages h) z :=
  isSymplecticFDerivAt_forceGradientIntegrator hsym_M hgrad
    (isSymm_fderiv_of_hasGradient hV ((hgrad.of_le one_le_two).differentiable one_ne_zero)
      hgrad_eq) stages h z

/-- Equivalence between inner-product self-adjointness of $L_{\tilde{q}} \circ (M \circ L_q)$ and
$L_{\tilde{q}} \circ M \circ L_q = L_q \circ M \circ L_{\tilde{q}}$ for symmetric operators. -/
theorem adjoint_commute_iff_comp_eq {L_q M L_tilde : E →L[ℝ] E}
    (hsym_q : ∀ u v : E, ⟪L_q u, v⟫_ℝ = ⟪u, L_q v⟫_ℝ)
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ)
    (hsym_tilde : ∀ u v : E, ⟪L_tilde u, v⟫_ℝ = ⟪u, L_tilde v⟫_ℝ) :
    (∀ u v : E, ⟪L_tilde (M (L_q u)), v⟫_ℝ = ⟪u, L_tilde (M (L_q v))⟫_ℝ) ↔
      L_tilde.comp (M.comp L_q) = L_q.comp (M.comp L_tilde) := by
  have hadj : ∀ u v : E, ⟪u, L_tilde (M (L_q v))⟫_ℝ = ⟪L_q (M (L_tilde u)), v⟫_ℝ := fun u v ↦ by
    rw [← hsym_tilde u (M (L_q v)), ← hsym_M (L_tilde u) (L_q v), ← hsym_q (M (L_tilde u)) v]
  exact ⟨fun hcomm ↦ ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply]; rw [hcomm u v, hadj u v],
    fun heq u v ↦ by
      have h := DFunLike.congr_fun heq u; simp only [ContinuousLinearMap.comp_apply] at h
      rw [h, ← hadj u v]⟩

/-- `hessianFreeStep` is Fréchet symplectic at `z` whenever $c = 0$ or $D(\nabla V)(\tilde{q})$
commutes with $M \circ D(\nabla V)(q)$ in the inner-product adjoint sense. -/
theorem isSymplecticFDerivAt_hessianFreeStep_of_commute (M : E →L[ℝ] E) {gradV : E → E}
    {L_q L_tilde : E →L[ℝ] E} {b c h : ℝ} {z : E × E}
    (hL_q : HasFDerivAt gradV L_q z.1)
    (hL_tilde : HasFDerivAt gradV L_tilde (z.1 - ((2 * c * h ^ 2) / b) • M (gradV z.1)))
    (hsym_tilde : ∀ u v : E, ⟪L_tilde u, v⟫_ℝ = ⟪u, L_tilde v⟫_ℝ)
    (hcomm : c = 0 ∨ ∀ u v : E, ⟪L_tilde (M (L_q u)), v⟫_ℝ = ⟪u, L_tilde (M (L_q v))⟫_ℝ) :
    SeparableSplitting.IsSymplecticFDerivAt (hessianFreeStep M gradV b c h) z := by
  by_cases hb : b = 0
  · subst hb
    rw [show hessianFreeStep M gradV 0 c h = id from
      funext (hessianFreeStep_zero_weight M gradV c h)]
    exact SeparableSplitting.isSymplecticFDerivAt_id z
  · let α : ℝ := (2 * c * h ^ 2) / b
    let drift : E → E := fun q ↦ (-(b * h)) • gradV (q - α • M (gradV q))
    let L_drift : E →L[ℝ] E :=
      (-(b * h)) • (L_tilde.comp (ContinuousLinearMap.id ℝ E - α • (M.comp L_q)))
    rw [show hessianFreeStep M gradV b c h = SeparableSplitting.driftStep drift (1 : ℝ) by
      funext w; rw [hessianFreeStep_of_ne_zero M gradV hb c h w]
      exact Prod.ext rfl
        (by simp [SeparableSplitting.driftStep_snd, drift, α, sub_eq_add_neg, neg_smul])]
    refine SeparableSplitting.isSymplecticFDerivAt_driftStep ((hL_tilde.comp z.1
      ((hasFDerivAt_id z.1).sub
        ((M.hasFDerivAt.comp z.1 hL_q).const_smul α))).const_smul (-(b * h)))
      (fun u v ↦ ?_) (1 : ℝ)
    have hL_eval : ∀ w : E, L_drift w =
        (-(b * h)) • L_tilde w + (2 * c * h ^ 3) • L_tilde (M (L_q w)) := fun w ↦ by
      simp only [L_drift, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.coe_id', id_eq, map_sub, map_smul]
      rw [smul_sub, smul_smul, show (-(b * h)) * α = -(2 * c * h ^ 3) by dsimp [α]; field_simp]
      module
    rw [hL_eval u, hL_eval v]; rcases hcomm with rfl | hcomm
    · simp only [mul_zero, zero_mul, zero_smul, add_zero, real_inner_smul_left,
        real_inner_smul_right, hsym_tilde u v]
    · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hsym_tilde u v, hcomm u v]

/-- Multi-stage `hessianFreeIntegrator` is Fréchet symplectic everywhere when $\nabla V = N$ is a
symmetric continuous linear map and $M$ is symmetric. -/
theorem isSymplecticFDerivAt_hessianFreeIntegrator_of_linear {M N : E →L[ℝ] E}
    (hsym_M : ∀ u v : E, ⟪M u, v⟫_ℝ = ⟪u, M v⟫_ℝ) (hsym_N : ∀ u v : E, ⟪N u, v⟫_ℝ = ⟪u, N v⟫_ℝ)
    (stages : List ForceGradientStage) (h : ℝ) (z : E × E) :
    SeparableSplitting.IsSymplecticFDerivAt (hessianFreeIntegrator M N stages h) z := by
  induction stages generalizing z with
  | nil => exact SeparableSplitting.isSymplecticFDerivAt_id z
  | cons st rest ih =>
    rw [show hessianFreeIntegrator M N (st :: rest) h = hessianFreeIntegrator M N rest h ∘
      (hessianFreeStep M N st.b st.c h ∘ positionUpdate M (st.a * h)) from rfl]
    exact (ih _).comp ((isSymplecticFDerivAt_hessianFreeStep_of_commute M N.hasFDerivAt
      N.hasFDerivAt hsym_N (Or.inr fun u v ↦ by
        rw [hsym_N (M (N u)) v, hsym_M (N u) (N v), hsym_N u (M (N v))])).comp
      (isSymplecticFDerivAt_positionUpdate hsym_M (st.a * h) z))
end Symplecticity

section VolumePreservation
/-- Flattens `(q, p) : (Fin d → ℝ) × (Fin d → ℝ)` into `Fin d ⊕ Fin d → ℝ`. -/
def phaseToSum {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) : Fin d ⊕ Fin d → ℝ := Sum.elim z.1 z.2
lemma phaseToSum_def {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    phaseToSum z = Sum.elim z.1 z.2 := rfl
@[simp, grind =] lemma phaseToSum_inl {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) (i : Fin d) :
    phaseToSum z (Sum.inl i) = z.1 i := rfl
@[simp, grind =] lemma phaseToSum_inr {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) (i : Fin d) :
    phaseToSum z (Sum.inr i) = z.2 i := rfl
/-- Splits `y : Fin d ⊕ Fin d → ℝ` into `(q, p) : (Fin d → ℝ) × (Fin d → ℝ)`. -/
def sumToPhase {d : ℕ} (y : Fin d ⊕ Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (y ∘ Sum.inl, y ∘ Sum.inr)
lemma sumToPhase_def {d : ℕ} (y : Fin d ⊕ Fin d → ℝ) :
    sumToPhase y = (y ∘ Sum.inl, y ∘ Sum.inr) := rfl
@[simp, grind =] lemma sumToPhase_phaseToSum {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    sumToPhase (phaseToSum z) = z := by ext <;> rfl
@[simp, grind =] lemma phaseToSum_sumToPhase {d : ℕ} (y : Fin d ⊕ Fin d → ℝ) :
    phaseToSum (sumToPhase y) = y := by ext k; cases k <;> rfl
/-- Conjugates a phase-space map on `(Fin d → ℝ) × (Fin d → ℝ)` to `Fin d ⊕ Fin d → ℝ`. -/
def liftPhaseMap {d : ℕ} (Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ))
    (y : Fin d ⊕ Fin d → ℝ) : Fin d ⊕ Fin d → ℝ := phaseToSum (Φ (sumToPhase y))
lemma liftPhaseMap_def {d : ℕ} (Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ))
    (y : Fin d ⊕ Fin d → ℝ) : liftPhaseMap Φ y = phaseToSum (Φ (sumToPhase y)) := rfl
@[simp, grind =] lemma liftPhaseMap_id {d : ℕ} :
    liftPhaseMap (id : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)) = id :=
  funext fun y ↦ by simp [liftPhaseMap_def]
theorem liftPhaseMap_comp {d : ℕ} (Ψ Φ : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)) :
    liftPhaseMap (Ψ ∘ Φ) = liftPhaseMap Ψ ∘ liftPhaseMap Φ := by funext y; simp [liftPhaseMap_def]

/-- Reindexing coordinates by an equivalence `e : m ≃ n` preserves `IsVolumePreservingMap`. -/
theorem isVolumePreservingMap_reindex {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {Φ : (m → ℝ) → (m → ℝ)} (hΦ : IsVolumePreservingMap Φ) :
    IsVolumePreservingMap (fun y : n → ℝ ↦ (Φ (y ∘ e)) ∘ e.symm) := by
  let L_e : (n → ℝ) →L[ℝ] (m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (e i)
  let L_esym : (m → ℝ) →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℝ) (e.symm j)
  rw [isVolumePreservingMap_iff] at hΦ ⊢
  rw [show (fun y : n → ℝ ↦ (Φ (y ∘ e)) ∘ e.symm) = L_esym ∘ Φ ∘ L_e from rfl]
  refine ⟨L_esym.differentiable.comp (hΦ.1.comp L_e.differentiable), fun y ↦ ?_⟩
  rw [show jacobianMatrix (L_esym ∘ Φ ∘ L_e) y =
      (jacobianMatrix Φ (y ∘ e)).submatrix e.symm e.symm by
    ext i j
    rw [jacobianMatrix_of_hasFDerivAt (L_esym.hasFDerivAt.comp y
        ((hΦ.1 (L_e y)).hasFDerivAt.comp y L_e.hasFDerivAt)),
      LinearMap.toMatrix'_apply, Matrix.submatrix_apply, jacobianMatrix_apply]
    have hsingle : L_e (Pi.single j (1 : ℝ)) = Pi.single (e.symm j) (1 : ℝ) := by
      ext k; simp [L_e, Pi.single_apply, e.eq_symm_apply.symm]
    change L_esym ((fderiv ℝ Φ (L_e y)) (L_e (Pi.single j 1))) i = _; rw [hsingle]; rfl,
    Matrix.det_submatrix_equiv_self e.symm, hΦ.2 (y ∘ e)]

private lemma isVolumePreservingMap_liftPhaseMap_momentumShear {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} (hF : Differentiable ℝ F) :
    IsVolumePreservingMap
      (liftPhaseMap (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ (z.1, z.2 + F z.1))) := by
  have hv_diff : Differentiable ℝ (fun z : Fin d ⊕ Fin d → ℝ ↦ (z ∘ Sum.inr) + F (z ∘ Sum.inl)) :=
    (differentiable_pi.mpr fun i ↦ differentiable_apply (Sum.inr i)).add
      (hF.comp (differentiable_pi.mpr fun i ↦ differentiable_apply (Sum.inl i)))
  rw [show liftPhaseMap (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ (z.1, z.2 + F z.1)) =
      partitionedVectorField id (fun q p ↦ p + F q) by funext y; ext k; cases k <;> rfl,
    isVolumePreservingMap_iff]
  refine ⟨differentiable_partitionedVectorField differentiable_id hv_diff, fun y ↦ ?_⟩
  rw [jacobianMatrix_partitionedVectorField_eq_fromBlocks (differentiable_id _) (hv_diff y),
    jacobianMatrix_id, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    show partialJacobian2 (fun q p ↦ p + F q) (y ∘ Sum.inl) (y ∘ Sum.inr) = 1 by
      rw [partialJacobian2_def,
        show (fun p ↦ p + F (y ∘ Sum.inl)) = fun p ↦ id p + F (y ∘ Sum.inl) from rfl,
        jacobianMatrix_add differentiable_id.differentiableAt (differentiableAt_const _),
        jacobianMatrix_id, jacobianMatrix_const, add_zero], Matrix.det_one]

private lemma isVolumePreservingMap_liftPhaseMap_positionShear {d : ℕ}
    {G : (Fin d → ℝ) → (Fin d → ℝ)} (hG : Differentiable ℝ G) :
    IsVolumePreservingMap
      (liftPhaseMap (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ (z.1 + G z.2, z.2))) := by
  convert isVolumePreservingMap_reindex (Equiv.sumComm (Fin d) (Fin d))
    (isVolumePreservingMap_liftPhaseMap_momentumShear hG) using 1
  funext y; ext k; cases k <;> rfl

/-- `positionUpdate M t` is volume-preserving on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem isVolumePreservingMap_positionUpdate {d : ℕ}
    (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (t : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (positionUpdate M t)) :=
  isVolumePreservingMap_liftPhaseMap_positionShear (M.differentiable.const_smul t)

/-- `forceGradientStep M gradV b c h` is volume-preserving on `(Fin d → ℝ) × (Fin d → ℝ)` for any
$C^2$ force field `gradV`. -/
theorem isVolumePreservingMap_forceGradientStep {d : ℕ}
    (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) {gradV : (Fin d → ℝ) → (Fin d → ℝ)}
    (hgrad : ContDiff ℝ 2 gradV) (b c h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (forceGradientStep M gradV b c h)) := by
  have hdiff1 : Differentiable ℝ gradV := (hgrad.of_le one_le_two).differentiable one_ne_zero
  rw [show forceGradientStep M gradV b c h = fun z ↦ (z.1, z.2 +
      ((-(b * h)) • gradV z.1 + (2 * c * h ^ 3) • fderiv ℝ gradV z.1 (M (gradV z.1)))) by
    funext z
    exact Prod.ext rfl (by simp [forceGradientStep_snd, sub_eq_add_neg, neg_smul, add_assoc])]
  exact isVolumePreservingMap_liftPhaseMap_momentumShear ((hdiff1.const_smul (-(b * h))).add
    (Differentiable.const_smul (fun q ↦ ((hgrad.fderiv_right (le_refl (1 + 1))).differentiable
      one_ne_zero q).clm_apply (M.differentiableAt.comp q (hdiff1 q))) (2 * c * h ^ 3)))

/-- `hessianFreeStep M gradV b c h` is volume-preserving on `(Fin d → ℝ) × (Fin d → ℝ)` for any
differentiable force field `gradV`. -/
theorem isVolumePreservingMap_hessianFreeStep {d : ℕ}
    (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) {gradV : (Fin d → ℝ) → (Fin d → ℝ)}
    (hgrad : Differentiable ℝ gradV) (b c h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (hessianFreeStep M gradV b c h)) := by
  by_cases hb : b = 0
  · subst hb; rw [show hessianFreeStep M gradV 0 c h = id from
      funext (hessianFreeStep_zero_weight M gradV c h), liftPhaseMap_id]
    exact isVolumePreservingMap_id
  · rw [show hessianFreeStep M gradV b c h = fun z ↦
        (z.1, z.2 + -(b * h) • gradV (z.1 - ((2 * c * h ^ 2) / b) • M (gradV z.1))) by
      funext z; rw [hessianFreeStep_of_ne_zero M gradV hb c h z]
      exact Prod.ext rfl (by simp [sub_eq_add_neg, neg_smul])]
    exact isVolumePreservingMap_liftPhaseMap_momentumShear ((hgrad.comp (differentiable_id.sub
      ((M.differentiable.comp hgrad).const_smul ((2 * c * h ^ 2) / b)))).const_smul (-(b * h)))

private lemma isVolumePreservingMap_foldl_stages {d : ℕ}
    (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (stepB : ℝ → ℝ → ℝ → (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ))
    (hstep : ∀ b c h, IsVolumePreservingMap (liftPhaseMap (stepB b c h)))
    (stages : List ForceGradientStage) (h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (stages.foldl
      (fun w st ↦ stepB st.b st.c h (positionUpdate M (st.a * h) w)) ·)) := by
  induction stages with
  | nil => exact liftPhaseMap_id ▸ isVolumePreservingMap_id
  | cons st rest ih =>
    rw [show (fun z ↦ (st :: rest).foldl
        (fun w st ↦ stepB st.b st.c h (positionUpdate M (st.a * h) w)) z) =
        (fun z ↦ rest.foldl (fun w st ↦ stepB st.b st.c h (positionUpdate M (st.a * h) w)) z) ∘
          (stepB st.b st.c h ∘ positionUpdate M (st.a * h)) from rfl,
      liftPhaseMap_comp, liftPhaseMap_comp]
    exact ih.comp ((hstep st.b st.c h).comp (isVolumePreservingMap_positionUpdate M (st.a * h)))

/-- Multi-stage `forceGradientIntegrator` is volume-preserving for any $C^2$ `gradV`. -/
theorem isVolumePreservingMap_forceGradientIntegrator {d : ℕ}
    (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) {gradV : (Fin d → ℝ) → (Fin d → ℝ)}
    (hgrad : ContDiff ℝ 2 gradV) (stages : List ForceGradientStage) (h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (forceGradientIntegrator M gradV stages h)) :=
  isVolumePreservingMap_foldl_stages M (forceGradientStep M gradV)
    (isVolumePreservingMap_forceGradientStep M hgrad) stages h

/-- Multi-stage `hessianFreeIntegrator` is volume-preserving for any differentiable `gradV`. -/
theorem isVolumePreservingMap_hessianFreeIntegrator {d : ℕ}
    (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) {gradV : (Fin d → ℝ) → (Fin d → ℝ)}
    (hgrad : Differentiable ℝ gradV) (stages : List ForceGradientStage) (h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (hessianFreeIntegrator M gradV stages h)) :=
  isVolumePreservingMap_foldl_stages M (hessianFreeStep M gradV)
    (isVolumePreservingMap_hessianFreeStep M hgrad) stages h
end VolumePreservation

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- Canonical 2-stage fourth-order position-symmetric force-gradient scheme (Chin Scheme A):
$a = (1/2, 1/2)$, $b = (1, 0)$, $c = (1/24, 0)$. -/
noncomputable def chinPositionFourthOrderStages : List ForceGradientStage :=
  [⟨1 / 2, 1, 1 / 24⟩, ⟨1 / 2, 0, 0⟩]
lemma chinPositionFourthOrderStages_def :
    chinPositionFourthOrderStages = [⟨1 / 2, 1, 1 / 24⟩, ⟨1 / 2, 0, 0⟩] := rfl
/-- Canonical 2-stage velocity-symmetric force-gradient scheme with parameter `c`:
$a = (0, 1)$, $b = (1/2, 1/2)$, $c = (c, c)$. -/
noncomputable def twoStageVelocityFGStages (c : ℝ) : List ForceGradientStage :=
  [⟨0, 1 / 2, c⟩, ⟨1, 1 / 2, c⟩]
lemma twoStageVelocityFGStages_def (c : ℝ) :
    twoStageVelocityFGStages c = [⟨0, 1 / 2, c⟩, ⟨1, 1 / 2, c⟩] := rfl
/-- `chinPositionFourthOrderStages` is consistent, position-symmetric, self-adjoint, and not
velocity-symmetric. -/
theorem chinPositionFourthOrderStages_spec :
    IsConsistentStages chinPositionFourthOrderStages ∧
      IsPositionSymmetric chinPositionFourthOrderStages ∧
      IsSelfAdjointStages chinPositionFourthOrderStages ∧
      ¬ IsVelocitySymmetric chinPositionFourthOrderStages := by
  have hpos : IsPositionSymmetric chinPositionFourthOrderStages := by
    rw [isPositionSymmetric_iff, chinPositionFourthOrderStages_def]
    refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun i ↦ by fin_cases i <;> simp, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by simp at hi; omega
    exact ⟨by simp, by simp⟩
  refine ⟨by rw [isConsistentStages_iff, chinPositionFourthOrderStages_def]
             constructor <;> norm_num, hpos, hpos.isSelfAdjointStages, fun hvel ↦ ?_⟩
  have h := hvel.1 (by simp [chinPositionFourthOrderStages_def])
  simp [chinPositionFourthOrderStages_def] at h
/-- `twoStageVelocityFGStages c` is consistent, velocity-symmetric, self-adjoint, and not
position-symmetric. -/
theorem twoStageVelocityFGStages_spec (c : ℝ) :
    IsConsistentStages (twoStageVelocityFGStages c) ∧
      IsVelocitySymmetric (twoStageVelocityFGStages c) ∧
      IsSelfAdjointStages (twoStageVelocityFGStages c) ∧
      ¬ IsPositionSymmetric (twoStageVelocityFGStages c) := by
  have hvel : IsVelocitySymmetric (twoStageVelocityFGStages c) := by
    rw [isVelocitySymmetric_iff, twoStageVelocityFGStages_def]
    refine ⟨fun _ ↦ rfl, fun i hi ↦ ?_, fun i ↦ by fin_cases i <;> simp⟩
    obtain rfl : i = 0 := by simp at hi; omega
    rfl
  refine ⟨by rw [isConsistentStages_iff, twoStageVelocityFGStages_def]
             constructor <;> norm_num, hvel, hvel.isSelfAdjointStages, fun hpos ↦ ?_⟩
  have h := (hpos.1 (by simp [twoStageVelocityFGStages_def])).1
  simp [twoStageVelocityFGStages_def] at h
/-- Non-vacuity sharpness: `[]` is inconsistent and `[⟨1, 1, 0⟩]` is not self-adjoint. -/
theorem not_isConsistentStages_nil_and_not_isSelfAdjointStages_asymmetric :
    ¬ IsConsistentStages [] ∧ ¬ IsSelfAdjointStages [⟨1, 1, 0⟩] :=
  ⟨fun h ↦ by simp [isConsistentStages_iff] at h, fun h ↦ by
    rcases h with hvel | hpos
    · have h0 := hvel.1 (by simp); norm_num at h0
    · have hlast := (hpos.1 (by simp)).1; norm_num at hlast⟩

/-- Exact $\mathcal{O}(h^5)$ separation witness on $\mathbb{R}$ for $V(q) = \frac{1}{3} q^3$
($\nabla V(q) = q^2$): `hessianFreeStep` and `forceGradientStep` differ by `(0, -4 * h ^ 5)`. -/
theorem hessianFreeStep_sub_forceGradientStep_cubic_1d (h : ℝ) :
    hessianFreeStep (ContinuousLinearMap.id ℝ ℝ) (fun q : ℝ ↦ q ^ 2) 1 1 h (1, 0) -
      forceGradientStep (ContinuousLinearMap.id ℝ ℝ) (fun q : ℝ ↦ q ^ 2) 1 1 h (1, 0) =
      (0, -4 * h ^ 5) := by
  rw [hessianFreeStep_of_ne_zero _ _ one_ne_zero 1 h (1, 0), forceGradientStep_def,
    show fderiv ℝ (fun q : ℝ ↦ q ^ 2) 1 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ by
      have hd : HasDerivAt (fun q : ℝ ↦ q ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
      ext; simp [hd.hasFDerivAt.fderiv]]
  ext
  · simp
  · simp only [Prod.snd_sub, ContinuousLinearMap.coe_id', id_eq, one_mul, div_one, zero_sub,
      smul_apply, smul_eq_mul]; ring

/-- Smooth 2D cubic potential $V(q_0, q_1) = \frac{1}{2} q_0^2 q_1$ on `Fin 2 → ℝ`. -/
noncomputable def fin2CubicPotential (q : Fin 2 → ℝ) : ℝ := (1 / 2 : ℝ) * (q 0) ^ 2 * (q 1)
lemma fin2CubicPotential_def (q : Fin 2 → ℝ) :
    fin2CubicPotential q = (1 / 2 : ℝ) * (q 0) ^ 2 * (q 1) := rfl
private noncomputable def mkFin2CLM (a00 a01 a10 a11 : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi
    ![a00 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) + a01 • ContinuousLinearMap.proj 1,
      a10 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) + a11 • ContinuousLinearMap.proj 1]
private lemma hasFDerivAt_fin2_sq (q : Fin 2 → ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2)
      ((2 * q 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) q := by
  have hp0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) q := hasFDerivAt_apply 0 q
  have h := hp0.fun_mul hp0; rw [← add_smul, ← two_mul] at h; simpa only [sq] using h
private lemma hasFDerivAt_fin2CubicPotential (q : Fin 2 → ℝ) :
    HasFDerivAt fin2CubicPotential (((q 0 * q 1) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) +
      (((1 / 2 : ℝ) * (q 0) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))) q := by
  convert ((hasFDerivAt_fin2_sq q).fun_mul (hasFDerivAt_apply 1 q)).const_smul (1 / 2 : ℝ) using 1
  · funext v; simp [fin2CubicPotential_def, mul_assoc]
  · ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
private lemma coordGrad_fin2CubicPotential (q : Fin 2 → ℝ) :
    coordGrad fin2CubicPotential q = ![q 0 * q 1, (1 / 2 : ℝ) * (q 0) ^ 2] := by
  ext i; rw [coordGrad_def, (hasFDerivAt_fin2CubicPotential q).fderiv]; fin_cases i <;> simp
private lemma hasFDerivAt_coordGrad_fin2CubicPotential (q : Fin 2 → ℝ) :
    HasFDerivAt (coordGrad fin2CubicPotential) (mkFin2CLM (q 1) (q 0) (q 0) 0) q := by
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q
  rw [show coordGrad fin2CubicPotential = fun x ↦ ![x 0 * x 1, (1 / 2 : ℝ) * (x 0) ^ 2] from
    funext coordGrad_fin2CubicPotential,
    show mkFin2CLM (q 1) (q 0) (q 0) 0 = ContinuousLinearMap.pi
      ![q 0 • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) +
          q 1 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2),
        (1 / 2 : ℝ) • ((2 * q 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))] by
      ext v i; fin_cases i <;> simp [mkFin2CLM] <;> ring]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
  · exact hp0.fun_mul hp1
  · exact (hasFDerivAt_fin2_sq q).const_mul (1 / 2 : ℝ)

/-- Coordinate sharpness witness on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` for $V(q) = \frac{1}{2} q_0^2 q_1$
and $M = I_2$: `fderiv` of `hessianFreeStep` at $z = ((1, 0), (0, 0))$ fails symplecticity for
$b, c, h \ne 0$. -/
theorem not_coordSymplectic_hessianFreeStep_fin2 {b c h : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) :
    let M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.id ℝ (Fin 2 → ℝ)
    let gradV : (Fin 2 → ℝ) → (Fin 2 → ℝ) := coordGrad fin2CubicPotential
    let z : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], 0)
    let L := fderiv ℝ (hessianFreeStep M gradV b c h) z
    let u : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], 0)
    let v : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, 1], 0)
    HasFDerivAt (hessianFreeStep M gradV b c h) L z ∧
      (∑ i : Fin 2, ((L u).1 i * (L v).2 i - (L v).1 i * (L u).2 i)) ≠
        (∑ i : Fin 2, (u.1 i * v.2 i - v.1 i * u.2 i)) := by
  intro M gradV z L u v
  let α : ℝ := (2 * c * h ^ 2) / b; let q_tilde : Fin 2 → ℝ := z.1 - α • M (gradV z.1)
  let H := fun q : Fin 2 → ℝ ↦ mkFin2CLM (q 1) (q 0) (q 0) 0
  have hq_tilde : q_tilde = ![1, -α / 2] := by
    ext i; fin_cases i <;>
      simp [q_tilde, z, M, gradV, coordGrad_fin2CubicPotential, α, sub_eq_add_neg]; ring
  let L_step := (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).prod
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) - ((b * h) • ((H q_tilde).comp
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ) - α • (M.comp (H z.1))))).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  have hstep_fderiv : HasFDerivAt (hessianFreeStep M gradV b c h) L_step z := by
    rw [funext (hessianFreeStep_of_ne_zero M gradV hb c h)]
    exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (((HasFDerivAt.comp z.1
      (hasFDerivAt_coordGrad_fin2CubicPotential q_tilde) ((hasFDerivAt_id z.1).sub
        ((M.hasFDerivAt.comp z.1 (hasFDerivAt_coordGrad_fin2CubicPotential z.1)).const_smul
          α))).comp z hasFDerivAt_fst).const_smul (b * h)))
  dsimp only [L]; rw [hstep_fderiv.fderiv]; refine ⟨hstep_fderiv, ?_⟩
  have hLu_snd1 : (L_step u).2 1 = -(b * h) := by
    change (0 - (b * h) • H q_tilde (![1, 0] - α • M (H ![1, 0] ![1, 0]))) 1 = _
    rw [hq_tilde, ContinuousLinearMap.id_apply,
      show H ![1, 0] ![1, 0] = ![0, 1] by ext i; fin_cases i <;> simp [H, mkFin2CLM],
      show (![1, 0] : Fin 2 → ℝ) - α • ![0, 1] = ![1, -α] by ext i; fin_cases i <;> simp]
    simp [H, mkFin2CLM]
  have hLv_snd0 : (L_step v).2 0 = -(b * h) * (1 + α ^ 2 / 2) := by
    change (0 - (b * h) • H q_tilde (![0, 1] - α • M (H ![1, 0] ![0, 1]))) 0 = _
    rw [hq_tilde, ContinuousLinearMap.id_apply,
      show H ![1, 0] ![0, 1] = ![1, 0] by ext i; fin_cases i <;> simp [H, mkFin2CLM],
      show (![0, 1] : Fin 2 → ℝ) - α • ![1, 0] = ![-α, 1] by ext i; fin_cases i <;> simp]
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_sub]
    change -((b * h) * ((-α / 2) * (-α) + 1 * 1)) = _; ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, show (L_step u).1 = ![1, 0] from rfl,
    show (L_step v).1 = ![0, 1] from rfl]
  simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.zero_apply, mul_zero, zero_mul, sub_self, add_zero, one_mul, hLu_snd1, hLv_snd0]
  rw [show -(b * h) * (1 + α ^ 2 / 2) - 0 + (0 - -(b * h)) = -(2 * c ^ 2 * h ^ 5 / b) by
    dsimp [α]; field_simp; ring, neg_ne_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)) (pow_ne_zero 5 hh)) hb

/-- Smooth 2D cubic potential $V(q) = \frac{1}{2} q_0^2 q_1$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclid2CubicPotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fin2CubicPotential (EuclideanSpace.equiv (Fin 2) ℝ q)
/-- Smooth 2D gradient $\nabla V(q) = (q_0 q_1, \frac{1}{2} q_0^2)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclid2CubicGrad (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (coordGrad fin2CubicPotential (EuclideanSpace.equiv (Fin 2) ℝ q))
private lemma contDiff_coordGrad_fin2CubicPotential :
    ContDiff ℝ 2 (coordGrad fin2CubicPotential) := contDiff_coordGrad (n := 2)
  ((contDiff_const.mul ((contDiff_pi.mp contDiff_id 0).pow 2)).mul (contDiff_pi.mp contDiff_id 1))

/-- Inner-product space sharpness witness on `EuclideanSpace ℝ (Fin 2)` for `euclid2CubicPotential`
and $M = I_2$: `forceGradientStep` is Fréchet symplectic at $z = ((1, 0), (0, 0))$, whereas
`hessianFreeStep` is NOT Fréchet symplectic for $b, c, h \ne 0$. -/
theorem not_isSymplecticFDerivAt_hessianFreeStep_euclid2Cubic {b c h : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let M : E₂ →L[ℝ] E₂ := ContinuousLinearMap.id ℝ E₂
    let z : E₂ × E₂ := (WithLp.toLp 2 ![1, 0], 0)
    SeparableSplitting.IsSymplecticFDerivAt (forceGradientStep M euclid2CubicGrad b c h) z ∧
      ¬ SeparableSplitting.IsSymplecticFDerivAt (hessianFreeStep M euclid2CubicGrad b c h) z := by
  intro E₂ M z; let e : E₂ ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  refine ⟨isSymplecticFDerivAt_forceGradientStep_of_potential (V := euclid2CubicPotential)
    (fun _ _ ↦ rfl) (((contDiff_const.mul ((contDiff_pi.mp contDiff_id 0).pow 2)).mul
      (contDiff_pi.mp contDiff_id 1)).comp e.toContinuousLinearMap.contDiff)
    (e.symm.toContinuousLinearMap.contDiff.comp
      (contDiff_coordGrad_fin2CubicPotential.comp e.toContinuousLinearMap.contDiff))
    (fun q u ↦ by
      rw [show euclid2CubicPotential = fin2CubicPotential ∘ e from rfl,
        ((hasFDerivAt_fin2CubicPotential (e q)).comp q e.toContinuousLinearMap.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have h0 : (euclid2CubicGrad q).ofLp 0 = q.ofLp 0 * q.ofLp 1 := by
        dsimp [euclid2CubicGrad]; rw [coordGrad_fin2CubicPotential]; rfl
      have h1 : (euclid2CubicGrad q).ofLp 1 = (1 / 2 : ℝ) * (q.ofLp 0) ^ 2 := by
        dsimp [euclid2CubicGrad]; rw [coordGrad_fin2CubicPotential]; rfl
      change q.ofLp 0 * q.ofLp 1 * u.ofLp 0 + 1 / 2 * q.ofLp 0 ^ 2 * u.ofLp 1 =
        u.ofLp 0 * (euclid2CubicGrad q).ofLp 0 + u.ofLp 1 * (euclid2CubicGrad q).ofLp 1
      rw [h0, h1]; ring) b c h z, ?_⟩
  rintro ⟨L_euc, hL_euc, hsym_euc⟩
  let eProd := e.prodCongr e
  let L_coord := eProd.toContinuousLinearMap.comp (L_euc.comp eProd.symm.toContinuousLinearMap)
  have hL_coord : HasFDerivAt (hessianFreeStep (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
      (coordGrad fin2CubicPotential) b c h) L_coord (![1, 0], 0) := by
    rw [show hessianFreeStep (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
        (coordGrad fin2CubicPotential) b c h =
        fun w ↦ eProd (hessianFreeStep M euclid2CubicGrad b c h (eProd.symm w)) by
      funext w; rw [hessianFreeStep_of_ne_zero _ _ hb c h w,
        hessianFreeStep_of_ne_zero _ _ hb c h (eProd.symm w)]
      exact Prod.ext rfl (by simp only [eProd, e, euclid2CubicGrad,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.prodCongr_symm,
        ContinuousLinearEquiv.apply_symm_apply, map_sub, map_smul]; rfl)]
    exact eProd.toContinuousLinearMap.hasFDerivAt.comp (![1, 0], 0)
      (((by simpa only [show eProd.symm (![1, 0], (0 : Fin 2 → ℝ)) = z by ext <;> rfl] using
        hL_euc : HasFDerivAt (hessianFreeStep M euclid2CubicGrad b c h) L_euc
        (eProd.symm (![1, 0], 0))).comp (![1, 0], 0)
        eProd.symm.toContinuousLinearMap.hasFDerivAt))
  obtain ⟨_, hfail⟩ := not_coordSymplectic_hessianFreeStep_fin2 hb hc hh
  apply hfail; rw [hL_coord.fderiv]
  let u₀ : E₂ × E₂ := (WithLp.toLp 2 ![1, 0], 0); let v₀ : E₂ × E₂ := (WithLp.toLp 2 ![0, 1], 0)
  have hform : ∀ a₁ a₂ : E₂ × E₂, SeparableSplitting.pairingSymplecticForm a₁ a₂ =
      ∑ i : Fin 2, ((eProd a₁).1 i * (eProd a₂).2 i - (eProd a₂).1 i * (eProd a₁).2 i) :=
    fun a₁ a₂ ↦ by
      rw [SeparableSplitting.pairingSymplecticForm_apply,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two]
      exact (by ring : a₂.2.ofLp 0 * a₁.1.ofLp 0 + a₂.2.ofLp 1 * a₁.1.ofLp 1 -
        (a₁.2.ofLp 0 * a₂.1.ofLp 0 + a₁.2.ofLp 1 * a₂.1.ofLp 1) =
        a₁.1.ofLp 0 * a₂.2.ofLp 0 - a₂.1.ofLp 0 * a₁.2.ofLp 0 +
        (a₁.1.ofLp 1 * a₂.2.ofLp 1 - a₂.1.ofLp 1 * a₁.2.ofLp 1))
  have hu : eProd u₀ = (![1, 0], 0) := by ext i <;> [fin_cases i <;> rfl; rfl]
  have hv : eProd v₀ = (![0, 1], 0) := by ext i <;> [fin_cases i <;> rfl; rfl]
  rw [show L_coord (![1, 0], 0) = eProd (L_euc u₀) by simp [L_coord, ← hu],
    show L_coord (![0, 1], 0) = eProd (L_euc v₀) by simp [L_coord, ← hv], ← hu, ← hv,
    ← hform (L_euc u₀) (L_euc v₀), ← hform u₀ v₀]
  exact hsym_euc u₀ v₀

/-- Volume-preservation witness on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` for the 2D cubic potential. -/
theorem isVolumePreservingMap_hessianFreeStep_fin2Cubic (b c h : ℝ) :
    IsVolumePreservingMap (liftPhaseMap (hessianFreeStep
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (coordGrad fin2CubicPotential) b c h)) :=
  isVolumePreservingMap_hessianFreeStep _
    ((contDiff_coordGrad_fin2CubicPotential.of_le one_le_two).differentiable one_ne_zero) b c h
end Witnesses

end NumericalAnalysis
