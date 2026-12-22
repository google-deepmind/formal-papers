module

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.BundleVerlinde
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Coalgebra.IsFrobenius

/-!
# Projective Regular Representations, Frobenius Coproducts, and Matrix Intertwiners

This module develops the twisted Frobenius coalgebra structure, left and right-inverse regular
projective representations, edge-mode gauge invariance, iterated tensor-chain factorization, and
projective matrix-coefficient intertwiners on `TauCeti.twistedMonoidAlgebra k G α`.

## Main definitions

* `PaperLib.TwistedMonoidAlgebra.leftMul`, `PaperLib.TwistedMonoidAlgebra.leftMulEquiv`,
  `PaperLib.TwistedMonoidAlgebra.rightInvMul`, `PaperLib.TwistedMonoidAlgebra.rightInvMulEquiv`,
  `PaperLib.TwistedMonoidAlgebra.gaugeAction`, `PaperLib.TwistedMonoidAlgebra.gaugeActionHom`:
  left/right-inverse regular projective representations ($\alpha$, $\alpha^{-1}$) and edge-mode
  gauge action $r(h) \otimes \ell(h)$.
* `PaperLib.TwistedMonoidAlgebra.casimirElem`, `PaperLib.TwistedMonoidAlgebra.rawCoproduct`,
  `PaperLib.TwistedMonoidAlgebra.rawCoalgebra`, `PaperLib.TwistedMonoidAlgebra.normTrace`,
  `PaperLib.TwistedMonoidAlgebra.coproduct`, `PaperLib.TwistedMonoidAlgebra.normalizedCoalgebra`:
  unnormalized and normalized special Frobenius coalgebra structures on $k_\alpha[G]$.
* `PaperLib.TwistedMonoidAlgebra.tensorChain`, `PaperLib.TwistedMonoidAlgebra.chainProd`,
  `PaperLib.TwistedMonoidAlgebra.chainCocycle`, `PaperLib.TwistedMonoidAlgebra.pureTensorChain`,
  `PaperLib.TwistedMonoidAlgebra.iterMul`, `PaperLib.TwistedMonoidAlgebra.tensorChainAddEquiv`,
  `PaperLib.TwistedMonoidAlgebra.iterRawCoproduct`, `PaperLib.TwistedMonoidAlgebra.iterCoproduct`,
  `PaperLib.TwistedMonoidAlgebra.site0LeftMul`, `PaperLib.TwistedMonoidAlgebra.bondGaugeOp`:
  $(n+1)$-site tensor chains, iterated coproducts, and bond gauge operators.
* `PaperLib.IsProjectiveRep.dualTensorMatrixCoeff`, `PaperLib.IsProjectiveRep.matrixCoeffMap`,
  `PaperLib.TwistedMonoidAlgebra.kleinEndAlgEquivTwisted`,
  `PaperLib.TwistedMonoidAlgebra.kleinMatrixAlgEquivTwisted`: matrix-coefficient intertwiners and
  explicit Klein-four Pauli algebra isomorphisms onto $\mathrm{End}_k(k \times k)$ and $M_2(k)$.

## Main results

* `PaperLib.TwistedMonoidAlgebra.isProjectiveRep_leftMulEquiv`,
  `PaperLib.TwistedMonoidAlgebra.isProjectiveRep_rightInvMulEquiv`,
  `PaperLib.TwistedMonoidAlgebra.isFrobenius_rawCoalgebra`,
  `PaperLib.TwistedMonoidAlgebra.isFrobenius_normalizedCoalgebra`,
  `PaperLib.TwistedMonoidAlgebra.mul'_comp_coproduct`,
  `PaperLib.TwistedMonoidAlgebra.gaugeAction_comp_rawCoproduct`,
  `PaperLib.TwistedMonoidAlgebra.gaugeAction_comp_coproduct`: Frobenius coalgebra structure,
  special shrinkability, and gauge invariance.
* `PaperLib.TwistedMonoidAlgebra.iterRawCoproduct_factorization`,
  `PaperLib.TwistedMonoidAlgebra.iterCoproduct_factorization`,
  `PaperLib.TwistedMonoidAlgebra.iterMul_comp_iterCoproduct`,
  `PaperLib.TwistedMonoidAlgebra.bondGaugeOp_comp_iterCoproduct`: iterated tensor-chain
  factorization, shrinkability, and bond gauge invariance.
* `PaperLib.CrossedGroupAlgebra.twistedGroupAlgebra_trace_rTensor_rawCoproduct`,
  `PaperLib.CrossedGroupAlgebra.twistedGroupAlgebra_trace_lTensor_rawCoproduct`: counit
  identities for `PaperLib.CrossedGroupAlgebra.twistedGroupAlgebra`.
* `PaperLib.IsProjectiveRep.rawCoproduct_dualTensorMatrixCoeff_tmul`,
  `PaperLib.IsProjectiveRep.matrixCoeffMap_mem_center_of_isProjectiveIntertwining`,
  `PaperLib.TwistedMonoidAlgebra.kleinMatrixAlgEquivTwisted_symm_pauli`,
  `PaperLib.TwistedMonoidAlgebra.not_surjective_ringHom_matrix_fin_two`: coproduct contraction,
  intertwiner centrality, Pauli matrix isomorphism, and the commutative-cocycle obstruction.

## References

* Joachim Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Cambridge
  University Press, 2003, DOI `10.1017/cbo9780511615443`.
* Vladimir Turaev, *Homotopy Quantum Field Theory*, EMS Tracts in Mathematics, Vol. 10,
  European Mathematical Society, 2010, DOI `10.4171/086`.
* Robbert Dijkgraaf and Edward Witten, *Topological gauge theories and group cohomology*,
  Comm. Math. Phys. 129 (1990), no. 2, 393–429, DOI `10.1007/BF02096988`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, Vol. 189,
  Springer-Verlag, New York, 1999, DOI `10.1007/978-1-4612-0525-8`.
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct PaperLib.groupCohomology

namespace PaperLib.TwistedMonoidAlgebra

open TauCeti TauCeti.TwistedMonoidAlgebra

/-! ### Section 1: Left and Right Regular Projective Representations -/

section LeftRegular
variable (k G : Type*) [CommSemiring k] [Monoid G] (α : G → G → kˣ) [IsFactorSet α]

/-- Left regular projective operator $\ell(h)(x) = u_h x$ on `twistedMonoidAlgebra k G α`. -/
noncomputable def leftMul (h : G) : twistedMonoidAlgebra k G α →ₗ[k] twistedMonoidAlgebra k G α :=
  LinearMap.mulLeft k (of h)
/-- Defining formula for `leftMul`. -/
theorem leftMul_def (h : G) :
    leftMul k G α h = LinearMap.mulLeft k (of h : twistedMonoidAlgebra k G α) := by rfl
/-- Pointwise evaluation formula for `leftMul`. -/
@[simp, grind =] theorem leftMul_apply (h : G) (x : twistedMonoidAlgebra k G α) :
    leftMul k G α h x = of h * x := by rfl
/-- Action of `leftMul` on basis elements: $\ell(h)(u_g) = \alpha(h, g) u_{h g}$. -/
@[grind =] theorem leftMul_of (h g : G) :
    leftMul k G α h (of g) = (α h g : k) • of (h * g) := by rw [leftMul_apply, of_mul_of]
/-- At $1 \in G$, `leftMul` is the identity linear map. -/
@[simp, grind =] theorem leftMul_one : leftMul k G α 1 = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp
/-- Cocycle composition law: $\ell(h_1) \circ \ell(h_2) = \alpha(h_1, h_2) \ell(h_1 h_2)$. -/
theorem leftMul_comp_leftMul (h₁ h₂ : G) :
    leftMul k G α h₁ ∘ₗ leftMul k G α h₂ = (α h₁ h₂ : k) • leftMul k G α (h₁ * h₂) :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, leftMul_apply, LinearMap.smul_apply, ← mul_assoc, of_mul_of,
      smul_mul_assoc]
end LeftRegular

section RegularGroup
variable (k G : Type*) [CommSemiring k] [Group G] (α : G → G → kˣ) [IsFactorSet α]

/-- Left regular linear automorphism $\ell(h) : k_\alpha[G] \simeq_k k_\alpha[G]$. -/
noncomputable def leftMulEquiv (h : G) :
    twistedMonoidAlgebra k G α ≃ₗ[k] twistedMonoidAlgebra k G α where
  toLinearMap := leftMul k G α h
  invFun x := dualOf α h * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
/-- Defining formula for `leftMulEquiv`. -/
@[simp, grind =] theorem leftMulEquiv_toLinearMap (h : G) : (leftMulEquiv k G α h :
    twistedMonoidAlgebra k G α →ₗ[k] twistedMonoidAlgebra k G α) = leftMul k G α h := by rfl
/-- Forward application of `leftMulEquiv`. -/
@[simp, grind =] theorem leftMulEquiv_apply (h : G) (x : twistedMonoidAlgebra k G α) :
    leftMulEquiv k G α h x = of h * x := by rfl
/-- Inverse application of `leftMulEquiv`. -/
@[simp, grind =] theorem leftMulEquiv_symm_apply (h : G) (x : twistedMonoidAlgebra k G α) :
    (leftMulEquiv k G α h).symm x = dualOf α h * x := by rfl
/-- `leftMulEquiv` is a projective representation of $G$ with factor set $\alpha$. -/
theorem isProjectiveRep_leftMulEquiv : TauCeti.IsProjectiveRep (leftMulEquiv k G α) α where
  isFactorSet := inferInstance
  map_one := LinearEquiv.ext fun x ↦ by simp
  mul_apply h₁ h₂ x := LinearMap.congr_fun (leftMul_comp_leftMul k G α h₁ h₂) x

private lemma inv_smul_eq_of_unit_smul {M : Type*} [AddCommMonoid M] [Module k M]
    (u : kˣ) {a b : M} (h : (u : k) • a = b) : a = ((u⁻¹ : kˣ) : k) • b := by
  rw [← h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Dual-basis product: $u_{h_2}^* u_{h_1}^* = \alpha(h_1, h_2)^{-1} u_{h_1 h_2}^*$. -/
theorem dualOf_mul_dualOf (h₁ h₂ : G) : (dualOf α h₂ : twistedMonoidAlgebra k G α) * dualOf α h₁ =
    (((α h₁ h₂)⁻¹ : kˣ) : k) • dualOf α (h₁ * h₂) := by
  refine inv_smul_eq_of_unit_smul k (α h₁ h₂) ?_
  calc (α h₁ h₂ : k) • ((dualOf α h₂ : twistedMonoidAlgebra k G α) * dualOf α h₁)
      = dualOf α h₂ * dualOf α h₁ * (of h₁ * of h₂) * dualOf α (h₁ * h₂) := by
        rw [of_mul_of, mul_smul_comm, smul_mul_assoc, mul_assoc (dualOf α h₂ * dualOf α h₁),
          of_mul_dualOf_self, mul_one]
    _ = dualOf α (h₁ * h₂) := by
        simp only [mul_assoc]; rw [← mul_assoc (dualOf α h₁), dualOf_mul_of_self, one_mul,
          ← mul_assoc (dualOf α h₂), dualOf_mul_of_self, one_mul]
/-- Right-inverse regular projective operator $r(h)(x) = x u_h^*$. -/
noncomputable def rightInvMul (h : G) :
    twistedMonoidAlgebra k G α →ₗ[k] twistedMonoidAlgebra k G α :=
  LinearMap.mulRight k (dualOf α h)
/-- Defining formula for `rightInvMul`. -/
theorem rightInvMul_def (h : G) :
    rightInvMul k G α h = LinearMap.mulRight k (dualOf α h) := by rfl
/-- Pointwise evaluation formula for `rightInvMul`. -/
@[simp, grind =] theorem rightInvMul_apply (h : G) (x : twistedMonoidAlgebra k G α) :
    rightInvMul k G α h x = x * dualOf α h := by rfl
/-- At $1 \in G$, `rightInvMul` is the identity linear map. -/
@[simp, grind =] theorem rightInvMul_one : rightInvMul k G α 1 = LinearMap.id :=
  LinearMap.ext fun x ↦ by simp [dualOf_def, IsFactorSet.one_left (α := α)]
/-- Basis action of `rightInvMul`: $r(h)(u_g) = \alpha(g h^{-1}, h)^{-1} u_{g h^{-1}}$. -/
theorem rightInvMul_of (g h : G) :
    rightInvMul k G α h (of g) = (((α (g * h⁻¹) h)⁻¹ : kˣ) : k) • of (g * h⁻¹) := by
  refine inv_smul_eq_of_unit_smul k (α (g * h⁻¹) h) ?_
  rw [rightInvMul_apply, ← mul_one (of (g * h⁻¹)), ← of_mul_dualOf_self (θ := α) h, ← mul_assoc,
    of_mul_of, inv_mul_cancel_right, smul_mul_assoc]
/-- Basis formula: $r(h)(u_g) = \alpha(h, h^{-1})^{-1}\alpha(g, h^{-1}) u_{g h^{-1}}$. -/
theorem rightInvMul_of_eq (g h : G) :
    rightInvMul k G α h (of g) = (((α h h⁻¹)⁻¹ * α g h⁻¹ : kˣ) : k) • of (g * h⁻¹) := by
  rw [rightInvMul_apply, dualOf_def, mul_smul_comm, of_mul_of, smul_smul, Units.val_mul]
/-- Projective cocycle law: $r(h_1) \circ r(h_2) = \alpha(h_1, h_2)^{-1} r(h_1 h_2)$. -/
theorem rightInvMul_comp_rightInvMul (h₁ h₂ : G) : rightInvMul k G α h₁ ∘ₗ rightInvMul k G α h₂ =
    (((α h₁ h₂)⁻¹ : kˣ) : k) • rightInvMul k G α (h₁ * h₂) := LinearMap.ext fun x ↦ by
  simp only [LinearMap.comp_apply, rightInvMul_apply, LinearMap.smul_apply, mul_assoc,
    dualOf_mul_dualOf, mul_smul_comm]
/-- Right-inverse regular linear automorphism $r(h) : k_\alpha[G] \simeq_k k_\alpha[G]$. -/
noncomputable def rightInvMulEquiv (h : G) :
    twistedMonoidAlgebra k G α ≃ₗ[k] twistedMonoidAlgebra k G α where
  toLinearMap := rightInvMul k G α h
  invFun x := x * of h
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
/-- Defining formula for `rightInvMulEquiv`. -/
@[simp, grind =] theorem rightInvMulEquiv_toLinearMap (h : G) : (rightInvMulEquiv k G α h :
    twistedMonoidAlgebra k G α →ₗ[k] twistedMonoidAlgebra k G α) = rightInvMul k G α h := by rfl
/-- Forward application of `rightInvMulEquiv`. -/
@[simp, grind =] theorem rightInvMulEquiv_apply (h : G) (x : twistedMonoidAlgebra k G α) :
    rightInvMulEquiv k G α h x = x * dualOf α h := by rfl
/-- Inverse application of `rightInvMulEquiv`. -/
@[simp, grind =] theorem rightInvMulEquiv_symm_apply (h : G) (x : twistedMonoidAlgebra k G α) :
    (rightInvMulEquiv k G α h).symm x = x * of h := by rfl
/-- `rightInvMulEquiv` is a projective representation of $G$ with factor set $\alpha^{-1}$. -/
theorem isProjectiveRep_rightInvMulEquiv :
    TauCeti.IsProjectiveRep (rightInvMulEquiv k G α) α⁻¹ where
  isFactorSet := inferInstance
  map_one := LinearEquiv.ext fun x ↦ by
    change rightInvMul k G α 1 x = x; rw [rightInvMul_one, LinearMap.id_apply]
  mul_apply h₁ h₂ x := LinearMap.congr_fun (rightInvMul_comp_rightInvMul k G α h₁ h₂) x
/-- Left and right-inverse regular operators commute:
$\ell(h_1) \circ r(h_2) = r(h_2) \circ \ell(h_1)$. -/
theorem leftMul_comp_rightInvMul (h₁ h₂ : G) :
    leftMul k G α h₁ ∘ₗ rightInvMul k G α h₂ = rightInvMul k G α h₂ ∘ₗ leftMul k G α h₁ :=
  LinearMap.ext fun x ↦ by simp [mul_assoc]
/-- `Commute` formulation for `leftMul` and `rightInvMul`. -/
theorem commute_leftMul_rightInvMul (h₁ h₂ : G) :
    Commute (leftMul k G α h₁) (rightInvMul k G α h₂) := leftMul_comp_rightInvMul k G α h₁ h₂

/-- Edge-mode gauge operator $r(h) \otimes \ell(h)$ on $k_\alpha[G] \otimes_k k_\alpha[G]$. -/
noncomputable def gaugeAction (h : G) :
    twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α →ₗ[k]
      twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α :=
  TensorProduct.map (rightInvMul k G α h) (leftMul k G α h)
/-- Defining formula for `gaugeAction`. -/
theorem gaugeAction_def (h : G) :
    gaugeAction k G α h = TensorProduct.map (rightInvMul k G α h) (leftMul k G α h) := by rfl
/-- Action of `gaugeAction` on pure tensors. -/
@[simp, grind =] theorem gaugeAction_tmul (h : G) (x y : twistedMonoidAlgebra k G α) :
    gaugeAction k G α h (x ⊗ₜ[k] y) = (x * dualOf α h) ⊗ₜ[k] (of h * y) := by rfl
/-- At $1 \in G$, `gaugeAction` is the identity map. -/
@[simp, grind =] theorem gaugeAction_one : gaugeAction k G α 1 = LinearMap.id := by
  rw [gaugeAction_def, rightInvMul_one, leftMul_one, TensorProduct.map_id]
/-- Multiplicativity of `gaugeAction` (cocycles $\alpha^{-1}$ and $\alpha$ cancel). -/
theorem gaugeAction_comp_gaugeAction (h₁ h₂ : G) :
    gaugeAction k G α h₁ ∘ₗ gaugeAction k G α h₂ = gaugeAction k G α (h₁ * h₂) := by
  rw [gaugeAction_def, gaugeAction_def, gaugeAction_def, ← TensorProduct.map_comp,
    rightInvMul_comp_rightInvMul, leftMul_comp_leftMul, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]
/-- Linear group homomorphism $G \to \mathrm{Aut}_k(k_\alpha[G] \otimes_k k_\alpha[G])$ for
`r(h) ⊗ l(h)`. -/
noncomputable def gaugeActionHom :
    G →* (twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α ≃ₗ[k]
      twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α) :=
  (show TauCeti.IsProjectiveRep
      (fun g ↦ TensorProduct.congr (rightInvMulEquiv k G α g) (leftMulEquiv k G α g))
      (1 : G → G → kˣ) by
    simpa [inv_mul_cancel] using
      (isProjectiveRep_rightInvMulEquiv k G α).tensorProduct
        (isProjectiveRep_leftMulEquiv k G α)).toMonoidHom
/-- Underlying linear map of `gaugeActionHom h` is `gaugeAction h`. -/
@[simp, grind =] theorem gaugeActionHom_apply_toLinearMap (h : G) : (gaugeActionHom k G α h :
    twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α →ₗ[k]
      twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α) = gaugeAction k G α h := by
  rw [gaugeActionHom, IsProjectiveRep.coe_toMonoidHom, TensorProduct.toLinearMap_congr]; rfl

private theorem smul_dualOf_eq_dualOf_mul_of (g u : G) :
    (α g u : k) • (dualOf α u : twistedMonoidAlgebra k G α) = dualOf α (g * u) * of g := by
  have h1 : dualOf α (g * u) * (of g * of u) * dualOf α u = dualOf α (g * u) * of g := by
    simp only [mul_assoc, of_mul_dualOf_self, mul_one]
  rw [← h1, of_mul_of, mul_smul_comm, smul_mul_assoc, dualOf_mul_of_self, one_mul]
private theorem leftMul_dualOf_mul_right (v h : G) :
    (of h : twistedMonoidAlgebra k G α) * dualOf α (v * h) = (α v h : k) • dualOf α v := by
  have h1 : dualOf α v * (of v * of h) * dualOf α (v * h) = of h * dualOf α (v * h) := by
    rw [← mul_assoc (dualOf α v), dualOf_mul_of_self, one_mul]
  rw [← h1, of_mul_of, mul_smul_comm, smul_mul_assoc, mul_assoc (dualOf α v),
    of_mul_dualOf_self, mul_one]
private theorem dualOf_mul_of_eq (u g : G) : (dualOf α u : twistedMonoidAlgebra k G α) * of g =
    (((α u (u⁻¹ * g))⁻¹ : kˣ) : k) • of (u⁻¹ * g) := by
  refine inv_smul_eq_of_unit_smul k (α u (u⁻¹ * g)) ?_
  have h1 : (dualOf α u : twistedMonoidAlgebra k G α) * (of u * of (u⁻¹ * g)) = of (u⁻¹ * g) := by
    rw [← mul_assoc, dualOf_mul_of_self, one_mul]
  rw [← h1, of_mul_of, mul_inv_cancel_left, mul_smul_comm]
end RegularGroup

/-! ### Section 2: Unnormalized Frobenius Coproduct `rawCoproduct` -/

section RawCoproduct
variable (k G : Type*) [CommSemiring k] [Group G] [Fintype G] (α : G → G → kˣ) [IsFactorSet α]

/-- Canonical Frobenius Casimir element $C_\alpha = \sum_{u \in G} u_u \otimes u_u^*$. -/
noncomputable def casimirElem : twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α :=
  ∑ u : G, (of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] dualOf α u
/-- Defining formula for `casimirElem`. -/
theorem casimirElem_def :
    casimirElem k G α = ∑ u : G, (of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] dualOf α u := by rfl
/-- Right-multiplication of `casimirElem` by $1 \otimes x$. -/
theorem casimirElem_mul_one_tmul (x : twistedMonoidAlgebra k G α) :
    casimirElem k G α * (1 ⊗ₜ[k] x) =
      ∑ u : G, (of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] (dualOf α u * x) := by
  rw [casimirElem_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
/-- Bimodule symmetry of `casimirElem`: $(x \otimes 1) C_\alpha = C_\alpha (1 \otimes x)$. -/
theorem tmul_one_mul_casimirElem (x : twistedMonoidAlgebra k G α) :
    (x ⊗ₜ[k] 1) * casimirElem k G α = casimirElem k G α * (1 ⊗ₜ[k] x) := by
  have hlin : LinearMap.mulRight k (casimirElem k G α) ∘ₗ (TensorProduct.mk k _ _).flip 1 =
      LinearMap.mulLeft k (casimirElem k G α) ∘ₗ TensorProduct.mk k _ _ 1 :=
    (basis k G α).ext fun g ↦ by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearMap.mulLeft_apply, basis_apply]
      rw [casimirElem_mul_one_tmul, casimirElem_def, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun u _ ↦ by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, of_mul_of, TensorProduct.smul_tmul,
          smul_dualOf_eq_dualOf_mul_of]).trans ?_
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl
  exact LinearMap.congr_fun hlin x
/-- Edge-mode gauge invariance of `casimirElem`: $(r(h) \otimes \ell(h))(C_\alpha) = C_\alpha$. -/
theorem gaugeAction_casimirElem (h : G) :
    gaugeAction k G α h (casimirElem k G α) = casimirElem k G α := by
  rw [casimirElem_def, map_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl).symm.trans ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Equiv.coe_mulRight]
  rw [gaugeAction_tmul, ← rightInvMul_apply, rightInvMul_of, mul_inv_cancel_right,
    leftMul_dualOf_mul_right, TensorProduct.smul_tmul, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]
/-- Unnormalized Frobenius coproduct $\Delta_{\mathrm{raw}}(x) = C_\alpha (1 \otimes x)$. -/
noncomputable def rawCoproduct : twistedMonoidAlgebra k G α →ₗ[k]
    twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α :=
  LinearMap.mulLeft k (casimirElem k G α) ∘ₗ TensorProduct.mk k _ _ 1
/-- Defining formula for `rawCoproduct`. -/
theorem rawCoproduct_def : rawCoproduct k G α =
    LinearMap.mulLeft k (casimirElem k G α) ∘ₗ TensorProduct.mk k _ _ 1 := by rfl
/-- Value of `rawCoproduct` at $1$: $\Delta_{\mathrm{raw}}(1) = C_\alpha$. -/
@[simp, grind =] theorem rawCoproduct_one : rawCoproduct k G α 1 = casimirElem k G α := by
  change casimirElem k G α * (1 ⊗ₜ[k] (1 : twistedMonoidAlgebra k G α)) = casimirElem k G α
  rw [← Algebra.TensorProduct.one_def, mul_one]
/-- Casimir right-multiplication formula: $\Delta_{\mathrm{raw}}(x) = C_\alpha (1 \otimes x)$. -/
theorem rawCoproduct_apply_eq_casimirElem_mul (x : twistedMonoidAlgebra k G α) :
    rawCoproduct k G α x = casimirElem k G α * (1 ⊗ₜ[k] x) := by rfl
/-- Casimir left-multiplication formula: $\Delta_{\mathrm{raw}}(x) = (x \otimes 1) C_\alpha$. -/
theorem rawCoproduct_apply_eq_mul_casimirElem (x : twistedMonoidAlgebra k G α) :
    rawCoproduct k G α x = (x ⊗ₜ[k] 1) * casimirElem k G α :=
  (tmul_one_mul_casimirElem k G α x).symm
/-- Explicit sum formula: $\Delta_{\mathrm{raw}}(x) = \sum_{u \in G} u_u \otimes (u_u^* x)$. -/
theorem rawCoproduct_apply (x : twistedMonoidAlgebra k G α) : rawCoproduct k G α x =
    ∑ u : G, (of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] (dualOf α u * x) :=
  casimirElem_mul_one_tmul k G α x
/-- Basis evaluation:
$\Delta_{\mathrm{raw}}(u_g) = \sum_u \alpha(u, u^{-1} g)^{-1} u_u \otimes u_{u^{-1} g}$. -/
theorem rawCoproduct_of (g : G) :
    rawCoproduct k G α (of g) = ∑ u : G, (((α u (u⁻¹ * g))⁻¹ : kˣ) : k) •
      ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of (u⁻¹ * g)) := by
  rw [rawCoproduct_apply]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [dualOf_mul_of_eq, TensorProduct.tmul_smul]
/-- Filtered formula:
$\Delta_{\mathrm{raw}}(u_g) = \sum_{g_1 g_2 = g} \alpha(g_1, g_2)^{-1}
u_{g_1} \otimes u_{g_2}$. -/
theorem rawCoproduct_of_eq_sum_filter [DecidableEq G] (g : G) : rawCoproduct k G α (of g) =
    ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 * p.2 = g),
      (((α p.1 p.2)⁻¹ : kˣ) : k) • ((of p.1 : twistedMonoidAlgebra k G α) ⊗ₜ[k] of p.2) := by
  rw [rawCoproduct_of, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; dsimp only
  rw [Finset.sum_eq_single (u⁻¹ * g)
    (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ (hb (eq_inv_mul_of_mul_eq h)).elim)
    (fun hm ↦ (hm (Finset.mem_univ _)).elim),
    ite_eq_left_iff.mpr fun h ↦ (h (mul_inv_cancel_left u g)).elim]
/-- Left Frobenius relation:
$\Delta_{\mathrm{raw}}(x y) = (x \otimes 1) \Delta_{\mathrm{raw}}(y)$. -/
theorem rawCoproduct_mul_left (x y : twistedMonoidAlgebra k G α) :
    rawCoproduct k G α (x * y) = (x ⊗ₜ[k] 1) * rawCoproduct k G α y := by
  rw [rawCoproduct_apply_eq_mul_casimirElem, rawCoproduct_apply_eq_mul_casimirElem, ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]
/-- Right Frobenius relation:
$\Delta_{\mathrm{raw}}(x y) = \Delta_{\mathrm{raw}}(x) (1 \otimes y)$. -/
theorem rawCoproduct_mul_right (x y : twistedMonoidAlgebra k G α) :
    rawCoproduct k G α (x * y) = rawCoproduct k G α x * (1 ⊗ₜ[k] y) := by
  rw [rawCoproduct_apply_eq_casimirElem_mul, rawCoproduct_apply_eq_casimirElem_mul, mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma lTensor_mul'_assoc_tmul {L : Type*} [Semiring L] [Algebra k L]
    (z : L ⊗[k] L) (y : L) :
    (LinearMap.mul' k L).lTensor L (TensorProduct.assoc k L L L (z ⊗ₜ[k] y)) =
      z * (1 ⊗ₜ[k] y) := by induction z using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, add_mul, h₁, h₂]
private lemma rTensor_mul'_assoc_symm_tmul {L : Type*} [Semiring L] [Algebra k L]
    (x : L) (z : L ⊗[k] L) :
    (LinearMap.mul' k L).rTensor L ((TensorProduct.assoc k L L L).symm (x ⊗ₜ[k] z)) =
      (x ⊗ₜ[k] 1) * z := by induction z using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, mul_add, h₁, h₂]

/-- Left Frobenius diagram identity for `rawCoproduct`. -/
theorem lTensor_mul'_comp_assoc_comp_rTensor_rawCoproduct :
    (LinearMap.mul' k _).lTensor (twistedMonoidAlgebra k G α) ∘ₗ
        (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
        (rawCoproduct k G α).rTensor (twistedMonoidAlgebra k G α) =
      rawCoproduct k G α ∘ₗ LinearMap.mul' k (twistedMonoidAlgebra k G α) :=
  TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      LinearMap.mul'_apply]
    rw [lTensor_mul'_assoc_tmul, rawCoproduct_mul_right]
/-- Right Frobenius diagram identity for `rawCoproduct`. -/
theorem rTensor_mul'_comp_assoc_symm_comp_lTensor_rawCoproduct :
    (LinearMap.mul' k _).rTensor (twistedMonoidAlgebra k G α) ∘ₗ
        (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
        (rawCoproduct k G α).lTensor (twistedMonoidAlgebra k G α) =
      rawCoproduct k G α ∘ₗ LinearMap.mul' k (twistedMonoidAlgebra k G α) :=
  TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      LinearMap.mul'_apply]
    rw [rTensor_mul'_assoc_symm_tmul, rawCoproduct_mul_left]
/-- Coassociativity of `rawCoproduct`. -/
theorem coassoc_rawCoproduct : (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
      (rawCoproduct k G α).rTensor (twistedMonoidAlgebra k G α) ∘ₗ rawCoproduct k G α =
    (rawCoproduct k G α).lTensor (twistedMonoidAlgebra k G α) ∘ₗ rawCoproduct k G α := by
  refine (basis k G α).ext fun g ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, basis_apply]
  rw [rawCoproduct_apply, map_sum, map_sum, map_sum]
  simp_rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, rawCoproduct_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ (Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun w ↦ ?_).symm
  dsimp only [Equiv.coe_mulLeft, TensorProduct.assoc_tmul]
  rw [← mul_assoc (dualOf α w), dualOf_mul_dualOf, smul_mul_assoc, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul]
  conv_rhs => rw [dualOf_mul_of_eq, inv_mul_cancel_left, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]
/-- Left counit law for `rawCoproduct` with `crossedTrace (crossedEta k G α)`. -/
theorem rTensor_crossedTrace_comp_rawCoproduct :
    (CrossedGroupAlgebra.crossedTrace (crossedEta k G α)).rTensor _ ∘ₗ rawCoproduct k G α =
      TensorProduct.mk k _ _ 1 := by
  classical
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, rawCoproduct_apply, map_sum]
  simp only [LinearMap.rTensor_tmul, crossedTrace_crossedEta_apply, coeff_of,
    TensorProduct.mk_apply]
  rw [Finset.sum_eq_single (1 : G) (fun u _ hu ↦ by simp [hu])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    dualOf_def, IsFactorSet.one_left (α := α), inv_one, inv_one, Units.val_one, one_smul,
    of_one, one_mul]
/-- Right counit law for `rawCoproduct` with `crossedTrace (crossedEta k G α)`. -/
theorem lTensor_crossedTrace_comp_rawCoproduct :
    (CrossedGroupAlgebra.crossedTrace (crossedEta k G α)).lTensor _ ∘ₗ rawCoproduct k G α =
      (TensorProduct.mk k _ _).flip 1 := by
  classical
  refine (basis k G α).ext fun g ↦ ?_
  simp only [LinearMap.comp_apply, basis_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    rawCoproduct_apply, map_sum, LinearMap.lTensor_tmul, crossedTrace_crossedEta_apply]
  have hterm : ∀ u : G, coeff (dualOf α u * of g) 1 = if g = u then 1 else 0 := fun u ↦ by
    rw [← crossedEta_apply, crossedEta_dualOf_left, coeff_of, eq_comm]
  simp_rw [hterm]
  rw [Finset.sum_eq_single g (fun u _ hu ↦ by simp [hu.symm])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
/-- Scalar-eliminated left counit law for `rawCoproduct`. -/
theorem lid_comp_rTensor_crossedTrace_comp_rawCoproduct :
    (TensorProduct.lid k (twistedMonoidAlgebra k G α)).toLinearMap ∘ₗ
        (CrossedGroupAlgebra.crossedTrace (crossedEta k G α)).rTensor _ ∘ₗ
        rawCoproduct k G α = LinearMap.id := LinearMap.ext fun x ↦ by
  have h := LinearMap.congr_fun (rTensor_crossedTrace_comp_rawCoproduct k G α) x
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap] at h ⊢
  rw [h, TensorProduct.lid_tmul, one_smul, LinearMap.id_apply]
/-- Scalar-eliminated right counit law for `rawCoproduct`. -/
theorem rid_comp_lTensor_crossedTrace_comp_rawCoproduct :
    (TensorProduct.rid k (twistedMonoidAlgebra k G α)).toLinearMap ∘ₗ
        (CrossedGroupAlgebra.crossedTrace (crossedEta k G α)).lTensor _ ∘ₗ
        rawCoproduct k G α = LinearMap.id := LinearMap.ext fun x ↦ by
  have h := LinearMap.congr_fun (lTensor_crossedTrace_comp_rawCoproduct k G α) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_toLinearMap] at h ⊢
  rw [h, TensorProduct.rid_tmul, one_smul, LinearMap.id_apply]
/-- Handle-loop multiplication identity: $\mu(\Delta_{\mathrm{raw}}(x)) = |G| \cdot x$. -/
theorem mul'_comp_rawCoproduct_apply (x : twistedMonoidAlgebra k G α) :
    LinearMap.mul' k _ (rawCoproduct k G α x) = (Fintype.card G : k) • x := by
  rw [rawCoproduct_apply, map_sum]
  have hterm (u : G) :
      LinearMap.mul' k (twistedMonoidAlgebra k G α) ((of u) ⊗ₜ[k] (dualOf α u * x)) = x := by
    rw [LinearMap.mul'_apply, ← mul_assoc, of_mul_dualOf_self, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
/-- Linear-map identity $\mu \circ \Delta_{\mathrm{raw}} = |G| \cdot \mathrm{id}$. -/
theorem mul'_comp_rawCoproduct : LinearMap.mul' k (twistedMonoidAlgebra k G α) ∘ₗ
    rawCoproduct k G α = (Fintype.card G : k) • LinearMap.id :=
  LinearMap.ext (mul'_comp_rawCoproduct_apply k G α)
/-- Unnormalized `Coalgebra` structure on `twistedMonoidAlgebra k G α`. -/
@[instance_reducible]
noncomputable def rawCoalgebra : Coalgebra k (twistedMonoidAlgebra k G α) where
  comul := rawCoproduct k G α; counit := CrossedGroupAlgebra.crossedTrace (crossedEta k G α)
  coassoc := coassoc_rawCoproduct k G α
  rTensor_counit_comp_comul := rTensor_crossedTrace_comp_rawCoproduct k G α
  lTensor_counit_comp_comul := lTensor_crossedTrace_comp_rawCoproduct k G α
/-- Comultiplication of `rawCoalgebra` is `rawCoproduct`. -/
theorem rawCoalgebra_comul : (rawCoalgebra k G α).comul = rawCoproduct k G α := by rfl
/-- Counit of `rawCoalgebra` is `CrossedGroupAlgebra.crossedTrace (crossedEta k G α)`. -/
theorem rawCoalgebra_counit :
    (rawCoalgebra k G α).counit = CrossedGroupAlgebra.crossedTrace (crossedEta k G α) := by rfl
/-- The unnormalized coalgebra `rawCoalgebra k G α` satisfies `Coalgebra.IsFrobenius`. -/
theorem isFrobenius_rawCoalgebra : let := rawCoalgebra k G α
    Coalgebra.IsFrobenius k (twistedMonoidAlgebra k G α) := by
  let := rawCoalgebra k G α
  refine ⟨?_⟩
  rw [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def, rawCoalgebra_comul,
    lTensor_mul'_comp_assoc_comp_rTensor_rawCoproduct,
    rTensor_mul'_comp_assoc_symm_comp_lTensor_rawCoproduct]
end RawCoproduct

/-! ### Section 3: Normalized Special Frobenius Coproduct `coproduct` and Gauge Invariance -/

section NormalizedCoproduct
variable (k G : Type*) [CommSemiring k] [Group G] [Fintype G] (α : G → G → kˣ) [IsFactorSet α]

/-- Rescaled Frobenius trace $\varepsilon_{\mathrm{norm}}(x) = |G| x_1$. -/
noncomputable def normTrace : twistedMonoidAlgebra k G α →ₗ[k] k :=
  (Fintype.card G : k) • CrossedGroupAlgebra.crossedTrace (crossedEta k G α)
/-- Defining formula for `normTrace`. -/
theorem normTrace_def : normTrace k G α =
    (Fintype.card G : k) • CrossedGroupAlgebra.crossedTrace (crossedEta k G α) := by rfl
/-- Evaluation of `normTrace` at $x$: $\varepsilon_{\mathrm{norm}}(x) = |G| x_1$. -/
@[simp, grind =] theorem normTrace_apply (x : twistedMonoidAlgebra k G α) :
    normTrace k G α x = (Fintype.card G : k) * coeff x 1 := by
  rw [normTrace_def, LinearMap.smul_apply, smul_eq_mul, crossedTrace_crossedEta_apply]
/-- Gauge invariance of `rawCoproduct`:
$(r(h) \otimes \ell(h)) \circ \Delta_{\mathrm{raw}} = \Delta_{\mathrm{raw}}$. -/
theorem gaugeAction_comp_rawCoproduct (h : G) :
    gaugeAction k G α h ∘ₗ rawCoproduct k G α = rawCoproduct k G α := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply]; nth_rw 1 [rawCoproduct_apply]; rw [map_sum]
  calc
    ∑ u : G, gaugeAction k G α h ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] (dualOf α u * x)) =
        ∑ u : G, (rightInvMul k G α h (of u) ⊗ₜ[k] leftMul k G α h (dualOf α u)) * (1 ⊗ₜ[k] x) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [gaugeAction_tmul, rightInvMul_apply, leftMul_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc]
    _ = gaugeAction k G α h (casimirElem k G α) * (1 ⊗ₜ[k] x) := by
      rw [← Finset.sum_mul, casimirElem_def, map_sum]; rfl
    _ = rawCoproduct k G α x := by
      rw [gaugeAction_casimirElem, rawCoproduct_apply_eq_casimirElem_mul]
/-- Pointwise edge-mode gauge invariance of `rawCoproduct`. -/
@[simp, grind =] theorem gaugeAction_rawCoproduct (h : G) (x : twistedMonoidAlgebra k G α) :
    gaugeAction k G α h (rawCoproduct k G α x) = rawCoproduct k G α x :=
  LinearMap.congr_fun (gaugeAction_comp_rawCoproduct k G α h) x

section InvertibleCard
variable [Invertible (Fintype.card G : k)]

/-- Normalized special Frobenius coproduct $\Delta = |G|^{-1} \Delta_{\mathrm{raw}}$. -/
noncomputable def coproduct : twistedMonoidAlgebra k G α →ₗ[k]
    twistedMonoidAlgebra k G α ⊗[k] twistedMonoidAlgebra k G α :=
  (⅟(Fintype.card G : k)) • rawCoproduct k G α
/-- Defining formula for `coproduct`. -/
theorem coproduct_def : coproduct k G α = (⅟(Fintype.card G : k)) • rawCoproduct k G α := by rfl
/-- Evaluation formula for `coproduct`. -/
@[grind =] theorem coproduct_apply (x : twistedMonoidAlgebra k G α) :
    coproduct k G α x = (⅟(Fintype.card G : k)) • rawCoproduct k G α x := by rfl
/-- Basis evaluation of `coproduct`. -/
theorem coproduct_of (g : G) :
    coproduct k G α (of g) = (⅟(Fintype.card G : k)) • ∑ u : G, (((α u (u⁻¹ * g))⁻¹ : kˣ) : k) •
      ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of (u⁻¹ * g)) := by
  rw [coproduct_apply, rawCoproduct_of]
/-- Shrinkability / special Frobenius separability: $\mu(\Delta(x)) = x$. -/
@[simp, grind =] theorem mul'_comp_coproduct_apply (x : twistedMonoidAlgebra k G α) :
    LinearMap.mul' k _ (coproduct k G α x) = x := by
  rw [coproduct_apply, map_smul, mul'_comp_rawCoproduct_apply, smul_smul, invOf_mul_self,
    one_smul]
/-- Shrinkability / special Frobenius separability: $\mu \circ \Delta = \mathrm{id}$. -/
@[simp, grind =] theorem mul'_comp_coproduct :
    LinearMap.mul' k (twistedMonoidAlgebra k G α) ∘ₗ coproduct k G α = LinearMap.id :=
  LinearMap.ext (mul'_comp_coproduct_apply k G α)
/-- Left Frobenius relation for `coproduct`: $\Delta(x y) = (x \otimes 1) \Delta(y)$. -/
theorem coproduct_mul_left (x y : twistedMonoidAlgebra k G α) :
    coproduct k G α (x * y) = (x ⊗ₜ[k] 1) * coproduct k G α y := by
  rw [coproduct_apply, coproduct_apply, rawCoproduct_mul_left, mul_smul_comm]
/-- Right Frobenius relation for `coproduct`: $\Delta(x y) = \Delta(x) (1 \otimes y)$. -/
theorem coproduct_mul_right (x y : twistedMonoidAlgebra k G α) :
    coproduct k G α (x * y) = coproduct k G α x * (1 ⊗ₜ[k] y) := by
  rw [coproduct_apply, coproduct_apply, rawCoproduct_mul_right, smul_mul_assoc]
/-- Coassociativity of normalized `coproduct`. -/
theorem coassoc_coproduct : (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
      (coproduct k G α).rTensor (twistedMonoidAlgebra k G α) ∘ₗ coproduct k G α =
    (coproduct k G α).lTensor (twistedMonoidAlgebra k G α) ∘ₗ coproduct k G α := by
  refine LinearMap.ext fun x ↦ ?_
  have hc := LinearMap.congr_fun (coassoc_rawCoproduct k G α) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc ⊢
  rw [coproduct_def, LinearMap.rTensor_smul, LinearMap.lTensor_smul]
  simp only [LinearMap.smul_apply, map_smul, hc]
/-- Left counit law for `coproduct` with `normTrace`. -/
theorem rTensor_normTrace_comp_coproduct :
    (normTrace k G α).rTensor _ ∘ₗ coproduct k G α = TensorProduct.mk k _ _ 1 := by
  rw [normTrace_def, coproduct_def, LinearMap.rTensor_smul, LinearMap.comp_smul,
    LinearMap.smul_comp, smul_smul, invOf_mul_self, one_smul,
    rTensor_crossedTrace_comp_rawCoproduct]
/-- Right counit law for `coproduct` with `normTrace`. -/
theorem lTensor_normTrace_comp_coproduct :
    (normTrace k G α).lTensor _ ∘ₗ coproduct k G α = (TensorProduct.mk k _ _).flip 1 := by
  rw [normTrace_def, coproduct_def, LinearMap.lTensor_smul, LinearMap.comp_smul,
    LinearMap.smul_comp, smul_smul, invOf_mul_self, one_smul,
    lTensor_crossedTrace_comp_rawCoproduct]
/-- Normalized `Coalgebra` structure on `twistedMonoidAlgebra k G α`. -/
@[instance_reducible]
noncomputable def normalizedCoalgebra : Coalgebra k (twistedMonoidAlgebra k G α) where
  comul := coproduct k G α; counit := normTrace k G α; coassoc := coassoc_coproduct k G α
  rTensor_counit_comp_comul := rTensor_normTrace_comp_coproduct k G α
  lTensor_counit_comp_comul := lTensor_normTrace_comp_coproduct k G α
/-- Comultiplication of `normalizedCoalgebra` is `coproduct`. -/
theorem normalizedCoalgebra_comul : (normalizedCoalgebra k G α).comul = coproduct k G α := by rfl
/-- Counit of `normalizedCoalgebra` is `normTrace`. -/
theorem normalizedCoalgebra_counit :
    (normalizedCoalgebra k G α).counit = normTrace k G α := by rfl
/-- The normalized coalgebra `normalizedCoalgebra k G α` satisfies `Coalgebra.IsFrobenius`. -/
theorem isFrobenius_normalizedCoalgebra : let := normalizedCoalgebra k G α
    Coalgebra.IsFrobenius k (twistedMonoidAlgebra k G α) := by
  let := normalizedCoalgebra k G α
  refine ⟨?_⟩
  rw [Coalgebra.IsFrobenius.left_def, Coalgebra.IsFrobenius.right_def, normalizedCoalgebra_comul]
  exact TensorProduct.ext' fun x y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap]
    rw [lTensor_mul'_assoc_tmul, rTensor_mul'_assoc_symm_tmul, ← coproduct_mul_right,
      coproduct_mul_left]
/-- Gauge invariance of `coproduct`: $(r(h) \otimes \ell(h)) \circ \Delta = \Delta$. -/
theorem gaugeAction_comp_coproduct (h : G) :
    gaugeAction k G α h ∘ₗ coproduct k G α = coproduct k G α := by
  rw [coproduct_def, LinearMap.comp_smul, gaugeAction_comp_rawCoproduct]
/-- Pointwise edge-mode gauge invariance of normalized `coproduct`. -/
@[simp, grind =] theorem gaugeAction_coproduct (h : G) (x : twistedMonoidAlgebra k G α) :
    gaugeAction k G α h (coproduct k G α x) = coproduct k G α x :=
  LinearMap.congr_fun (gaugeAction_comp_coproduct k G α h) x
end InvertibleCard
end NormalizedCoproduct

/-! ### Section 4: Iterated Tensor-Chain Factorization and $n$-Site Coproduct -/

section ChainProd
variable {k G : Type*} [CommSemiring k] [Monoid G]

/-- Ordered group product $g_0 g_1 \cdots g_n$ in a noncommutative monoid $G$. -/
def chainProd : ∀ {n : ℕ}, (Fin (n + 1) → G) → G
  | 0, gs => gs 0
  | _ + 1, gs => gs 0 * chainProd (fun i ↦ gs i.succ)
/-- Base case of `chainProd` at $n = 0$. -/
@[simp, grind =] theorem chainProd_zero (gs : Fin 1 → G) : chainProd gs = gs 0 := by rfl
/-- Inductive step of `chainProd` at $n + 1$. -/
@[simp, grind =] theorem chainProd_succ {n : ℕ} (gs : Fin (n + 2) → G) :
    chainProd gs = gs 0 * chainProd (fun i ↦ gs i.succ) := by rfl
/-- Cons evaluation of `chainProd`. -/
@[grind =] theorem chainProd_cons {n : ℕ} (g : G) (gs : Fin (n + 1) → G) :
    chainProd (Fin.cons g gs : Fin (n + 2) → G) = g * chainProd gs := by simp [chainProd_succ]
/-- Accumulated $2$-cocycle factor $\prod_{i=0}^{n-1} \alpha(g_i, g_{i+1}\cdots g_n)$. -/
def chainCocycle (α : G → G → kˣ) : ∀ {n : ℕ}, (Fin (n + 1) → G) → kˣ
  | 0, _ => 1
  | _ + 1, gs => α (gs 0) (chainProd (fun i ↦ gs i.succ)) * chainCocycle α (fun i ↦ gs i.succ)
/-- Base case of `chainCocycle` at $n = 0$. -/
@[simp, grind =] theorem chainCocycle_zero (α : G → G → kˣ) (gs : Fin 1 → G) :
    chainCocycle α gs = 1 := by rfl
/-- Inductive step of `chainCocycle` at $n + 1$. -/
@[simp, grind =] theorem chainCocycle_succ (α : G → G → kˣ) {n : ℕ} (gs : Fin (n + 2) → G) :
    chainCocycle α gs =
      α (gs 0) (chainProd (fun i ↦ gs i.succ)) * chainCocycle α (fun i ↦ gs i.succ) := by rfl
/-- Cons evaluation of `chainCocycle`. -/
@[grind =] theorem chainCocycle_cons (α : G → G → kˣ) {n : ℕ} (g : G)
    (gs : Fin (n + 1) → G) : chainCocycle α (Fin.cons g gs : Fin (n + 2) → G) =
      α g (chainProd gs) * chainCocycle α gs := by simp [chainCocycle_succ]
end ChainProd

section TensorChain
variable (k G : Type*) [CommSemiring k] [Monoid G] (α : G → G → kˣ) [IsFactorSet α]

/-- Bundled carrier and module structure for $(n+1)$-fold tensor powers. -/
@[reducible, expose] noncomputable def tensorChainPack :
    ℕ → Σ (T : Type _), Σ (_ : AddCommMonoid T), Module k T :=
  Nat.rec ⟨twistedMonoidAlgebra k G α, inferInstance, inferInstance⟩ fun _ p ↦
    let _ := p.2.1; let _ := p.2.2
    ⟨twistedMonoidAlgebra k G α ⊗[k] p.1, inferInstance, inferInstance⟩
/-- Inductive $(n+1)$-fold tensor power $k_\alpha[G]^{\otimes (n+1)}$ over $k$. -/
abbrev tensorChain (n : ℕ) : Type _ := (tensorChainPack k G α n).1
/-- Additive commutative monoid structure on `tensorChain k G α n`. -/
@[reducible] noncomputable instance instAddCommMonoidTensorChain (n : ℕ) :
    AddCommMonoid (tensorChain k G α n) := (tensorChainPack k G α n).2.1
/-- `k`-module structure on `tensorChain k G α n`. -/
@[reducible] noncomputable instance instModuleTensorChain (n : ℕ) :
    Module k (tensorChain k G α n) := (tensorChainPack k G α n).2.2
/-- Pure tensor $v_0 \otimes \cdots \otimes v_n \in k_\alpha[G]^{\otimes (n+1)}$. -/
noncomputable def pureTensorChain :
    ∀ (n : ℕ), (Fin (n + 1) → twistedMonoidAlgebra k G α) → tensorChain k G α n
  | 0, v => v 0
  | n + 1, v => v 0 ⊗ₜ[k] pureTensorChain n (fun i ↦ v i.succ)
/-- Base case of `pureTensorChain` at $n = 0$. -/
@[simp, grind =] theorem pureTensorChain_zero (v : Fin 1 → twistedMonoidAlgebra k G α) :
    pureTensorChain k G α 0 v = v 0 := by rfl
/-- Inductive step of `pureTensorChain` at $n + 1$. -/
@[simp, grind =] theorem pureTensorChain_succ (n : ℕ)
    (v : Fin (n + 2) → twistedMonoidAlgebra k G α) : pureTensorChain k G α (n + 1) v =
      v 0 ⊗ₜ[k] pureTensorChain k G α n (fun i ↦ v i.succ) := by rfl
/-- Iterated multiplication $\mu^{(n)} : k_\alpha[G]^{\otimes (n+1)} \to_k k_\alpha[G]$. -/
noncomputable def iterMul : ∀ (n : ℕ), tensorChain k G α n →ₗ[k] twistedMonoidAlgebra k G α
  | 0 => LinearMap.id
  | n + 1 => LinearMap.mul' k _ ∘ₗ (iterMul n).lTensor (twistedMonoidAlgebra k G α)
/-- Base case of `iterMul` at $n = 0$. -/
@[simp, grind =] theorem iterMul_zero : iterMul k G α 0 = LinearMap.id := by rfl
/-- Inductive step of `iterMul` at $n + 1$. -/
@[simp, grind =] theorem iterMul_succ (n : ℕ) : iterMul k G α (n + 1) =
    LinearMap.mul' k _ ∘ₗ (iterMul k G α n).lTensor (twistedMonoidAlgebra k G α) := by rfl
/-- Evaluation of `iterMul` on a pure tensor of basis elements. -/
theorem iterMul_pureTensorChain_of : ∀ (n : ℕ) (gs : Fin (n + 1) → G),
    iterMul k G α n (pureTensorChain k G α n (fun i ↦ of (gs i))) =
      (chainCocycle α gs : k) • of (chainProd gs)
  | 0, gs => by simp
  | n + 1, gs => by
    change LinearMap.mul' k _ ((of (gs 0) : twistedMonoidAlgebra k G α) ⊗ₜ[k]
        iterMul k G α n (pureTensorChain k G α n (fun i ↦ of (gs i.succ)))) = _
    rw [iterMul_pureTensorChain_of n (fun i ↦ gs i.succ), LinearMap.mul'_apply,
      mul_smul_comm, of_mul_of, smul_smul, mul_comm, ← Units.val_mul]; rfl
/-- Associator merging $(m+1)$-site and $(n+1)$-site chains into an $(n+m+2)$-site chain. -/
noncomputable def tensorChainAddEquiv :
    ∀ (m n : ℕ), tensorChain k G α m ⊗[k] tensorChain k G α n ≃ₗ[k] tensorChain k G α (n + m + 1)
  | 0, _ => LinearEquiv.refl k _
  | m + 1, n =>
    (TensorProduct.assoc k (twistedMonoidAlgebra k G α) (tensorChain k G α m)
        (tensorChain k G α n)).trans
      ((tensorChainAddEquiv m n).lTensor (twistedMonoidAlgebra k G α))
/-- Base case of `tensorChainAddEquiv` at $m = 0$. -/
theorem tensorChainAddEquiv_zero (n : ℕ) :
    tensorChainAddEquiv k G α 0 n = LinearEquiv.refl k _ := by rfl
/-- Inductive step of `tensorChainAddEquiv` at $m + 1$. -/
theorem tensorChainAddEquiv_succ (m n : ℕ) : tensorChainAddEquiv k G α (m + 1) n =
    (TensorProduct.assoc k (twistedMonoidAlgebra k G α) (tensorChain k G α m)
        (tensorChain k G α n)).trans
      ((tensorChainAddEquiv k G α m n).lTensor (twistedMonoidAlgebra k G α)) := by rfl
end TensorChain

section IteratedCoproduct
variable (k G : Type*) [CommSemiring k] [Group G] [Fintype G] (α : G → G → kˣ) [IsFactorSet α]

/-- Iterated unnormalized $(n+1)$-site coproduct $\Delta_{\mathrm{raw}}^{(n)}$. -/
noncomputable def iterRawCoproduct :
    ∀ (n : ℕ), twistedMonoidAlgebra k G α →ₗ[k] tensorChain k G α n
  | 0 => LinearMap.id
  | n + 1 => (iterRawCoproduct n).lTensor (twistedMonoidAlgebra k G α) ∘ₗ rawCoproduct k G α
/-- Defining step of `iterRawCoproduct` at `0`. -/
@[simp, grind =] theorem iterRawCoproduct_zero : iterRawCoproduct k G α 0 = LinearMap.id := by rfl
/-- Defining step of `iterRawCoproduct` at `n + 1`. -/
theorem iterRawCoproduct_succ (n : ℕ) : iterRawCoproduct k G α (n + 1) =
    (iterRawCoproduct k G α n).lTensor (twistedMonoidAlgebra k G α) ∘ₗ
      rawCoproduct k G α := by rfl
/-- Explicit $(n+1)$-site formula for $\Delta_{\mathrm{raw}}^{(n)}(u_g)$ in terms of
`chainProd` and `chainCocycle`. -/
theorem iterRawCoproduct_of [DecidableEq G] : ∀ (n : ℕ) (g : G),
    iterRawCoproduct k G α n (of g) =
      ∑ gs ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g),
        (((chainCocycle α gs)⁻¹ : kˣ) : k) • pureTensorChain k G α n (fun i ↦ of (gs i))
  | 0, g => by
    rw [iterRawCoproduct_zero, LinearMap.id_apply, Finset.sum_filter,
      Finset.sum_eq_single (fun _ ↦ g)
        (fun gs _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
          (hne (funext fun i ↦ by rw [Fin.eq_zero i]; exact heq)).elim)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp
  | n + 1, g => by
    rw [iterRawCoproduct_succ, LinearMap.comp_apply, rawCoproduct_of, map_sum]
    have hterm (u : G) : (iterRawCoproduct k G α n).lTensor _
          ((((α u (u⁻¹ * g))⁻¹ : kˣ) : k) •
            ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of (u⁻¹ * g))) =
        ∑ gs' ∈ Finset.univ.filter (fun gs' : Fin (n + 1) → G ↦ chainProd gs' = u⁻¹ * g),
          (((chainCocycle α (Fin.cons u gs' : Fin (n + 2) → G))⁻¹ : kˣ) : k) •
            pureTensorChain k G α (n + 1)
              (fun i ↦ of ((Fin.cons u gs' : Fin (n + 2) → G) i)) := by
      rw [map_smul, LinearMap.lTensor_tmul, iterRawCoproduct_of n (u⁻¹ * g),
        TensorProduct.tmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun gs' hgs' ↦ ?_
      rw [TensorProduct.tmul_smul, smul_smul, ← Units.val_mul, ← mul_inv,
        chainCocycle_cons, (Finset.mem_filter.mp hgs').2]; rfl
    simp_rw [hterm, Finset.sum_filter, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) ↦ G)) _ _ fun ⟨u, gs'⟩ ↦ ?_
    dsimp only [Fin.consEquiv_apply]
    have hiff : chainProd (Fin.cons u gs' : Fin (n + 2) → G) = g ↔ chainProd gs' = u⁻¹ * g := by
      rw [chainProd_cons]; exact ⟨eq_inv_mul_of_mul_eq, mul_eq_of_eq_inv_mul⟩
    simp only [hiff]
/-- Iterated shrinkability: $\mu^{(n)} \circ \Delta_{\mathrm{raw}}^{(n)} = |G|^n \mathrm{id}$. -/
theorem iterMul_comp_iterRawCoproduct : ∀ (n : ℕ),
    iterMul k G α n ∘ₗ iterRawCoproduct k G α n = (Fintype.card G : k) ^ n • LinearMap.id
  | 0 => by simp
  | n + 1 => by
    rw [iterMul_succ, iterRawCoproduct_succ, LinearMap.comp_assoc]
    conv_lhs => rhs; rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
      iterMul_comp_iterRawCoproduct n]
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_comp, LinearMap.id_comp,
      LinearMap.comp_smul, mul'_comp_rawCoproduct, smul_smul, ← pow_succ]

private lemma assoc_comp_map_lTensor_comp {R A M M' N N' P : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P] [Module R P] (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (h : P →ₗ[R] (A ⊗[R] M) ⊗[R] N) :
    (TensorProduct.assoc R A M' N').toLinearMap ∘ₗ (TensorProduct.map (f.lTensor A) g ∘ₗ h) =
      (TensorProduct.map f g).lTensor A ∘ₗ ((TensorProduct.assoc R A M N).toLinearMap ∘ₗ h) := by
  have hbase : (TensorProduct.assoc R A M' N').toLinearMap ∘ₗ TensorProduct.map (f.lTensor A) g =
      (TensorProduct.map f g).lTensor A ∘ₗ (TensorProduct.assoc R A M N).toLinearMap :=
    TensorProduct.ext' fun xy n ↦ by
      induction xy using TensorProduct.inductionOn with
      | tmul => rfl
      | add _ _ h₁ h₂ =>
        simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  exact LinearMap.ext fun p ↦ LinearMap.congr_fun hbase (h p)
private lemma map_comp_rTensor {R M₁ M₂ M₃ N₁ N₂ : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N₁] [Module R N₁]
    [AddCommMonoid N₂] [Module R N₂] (f : M₂ →ₗ[R] M₃) (g : M₁ →ₗ[R] M₂) (h : N₁ →ₗ[R] N₂) :
    TensorProduct.map (f ∘ₗ g) h = TensorProduct.map f h ∘ₗ g.rTensor N₁ :=
  TensorProduct.ext' fun _ _ ↦ rfl
private lemma rTensor_comp_lTensor {R A M N P : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P] (f : A →ₗ[R] M)
    (g : N →ₗ[R] P) : f.rTensor P ∘ₗ g.lTensor A = g.lTensor M ∘ₗ f.rTensor N :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- Iterated tensor-chain factorization of `iterRawCoproduct` along `tensorChainAddEquiv`. -/
theorem iterRawCoproduct_factorization : ∀ (m n : ℕ),
    (tensorChainAddEquiv k G α m n).toLinearMap ∘ₗ
        TensorProduct.map (iterRawCoproduct k G α m) (iterRawCoproduct k G α n) ∘ₗ
          rawCoproduct k G α =
      iterRawCoproduct k G α (n + m + 1)
  | 0, n => by
    rw [tensorChainAddEquiv_zero, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
      iterRawCoproduct_zero]; exact rfl
  | m + 1, n => by
    have hstep : (tensorChainAddEquiv k G α (m + 1) n).toLinearMap =
        (tensorChainAddEquiv k G α m n).toLinearMap.lTensor _ ∘ₗ
          (TensorProduct.assoc k (twistedMonoidAlgebra k G α) _ _).toLinearMap := by
      rw [tensorChainAddEquiv_succ]; rfl
    rw [hstep, iterRawCoproduct_succ k G α m, map_comp_rTensor]
    simp only [LinearMap.comp_assoc]
    rw [assoc_comp_map_lTensor_comp, coassoc_rawCoproduct]
    conv_lhs => rhs; rw [← LinearMap.comp_assoc (rawCoproduct k G α), ← LinearMap.lTensor_comp]
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, iterRawCoproduct_factorization m n]; rfl

section NormalizedIteratedCoproduct
variable [Invertible (Fintype.card G : k)]

/-- Normalized iterated $(n+1)$-site Frobenius coproduct $\Delta^{(n)}$. -/
noncomputable def iterCoproduct : ∀ (n : ℕ), twistedMonoidAlgebra k G α →ₗ[k] tensorChain k G α n
  | 0 => LinearMap.id
  | n + 1 => (iterCoproduct n).lTensor (twistedMonoidAlgebra k G α) ∘ₗ coproduct k G α
/-- Defining step of `iterCoproduct` at `0`. -/
@[simp, grind =] theorem iterCoproduct_zero : iterCoproduct k G α 0 = LinearMap.id := by rfl
/-- Defining step of `iterCoproduct` at `n + 1`. -/
theorem iterCoproduct_succ (n : ℕ) : iterCoproduct k G α (n + 1) =
    (iterCoproduct k G α n).lTensor (twistedMonoidAlgebra k G α) ∘ₗ coproduct k G α := by rfl
/-- Scaling relation: $\Delta^{(n)} = |G|^{-n} \Delta_{\mathrm{raw}}^{(n)}$. -/
theorem iterCoproduct_eq_smul_iterRawCoproduct :
    ∀ (n : ℕ), iterCoproduct k G α n = (⅟(Fintype.card G : k)) ^ n • iterRawCoproduct k G α n
  | 0 => by simp
  | n + 1 => by
    rw [iterCoproduct_succ, iterRawCoproduct_succ, iterCoproduct_eq_smul_iterRawCoproduct n,
      coproduct_def, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, pow_succ]
/-- Explicit basis evaluation formula for normalized `iterCoproduct`. -/
theorem iterCoproduct_of [DecidableEq G] (n : ℕ) (g : G) :
    iterCoproduct k G α n (of g) = (⅟(Fintype.card G : k)) ^ n •
      ∑ gs ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g),
        (((chainCocycle α gs)⁻¹ : kˣ) : k) • pureTensorChain k G α n (fun i ↦ of (gs i)) := by
  rw [iterCoproduct_eq_smul_iterRawCoproduct, LinearMap.smul_apply, iterRawCoproduct_of]
/-- Pointwise iterated shrinkability: $\mu^{(n)}(\Delta^{(n)}(x)) = x$. -/
@[simp, grind =] theorem iterMul_comp_iterCoproduct_apply (n : ℕ)
    (x : twistedMonoidAlgebra k G α) : iterMul k G α n (iterCoproduct k G α n x) = x := by
  rw [iterCoproduct_eq_smul_iterRawCoproduct, LinearMap.smul_apply, map_smul]
  have h := LinearMap.congr_fun (iterMul_comp_iterRawCoproduct k G α n) x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, smul_smul, ← mul_pow, invOf_mul_self, one_pow, one_smul]
/-- Iterated normalized shrinkability: $\mu^{(n)} \circ \Delta^{(n)} = \mathrm{id}$. -/
@[simp, grind =] theorem iterMul_comp_iterCoproduct (n : ℕ) :
    iterMul k G α n ∘ₗ iterCoproduct k G α n = LinearMap.id :=
  LinearMap.ext (iterMul_comp_iterCoproduct_apply k G α n)
/-- Iterated tensor-chain factorization of `iterCoproduct` along `tensorChainAddEquiv`. -/
theorem iterCoproduct_factorization (m n : ℕ) : (tensorChainAddEquiv k G α m n).toLinearMap ∘ₗ
      TensorProduct.map (iterCoproduct k G α m) (iterCoproduct k G α n) ∘ₗ coproduct k G α =
    iterCoproduct k G α (n + m + 1) := by
  rw [iterCoproduct_eq_smul_iterRawCoproduct k G α m,
    iterCoproduct_eq_smul_iterRawCoproduct k G α n,
    iterCoproduct_eq_smul_iterRawCoproduct k G α (n + m + 1), coproduct_def]
  simp only [TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_comp,
    LinearMap.comp_smul]
  rw [iterRawCoproduct_factorization, smul_smul, smul_smul]; congr 1; ring
end NormalizedIteratedCoproduct
end IteratedCoproduct

section BondGaugeDefs
variable (k G : Type*) [CommSemiring k] [Group G] (α : G → G → kˣ) [IsFactorSet α]

/-- Action of `leftMul k G α h` on site $0$ of `tensorChain k G α n`. -/
noncomputable def site0LeftMul (h : G) : ∀ (n : ℕ), tensorChain k G α n →ₗ[k] tensorChain k G α n
  | 0 => leftMul k G α h
  | n + 1 => (leftMul k G α h).rTensor (tensorChain k G α n)
/-- Base case of `site0LeftMul` at $n = 0$. -/
@[simp, grind =] theorem site0LeftMul_zero (h : G) :
    site0LeftMul k G α h 0 = leftMul k G α h := by rfl
/-- Inductive step of `site0LeftMul` at $n + 1$. -/
@[simp, grind =] theorem site0LeftMul_succ (h : G) (n : ℕ) :
    site0LeftMul k G α h (n + 1) = (leftMul k G α h).rTensor (tensorChain k G α n) := by rfl
/-- Bond gauge operator $r(h)_i \otimes \ell(h)_{i+1}$ on the $i$-th bond of `tensorChain`. -/
noncomputable def bondGaugeOp :
    ∀ (n : ℕ), Fin n → G → (tensorChain k G α n →ₗ[k] tensorChain k G α n)
  | 0, i, _ => i.elim0
  | n + 1, i, h => Fin.cases
      (TensorProduct.map (rightInvMul k G α h) (site0LeftMul k G α h n))
      (fun j ↦ (bondGaugeOp n j h).lTensor (twistedMonoidAlgebra k G α)) i
/-- Evaluation of `bondGaugeOp` at bond `0` of an $(n+2)$-site chain. -/
@[simp, grind =] theorem bondGaugeOp_succ_zero (n : ℕ) (h : G) : bondGaugeOp k G α (n + 1) 0 h =
    TensorProduct.map (rightInvMul k G α h) (site0LeftMul k G α h n) := by rfl
/-- Evaluation of `bondGaugeOp` at bond `j.succ` of an $(n+2)$-site chain. -/
@[simp, grind =] theorem bondGaugeOp_succ_succ (n : ℕ) (j : Fin n) (h : G) :
    bondGaugeOp k G α (n + 1) j.succ h =
      (bondGaugeOp k G α n j h).lTensor (twistedMonoidAlgebra k G α) := by rfl
/-- On a $2$-site chain (`n = 1`), `bondGaugeOp` is `gaugeAction`. -/
@[grind =] theorem bondGaugeOp_one (h : G) :
    bondGaugeOp k G α 1 0 h = gaugeAction k G α h := by
  rw [bondGaugeOp_succ_zero, site0LeftMul_zero, gaugeAction_def]
end BondGaugeDefs

section BondGaugeFintype
variable (k G : Type*) [CommSemiring k] [Group G] [Fintype G] (α : G → G → kˣ) [IsFactorSet α]

private lemma rTensor_leftMul_comp_rawCoproduct (h : G) :
    (leftMul k G α h).rTensor (twistedMonoidAlgebra k G α) ∘ₗ rawCoproduct k G α =
      rawCoproduct k G α ∘ₗ leftMul k G α h := by
  have hr : ∀ z, (leftMul k G α h).rTensor (twistedMonoidAlgebra k G α) z = (of h ⊗ₜ[k] 1) * z :=
    fun z ↦ by induction z using TensorProduct.inductionOn with
      | tmul => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add _ _ h₁ h₂ => rw [map_add, mul_add, h₁, h₂]
  exact LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, hr, leftMul_apply, rawCoproduct_mul_left]
/-- Intertwining of `leftMul` into site $0$ of `iterRawCoproduct`. -/
theorem site0LeftMul_comp_iterRawCoproduct (h : G) :
    ∀ (n : ℕ), site0LeftMul k G α h n ∘ₗ iterRawCoproduct k G α n =
      iterRawCoproduct k G α n ∘ₗ leftMul k G α h
  | 0 => by simp
  | n + 1 => by
    rw [site0LeftMul_succ, iterRawCoproduct_succ, ← LinearMap.comp_assoc, rTensor_comp_lTensor,
      LinearMap.comp_assoc, rTensor_leftMul_comp_rawCoproduct, ← LinearMap.comp_assoc]
/-- Bond gauge invariance of `iterRawCoproduct`: every bond operator fixes
$\Delta_{\mathrm{raw}}^{(n)}$. -/
theorem bondGaugeOp_comp_iterRawCoproduct : ∀ (n : ℕ) (i : Fin n) (h : G),
    bondGaugeOp k G α n i h ∘ₗ iterRawCoproduct k G α n = iterRawCoproduct k G α n
  | 0, i, _ => i.elim0
  | n + 1, i, h => Fin.cases (by
      have hl : TensorProduct.map (LinearMap.id : twistedMonoidAlgebra k G α →ₗ[k] _)
          (iterRawCoproduct k G α n) = (iterRawCoproduct k G α n).lTensor _ := rfl
      rw [bondGaugeOp_succ_zero, iterRawCoproduct_succ, ← LinearMap.comp_assoc, ← hl,
        ← TensorProduct.map_comp, LinearMap.comp_id, site0LeftMul_comp_iterRawCoproduct,
        ← LinearMap.id_comp (rightInvMul k G α h), TensorProduct.map_comp, hl,
        LinearMap.comp_assoc, ← gaugeAction_def, gaugeAction_comp_rawCoproduct])
    (fun j ↦ by
      rw [bondGaugeOp_succ_succ, iterRawCoproduct_succ, ← LinearMap.comp_assoc,
        ← LinearMap.lTensor_comp, bondGaugeOp_comp_iterRawCoproduct n j h]) i
/-- Bond gauge invariance of `iterCoproduct`: every bond operator fixes $\Delta^{(n)}$. -/
theorem bondGaugeOp_comp_iterCoproduct [Invertible (Fintype.card G : k)]
    (n : ℕ) (i : Fin n) (h : G) :
    bondGaugeOp k G α n i h ∘ₗ iterCoproduct k G α n = iterCoproduct k G α n := by
  rw [iterCoproduct_eq_smul_iterRawCoproduct, LinearMap.comp_smul,
    bondGaugeOp_comp_iterRawCoproduct]
end BondGaugeFintype

end PaperLib.TwistedMonoidAlgebra

namespace PaperLib.CrossedGroupAlgebra
variable (K G : Type*) [CommRing K] [Group G] [Fintype G]
  (θ : G → G → Kˣ) [groupCohomology.IsNormalizedCrossedCocycle θ]

/-- Left counit identity pairing `(twistedGroupAlgebra K G θ).trace` with `rawCoproduct`. -/
theorem twistedGroupAlgebra_trace_rTensor_rawCoproduct :
    (twistedGroupAlgebra K G θ).trace.rTensor _ ∘ₗ
        TwistedMonoidAlgebra.rawCoproduct K G θ = TensorProduct.mk K _ _ 1 := by
  rw [trace_def, twistedGroupAlgebra_eta,
    TwistedMonoidAlgebra.rTensor_crossedTrace_comp_rawCoproduct]
/-- Right counit identity pairing `(twistedGroupAlgebra K G θ).trace` with `rawCoproduct`. -/
theorem twistedGroupAlgebra_trace_lTensor_rawCoproduct :
    (twistedGroupAlgebra K G θ).trace.lTensor _ ∘ₗ
        TwistedMonoidAlgebra.rawCoproduct K G θ = (TensorProduct.mk K _ _).flip 1 := by
  rw [trace_def, twistedGroupAlgebra_eta,
    TwistedMonoidAlgebra.lTensor_crossedTrace_comp_rawCoproduct]
/-- Scalar-eliminated left counit law for `twistedGroupAlgebra K G θ`. -/
theorem lid_comp_twistedGroupAlgebra_trace_rTensor_rawCoproduct :
    (TensorProduct.lid K (TauCeti.twistedMonoidAlgebra K G θ)).toLinearMap ∘ₗ
        (twistedGroupAlgebra K G θ).trace.rTensor _ ∘ₗ
        TwistedMonoidAlgebra.rawCoproduct K G θ = LinearMap.id := by
  rw [trace_def, twistedGroupAlgebra_eta,
    TwistedMonoidAlgebra.lid_comp_rTensor_crossedTrace_comp_rawCoproduct]
/-- Scalar-eliminated right counit law for `twistedGroupAlgebra K G θ`. -/
theorem rid_comp_twistedGroupAlgebra_trace_lTensor_rawCoproduct :
    (TensorProduct.rid K (TauCeti.twistedMonoidAlgebra K G θ)).toLinearMap ∘ₗ
        (twistedGroupAlgebra K G θ).trace.lTensor _ ∘ₗ
        TwistedMonoidAlgebra.rawCoproduct K G θ = LinearMap.id := by
  rw [trace_def, twistedGroupAlgebra_eta,
    TwistedMonoidAlgebra.rid_comp_lTensor_crossedTrace_comp_rawCoproduct]

end PaperLib.CrossedGroupAlgebra

namespace PaperLib.IsProjectiveRep

open TauCeti TauCeti.IsProjectiveRep

/-! ### Section 5: Matrix-Coefficient Intertwiners and Coproduct Contraction -/

section MatrixCoeffNoFintype
variable {k G V : Type*} [CommSemiring k] [Group G]
  [AddCommMonoid V] [Module k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

private lemma symm_mul_apply (hρ : IsProjectiveRep ρ α) (u w : G) (v : V) :
    (ρ (u * w)).symm v = (α u w : k) • (ρ w).symm ((ρ u).symm v) := by
  rw [LinearEquiv.symm_apply_eq, map_smul, ← hρ.mul_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
private lemma symm_apply_apply_mul_right (hρ : IsProjectiveRep ρ α) (g h : G) (v : V) :
    (ρ g).symm (ρ h v) = (α h (h⁻¹ * g) : k) • (ρ (h⁻¹ * g)).symm v := by
  have hmul := symm_mul_apply hρ h (h⁻¹ * g) (ρ h v)
  simpa only [mul_inv_cancel_left, LinearEquiv.symm_apply_apply] using hmul
private lemma symm_symm_apply (hρ : IsProjectiveRep ρ α) (g h : G) (v : V) :
    (ρ h).symm ((ρ g).symm v) = (((α g h)⁻¹ : kˣ) : k) • (ρ (g * h)).symm v := by
  rw [symm_mul_apply hρ, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
end MatrixCoeffNoFintype

section MatrixCoeff
open TauCeti.TwistedMonoidAlgebra PaperLib.TwistedMonoidAlgebra
variable {k G V : Type*} [CommSemiring k] [Group G] [Fintype G]
  [AddCommMonoid V] [Module k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Matrix-coefficient intertwiner $\Phi_\rho(\varphi \otimes v) = \sum_{g \in G}
\varphi(\rho(g)^{-1} v)\, u_g$ from `Module.Dual k V ⊗[k] V` to `twistedMonoidAlgebra k G α`. -/
noncomputable def dualTensorMatrixCoeff (hρ : IsProjectiveRep ρ α) : let := hρ.isFactorSet
    Module.Dual k V ⊗[k] V →ₗ[k] twistedMonoidAlgebra k G α := let := hρ.isFactorSet
  TensorProduct.lift (LinearMap.mk₂ k
    (fun (φ : Module.Dual k V) (v : V) ↦ ∑ g : G, φ ((ρ g).symm v) • of g)
    (fun _ _ _ ↦ by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]))
/-- Pure-tensor evaluation formula for `dualTensorMatrixCoeff`. -/
theorem dualTensorMatrixCoeff_tmul (hρ : IsProjectiveRep ρ α) (φ : Module.Dual k V)
    (v : V) : let := hρ.isFactorSet
    dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] v) = ∑ g : G, φ ((ρ g).symm v) • of g := by rfl
/-- Coordinate extraction on `dualTensorMatrixCoeff`. -/
@[simp] theorem coeff_dualTensorMatrixCoeff_tmul (hρ : IsProjectiveRep ρ α) (φ : Module.Dual k V)
    (v : V) (g : G) : let := hρ.isFactorSet
    coeff (dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] v)) g = φ ((ρ g).symm v) := by
  classical
  dsimp only; have := hρ.isFactorSet
  rw [dualTensorMatrixCoeff_tmul, coeff_def, ← Module.Basis.coord_apply, map_sum]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]
/-- Right-factor intertwining on pure tensors: $1 \otimes \rho(h)$ maps to $\ell(h)$. -/
theorem dualTensorMatrixCoeff_tmul_apply_right (hρ : IsProjectiveRep ρ α) (h : G)
    (φ : Module.Dual k V) (v : V) : let := hρ.isFactorSet
    dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] ρ h v) =
      leftMul k G α h (dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] v)) := by
  dsimp only; have := hρ.isFactorSet
  rw [dualTensorMatrixCoeff_tmul, dualTensorMatrixCoeff_tmul, map_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun u ↦ ?_).symm
  dsimp only [Equiv.coe_mulLeft]
  rw [map_smul, leftMul_of, smul_smul, symm_apply_apply_mul_right hρ,
    inv_mul_cancel_left, map_smul, smul_eq_mul, mul_comm (α h u : k)]
/-- Intertwiner identity $1 \otimes \rho(h) \mapsto \ell(h)$ for `dualTensorMatrixCoeff`. -/
theorem dualTensorMatrixCoeff_comp_lTensor (hρ : IsProjectiveRep ρ α) (h : G) :
    let := hρ.isFactorSet
    dualTensorMatrixCoeff hρ ∘ₗ (ρ h : V →ₗ[k] V).lTensor (Module.Dual k V) =
      leftMul k G α h ∘ₗ dualTensorMatrixCoeff hρ := let := hρ.isFactorSet
  TensorProduct.ext' fun φ v ↦ dualTensorMatrixCoeff_tmul_apply_right hρ h φ v
/-- Left-factor intertwining on pure tensors: $\rho^*(h) \otimes 1$ maps to $r(h)$. -/
theorem dualTensorMatrixCoeff_dualProjectiveRep_tmul (hρ : IsProjectiveRep ρ α) (h : G)
    (φ : Module.Dual k V) (v : V) : let := hρ.isFactorSet
    dualTensorMatrixCoeff hρ (dualProjectiveRep ρ h φ ⊗ₜ[k] v) =
      rightInvMul k G α h (dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] v)) := by
  dsimp only; have := hρ.isFactorSet
  rw [dualTensorMatrixCoeff_tmul, dualTensorMatrixCoeff_tmul, map_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun u ↦ ?_).symm
  dsimp only [Equiv.coe_mulRight]
  rw [map_smul, rightInvMul_of, smul_smul, dualProjectiveRep_apply,
    symm_symm_apply hρ, inv_mul_cancel_right, map_smul, smul_eq_mul, mul_comm]
/-- Intertwiner identity $\rho^*(h) \otimes 1 \mapsto r(h)$ for `dualTensorMatrixCoeff`. -/
theorem dualTensorMatrixCoeff_comp_rTensor_dualProjectiveRep (hρ : IsProjectiveRep ρ α) (h : G) :
    let := hρ.isFactorSet
    dualTensorMatrixCoeff hρ ∘ₗ
        (dualProjectiveRep ρ h : Module.Dual k V →ₗ[k] Module.Dual k V).rTensor V =
      rightInvMul k G α h ∘ₗ dualTensorMatrixCoeff hρ := let := hρ.isFactorSet
  TensorProduct.ext' fun φ v ↦ dualTensorMatrixCoeff_dualProjectiveRep_tmul hρ h φ v
/-- Coproduct contraction: $\Delta_{\mathrm{raw}}(\Phi_\rho(\varphi \otimes v)) =
\sum_i \Phi_\rho(b^*_i \otimes v) \otimes \Phi_\rho(\varphi \otimes b_i)$. -/
theorem rawCoproduct_dualTensorMatrixCoeff_tmul {ι : Type*} [Fintype ι]
    (hρ : IsProjectiveRep ρ α) (b : Module.Basis ι k V) (φ : Module.Dual k V) (v : V) :
    let := hρ.isFactorSet
    rawCoproduct k G α (dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] v)) = ∑ i : ι,
      dualTensorMatrixCoeff hρ (b.coord i ⊗ₜ[k] v) ⊗ₜ[k]
        dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] b i) := by
  dsimp only; have := hρ.isFactorSet
  have hlhs : rawCoproduct k G α (dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] v)) =
      ∑ u : G, ∑ w : G, (∑ i : ι, b.coord i ((ρ u).symm v) * φ ((ρ w).symm (b i))) •
        ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of w) := by
    rw [dualTensorMatrixCoeff_tmul, map_sum]
    calc ∑ g : G, rawCoproduct k G α (φ ((ρ g).symm v) • of g)
        = ∑ u : G, ∑ g : G, (φ ((ρ g).symm v) * (((α u (u⁻¹ * g))⁻¹ : kˣ) : k)) •
            ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of (u⁻¹ * g)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_smul, rawCoproduct_of, Finset.smul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_smul]
      _ = ∑ u : G, ∑ w : G, φ ((ρ w).symm ((ρ u).symm v)) •
            ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of w) :=
          Finset.sum_congr rfl fun u _ ↦ (Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w ↦ by
            dsimp only [Equiv.coe_mulLeft]
            rw [inv_mul_cancel_left, symm_mul_apply hρ, map_smul, smul_eq_mul, mul_right_comm,
              ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]).symm
      _ = ∑ u : G, ∑ w : G, (∑ i : ι, b.coord i ((ρ u).symm v) * φ ((ρ w).symm (b i))) •
            ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of w) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by
            congr 1; conv_lhs => rw [← b.sum_repr ((ρ u).symm v)]
            simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hrhs : (∑ i : ι, dualTensorMatrixCoeff hρ (b.coord i ⊗ₜ[k] v) ⊗ₜ[k]
        dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] b i)) =
      ∑ u : G, ∑ w : G, (∑ i : ι, b.coord i ((ρ u).symm v) * φ ((ρ w).symm (b i))) •
        ((of u : twistedMonoidAlgebra k G α) ⊗ₜ[k] of w) := by
    simp_rw [dualTensorMatrixCoeff_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_smul.symm
  exact hlhs.trans hrhs.symm

/-- Matrix-coefficient map $\Psi_\rho(f) = \sum_{g \in G} \mathrm{tr}(f \circ \rho(g)^{-1})\, u_g$
into `twistedMonoidAlgebra k G α`. -/
noncomputable def matrixCoeffMap (hρ : IsProjectiveRep ρ α) : let := hρ.isFactorSet
    Module.End k V →ₗ[k] twistedMonoidAlgebra k G α := let := hρ.isFactorSet
  { toFun f := ∑ g : G, LinearMap.trace k V (f ∘ₗ ((ρ g).symm : V →ₗ[k] V)) • of g
    map_add' _ _ := by simp only [LinearMap.add_comp, map_add, add_smul, Finset.sum_add_distrib]
    map_smul' _ _ := by
      simp only [LinearMap.smul_comp, map_smul, smul_eq_mul, RingHom.id_apply, ← smul_smul,
        ← Finset.smul_sum] }
/-- Evaluation formula for `matrixCoeffMap`. -/
theorem matrixCoeffMap_apply (hρ : IsProjectiveRep ρ α) (f : Module.End k V) :
    let := hρ.isFactorSet
    matrixCoeffMap hρ f =
      ∑ g : G, LinearMap.trace k V (f ∘ₗ ((ρ g).symm : V →ₗ[k] V)) • of g := by rfl
/-- Coordinate extraction on `matrixCoeffMap`. -/
@[simp] theorem coeff_matrixCoeffMap (hρ : IsProjectiveRep ρ α) (f : Module.End k V) (g : G) :
    let := hρ.isFactorSet
    coeff (matrixCoeffMap hρ f) g = LinearMap.trace k V (f ∘ₗ ((ρ g).symm : V →ₗ[k] V)) := by
  classical
  dsimp only; have := hρ.isFactorSet
  rw [matrixCoeffMap_apply, coeff_def, ← Module.Basis.coord_apply, map_sum]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

private lemma trace_dualTensorHom_of_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι k V) (ψ : Module.Dual k V) (v : V) :
    LinearMap.trace k V (dualTensorHom k V V (ψ ⊗ₜ[k] v)) = ψ v := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, dualTensorHom_apply, map_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Compatibility of `matrixCoeffMap` and `dualTensorMatrixCoeff` along `dualTensorHom` on a
finitely generated free module. -/
theorem matrixCoeffMap_dualTensorHom_of_basis {ι : Type*} [Finite ι] (hρ : IsProjectiveRep ρ α)
    (b : Module.Basis ι k V) (φ : Module.Dual k V) (v : V) : let := hρ.isFactorSet
    matrixCoeffMap hρ (dualTensorHom k V V (φ ⊗ₜ[k] v)) =
      dualTensorMatrixCoeff hρ (φ ⊗ₜ[k] v) := by
  dsimp only; have := hρ.isFactorSet
  rw [matrixCoeffMap_apply, dualTensorMatrixCoeff_tmul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hcomp : dualTensorHom k V V (φ ⊗ₜ[k] v) ∘ₗ ((ρ g).symm : V →ₗ[k] V) =
      dualTensorHom k V V ((φ ∘ₗ ((ρ g).symm : V →ₗ[k] V)) ⊗ₜ[k] v) := LinearMap.ext fun _ ↦ rfl
  rw [hcomp, trace_dualTensorHom_of_basis b]; rfl
/-- Left-multiplication intertwiner: $\Psi_\rho(\rho(h) \circ f) = \ell(h)(\Psi_\rho(f))$. -/
theorem matrixCoeffMap_mul_left (hρ : IsProjectiveRep ρ α) (h : G) (f : Module.End k V) :
    let := hρ.isFactorSet
    matrixCoeffMap hρ ((ρ h : V →ₗ[k] V) ∘ₗ f) = leftMul k G α h (matrixCoeffMap hρ f) := by
  dsimp only; have := hρ.isFactorSet
  rw [matrixCoeffMap_apply, matrixCoeffMap_apply, map_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun u ↦ ?_).symm
  dsimp only [Equiv.coe_mulLeft]
  rw [map_smul, leftMul_of, smul_smul]
  have hcomp : ((ρ (h * u)).symm : V →ₗ[k] V) ∘ₗ (ρ h : V →ₗ[k] V) =
      (α h u : k) • ((ρ u).symm : V →ₗ[k] V) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply]
    rw [symm_apply_apply_mul_right hρ, inv_mul_cancel_left]
  have htr : LinearMap.trace k V (((ρ h : V →ₗ[k] V) ∘ₗ f) ∘ₗ ((ρ (h * u)).symm : V →ₗ[k] V)) =
      (α h u : k) * LinearMap.trace k V (f ∘ₗ ((ρ u).symm : V →ₗ[k] V)) := by
    change LinearMap.trace k V
      ((ρ h : Module.End k V) * (f ∘ₗ ((ρ (h * u)).symm : V →ₗ[k] V))) = _
    rw [LinearMap.trace_mul_comm]
    change LinearMap.trace k V
      (f ∘ₗ (((ρ (h * u)).symm : V →ₗ[k] V) ∘ₗ (ρ h : V →ₗ[k] V))) = _
    rw [hcomp, LinearMap.comp_smul, map_smul, smul_eq_mul]
  rw [htr, mul_comm]
/-- Right-inverse intertwiner: $\Psi_\rho(f \circ \rho(h)^{-1}) = r(h)(\Psi_\rho(f))$. -/
theorem matrixCoeffMap_mul_right_symm (hρ : IsProjectiveRep ρ α) (h : G) (f : Module.End k V) :
    let := hρ.isFactorSet
    matrixCoeffMap hρ (f ∘ₗ ((ρ h).symm : V →ₗ[k] V)) =
      rightInvMul k G α h (matrixCoeffMap hρ f) := by
  dsimp only; have := hρ.isFactorSet
  rw [matrixCoeffMap_apply, matrixCoeffMap_apply, map_sum]
  refine (Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun u ↦ ?_).symm
  dsimp only [Equiv.coe_mulRight]
  rw [map_smul, rightInvMul_of, smul_smul]
  have hcomp : ((ρ h).symm : V →ₗ[k] V) ∘ₗ ((ρ (u * h⁻¹)).symm : V →ₗ[k] V) =
      (((α (u * h⁻¹) h)⁻¹ : kˣ) : k) • ((ρ u).symm : V →ₗ[k] V) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply]
    rw [symm_symm_apply hρ, inv_mul_cancel_right]
  rw [LinearMap.comp_assoc, hcomp, LinearMap.comp_smul, map_smul, smul_eq_mul, mul_comm]
/-- Conjugation equivariance:
$\Psi_\rho(\rho(h) \circ f \circ \rho(h)^{-1}) = u_h \Psi_\rho(f) u_h^*$. -/
theorem matrixCoeffMap_projectiveConjEnd (hρ : IsProjectiveRep ρ α) (h : G)
    (f : Module.End k V) : let := hρ.isFactorSet
    matrixCoeffMap hρ (projectiveConjEnd ρ h f) =
      of h * matrixCoeffMap hρ f * dualOf α h := by
  dsimp only; have := hρ.isFactorSet
  rw [projectiveConjEnd_toLinearMap, matrixCoeffMap_mul_left, leftMul_apply,
    matrixCoeffMap_mul_right_symm, rightInvMul_apply, mul_assoc]
/-- Any `ρ`-intertwining endomorphism maps into the center of `twistedMonoidAlgebra k G α`. -/
theorem matrixCoeffMap_mem_center_of_isProjectiveIntertwining (hρ : IsProjectiveRep ρ α)
    {f : Module.End k V} (hf : IsProjectiveIntertwining ρ ρ f) : let := hρ.isFactorSet
    matrixCoeffMap hρ f ∈ Subalgebra.center k (twistedMonoidAlgebra k G α) := by
  dsimp only; have := hρ.isFactorSet
  have hcomm_of (h : G) : of h * matrixCoeffMap hρ f = matrixCoeffMap hρ f * of h := by
    have hconj := matrixCoeffMap_projectiveConjEnd hρ h f
    rw [forall_projectiveConjEnd_eq_self_iff.mpr hf h] at hconj
    rw [← mul_one (of h * _), ← dualOf_mul_of_self (θ := α) h]
    simp only [← mul_assoc]; rw [← hconj]
  rw [Subalgebra.mem_center_iff]; intro y
  have hlin : LinearMap.mulLeft k (matrixCoeffMap hρ f) =
      LinearMap.mulRight k (matrixCoeffMap hρ f) := (basis k G α).ext fun h ↦ by
    simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, basis_apply]
    exact (hcomm_of h).symm
  exact (LinearMap.congr_fun hlin y).symm
end MatrixCoeff

section MatrixCoeffCommRing
variable {k G V : Type*} [CommRing k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
  {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}

/-- Compatibility of `matrixCoeffMap` and `dualTensorMatrixCoeff` along `dualTensorHom` on a
finite free module over a commutative ring. -/
theorem matrixCoeffMap_comp_dualTensorHom (hρ : IsProjectiveRep ρ α) : let := hρ.isFactorSet
    matrixCoeffMap hρ ∘ₗ dualTensorHom k V V = dualTensorMatrixCoeff hρ := by
  dsimp only; have := hρ.isFactorSet
  exact TensorProduct.ext' fun φ v ↦
    matrixCoeffMap_dualTensorHom_of_basis hρ (Module.Free.chooseBasis k V) φ v
end MatrixCoeffCommRing

end PaperLib.IsProjectiveRep

namespace PaperLib.TwistedMonoidAlgebra

open TauCeti TauCeti.TwistedMonoidAlgebra

/-! ### Section 6: Klein Four-Group Pauli Isomorphism onto $M_2(k)$ and Commutative Obstruction -/

section KleinPauliMatrix

private lemma kleinFour_univ : (Finset.univ : Finset KleinFour) =
    {1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
      Multiplicative.ofAdd (1, 1)} := by decide
private lemma trace_end_finTwoProd {k : Type*} [CommRing k] (T : Module.End k (k × k)) :
    LinearMap.trace k (k × k) T = (T (1, 0)).1 + (T (0, 1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace k (Module.Basis.finTwoProd k), Matrix.trace,
    Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply]
private lemma kleinPauliRep_symm_one_zero (k : Type*) [CommRing k] :
    ((kleinPauliRep k 1).symm (1, 0) = (1, 0)) ∧
      ((kleinPauliRep k (Multiplicative.ofAdd (1, 0))).symm (1, 0) = (0, 1)) ∧
      ((kleinPauliRep k (Multiplicative.ofAdd (0, 1))).symm (1, 0) = (1, 0)) ∧
      ((kleinPauliRep k (Multiplicative.ofAdd (1, 1))).symm (1, 0) = (0, -1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [LinearEquiv.symm_apply_eq] <;> simp
private lemma kleinPauliRep_symm_zero_one (k : Type*) [CommRing k] :
    ((kleinPauliRep k 1).symm (0, 1) = (0, 1)) ∧
      ((kleinPauliRep k (Multiplicative.ofAdd (1, 0))).symm (0, 1) = (1, 0)) ∧
      ((kleinPauliRep k (Multiplicative.ofAdd (0, 1))).symm (0, 1) = (0, -1)) ∧
      ((kleinPauliRep k (Multiplicative.ofAdd (1, 1))).symm (0, 1) = (1, 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [LinearEquiv.symm_apply_eq] <;> simp
private lemma kleinPauliRep_matrixCoeffMap_apply (k : Type*) [CommRing k]
    (f : Module.End k (k × k)) :
    PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k) f =
      ((f (1, 0)).1 + (f (0, 1)).2) • (of (1 : KleinFour) :
          twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)) +
        ((f (0, 1)).1 + (f (1, 0)).2) • of (Multiplicative.ofAdd (1, 0)) +
        ((f (1, 0)).1 - (f (0, 1)).2) • of (Multiplicative.ofAdd (0, 1)) +
        ((f (1, 0)).2 - (f (0, 1)).1) • of (Multiplicative.ofAdd (1, 1)) := by
  rw [PaperLib.IsProjectiveRep.matrixCoeffMap_apply, kleinFour_univ, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h10 := kleinPauliRep_symm_one_zero k; have h01 := kleinPauliRep_symm_zero_one k
  have hf0m1 : f (0, -1) = -f (0, 1) := by rw [← map_neg]; congr 1; ext <;> simp
  simp only [trace_end_finTwoProd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    h10.1, h10.2.1, h10.2.2.1, h10.2.2.2, h01.1, h01.2.1, h01.2.2.1, h01.2.2.2,
    hf0m1, Prod.fst_neg, Prod.snd_neg, ← sub_eq_add_neg, add_assoc]
  rw [add_comm (-(f (0, 1)).1) (f (1, 0)).2, ← sub_eq_add_neg]
private lemma kleinPauliRep_matrixCoeffMap_of (k : Type*) [CommRing k] (g : KleinFour) :
    PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k)
        (kleinPauliRep k g : Module.End k (k × k)) = (2 : k) • of g := by
  have h1 : PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k) 1 =
      (2 : k) • (1 : twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)) := by
    rw [kleinPauliRep_matrixCoeffMap_apply]; simp [of_one, one_add_one_eq_two]
  have hmul : (kleinPauliRep k g : Module.End k (k × k)) =
      (kleinPauliRep k g : (k × k) →ₗ[k] (k × k)) ∘ₗ (1 : Module.End k (k × k)) := by
    change _ = _ ∘ₗ LinearMap.id; rw [LinearMap.comp_id]
  rw [hmul, PaperLib.IsProjectiveRep.matrixCoeffMap_mul_left (isProjectiveRep_kleinPauliRep k),
    h1, leftMul_apply, mul_smul_comm, mul_one]
private lemma toAlgHom_comp_matrixCoeffMap_klein (k : Type*) [CommRing k] [Invertible (2 : k)]
    (f : Module.End k (k × k)) : (isProjectiveRep_kleinPauliRep k).toAlgHom
      ((⅟(2 : k)) •
        PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k) f) = f := by
  have h2 {a b : k} (h : a = (2 : k) * b) : ⅟(2 : k) * a = b := by
    rw [h, ← mul_assoc, invOf_mul_self, one_mul]
  let T : Module.End k (k × k) := (isProjectiveRep_kleinPauliRep k).toAlgHom
    ((⅟(2 : k)) • PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k) f)
  have heval : T (1, 0) = f (1, 0) ∧ T (0, 1) = f (0, 1) := by
    dsimp only [T]; rw [kleinPauliRep_matrixCoeffMap_apply]
    simp only [map_smul, map_add, TauCeti.IsProjectiveRep.toAlgHom_of, LinearMap.smul_apply,
      LinearMap.add_apply, LinearEquiv.coe_toLinearMap, kleinPauliRep_one,
          kleinPauliRep_ofAdd_one_zero,
      kleinPauliRep_ofAdd_zero_one, kleinPauliRep_ofAdd_one_one, FunLike.coe_one_eq_id, id_eq,
      pauliX_apply, pauliZ_apply, mul_apply_eq_comp]
    constructor <;> ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      exact h2 (by ring)
  refine LinearMap.ext fun ⟨u, v⟩ ↦ ?_
  have huv : (u, v) = u • ((1 : k), (0 : k)) + v • ((0 : k), (1 : k)) := by ext <;> simp
  change T (u, v) = f (u, v)
  rw [huv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, heval.1, heval.2]
private lemma matrixCoeffMap_comp_toAlgHom_klein (k : Type*) [CommRing k] [Invertible (2 : k)]
    (a : twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)) :
    (⅟(2 : k)) • PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k)
        ((isProjectiveRep_kleinPauliRep k).toAlgHom a) = a := by
  have hlin : ((⅟(2 : k)) •
        PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k)) ∘ₗ
      (isProjectiveRep_kleinPauliRep k).toAlgHom.toLinearMap = LinearMap.id :=
    (basis k KleinFour (kleinFourCocycle k)).ext fun g ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
        basis_apply, TauCeti.IsProjectiveRep.toAlgHom_of, kleinPauliRep_matrixCoeffMap_of,
        smul_smul, invOf_mul_self, one_smul, LinearMap.id_apply]
  exact LinearMap.congr_fun hlin a

/-- Explicit `k`-algebra isomorphism `Module.End k (k × k) ≃ₐ[k] k_α[V₄]` over any commutative
ring `k` with `2` invertible. -/
noncomputable def kleinEndAlgEquivTwisted (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Module.End k (k × k) ≃ₐ[k] twistedMonoidAlgebra k KleinFour (kleinFourCocycle k) :=
  let φ := (isProjectiveRep_kleinPauliRep k).toAlgHom
  let lin : twistedMonoidAlgebra k KleinFour (kleinFourCocycle k) ≃ₗ[k] Module.End k (k × k) :=
    LinearEquiv.ofLinearMap φ.toLinearMap
      ((⅟(2 : k)) • PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k))
      (LinearMap.ext (toAlgHom_comp_matrixCoeffMap_klein k))
      (LinearMap.ext (matrixCoeffMap_comp_toAlgHom_klein k))
  (AlgEquiv.ofLinearEquiv lin φ.map_mul).symm
/-- Forward evaluation of `kleinEndAlgEquivTwisted` via scaled `matrixCoeffMap`. -/
@[simp, grind =] theorem kleinEndAlgEquivTwisted_apply (k : Type*) [CommRing k]
    [Invertible (2 : k)] (f : Module.End k (k × k)) : kleinEndAlgEquivTwisted k f =
      (⅟(2 : k)) •
        PaperLib.IsProjectiveRep.matrixCoeffMap (isProjectiveRep_kleinPauliRep k) f := by rfl
/-- Inverse evaluation of `kleinEndAlgEquivTwisted` via `toAlgHom`. -/
@[simp, grind =] theorem kleinEndAlgEquivTwisted_symm_apply (k : Type*) [CommRing k]
    [Invertible (2 : k)] (a : twistedMonoidAlgebra k KleinFour (kleinFourCocycle k)) :
    (kleinEndAlgEquivTwisted k).symm a = (isProjectiveRep_kleinPauliRep k).toAlgHom a := by rfl
/-- Evaluation of `kleinEndAlgEquivTwisted` on a Pauli operator `kleinPauliRep k g`. -/
@[grind =] theorem kleinEndAlgEquivTwisted_of_kleinPauliRep (k : Type*) [CommRing k]
    [Invertible (2 : k)] (g : KleinFour) :
    kleinEndAlgEquivTwisted k (kleinPauliRep k g : Module.End k (k × k)) = of g := by
  rw [kleinEndAlgEquivTwisted_apply, kleinPauliRep_matrixCoeffMap_of, smul_smul, invOf_mul_self,
    one_smul]
/-- Agreement of `kleinEndAlgEquivTwisted` with `(TauCeti.kleinTwistedAlgEquivEnd hchar).symm`
over any field `k` of characteristic $\ne 2$. -/
theorem kleinEndAlgEquivTwisted_eq_symm_kleinTwistedAlgEquivEnd {k : Type*} [Field k]
    (hchar : ringChar k ≠ 2) [Invertible (2 : k)] :
    kleinEndAlgEquivTwisted k = (TauCeti.kleinTwistedAlgEquivEnd hchar).symm := by
  refine AlgEquiv.symm_bijective.injective ?_
  ext1 a; simp [TauCeti.kleinTwistedAlgEquivEnd_apply]
/-- Explicit `k`-algebra isomorphism $M_2(k) \simeq_k k_{\alpha_{\mathrm{Klein}}}[V_4]$ over any
commutative ring $k$ with `2` invertible. -/
noncomputable def kleinMatrixAlgEquivTwisted (k : Type*) [CommRing k] [Invertible (2 : k)] :
    Matrix (Fin 2) (Fin 2) k ≃ₐ[k] twistedMonoidAlgebra k KleinFour (kleinFourCocycle k) :=
  (Matrix.toLinAlgEquiv (Module.Basis.finTwoProd k)).trans (kleinEndAlgEquivTwisted k)
/-- Defining decomposition of `kleinMatrixAlgEquivTwisted`. -/
theorem kleinMatrixAlgEquivTwisted_def (k : Type*) [CommRing k] [Invertible (2 : k)] :
    kleinMatrixAlgEquivTwisted k =
      (Matrix.toLinAlgEquiv (Module.Basis.finTwoProd k)).trans
        (kleinEndAlgEquivTwisted k) := by rfl
/-- Inverse evaluation of `kleinMatrixAlgEquivTwisted` on basis elements `of g`. -/
@[simp, grind =] theorem kleinMatrixAlgEquivTwisted_symm_of (k : Type*) [CommRing k]
    [Invertible (2 : k)] (g : KleinFour) : (kleinMatrixAlgEquivTwisted k).symm (of g) =
      LinearMap.toMatrixAlgEquiv (Module.Basis.finTwoProd k)
        (kleinPauliRep k g : Module.End k (k × k)) := by
  rw [kleinMatrixAlgEquivTwisted_def, AlgEquiv.symm_trans_apply,
    kleinEndAlgEquivTwisted_symm_apply, TauCeti.IsProjectiveRep.toAlgHom_of,
    Matrix.toLinAlgEquiv_symm]
/-- Pauli matrix images under `(kleinMatrixAlgEquivTwisted k).symm` on `KleinFour`. -/
theorem kleinMatrixAlgEquivTwisted_symm_pauli (k : Type*) [CommRing k] [Invertible (2 : k)] :
    ((kleinMatrixAlgEquivTwisted k).symm (of (1 : KleinFour)) =
        Matrix.of fun | 0, 0 => (1 : k) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1) ∧
      ((kleinMatrixAlgEquivTwisted k).symm (of (Multiplicative.ofAdd (1, 0))) =
        Matrix.of fun | 0, 0 => (0 : k) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0) ∧
      ((kleinMatrixAlgEquivTwisted k).symm (of (Multiplicative.ofAdd (0, 1))) =
        Matrix.of fun | 0, 0 => (1 : k) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1) ∧
      ((kleinMatrixAlgEquivTwisted k).symm (of (Multiplicative.ofAdd (1, 1))) =
        Matrix.of fun | 0, 0 => (0 : k) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0) := by
  simp only [kleinMatrixAlgEquivTwisted_symm_of]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrixAlgEquiv_apply]
/-- Commutative-cocycle obstruction: if $G$ is commutative and $\alpha$ is symmetric, no ring
homomorphism $k_\alpha[G] \to M_2(k)$ over a nontrivial commutative semiring $k$ is surjective. -/
theorem not_surjective_ringHom_matrix_fin_two {k G : Type*} [CommSemiring k] [Nontrivial k]
    [CommMonoid G] {α : G → G → kˣ} [IsFactorSet α] (hsym : ∀ x y : G, α x y = α y x)
    (φ : twistedMonoidAlgebra k G α →+* Matrix (Fin 2) (Fin 2) k) :
    ¬ Function.Surjective φ := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (Matrix.of fun | 0, 1 => (1 : k) | _, _ => 0)
  obtain ⟨b, hb⟩ := hsurj (Matrix.of fun | 1, 0 => (1 : k) | _, _ => 0)
  have hmat := congrArg φ (TauCeti.TwistedMonoidAlgebra.mul_comm_iff_forall_eq.mpr hsym a b)
  rw [map_mul, map_mul, ha, hb] at hmat
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hmat
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
/-- Non-surjectivity onto $M_2(k)$ for `k`-algebra homomorphisms from commutative
`twistedMonoidAlgebra k G α`. -/
theorem not_surjective_algHom_matrix_fin_two {k G : Type*} [CommSemiring k] [Nontrivial k]
    [CommMonoid G] {α : G → G → kˣ} [IsFactorSet α] (hsym : ∀ x y : G, α x y = α y x)
    (φ : twistedMonoidAlgebra k G α →ₐ[k] Matrix (Fin 2) (Fin 2) k) : ¬ Function.Surjective φ :=
  not_surjective_ringHom_matrix_fin_two hsym φ.toRingHom
/-- Rational separation witness contrasting $M_2(\mathbb{Q}) \simeq_{\mathbb{Q}}
\mathbb{Q}_{\alpha_{\mathrm{Klein}}}[V_4]$ against non-surjectivity from $\mathbb{Q}_1[V_4]$. -/
theorem exists_nontrivial_klein_matrix_separation_rat : Nontrivial ℚ ∧
      Nonempty (Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ]
        twistedMonoidAlgebra ℚ KleinFour (kleinFourCocycle ℚ)) ∧
      (∀ φ : twistedMonoidAlgebra ℚ KleinFour (1 : KleinFour → KleinFour → ℚˣ) →+*
        Matrix (Fin 2) (Fin 2) ℚ, ¬ Function.Surjective φ) := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  exact ⟨inferInstance, ⟨kleinMatrixAlgEquivTwisted ℚ⟩,
    fun φ ↦ not_surjective_ringHom_matrix_fin_two (fun _ _ ↦ rfl) φ⟩

end KleinPauliMatrix

end PaperLib.TwistedMonoidAlgebra
