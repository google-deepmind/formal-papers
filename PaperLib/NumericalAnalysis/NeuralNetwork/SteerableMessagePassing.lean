module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Intertwining
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.MeasureTheory.Group.OrthogonalHaar
public import PaperLib.Analysis.Normed.AffineCocycle
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Steerable Message-Passing Neural Networks

Formalizes $\mathrm{O}(d)$-steerable representations, equivariant maps, bilinear Clebsch--Gordan
tensor-product contractions, position-dependent $\mathrm{E}(d)$-equivariant message-passing layers
(`NeuralNetwork.SteerableMPNNLayer`), and cluster pooling/copy-back extension on Euclidean spaces.

## Main declarations

* `NeuralNetwork.orthOfLinearIsometryEquiv`, `NeuralNetwork.affineOrthPart`: group maps extracting
  orthogonal parts of Euclidean linear and affine isometries.
* `NeuralNetwork.vecOrthogonalRep`, `NeuralNetwork.harmonicOrthogonalRep`: $\ell = 1$ vector and
  degree-$\ell$ spherical harmonic $\mathrm{O}(d)$ representations.
* `NeuralNetwork.IsRepEquivariant`, `NeuralNetwork.bilinearIntertwiningMap`,
  `NeuralNetwork.scalarVecClebschGordan`, `NeuralNetwork.vecScalarClebschGordan`,
  `NeuralNetwork.vecInnerClebschGordan`, `NeuralNetwork.directSumClebschGordan`: representation
  equivariance API and bilinear Clebsch--Gordan contractions.
* `NeuralNetwork.ballNeighbors`, `NeuralNetwork.SteerableMPNNLayer`,
  `NeuralNetwork.steerableMeanPool`, `NeuralNetwork.steerableCopyBack`: Euclidean message-passing
  layers and cluster pooling/copy-back operators with full $\mathrm{E}(d)$-equivariance.

## References

* Julian Suk, Christoph Brune, Jelmer M. Wolterink, *SE(3) symmetry lets graph neural networks
  learn arterial velocity estimation from small datasets*, arXiv:2302.08780 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

section OrthogonalPart

/-- Canonical group isomorphism `(EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) ≃*
Matrix.orthogonalGroup (Fin d) ℝ`. -/
@[expose]
noncomputable def orthOfLinearIsometryEquiv (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) ≃*
      Matrix.orthogonalGroup (Fin d) ℝ where
  toFun L :=
    ⟨Matrix.toEuclideanLin.symm L.toLinearIsometry.toLinearMap, by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact L.toMatrix_mem_unitaryGroup
        (EuclideanSpace.basisFun (Fin d) ℝ) (EuclideanSpace.basisFun (Fin d) ℝ)⟩
  invFun g := Matrix.OrthogonalGroup.toLinearIsometryEquiv g
  left_inv L := LinearIsometryEquiv.ext fun x ↦ by
    rw [Matrix.OrthogonalGroup.toLinearIsometryEquiv_apply]
    exact LinearMap.congr_fun
      (Matrix.toEuclideanLin.apply_symm_apply L.toLinearIsometry.toLinearMap) x
  right_inv g := Subtype.ext <| Matrix.toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
    rw [Matrix.toEuclideanLin.apply_symm_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  map_mul' L₁ L₂ := Subtype.ext <| Matrix.toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
    have h1 := LinearMap.congr_fun
      (Matrix.toEuclideanLin.apply_symm_apply L₁.toLinearIsometry.toLinearMap) (L₂ x)
    have h2 := LinearMap.congr_fun
      (Matrix.toEuclideanLin.apply_symm_apply L₂.toLinearIsometry.toLinearMap) x
    have h12 := LinearMap.congr_fun
      (Matrix.toEuclideanLin.apply_symm_apply (L₁ * L₂).toLinearIsometry.toLinearMap) x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

@[simp, grind =]
theorem toLinearIsometryEquiv_orthOfLinearIsometryEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix.OrthogonalGroup.toLinearIsometryEquiv (orthOfLinearIsometryEquiv d L) = L :=
  (orthOfLinearIsometryEquiv d).left_inv L

@[simp, grind =]
theorem orthOfLinearIsometryEquiv_toLinearIsometryEquiv {d : ℕ}
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthOfLinearIsometryEquiv d (Matrix.OrthogonalGroup.toLinearIsometryEquiv g) = g :=
  (orthOfLinearIsometryEquiv d).right_inv g

/-- Point-group homomorphism $\mathrm{E}(d) \to* \mathrm{O}(d)$ extracting the orthogonal part. -/
@[expose]
noncomputable def affineOrthPart (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) →*
      Matrix.orthogonalGroup (Fin d) ℝ :=
  (orthOfLinearIsometryEquiv d).toMonoidHom.comp
    (AffineIsometryEquiv.linearPartHom :
      (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) →* _)

theorem affineOrthPart_apply {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    affineOrthPart d g =
      orthOfLinearIsometryEquiv d (AffineIsometryEquiv.linearPartHom g) :=
  rfl

/-- Relative displacement vectors transform under affine isometries via `affineOrthPart d g`. -/
theorem affineIsometryEquiv_sub_eq {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    g x - g y = Matrix.OrthogonalGroup.toLinearIsometryEquiv (affineOrthPart d g) (x - y) := by
  rw [affineOrthPart_apply, toLinearIsometryEquiv_orthOfLinearIsometryEquiv,
    AffineIsometryEquiv.linearPartHom_apply]
  have h := g.map_vadd y (x - y)
  rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at h
  rw [h, add_sub_cancel_right]

/-- Pure translations lie in the kernel of `affineOrthPart d`. -/
@[simp]
theorem affineOrthPart_constVAdd {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    affineOrthPart d (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v) = 1 := by
  rw [affineOrthPart_apply, AffineIsometryEquiv.linearPartHom_constVAdd, map_one]

/-- Defining `ℓ = 1` vector representation of `Matrix.orthogonalGroup (Fin d) ℝ`. -/
@[expose]
noncomputable def vecOrthogonalRep (d : ℕ) :
    Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) (EuclideanSpace ℝ (Fin d)) where
  toFun g := (Matrix.OrthogonalGroup.toLinearIsometryEquiv g).toLinearMap
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

@[simp, grind =]
theorem vecOrthogonalRep_apply {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vecOrthogonalRep d g x = Matrix.OrthogonalGroup.toLinearIsometryEquiv g x := rfl

/-- Relative position displacements transform by `vecOrthogonalRep d (affineOrthPart d g)`. -/
theorem affineIsometryEquiv_sub_eq_vecOrthogonalRep {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    g x - g y = vecOrthogonalRep d (affineOrthPart d g) (x - y) :=
  affineIsometryEquiv_sub_eq g x y

/-- Canonical degree-`l` spherical harmonic representation of `Matrix.orthogonalGroup (Fin d) ℝ`. -/
noncomputable abbrev harmonicOrthogonalRep (d l : ℕ) :
    Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ)
      (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) :=
  MvPolynomial.harmonicRep (Fin d) ℝ l

/-- Pointwise evaluation of `harmonicOrthogonalRep d l g p` at `x`. -/
theorem harmonicOrthogonalRep_eval_apply {d l : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (p : MvPolynomial.harmonicSubmodule (Fin d) ℝ l) (x : Fin d → ℝ) :
    MvPolynomial.eval x ((harmonicOrthogonalRep d l g p : MvPolynomial (Fin d) ℝ)) =
      MvPolynomial.eval (Matrix.mulVec (g⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) x)
        (p : MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.eval_harmonicRep_apply g p x

end OrthogonalPart

/-! ### Equivariant Maps Between Group Representations -/

section RepEquivariance

section Closure

variable {k G V V₁ V₂ V₃ : Type*} [Semiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂] [AddCommMonoid V₃] [Module k V₃]

/-- Equivariance of a map `φ : V₁ → V₂` between representations `ρ₁` and `ρ₂` of `G` over `k`. -/
@[expose]
def IsRepEquivariant (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (φ : V₁ → V₂) : Prop := ∀ (g : G) (x : V₁), φ (ρ₁ g x) = ρ₂ g (φ x)

theorem isRepEquivariant_iff (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (φ : V₁ → V₂) : IsRepEquivariant ρ₁ ρ₂ φ ↔ ∀ (g : G) (x : V₁), φ (ρ₁ g x) = ρ₂ g (φ x) :=
  Iff.rfl

/-- Bridge between `IsRepEquivariant` and `MulAction.IsEquivariant` when actions agree. -/
theorem isRepEquivariant_iff_mulAction [SMul G V₁] [SMul G V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    (h₁ : ∀ (g : G) (x : V₁), ρ₁ g x = g • x) (h₂ : ∀ (g : G) (y : V₂), ρ₂ g y = g • y)
    (φ : V₁ → V₂) : IsRepEquivariant ρ₁ ρ₂ φ ↔ MulAction.IsEquivariant G φ := by
  rw [isRepEquivariant_iff, MulAction.isEquivariant_iff]; simp only [h₁, h₂]

/-- Every `Representation.IntertwiningMap` is `IsRepEquivariant`. -/
theorem IntertwiningMap.isRepEquivariant {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} (T : ρ₁.IntertwiningMap ρ₂) : IsRepEquivariant ρ₁ ρ₂ T :=
  fun g x ↦ LinearMap.congr_fun (T.isIntertwining' g) x

/-- Every linear `IsRepEquivariant` map upgrades to a `Representation.IntertwiningMap`. -/
@[expose]
def isRepEquivariant.toIntertwiningMap {ρ₁ : Representation k G V₁}
    {ρ₂ : Representation k G V₂} (T : V₁ →ₗ[k] V₂) (hT : IsRepEquivariant ρ₁ ρ₂ T) :
    ρ₁.IntertwiningMap ρ₂ := T.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ hT

/-- The identity map on any representation is equivariant. -/
theorem isRepEquivariant_id (ρ : Representation k G V) : IsRepEquivariant ρ ρ id := fun _ _ ↦ rfl

/-- Composition of equivariant maps is equivariant. -/
theorem isRepEquivariant_comp {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {ρ₃ : Representation k G V₃} {ψ : V₂ → V₃} {φ : V₁ → V₂}
    (hψ : IsRepEquivariant ρ₂ ρ₃ ψ) (hφ : IsRepEquivariant ρ₁ ρ₂ φ) :
    IsRepEquivariant ρ₁ ρ₃ (ψ ∘ φ) :=
  fun g x ↦ by simp only [Function.comp_apply, hφ g x, hψ g (φ x)]

/-- Pointwise sum of equivariant maps is equivariant. -/
theorem isRepEquivariant_add {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {φ₁ φ₂ : V₁ → V₂} (h₁ : IsRepEquivariant ρ₁ ρ₂ φ₁) (h₂ : IsRepEquivariant ρ₁ ρ₂ φ₂) :
    IsRepEquivariant ρ₁ ρ₂ (fun x ↦ φ₁ x + φ₂ x) :=
  fun g x ↦ by simp only [h₁ g x, h₂ g x, map_add]

/-- Residual blocks `x ↦ x + φ x` preserve representation equivariance. -/
theorem isRepEquivariant_resNet {ρ : Representation k G V} {φ : V → V}
    (hφ : IsRepEquivariant ρ ρ φ) : IsRepEquivariant ρ ρ (fun x ↦ x + φ x) :=
  isRepEquivariant_add (isRepEquivariant_id ρ) hφ

/-- Pairing two equivariant maps into `ρ₂.prod ρ₃` is equivariant. -/
theorem isRepEquivariant_prodMk {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {ρ₃ : Representation k G V₃} {φ₁ : V₁ → V₂} {φ₂ : V₁ → V₃}
    (h₁ : IsRepEquivariant ρ₁ ρ₂ φ₁) (h₂ : IsRepEquivariant ρ₁ ρ₃ φ₂) :
    IsRepEquivariant ρ₁ (ρ₂.prod ρ₃) (fun x ↦ (φ₁ x, φ₂ x)) :=
  fun g x ↦ Prod.ext (h₁ g x) (h₂ g x)

/-- First projection from `ρ₁.prod ρ₂` is equivariant. -/
theorem isRepEquivariant_fst (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    IsRepEquivariant (ρ₁.prod ρ₂) ρ₁ Prod.fst := fun _ _ ↦ rfl

/-- Second projection from `ρ₁.prod ρ₂` is equivariant. -/
theorem isRepEquivariant_snd (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    IsRepEquivariant (ρ₁.prod ρ₂) ρ₂ Prod.snd := fun _ _ ↦ rfl

/-- Any `G`-invariant map into `V₂` is equivariant into the trivial representation. -/
theorem isRepEquivariant_trivial {ρ₁ : Representation k G V₁} {φ : V₁ → V₂}
    (hφ : ∀ g x, φ (ρ₁ g x) = φ x) : IsRepEquivariant ρ₁ (Representation.trivial k G V₂) φ :=
  fun g x ↦ hφ g x

end Closure

/-- Scalar multiples of equivariant maps over a commutative semiring are equivariant. -/
theorem isRepEquivariant_smul {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (c : k) {φ : V₁ → V₂}
    (hφ : IsRepEquivariant ρ₁ ρ₂ φ) : IsRepEquivariant ρ₁ ρ₂ (fun x ↦ c • φ x) :=
  fun g x ↦ by simp only [hφ g x, map_smul]

end RepEquivariance

/-! ### Bilinear Clebsch--Gordan Tensor-Product Contractions -/

section ClebschGordan

section Bilinear

variable {k G V₁ V₂ V₃ : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid V₃] [Module k V₃]

/-- Construct `(ρ₁.tprod ρ₂).IntertwiningMap ρ₃` from an equivariant bilinear map `B`. -/
@[expose]
noncomputable def bilinearIntertwiningMap
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    (B : V₁ →ₗ[k] V₂ →ₗ[k] V₃)
    (hB : ∀ (g : G) (x : V₁) (y : V₂), B (ρ₁ g x) (ρ₂ g y) = ρ₃ g (B x y)) :
    (ρ₁.tprod ρ₂).IntertwiningMap ρ₃ :=
  (TensorProduct.lift B).intertwiningMap_of_isIntertwiningMap (ρ₁.tprod ρ₂) ρ₃ fun g z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
      exact hB g x y
    | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

@[simp, grind =]
theorem bilinearIntertwiningMap_apply
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    (B : V₁ →ₗ[k] V₂ →ₗ[k] V₃)
    (hB : ∀ (g : G) (x : V₁) (y : V₂), B (ρ₁ g x) (ρ₂ g y) = ρ₃ g (B x y)) (x : V₁) (y : V₂) :
    bilinearIntertwiningMap ρ₁ ρ₂ ρ₃ B hB (x ⊗ₜ[k] y) = B x y := TensorProduct.lift.tmul x y

/-- Every intertwining map `(ρ₁.tprod ρ₂).IntertwiningMap ρ₃` is equivariant on `x ⊗ₜ y`. -/
theorem bilinearIntertwiningMap_equivariant
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) (ρ₃ : Representation k G V₃)
    (T : (ρ₁.tprod ρ₂).IntertwiningMap ρ₃) (g : G) (x : V₁) (y : V₂) :
    T ((ρ₁ g x) ⊗ₜ[k] (ρ₂ g y)) = ρ₃ g (T (x ⊗ₜ[k] y)) := by
  have h := LinearMap.congr_fun (T.isIntertwining' g) (x ⊗ₜ[k] y)
  simpa only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
    Representation.tprod_apply, TensorProduct.map_tmul] using h

end Bilinear

section ScalarCG

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- Scalar-times-representation Clebsch--Gordan tensor product `(1 ⊗ ρ) → ρ`. -/
@[expose]
noncomputable def scalarVecClebschGordan (ρ : Representation k G V) :
    ((Representation.trivial k G k).tprod ρ).IntertwiningMap ρ :=
  bilinearIntertwiningMap (Representation.trivial k G k) ρ ρ (LinearMap.lsmul k V)
    fun g c v ↦ by simp only [Representation.trivial_apply, LinearMap.lsmul_apply, map_smul]

@[simp, grind =]
theorem scalarVecClebschGordan_apply (ρ : Representation k G V) (c : k) (v : V) :
    scalarVecClebschGordan ρ (c ⊗ₜ[k] v) = c • v := rfl

/-- Representation-times-scalar Clebsch--Gordan tensor product `(ρ ⊗ 1) → ρ`. -/
@[expose]
noncomputable def vecScalarClebschGordan (ρ : Representation k G V) :
    (ρ.tprod (Representation.trivial k G k)).IntertwiningMap ρ :=
  bilinearIntertwiningMap ρ (Representation.trivial k G k) ρ (LinearMap.lsmul k V).flip
    fun g v c ↦ by
      simp only [Representation.trivial_apply, LinearMap.flip_apply,
        LinearMap.lsmul_apply, map_smul]

@[simp, grind =]
theorem vecScalarClebschGordan_apply (ρ : Representation k G V) (v : V) (c : k) :
    vecScalarClebschGordan ρ (v ⊗ₜ[k] c) = c • v := rfl

end ScalarCG

/-- Euclidean inner-product Clebsch--Gordan contraction `(ℓ = 1) ⊗ (ℓ = 1) → (ℓ = 0)`. -/
@[expose]
noncomputable def vecInnerClebschGordan (d : ℕ) :
    ((vecOrthogonalRep d).tprod (vecOrthogonalRep d)).IntertwiningMap
      (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin d) ℝ) ℝ) :=
  bilinearIntertwiningMap (vecOrthogonalRep d) (vecOrthogonalRep d)
    (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin d) ℝ) ℝ)
    (innerₗ (EuclideanSpace ℝ (Fin d))) fun g u v ↦ by
      simp only [vecOrthogonalRep_apply, innerₗ_apply_apply,
        LinearIsometryEquiv.inner_map_map, Representation.trivial_apply]

@[simp, grind =]
theorem vecInnerClebschGordan_apply (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    vecInnerClebschGordan d (u ⊗ₜ[ℝ] v) = inner ℝ u v := rfl

section DirectSumCG

variable {k G ι : Type*} [CommSemiring k] [DecidableEq ι] {V₁ V₂ V₃ : ι → Type*}
  [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module k (V₁ i)]
  [∀ i, AddCommMonoid (V₂ i)] [∀ i, Module k (V₂ i)]
  [∀ i, AddCommMonoid (V₃ i)] [∀ i, Module k (V₃ i)]

private noncomputable def directSumDiagBilinear (B : ∀ i, V₁ i →ₗ[k] V₂ i →ₗ[k] V₃ i) :
    DirectSum ι V₁ →ₗ[k] DirectSum ι V₂ →ₗ[k] DirectSum ι V₃ :=
  DirectSum.toModule k ι (DirectSum ι V₂ →ₗ[k] DirectSum ι V₃) fun i ↦
    { toFun := fun x ↦ (DirectSum.lof k ι V₃ i).comp ((B i x).comp (DirectSum.component k ι V₂ i))
      map_add' := fun x₁ x₂ ↦ by ext y; simp only [LinearMap.add_apply, LinearMap.comp_apply,
        map_add]
      map_smul' := fun c x ↦ by
        ext y; simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, RingHom.id_apply] }

private lemma directSumDiagBilinear_lof_apply (B : ∀ i, V₁ i →ₗ[k] V₂ i →ₗ[k] V₃ i)
    (i : ι) (x : V₁ i) (y : DirectSum ι V₂) :
    directSumDiagBilinear B (DirectSum.lof k ι V₁ i x) y =
      DirectSum.lof k ι V₃ i (B i x (y i)) := by
  simp only [directSumDiagBilinear, DirectSum.toModule_lof]; rfl

/-- Direct-sum Clebsch--Gordan bilinear coupling combining channel-wise intertwining maps. -/
noncomputable def directSumClebschGordan [Monoid G]
    (ρ₁ : ∀ i, Representation k G (V₁ i)) (ρ₂ : ∀ i, Representation k G (V₂ i))
    (σ : ∀ i, Representation k G (V₃ i)) (T : ∀ i, ((ρ₁ i).tprod (ρ₂ i)).IntertwiningMap (σ i)) :
    ((Representation.directSum ρ₁).tprod (Representation.directSum ρ₂)).IntertwiningMap
      (Representation.directSum σ) :=
  bilinearIntertwiningMap (Representation.directSum ρ₁)
    (Representation.directSum ρ₂) (Representation.directSum σ)
    (directSumDiagBilinear fun i ↦ TensorProduct.curry (T i).toLinearMap)
    fun g x y ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i xi =>
        rw [← DirectSum.lof_eq_of k (ι := ι) (M := V₁) i xi]
        simp only [Representation.directSum_apply, DirectSum.lmap_lof,
          directSumDiagBilinear_lof_apply, DirectSum.lmap_apply,
          TensorProduct.curry_apply, Representation.IntertwiningMap.coe_toLinearMap]
        congr 1
        exact bilinearIntertwiningMap_equivariant (ρ₁ i) (ρ₂ i) (σ i) (T i) g xi (y i)
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

@[simp]
theorem directSumClebschGordan_lof_tmul_lof [Monoid G]
    (ρ₁ : ∀ i, Representation k G (V₁ i)) (ρ₂ : ∀ i, Representation k G (V₂ i))
    (σ : ∀ i, Representation k G (V₃ i)) (T : ∀ i, ((ρ₁ i).tprod (ρ₂ i)).IntertwiningMap (σ i))
    (i : ι) (x : V₁ i) (y : V₂ i) :
    directSumClebschGordan ρ₁ ρ₂ σ T (DirectSum.lof k ι V₁ i x ⊗ₜ[k] DirectSum.lof k ι V₂ i y) =
      DirectSum.lof k ι V₃ i (T i (x ⊗ₜ[k] y)) := by
  simp [directSumClebschGordan, directSumDiagBilinear_lof_apply]

end DirectSumCG

/-- Non-degeneracy witness for `vecInnerClebschGordan` in dimension `d = 3`. -/
theorem exists_vecInnerClebschGordan_nontrivial :
    ∃ (u : EuclideanSpace ℝ (Fin 3)), vecInnerClebschGordan 3 (u ⊗ₜ[ℝ] u) = 1 := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  rw [vecInnerClebschGordan_apply, real_inner_self_eq_norm_sq, EuclideanSpace.single,
    PiLp.norm_single]
  norm_num

end ClebschGordan

/-! ### Position-Dependent Neighborhoods and Steerable Message-Passing Layers -/

section SteerableMPNN

/-- Position-dependent punctured metric ball neighborhood $\mathcal{N}_r(i)$. -/
@[expose]
noncomputable def ballNeighbors {d n : ℕ} (r : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ j ≠ i ∧ dist (p j) (p i) ≤ r

@[simp]
theorem mem_ballNeighbors_iff {d n : ℕ} (r : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) : j ∈ ballNeighbors r p i ↔ j ≠ i ∧ dist (p j) (p i) ≤ r := by
  classical
  simp [ballNeighbors]

/-- Metric ball neighborhoods are invariant under all Euclidean isometries. -/
theorem ballNeighbors_affineIsometryEquiv {d n : ℕ} (r : ℝ)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ballNeighbors r (fun k ↦ g (p k)) i = ballNeighbors r p i := by
  ext j; simp only [mem_ballNeighbors_iff, g.isometry.dist_eq]

/-- An $\mathrm{E}(d)$-steerable message-passing neural network layer on point clouds in
`EuclideanSpace ℝ (Fin d)` with position-dependent neighborhoods, steerable attributes, and a
bilinear Clebsch--Gordan tensor-product coupling `attrProd : (ρFm.tprod ρAvert) → ρFm`. -/
structure SteerableMPNNLayer (d n : ℕ) {F Fm Aedge Avert Fout : Type*}
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Fm] [Module ℝ Fm]
    [AddCommGroup Aedge] [Module ℝ Aedge] [AddCommGroup Avert] [Module ℝ Avert]
    [AddCommGroup Fout] [Module ℝ Fout]
    (ρF : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) F)
    (ρFm : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Fm)
    (ρAedge : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Aedge)
    (ρAvert : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Avert)
    (ρFout : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Fout) where
  /-- Position-dependent neighborhood assignment `i ↦ 𝓝(i)`. -/
  neighbors : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Finset (Fin n)
  /-- $\mathrm{E}(d)$-invariance of the neighborhood graph. -/
  neighbors_equivariant : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n),
    neighbors (fun k ↦ g (p k)) i = neighbors p i
  /-- Geometric edge attribute `a_{ij}` derived from point positions `p`. -/
  edgeAttr : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n → Aedge
  /-- $\mathrm{E}(d)$-equivariance of edge attributes under `ρAedge (affineOrthPart d g)`. -/
  edgeAttr_equivariant : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n),
    edgeAttr (fun k ↦ g (p k)) i j = ρAedge (affineOrthPart d g) (edgeAttr p i j)
  /-- Geometric vertex attribute `a_i` derived from point positions `p`. -/
  vertAttr : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Avert
  /-- $\mathrm{E}(d)$-equivariance of vertex attributes under `ρAvert (affineOrthPart d g)`. -/
  vertAttr_equivariant : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n),
    vertAttr (fun k ↦ g (p k)) i = ρAvert (affineOrthPart d g) (vertAttr p i)
  /-- Equivariant edge message network `φ_m(f_i, f_j, ‖p_j - p_i‖², a_{ij})`. -/
  phiM : F → F → ℝ → Aedge → Fm
  /-- $\mathrm{O}(d)$-equivariance of `phiM`. -/
  phiM_equivariant : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (fi fj : F) (distSq : ℝ)
    (aij : Aedge), phiM (ρF R fi) (ρF R fj) distSq (ρAedge R aij) = ρFm R (phiM fi fj distSq aij)
  /-- Bilinear Clebsch--Gordan coupling between message features and vertex attributes. -/
  attrProd : (ρFm.tprod ρAvert).IntertwiningMap ρFm
  /-- Equivariant node update network `φ_f(f_i, m_i)`. -/
  phiF : F → Fm → Fout
  /-- $\mathrm{O}(d)$-equivariance of `phiF`. -/
  phiF_equivariant : ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (fi : F) (mi : Fm),
    phiF (ρF R fi) (ρFm R mi) = ρFout R (phiF fi mi)

namespace SteerableMPNNLayer

variable {d n : ℕ} {F Fm Aedge Avert Fout : Type*}
  [AddCommGroup F] [Module ℝ F] [AddCommGroup Fm] [Module ℝ Fm]
  [AddCommGroup Aedge] [Module ℝ Aedge] [AddCommGroup Avert] [Module ℝ Avert]
  [AddCommGroup Fout] [Module ℝ Fout]
  {ρF : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) F}
  {ρFm : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Fm}
  {ρAedge : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Aedge}
  {ρAvert : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Avert}
  {ρFout : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) Fout}

/-- Equivariance of the bilinear Clebsch--Gordan product `layer.attrProd` on pure tensors. -/
theorem attrProd_apply (layer : SteerableMPNNLayer d n ρF ρFm ρAedge ρAvert ρFout)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (m : Fm) (a : Avert) :
    layer.attrProd ((ρFm R m) ⊗ₜ[ℝ] (ρAvert R a)) = ρFm R (layer.attrProd (m ⊗ₜ[ℝ] a)) :=
  bilinearIntertwiningMap_equivariant ρFm ρAvert ρFm layer.attrProd R m a

/-- Pairwise steerable message `m_{ij}` along directed edge `(i, j)`. -/
@[expose]
noncomputable def message (layer : SteerableMPNNLayer d n ρF ρFm ρAedge ρAvert ρFout)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → F) (i j : Fin n) : Fm :=
  layer.phiM (f i) (f j) (‖p j - p i‖ ^ 2) (layer.edgeAttr p i j)

/-- Aggregated and Clebsch--Gordan-modulated node message `m_i` at vertex `i`. -/
@[expose]
noncomputable def aggregate (layer : SteerableMPNNLayer d n ρF ρFm ρAedge ρAvert ρFout)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → F) (i : Fin n) : Fm :=
  ∑ j ∈ layer.neighbors p i, layer.attrProd ((layer.message p f i j) ⊗ₜ[ℝ] (layer.vertAttr p i))

/-- Forward pass of a `SteerableMPNNLayer` producing updated node features at node `i`. -/
@[expose]
noncomputable def forward (layer : SteerableMPNNLayer d n ρF ρFm ρAedge ρAvert ρFout)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → F) (i : Fin n) : Fout :=
  layer.phiF (f i) (layer.aggregate p f i)

/-- Pairwise messages transform equivariantly under all Euclidean isometries `g ∈ E(d)`. -/
theorem message_affineIsometryEquiv (layer : SteerableMPNNLayer d n ρF ρFm ρAedge ρAvert ρFout)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → F) (i j : Fin n) :
    layer.message (fun k ↦ g (p k)) (fun k ↦ ρF (affineOrthPart d g) (f k)) i j =
      ρFm (affineOrthPart d g) (layer.message p f i j) := by
  simp only [message]
  have hnorm : ‖g (p j) - g (p i)‖ ^ 2 = ‖p j - p i‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, g.isometry.dist_eq]
  rw [hnorm, layer.edgeAttr_equivariant g p i j, layer.phiM_equivariant]

/-- Aggregated Clebsch--Gordan messages transform equivariantly under `g ∈ E(d)`. -/
theorem aggregate_affineIsometryEquiv (layer : SteerableMPNNLayer d n ρF ρFm ρAedge ρAvert ρFout)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → F) (i : Fin n) :
    layer.aggregate (fun k ↦ g (p k)) (fun k ↦ ρF (affineOrthPart d g) (f k)) i =
      ρFm (affineOrthPart d g) (layer.aggregate p f i) := by
  simp only [aggregate, layer.neighbors_equivariant g p i, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [layer.message_affineIsometryEquiv g p f i j, layer.vertAttr_equivariant g p i,
    layer.attrProd_apply]

/-- Full forward pass of a `SteerableMPNNLayer` is $\mathrm{E}(d)$-equivariant. -/
theorem forward_affineIsometryEquiv (layer : SteerableMPNNLayer d n ρF ρFm ρAedge ρAvert ρFout)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → F) (i : Fin n) :
    layer.forward (fun k ↦ g (p k)) (fun k ↦ ρF (affineOrthPart d g) (f k)) i =
      ρFout (affineOrthPart d g) (layer.forward p f i) := by
  simp only [forward, layer.aggregate_affineIsometryEquiv g p f i, layer.phiF_equivariant]

end SteerableMPNNLayer

/-- Non-degenerate instantiation of `SteerableMPNNLayer` in `d = 3`, `n = 2`. -/
theorem exists_steerableMPNNLayer_witness :
    ∃ layer : SteerableMPNNLayer 3 2 (vecOrthogonalRep 3) (vecOrthogonalRep 3)
      (vecOrthogonalRep 3) (Representation.trivial ℝ (Matrix.orthogonalGroup (Fin 3) ℝ) ℝ)
      (vecOrthogonalRep 3),
      ∀ (g : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
        (p f : Fin 2 → EuclideanSpace ℝ (Fin 3)) (i : Fin 2),
        layer.forward (fun k ↦ g (p k))
          (fun k ↦ vecOrthogonalRep 3 (affineOrthPart 3 g) (f k)) i =
          vecOrthogonalRep 3 (affineOrthPart 3 g) (layer.forward p f i) :=
  ⟨{
    neighbors := ballNeighbors 2
    neighbors_equivariant := ballNeighbors_affineIsometryEquiv 2
    edgeAttr := fun p i j ↦ p j - p i
    edgeAttr_equivariant := fun g p i j ↦ affineIsometryEquiv_sub_eq_vecOrthogonalRep g (p j) (p i)
    vertAttr := fun _ _ ↦ (1 : ℝ)
    vertAttr_equivariant := fun _ _ _ ↦ rfl
    phiM := fun fi fj _ aij ↦ fi + fj + aij
    phiM_equivariant := fun R fi fj _ aij ↦ by simp only [map_add]
    attrProd := vecScalarClebschGordan (vecOrthogonalRep 3)
    phiF := fun fi mi ↦ fi + mi
    phiF_equivariant := fun R fi mi ↦ by simp only [map_add]
  }, fun g p f i ↦ SteerableMPNNLayer.forward_affineIsometryEquiv _ g p f i⟩

end SteerableMPNN

/-! ### Equivariant Cluster Pooling and Copy-Back Extension -/

section PoolingAndExtension

variable {d n : ℕ} {F : Type*}

/-- Steerable cluster mean pooling over `fineNodes` assigned to coarse cluster `q`. -/
@[expose]
noncomputable def steerableMeanPool [AddCommGroup F] [Module ℝ F]
    (target : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n)
    (fineNodes : Finset (Fin n)) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin n → F) (q : Fin n) : F :=
  let cluster := fineNodes.filter fun i ↦ target p i = q
  (cluster.card : ℝ)⁻¹ • ∑ i ∈ cluster, f i

/-- Steerable copy-back extension mapping coarse cluster features to fine nodes via `target p`. -/
@[expose]
def steerableCopyBack (target : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n)
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (fCoarse : Fin n → F) (i : Fin n) : F :=
  fCoarse (target p i)

/-- Cluster mean pooling is $\mathrm{E}(d)$-equivariant when `target` is invariant. -/
theorem steerableMeanPool_affineIsometryEquiv [AddCommGroup F] [Module ℝ F]
    (ρ : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) F)
    (target : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n)
    (htarget : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
      (p : Fin n → EuclideanSpace ℝ (Fin d)), target (fun k ↦ g (p k)) = target p)
    (fineNodes : Finset (Fin n)) (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → F) (q : Fin n) :
    steerableMeanPool target fineNodes (fun k ↦ g (p k))
      (fun k ↦ ρ (affineOrthPart d g) (f k)) q =
      ρ (affineOrthPart d g) (steerableMeanPool target fineNodes p f q) := by
  simp only [steerableMeanPool, htarget g p, map_smul, map_sum]

/-- Copy-back extension is $\mathrm{E}(d)$-equivariant when `target` is invariant. -/
theorem steerableCopyBack_affineIsometryEquiv [AddCommMonoid F] [Module ℝ F]
    (ρ : Representation ℝ (Matrix.orthogonalGroup (Fin d) ℝ) F)
    (target : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n)
    (htarget : ∀ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
      (p : Fin n → EuclideanSpace ℝ (Fin d)), target (fun k ↦ g (p k)) = target p)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : Fin n → EuclideanSpace ℝ (Fin d)) (fCoarse : Fin n → F) (i : Fin n) :
    steerableCopyBack target (fun k ↦ g (p k))
      (fun k ↦ ρ (affineOrthPart d g) (fCoarse k)) i =
      ρ (affineOrthPart d g) (steerableCopyBack target p fCoarse i) := by
  simp only [steerableCopyBack, htarget g p]

/-- Left-inverse identity `steerableMeanPool ∘ steerableCopyBack = id` on nonempty clusters. -/
theorem steerableMeanPool_steerableCopyBack [AddCommGroup F] [Module ℝ F]
    (target : (Fin n → EuclideanSpace ℝ (Fin d)) → Fin n → Fin n)
    (fineNodes : Finset (Fin n)) (p : Fin n → EuclideanSpace ℝ (Fin d))
    (fCoarse : Fin n → F) (q : Fin n)
    (hne : (fineNodes.filter fun i ↦ target p i = q).Nonempty) :
    steerableMeanPool target fineNodes p (steerableCopyBack target p fCoarse) q = fCoarse q := by
  simp only [steerableMeanPool, steerableCopyBack]
  set cluster := fineNodes.filter fun i ↦ target p i = q
  have hsum : ∑ i ∈ cluster, fCoarse (target p i) = cluster.card • fCoarse q := by
    rw [Finset.sum_congr rfl fun i hi ↦ congrArg fCoarse (Finset.mem_filter.mp hi).2,
      Finset.sum_const]
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ cluster.card (fCoarse q), smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_smul]

end PoolingAndExtension

end NeuralNetwork
