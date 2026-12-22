module

public import PaperLib.Algebra.Bialgebra.Coendomorphism.Basic
public import Mathlib.Algebra.Category.AlgCat.Monoidal
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Universal Property and Left Adjunction $a(A, -) \dashv A \otimes -$ for Tambara's Algebra

For a finite-dimensional associative unital algebra $A$ over a field $k$, this module proves the
universal property of Tambara's coendomorphism algebra `Algebra.CoendAlg k A B` ($a(A, B)$) and
its unit `Algebra.CoendAlg.unit` ($\eta_B : B \to A \otimes a(A, B)$), establishes the natural
adjunction bijection
$\mathrm{Hom}_{\mathrm{Alg}_k}(a(A, B), C) \simeq \mathrm{Hom}_{\mathrm{Alg}_k}(B, A \otimes C)$,
constructs the functoriality `Algebra.CoendAlg.map`, contravariant left functoriality
`Algebra.CoendAlg.mapLeft`, equivalence congruence `Algebra.CoendAlg.congr`, categorical functor
`Algebra.CoendAlg.functor`, and adjunction `Algebra.CoendAlg.adjunction`
($a(A, -) \dashv A \otimes -$ on `AlgCat k`), and proves the scalar specialization
$\mathrm{Hom}_{\mathrm{Alg}_k}(a(A, B), k) \simeq \mathrm{Hom}_{\mathrm{Alg}_k}(B, A)$ together
with a concrete non-vacuity witness over `ℚ`.

## Main declarations

- `Algebra.CoendAlg.lift`, `Algebra.CoendAlg.lift_gen`, `Algebra.CoendAlg.lift_basisGen`,
  `Algebra.CoendAlg.map_lift_comp_unit`, `Algebra.CoendAlg.lift_unique`: universal factorization
  of $k$-algebra homomorphisms $f : B \to A \otimes C$ through $\eta_B$.
- `Algebra.CoendAlg.adjEquiv`, `Algebra.CoendAlg.existsUnique_algHom_comp_unit`: natural bijection
  $\gamma_{B, C} : (a(A, B) \to_{\mathrm{Alg}_k} C) \simeq (B \to_{\mathrm{Alg}_k} A \otimes C)$.
- `Algebra.CoendAlg.map`, `Algebra.CoendAlg.mapLeft`, `Algebra.CoendAlg.congr`: covariant
  functoriality in $B$, contravariant functoriality in $A$, and isomorphism invariance of
  $a(A, B)$.
- `Algebra.CoendAlg.functor`, `Algebra.CoendAlg.adjunction`: Tambara's functor
  $a(A, -) : \mathrm{Alg}_k \to \mathrm{Alg}_k$ and left adjunction $a(A, -) \dashv A \otimes -$.
- `Algebra.CoendAlg.homFieldEquiv`, `Algebra.CoendAlg.homFieldEquiv_basis_apply`: specialization
  to $C = k$ identifying characters $a(A, B) \to k$ with algebra homomorphisms $B \to A$.
- `Algebra.CoendAlg.homFieldEquiv_rat_witness`: concrete non-vacuity witness over `ℚ`.

## References

* G. Militaru, *The automorphisms group and the classification of gradings of finite dimensional
  associative algebras*, arXiv:2105.12669 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct
open CategoryTheory

namespace Algebra

universe u v w

namespace CoendAlg

section UniversalLift

variable {k : Type u} {A : Type v} {B : Type w}
  [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- Universal `k`-algebra lift `CoendAlg k A B →ₐ[k] C` induced by `f : B →ₐ[k] A ⊗[k] C`. -/
noncomputable def lift [FiniteDimensional k A] {C : Type*} [Ring C] [Algebra k C]
    (f : B →ₐ[k] A ⊗[k] C) : CoendAlg k A B →ₐ[k] C :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun p : Module.Dual k A × B ↦ dualEvalEquiv k A C (f p.2) p.1), by
      intro x y hxy
      cases hxy with
      | add_left φ₁ φ₂ b => simp [map_add]
      | smul_left c φ b => simp [map_smul]
      | add_right φ b₁ b₂ => simp [map_add]
      | smul_right φ c b => simp [map_smul]
      | one_right φ => simp
      | mul_right φ b₁ b₂ m s t hφ =>
        simp only [FreeAlgebra.lift_ι_apply, map_sum, map_mul]
        exact dualEvalEquiv_mul_apply (f b₁) (f b₂) φ s t hφ⟩

@[simp, grind =]
theorem lift_gen [FiniteDimensional k A] {C : Type*} [Ring C] [Algebra k C]
    (f : B →ₐ[k] A ⊗[k] C) (φ : Module.Dual k A) (b : B) :
    lift f (gen k A B φ b) = dualEvalEquiv k A C (f b) φ := by
  change RingQuot.liftAlgHom k _
    (RingQuot.mkAlgHom k (CoendRel k A B) (FreeAlgebra.ι k (φ, b))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

@[simp, grind =]
theorem lift_basisGen [FiniteDimensional k A] {ι κ : Type*} {C : Type*} [Ring C] [Algebra k C]
    (bA : Module.Basis ι k A) (bB : Module.Basis κ k B) (f : B →ₐ[k] A ⊗[k] C)
    (s : ι) (i : κ) :
    lift f (basisGen k bA bB s i) = dualEvalEquiv k A C (f (bB i)) (bA.coord s) :=
  lift_gen f (bA.coord s) (bB i)

/-- Universal factorization diagram: `(Id_A ⊗ lift f) ∘ η_B = f`. -/
@[simp]
theorem map_lift_comp_unit [FiniteDimensional k A] {C : Type*} [Ring C] [Algebra k C]
    (f : B →ₐ[k] A ⊗[k] C) :
    (Algebra.TensorProduct.map (AlgHom.id k A) (lift f)).comp (unit k A B) = f := by
  ext b
  apply (dualEvalEquiv k A C).injective
  ext φ
  simp

/-- Uniqueness of the universal factorization through `unit k A B`. -/
theorem lift_unique [FiniteDimensional k A] {C : Type*} [Ring C] [Algebra k C]
    (f : B →ₐ[k] A ⊗[k] C) {θ : CoendAlg k A B →ₐ[k] C}
    (hθ : (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) = f) :
    θ = lift f := by
  apply hom_ext
  intro φ b
  have h1 := congrArg (fun g : B →ₐ[k] A ⊗[k] C ↦ dualEvalEquiv k A C (g b) φ) hθ
  have h2 : dualEvalEquiv k A C
      (((Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B)) b) φ =
      θ (gen k A B φ b) := by
    simp only [AlgHom.comp_apply, dualEvalEquiv_map_id_left, dualEvalEquiv_unit]
  exact h2.symm.trans (h1.trans (lift_gen f φ b).symm)

variable (k A B) in
/-- Natural adjunction bijection
`γ_{B, C} : (CoendAlg k A B →ₐ[k] C) ≃ (B →ₐ[k] A ⊗[k] C)`. -/
@[expose] noncomputable def adjEquiv [FiniteDimensional k A] (C : Type*) [Ring C] [Algebra k C] :
    (CoendAlg k A B →ₐ[k] C) ≃ (B →ₐ[k] A ⊗[k] C) where
  toFun θ := (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B)
  invFun f := lift f
  left_inv _ := (lift_unique _ rfl).symm
  right_inv f := map_lift_comp_unit f

/-- Definitional unfolding of `CoendAlg.adjEquiv`. -/
theorem adjEquiv_def [FiniteDimensional k A] (C : Type*) [Ring C] [Algebra k C]
    (θ : CoendAlg k A B →ₐ[k] C) :
    adjEquiv k A B C θ = (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) := by
  simp only [adjEquiv, Equiv.coe_fn_mk]

@[simp, grind =]
theorem adjEquiv_apply [FiniteDimensional k A] (C : Type*) [Ring C] [Algebra k C]
    (θ : CoendAlg k A B →ₐ[k] C) :
    adjEquiv k A B C θ = (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) := by
  simp only [adjEquiv, Equiv.coe_fn_mk]

@[simp, grind =]
theorem adjEquiv_symm_apply [FiniteDimensional k A] (C : Type*) [Ring C] [Algebra k C]
    (f : B →ₐ[k] A ⊗[k] C) :
    (adjEquiv k A B C).symm f = lift f := by
  simp only [adjEquiv, Equiv.coe_fn_symm_mk]

/-- Existence and uniqueness form of the universal property of `(CoendAlg k A B, unit k A B)`. -/
theorem existsUnique_algHom_comp_unit [FiniteDimensional k A] {C : Type*} [Ring C] [Algebra k C]
    (f : B →ₐ[k] A ⊗[k] C) :
    ∃! θ : CoendAlg k A B →ₐ[k] C,
      (Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B) = f :=
  ⟨lift f, map_lift_comp_unit f, fun _ hθ ↦ lift_unique f hθ⟩

end UniversalLift

section Functoriality

variable {k : Type u} [Field k]

private def mapBoth {A₁ A₂ B₁ B₂ : Type*} [Ring A₁] [Algebra k A₁]
    [Ring A₂] [Algebra k A₂] [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    (f : A₂ →ₐ[k] A₁) (g : B₁ →ₐ[k] B₂) :
    CoendAlg k A₁ B₁ →ₐ[k] CoendAlg k A₂ B₂ :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k
      (fun p : Module.Dual k A₁ × B₁ ↦ gen k A₂ B₂ (p.1.comp f.toLinearMap) (g p.2)), by
      intro x y hxy
      cases hxy with
      | add_left φ₁ φ₂ b =>
        simp only [FreeAlgebra.lift_ι_apply, map_add, LinearMap.add_comp, gen_add_left]
      | smul_left c φ b =>
        simp only [FreeAlgebra.lift_ι_apply, map_smul, LinearMap.smul_comp, gen_smul_left]
      | add_right φ b₁ b₂ =>
        simp only [FreeAlgebra.lift_ι_apply, map_add, gen_add_right]
      | smul_right φ c b =>
        simp only [FreeAlgebra.lift_ι_apply, map_smul, gen_smul_right]
      | one_right φ =>
        simp only [FreeAlgebra.lift_ι_apply, map_one, gen_one_right, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, map_smul]
      | mul_right φ b₁ b₂ m s t hφ =>
        simp only [FreeAlgebra.lift_ι_apply, map_mul, map_sum]
        refine gen_mul_right (φ.comp f.toLinearMap) (g b₁) (g b₂)
          (fun i ↦ (s i).comp f.toLinearMap) (fun i ↦ (t i).comp f.toLinearMap) ?_
        intro x y
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
        exact hφ (f x) (f y)⟩

private theorem mapBoth_gen {A₁ A₂ B₁ B₂ : Type*} [Ring A₁] [Algebra k A₁]
    [Ring A₂] [Algebra k A₂] [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    (f : A₂ →ₐ[k] A₁) (g : B₁ →ₐ[k] B₂) (φ : Module.Dual k A₁) (b : B₁) :
    mapBoth f g (gen k A₁ B₁ φ b) = gen k A₂ B₂ (φ.comp f.toLinearMap) (g b) := by
  change RingQuot.liftAlgHom k _
    (RingQuot.mkAlgHom k (CoendRel k A₁ B₁) (FreeAlgebra.ι k (φ, b))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Functorial action of `a(A, -)` on a `k`-algebra homomorphism `g : B₁ →ₐ[k] B₂`. -/
noncomputable def map {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {B₁ : Type*} {B₂ : Type*} [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    (g : B₁ →ₐ[k] B₂) : CoendAlg k A B₁ →ₐ[k] CoendAlg k A B₂ :=
  lift ((unit k A B₂).comp g)

@[simp, grind =]
theorem map_gen {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {B₁ : Type*} {B₂ : Type*} [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    (g : B₁ →ₐ[k] B₂) (φ : Module.Dual k A) (b : B₁) :
    map (A := A) g (gen k A B₁ φ b) = gen k A B₂ φ (g b) := by
  simp [map]

@[simp]
theorem map_id {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {B : Type*} [Ring B] [Algebra k B] :
    map (k := k) (A := A) (AlgHom.id k B) = AlgHom.id k (CoendAlg k A B) := by
  apply hom_ext
  intro φ b
  simp

@[simp]
theorem map_comp {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A]
    {B₁ B₂ B₃ : Type*} [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    [Ring B₃] [Algebra k B₃] (h : B₂ →ₐ[k] B₃) (g : B₁ →ₐ[k] B₂) :
    map (k := k) (A := A) (h.comp g) = (map h).comp (map g) := by
  apply hom_ext
  intro φ b
  simp

/-- Contravariant functorial action of `a(-, B)` on a `k`-algebra homomorphism
`f : A₁ →ₐ[k] A₂`, sending `gen k A₂ B ψ b` to `gen k A₁ B (ψ.comp f.toLinearMap) b`. -/
def mapLeft {A₁ A₂ B : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring B] [Algebra k B] (f : A₁ →ₐ[k] A₂) :
    CoendAlg k A₂ B →ₐ[k] CoendAlg k A₁ B :=
  mapBoth f (AlgHom.id k B)

@[simp, grind =]
theorem mapLeft_gen {A₁ A₂ B : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring B] [Algebra k B] (f : A₁ →ₐ[k] A₂) (ψ : Module.Dual k A₂) (b : B) :
    mapLeft (B := B) f (gen k A₂ B ψ b) = gen k A₁ B (ψ.comp f.toLinearMap) b :=
  mapBoth_gen f (AlgHom.id k B) ψ b

@[simp]
theorem mapLeft_id {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] :
    mapLeft (k := k) (B := B) (AlgHom.id k A) = AlgHom.id k (CoendAlg k A B) := by
  apply hom_ext
  intro φ b
  simp

@[simp]
theorem mapLeft_comp {A₁ A₂ A₃ B : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring A₃] [Algebra k A₃] [Ring B] [Algebra k B]
    (g : A₂ →ₐ[k] A₃) (f : A₁ →ₐ[k] A₂) :
    mapLeft (k := k) (B := B) (g.comp f) = (mapLeft (B := B) f).comp (mapLeft (B := B) g) := by
  apply hom_ext
  intro φ b
  simp [LinearMap.comp_assoc]

/-- Congruence equivalence `CoendAlg k A₁ B₁ ≃ₐ[k] CoendAlg k A₂ B₂` induced by `k`-algebra
equivalences `eA : A₁ ≃ₐ[k] A₂` and `eB : B₁ ≃ₐ[k] B₂`. -/
@[expose] def congr {A₁ A₂ B₁ B₂ : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    (eA : A₁ ≃ₐ[k] A₂) (eB : B₁ ≃ₐ[k] B₂) : CoendAlg k A₁ B₁ ≃ₐ[k] CoendAlg k A₂ B₂ :=
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (fun p : Module.Dual k A₁ × B₁ ↦
        gen k A₂ B₂ (p.1.comp (eA.symm : A₂ →ₐ[k] A₁).toLinearMap) (eB p.2)), by
        intro x y hxy
        cases hxy with
        | add_left φ₁ φ₂ b =>
          simp only [FreeAlgebra.lift_ι_apply, map_add, LinearMap.add_comp, gen_add_left]
        | smul_left c φ b =>
          simp only [FreeAlgebra.lift_ι_apply, map_smul, LinearMap.smul_comp, gen_smul_left]
        | add_right φ b₁ b₂ =>
          simp only [FreeAlgebra.lift_ι_apply, map_add, gen_add_right]
        | smul_right φ c b =>
          simp only [FreeAlgebra.lift_ι_apply, map_smul, gen_smul_right]
        | one_right φ =>
          simp only [FreeAlgebra.lift_ι_apply, map_one, gen_one_right, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply, map_smul]
        | mul_right φ b₁ b₂ m s t hφ =>
          simp only [FreeAlgebra.lift_ι_apply, map_mul, map_sum]
          refine gen_mul_right (φ.comp (eA.symm : A₂ →ₐ[k] A₁).toLinearMap) (eB b₁) (eB b₂)
            (fun i ↦ (s i).comp (eA.symm : A₂ →ₐ[k] A₁).toLinearMap)
            (fun i ↦ (t i).comp (eA.symm : A₂ →ₐ[k] A₁).toLinearMap) ?_
          intro x y
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
          exact hφ (eA.symm x) (eA.symm y)⟩)
    (RingQuot.liftAlgHom k
      ⟨FreeAlgebra.lift k (fun p : Module.Dual k A₂ × B₂ ↦
        gen k A₁ B₁ (p.1.comp (eA : A₁ →ₐ[k] A₂).toLinearMap) (eB.symm p.2)), by
        intro x y hxy
        cases hxy with
        | add_left φ₁ φ₂ b =>
          simp only [FreeAlgebra.lift_ι_apply, map_add, LinearMap.add_comp, gen_add_left]
        | smul_left c φ b =>
          simp only [FreeAlgebra.lift_ι_apply, map_smul, LinearMap.smul_comp, gen_smul_left]
        | add_right φ b₁ b₂ =>
          simp only [FreeAlgebra.lift_ι_apply, map_add, gen_add_right]
        | smul_right φ c b =>
          simp only [FreeAlgebra.lift_ι_apply, map_smul, gen_smul_right]
        | one_right φ =>
          simp only [FreeAlgebra.lift_ι_apply, map_one, gen_one_right, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply, map_smul]
        | mul_right φ b₁ b₂ m s t hφ =>
          simp only [FreeAlgebra.lift_ι_apply, map_mul, map_sum]
          refine gen_mul_right (φ.comp (eA : A₁ →ₐ[k] A₂).toLinearMap) (eB.symm b₁) (eB.symm b₂)
            (fun i ↦ (s i).comp (eA : A₁ →ₐ[k] A₂).toLinearMap)
            (fun i ↦ (t i).comp (eA : A₁ →ₐ[k] A₂).toLinearMap) ?_
          intro x y
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
          exact hφ (eA x) (eA y)⟩)
    (by
      apply hom_ext
      intro ψ b
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change RingQuot.liftAlgHom k _ (RingQuot.liftAlgHom k _
        (RingQuot.mkAlgHom k (CoendRel k A₂ B₂) (FreeAlgebra.ι k (ψ, b)))) = gen k A₂ B₂ ψ b
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k (CoendRel k A₁ B₁)
        (FreeAlgebra.ι k (ψ.comp (eA : A₁ →ₐ[k] A₂).toLinearMap, eB.symm b))) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, AlgEquiv.apply_symm_apply]
      congr 1
      ext a
      simp)
    (by
      apply hom_ext
      intro φ b
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change RingQuot.liftAlgHom k _ (RingQuot.liftAlgHom k _
        (RingQuot.mkAlgHom k (CoendRel k A₁ B₁) (FreeAlgebra.ι k (φ, b)))) = gen k A₁ B₁ φ b
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
      change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k (CoendRel k A₂ B₂)
        (FreeAlgebra.ι k (φ.comp (eA.symm : A₂ →ₐ[k] A₁).toLinearMap, eB b))) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, AlgEquiv.symm_apply_apply]
      congr 1
      ext a
      simp)

@[simp, grind =]
theorem congr_gen {A₁ A₂ B₁ B₂ : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    (eA : A₁ ≃ₐ[k] A₂) (eB : B₁ ≃ₐ[k] B₂) (φ : Module.Dual k A₁) (b : B₁) :
    congr eA eB (gen k A₁ B₁ φ b) =
      gen k A₂ B₂ (φ.comp (eA.symm : A₂ →ₐ[k] A₁).toLinearMap) (eB b) := by
  simp only [congr, AlgEquiv.ofAlgHom_apply]
  change RingQuot.liftAlgHom k _
    (RingQuot.mkAlgHom k (CoendRel k A₁ B₁) (FreeAlgebra.ι k (φ, b))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

@[simp]
theorem congr_symm {A₁ A₂ B₁ B₂ : Type*} [Ring A₁] [Algebra k A₁] [Ring A₂] [Algebra k A₂]
    [Ring B₁] [Algebra k B₁] [Ring B₂] [Algebra k B₂]
    (eA : A₁ ≃ₐ[k] A₂) (eB : B₁ ≃ₐ[k] B₂) :
    (congr eA eB).symm = congr eA.symm eB.symm :=
  AlgEquiv.ofAlgHom_symm _ _ _ _

end Functoriality

section CategoricalAdjunction

open scoped MonoidalCategory

variable (k : Type u) (A : Type u) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- Tambara's left-adjoint functor `a(A, -) : AlgCat k ⥤ AlgCat k`. -/
@[expose] noncomputable def functor : AlgCat.{u} k ⥤ AlgCat.{u} k where
  obj B := AlgCat.of k (CoendAlg k A B)
  map f := AlgCat.ofHom (CoendAlg.map f.hom)
  map_id B := by
    apply AlgCat.hom_ext
    simp
  map_comp f g := by
    apply AlgCat.hom_ext
    simp

@[simp]
theorem functor_obj (B : AlgCat.{u} k) :
    (functor k A).obj B = AlgCat.of k (CoendAlg k A B) := rfl

@[simp]
theorem functor_map {B₁ B₂ : AlgCat.{u} k} (f : B₁ ⟶ B₂) :
    ((functor k A).map f).hom = CoendAlg.map f.hom := rfl

/-- For any finite-dimensional `k`-algebra `A`, Tambara's functor `a(A, -) : AlgCat k ⥤ AlgCat k`
is left adjoint to `A ⊗ -`. -/
noncomputable def adjunction :
    functor k A ⊣ MonoidalCategory.tensorLeft (AlgCat.of k A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B C ↦
        { toFun := fun θ ↦ AlgCat.ofHom (adjEquiv k A B C θ.hom)
          invFun := fun f ↦ AlgCat.ofHom ((adjEquiv k A B C).symm f.hom)
          left_inv := fun θ ↦ by
            apply AlgCat.hom_ext
            exact (adjEquiv k A B C).symm_apply_apply θ.hom
          right_inv := fun f ↦ by
            apply AlgCat.hom_ext
            exact (adjEquiv k A B C).apply_symm_apply f.hom }
      homEquiv_naturality_left_symm := fun {B₁ B₂ C} g f ↦ by
        apply AlgCat.hom_ext
        apply hom_ext
        intro φ b₁
        change lift (f.hom.comp g.hom) (gen k A B₁ φ b₁) =
          lift f.hom (map g.hom (gen k A B₁ φ b₁))
        simp [lift_gen]
      homEquiv_naturality_right := fun {B C₁ C₂} θ h ↦ by
        apply AlgCat.hom_ext
        ext b
        apply (dualEvalEquiv k A C₂).injective
        ext φ
        let θ' : CoendAlg k A B →ₐ[k] C₁ := θ.hom
        change dualEvalEquiv k A C₂ ((Algebra.TensorProduct.map (AlgHom.id k A)
            (h.hom.comp θ')).comp (unit k A B) b) φ =
          dualEvalEquiv k A C₂ ((Algebra.TensorProduct.map (AlgHom.id k A) h.hom)
            (((Algebra.TensorProduct.map (AlgHom.id k A) θ').comp (unit k A B)) b)) φ
        simp }

end CategoricalAdjunction

section ScalarSpecialization

variable (k : Type u) (A : Type v) (B : Type w)
  [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] [Ring B] [Algebra k B]

/-- Canonical bijection `γ : (CoendAlg k A B →ₐ[k] k) ≃ (B →ₐ[k] A)` given by
`θ ↦ (A ⊗ k ≃ₐ A) ∘ (Id_A ⊗ θ) ∘ η_B`. -/
@[expose] noncomputable def homFieldEquiv : (CoendAlg k A B →ₐ[k] k) ≃ (B →ₐ[k] A) :=
  (adjEquiv k A B k).trans
    { toFun := fun f ↦ (Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A).comp f
      invFun := fun g ↦ ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k).comp g
      left_inv := fun f ↦ by
        ext b
        change ((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k)
          ((Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A) (f b)) = f b
        exact (Algebra.TensorProduct.rid k k A).symm_apply_apply (f b)
      right_inv := fun g ↦ by
        ext b
        change (Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A)
          (((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k) (g b)) = g b
        exact (Algebra.TensorProduct.rid k k A).apply_symm_apply (g b) }

/-- Definitional formula for `CoendAlg.homFieldEquiv`. -/
theorem homFieldEquiv_def (θ : CoendAlg k A B →ₐ[k] k) :
    homFieldEquiv k A B θ =
      (Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A).comp
        ((Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B)) := by
  simp only [homFieldEquiv, Equiv.trans_apply, adjEquiv_apply, Equiv.coe_fn_mk]

@[simp, grind =]
theorem homFieldEquiv_apply (θ : CoendAlg k A B →ₐ[k] k) :
    homFieldEquiv k A B θ =
      (Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A).comp
        ((Algebra.TensorProduct.map (AlgHom.id k A) θ).comp (unit k A B)) := by
  simp only [homFieldEquiv, Equiv.trans_apply, adjEquiv_apply, Equiv.coe_fn_mk]

@[simp, grind =]
theorem homFieldEquiv_symm_gen (g : B →ₐ[k] A) (φ : Module.Dual k A) (b : B) :
    (homFieldEquiv k A B).symm g (gen k A B φ b) = φ (g b) := by
  have h : (homFieldEquiv k A B).symm g =
      lift (((Algebra.TensorProduct.rid k k A).symm : A →ₐ[k] A ⊗[k] k).comp g) := rfl
  rw [h, lift_gen]
  simp

/-- Basis expansion of `CoendAlg.homFieldEquiv k A B θ` on a finite basis `bA` of `A` and
any basis `bB` of `B`. -/
theorem homFieldEquiv_basis_apply {ι κ : Type*} [Fintype ι] (bA : Module.Basis ι k A)
    (bB : Module.Basis κ k B) (θ : CoendAlg k A B →ₐ[k] k) (i : κ) :
    homFieldEquiv k A B θ (bB i) = ∑ s : ι, θ (basisGen k bA bB s i) • bA s := by
  rw [homFieldEquiv_apply]
  change (Algebra.TensorProduct.rid k k A : A ⊗[k] k →ₐ[k] A)
    ((Algebra.TensorProduct.map (AlgHom.id k A) θ) (unit k A B (bB i))) = _
  rw [unit_basis_apply k A B bA bB i]
  simp [basisGen_def]

/-- Concrete non-vacuity witness over `ℚ`: for `A = ℚ × ℚ` and `B = ℚ × ℚ`, `CoendAlg ℚ A B`
admits distinct `ℚ`-algebra characters corresponding under `homFieldEquiv` to the identity and
coordinate-swap endomorphisms of `ℚ × ℚ`. -/
theorem homFieldEquiv_rat_witness :
    ∃ (θ₁ θ₂ : CoendAlg ℚ (ℚ × ℚ) (ℚ × ℚ) →ₐ[ℚ] ℚ),
      homFieldEquiv ℚ (ℚ × ℚ) (ℚ × ℚ) θ₁ = AlgHom.id ℚ (ℚ × ℚ) ∧
      homFieldEquiv ℚ (ℚ × ℚ) (ℚ × ℚ) θ₂ =
        { toFun := Prod.swap
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl } ∧
      θ₁ ≠ θ₂ := by
  let g₁ : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) := AlgHom.id ℚ (ℚ × ℚ)
  let g₂ : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) :=
    { toFun := Prod.swap
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  refine ⟨(homFieldEquiv ℚ (ℚ × ℚ) (ℚ × ℚ)).symm g₁,
    (homFieldEquiv ℚ (ℚ × ℚ) (ℚ × ℚ)).symm g₂,
    (homFieldEquiv ℚ (ℚ × ℚ) (ℚ × ℚ)).apply_symm_apply g₁,
    (homFieldEquiv ℚ (ℚ × ℚ) (ℚ × ℚ)).apply_symm_apply g₂, ?_⟩
  intro h
  have h12 : g₁ = g₂ := by
    simpa only [Equiv.apply_symm_apply] using congrArg (homFieldEquiv ℚ (ℚ × ℚ) (ℚ × ℚ)) h
  have heval : ((1 : ℚ), (0 : ℚ)) = ((0 : ℚ), (1 : ℚ)) :=
    congrArg (fun g : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) ↦ g ((1 : ℚ), (0 : ℚ))) h12
  cases heval

end ScalarSpecialization

end CoendAlg

end Algebra
