module

public import PaperLib.RingTheory.Poisson.Basic.Subalgebra

/-!
# Direct Products and Tensor Products of Poisson Algebras

Building on `PaperLib.RingTheory.Poisson.Basic.Subalgebra`, this module constructs the direct
product Poisson bracket (`LinearMap.prodPoisson`) and the characteristic-free tensor product Poisson
bracket (`LinearMap.tensorPoisson`) on commutative `R`-algebras over an arbitrary commutative ring
`R`, proves their universal product and coproduct properties (`LinearMap.prodPoissonAlgHomEquiv`,
`LinearMap.IsPoissonBracket.isPoissonAlgHom_productMap_iff`), and provides `[Nontrivial R]`
non-Casimir rescaling witnesses on the tensor square of the Heisenberg Lie-Poisson algebra.

## Main declarations

- `LinearMap.prodPoisson`, `LinearMap.IsPoissonBracket.prodPoisson`,
  `LinearMap.isPoissonAlgHom_fst`, `LinearMap.isPoissonAlgHom_snd`,
  `LinearMap.isPoissonAlgHom_prod_iff`, `LinearMap.prodPoissonAlgHomEquiv`.
- `LinearMap.tensorPoisson`, `LinearMap.eq_tensorPoisson_of_tmul`,
  `LinearMap.existsUnique_tensorPoisson`, `LinearMap.IsPoissonBracket.tensorPoisson`,
  `LinearMap.isPoissonAlgHom_includeLeft`, `LinearMap.isPoissonAlgHom_includeRight`,
  `LinearMap.tensorPoisson_includeLeft_includeRight`,
  `LinearMap.IsPoissonBracket.isPoissonAlgHom_productMap_iff`.
- `LinearMap.not_mem_center_and_not_isPoissonBracket_casimirScale`,
  `LinearMap.not_jacobi_casimirScale_heisenberg_tensor`.
-/

public section

open scoped TensorProduct

namespace LinearMap

/-! ### Direct products and tensor products of Poisson algebras -/

section ProductsAndTensor

variable {R P₁ P₂ Q : Type*} [CommRing R] [CommRing P₁] [Algebra R P₁]
  [CommRing P₂] [Algebra R P₂] [CommRing Q] [Algebra R Q]

/-- Componentwise `R`-bilinear Poisson bracket on the direct product `P₁ × P₂`. -/
def prodPoisson (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    (P₁ × P₂) →ₗ[R] (P₁ × P₂) →ₗ[R] (P₁ × P₂) where
  toFun x :=
    { toFun := fun y ↦ (B₁ x.1 y.1, B₂ x.2 y.2)
      map_add' := fun y₁ y₂ ↦ by ext <;> simp
      map_smul' := fun r y ↦ by ext <;> simp }
  map_add' x₁ x₂ := by ext y <;> simp
  map_smul' r x := by ext y <;> simp

/-- Componentwise formula for `LinearMap.prodPoisson`. -/
@[simp, grind =]
theorem prodPoisson_apply (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (x y : P₁ × P₂) :
    prodPoisson B₁ B₂ x y = (B₁ x.1 y.1, B₂ x.2 y.2) := by rfl

/-- The direct product bracket `prodPoisson B₁ B₂` of two Poisson brackets is a Poisson bracket. -/
theorem IsPoissonBracket.prodPoisson {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) :
    (LinearMap.prodPoisson B₁ B₂).IsPoissonBracket := by
  rw [isPoissonBracket_iff]
  refine ⟨fun x ↦ Prod.ext (hB₁.apply_self x.1) (hB₂.apply_self x.2),
    fun x y z ↦ Prod.ext (hB₁.jacobi x.1 y.1 z.1) (hB₂.jacobi x.2 y.2 z.2),
    fun x y z ↦ Prod.ext (hB₁.leibniz_right x.1 y.1 z.1) (hB₂.leibniz_right x.2 y.2 z.2)⟩

/-- First projection `AlgHom.fst R P₁ P₂` is a Poisson algebra morphism from `prodPoisson B₁ B₂` to
`B₁`. -/
theorem isPoissonAlgHom_fst (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    IsPoissonAlgHom (prodPoisson B₁ B₂) B₁ (AlgHom.fst R P₁ P₂) := by
  rw [isPoissonAlgHom_iff]; intro _ _; rfl

/-- Second projection `AlgHom.snd R P₁ P₂` is a Poisson algebra morphism from `prodPoisson B₁ B₂`
to `B₂`. -/
theorem isPoissonAlgHom_snd (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    IsPoissonAlgHom (prodPoisson B₁ B₂) B₂ (AlgHom.snd R P₁ P₂) := by
  rw [isPoissonAlgHom_iff]; intro _ _; rfl

/-- Universal product property for Poisson algebra morphisms into `(P₁ × P₂, prodPoisson B₁ B₂)`:
`φ₁.prod φ₂` is a Poisson morphism iff both `φ₁` and `φ₂` are Poisson morphisms. -/
theorem isPoissonAlgHom_prod_iff {BQ : Q →ₗ[R] Q →ₗ[R] Q}
    {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    {φ₁ : Q →ₐ[R] P₁} {φ₂ : Q →ₐ[R] P₂} :
    IsPoissonAlgHom BQ (prodPoisson B₁ B₂) (φ₁.prod φ₂) ↔
      IsPoissonAlgHom BQ B₁ φ₁ ∧ IsPoissonAlgHom BQ B₂ φ₂ := by
  simp only [isPoissonAlgHom_iff, AlgHom.prod_apply, prodPoisson_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun f g ↦ (h f g).1, fun f g ↦ (h f g).2⟩,
    fun ⟨h₁, h₂⟩ f g ↦ ⟨h₁ f g, h₂ f g⟩⟩

/-- Equivalence between Poisson morphisms into `P₁ × P₂` and pairs of Poisson morphisms. -/
def prodPoissonAlgHomEquiv (BQ : Q →ₗ[R] Q →ₗ[R] Q)
    (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    {ψ : Q →ₐ[R] P₁ × P₂ // IsPoissonAlgHom BQ (prodPoisson B₁ B₂) ψ} ≃
      {φ₁ : Q →ₐ[R] P₁ // IsPoissonAlgHom BQ B₁ φ₁} ×
        {φ₂ : Q →ₐ[R] P₂ // IsPoissonAlgHom BQ B₂ φ₂} where
  toFun ψ := (⟨(AlgHom.fst R P₁ P₂).comp ψ.val, (isPoissonAlgHom_fst B₁ B₂).comp ψ.property⟩,
    ⟨(AlgHom.snd R P₁ P₂).comp ψ.val, (isPoissonAlgHom_snd B₁ B₂).comp ψ.property⟩)
  invFun φ := ⟨φ.1.val.prod φ.2.val, isPoissonAlgHom_prod_iff.mpr ⟨φ.1.property, φ.2.property⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

/-- Forward evaluation formula for `LinearMap.prodPoissonAlgHomEquiv`. -/
@[simp, grind =]
theorem prodPoissonAlgHomEquiv_apply (BQ : Q →ₗ[R] Q →ₗ[R] Q)
    (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (ψ : {ψ : Q →ₐ[R] P₁ × P₂ // IsPoissonAlgHom BQ (prodPoisson B₁ B₂) ψ}) :
    prodPoissonAlgHomEquiv BQ B₁ B₂ ψ =
      (⟨(AlgHom.fst R P₁ P₂).comp ψ.val, (isPoissonAlgHom_fst B₁ B₂).comp ψ.property⟩,
        ⟨(AlgHom.snd R P₁ P₂).comp ψ.val, (isPoissonAlgHom_snd B₁ B₂).comp ψ.property⟩) := by rfl

/-- Backward evaluation formula for `LinearMap.prodPoissonAlgHomEquiv`. -/
@[simp, grind =]
theorem prodPoissonAlgHomEquiv_symm_apply (BQ : Q →ₗ[R] Q →ₗ[R] Q)
    (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (φ₁ : {φ₁ : Q →ₐ[R] P₁ // IsPoissonAlgHom BQ B₁ φ₁})
    (φ₂ : {φ₂ : Q →ₐ[R] P₂ // IsPoissonAlgHom BQ B₂ φ₂}) :
    (prodPoissonAlgHomEquiv BQ B₁ B₂).symm (φ₁, φ₂) =
      ⟨φ₁.val.prod φ₂.val, isPoissonAlgHom_prod_iff.mpr ⟨φ₁.property, φ₂.property⟩⟩ := by rfl

/-- Tensor product `R`-bilinear bracket on `P₁ ⊗[R] P₂` given on pure tensors by
`{f₁ ⊗ f₂, g₁ ⊗ g₂} = {f₁, g₁}₁ ⊗ (f₂ * g₂) + (f₁ * g₁) ⊗ {f₂, g₂}₂`. -/
def tensorPoisson (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    (P₁ ⊗[R] P₂) →ₗ[R] (P₁ ⊗[R] P₂) →ₗ[R] (P₁ ⊗[R] P₂) :=
  TensorProduct.map₂ B₁ (LinearMap.mul R P₂) + TensorProduct.map₂ (LinearMap.mul R P₁) B₂

/-- Definitional unfolding of `LinearMap.tensorPoisson`. -/
theorem tensorPoisson_def (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    tensorPoisson B₁ B₂ =
      TensorProduct.map₂ B₁ (LinearMap.mul R P₂) + TensorProduct.map₂ (LinearMap.mul R P₁) B₂ := by
  rfl

/-- Evaluation of `LinearMap.tensorPoisson` on pure tensors. -/
@[simp, grind =]
theorem tensorPoisson_tmul (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (f₁ g₁ : P₁) (f₂ g₂ : P₂) :
    tensorPoisson B₁ B₂ (f₁ ⊗ₜ[R] f₂) (g₁ ⊗ₜ[R] g₂) =
      B₁ f₁ g₁ ⊗ₜ[R] (f₂ * g₂) + (f₁ * g₁) ⊗ₜ[R] B₂ f₂ g₂ := by rfl

/-- Uniqueness of `tensorPoisson B₁ B₂` from its values on pure tensors. -/
theorem eq_tensorPoisson_of_tmul (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂)
    (B : (P₁ ⊗[R] P₂) →ₗ[R] (P₁ ⊗[R] P₂) →ₗ[R] (P₁ ⊗[R] P₂))
    (hB : ∀ (f₁ g₁ : P₁) (f₂ g₂ : P₂),
      B (f₁ ⊗ₜ[R] f₂) (g₁ ⊗ₜ[R] g₂) = B₁ f₁ g₁ ⊗ₜ[R] (f₂ * g₂) + (f₁ * g₁) ⊗ₜ[R] B₂ f₂ g₂) :
    B = tensorPoisson B₁ B₂ := by ext f₁ f₂ g₁ g₂; exact hB f₁ g₁ f₂ g₂

/-- Existence and uniqueness of the tensor product `R`-bilinear bracket on `P₁ ⊗[R] P₂`. -/
theorem existsUnique_tensorPoisson (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁) (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    ∃! B : (P₁ ⊗[R] P₂) →ₗ[R] (P₁ ⊗[R] P₂) →ₗ[R] (P₁ ⊗[R] P₂),
      ∀ (f₁ g₁ : P₁) (f₂ g₂ : P₂),
        B (f₁ ⊗ₜ[R] f₂) (g₁ ⊗ₜ[R] g₂) = B₁ f₁ g₁ ⊗ₜ[R] (f₂ * g₂) + (f₁ * g₁) ⊗ₜ[R] B₂ f₂ g₂ :=
  ⟨tensorPoisson B₁ B₂, tensorPoisson_tmul B₁ B₂, eq_tensorPoisson_of_tmul B₁ B₂⟩

private lemma tensorPoisson_skew {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) (x y : P₁ ⊗[R] P₂) :
    tensorPoisson B₁ B₂ x y = -tensorPoisson B₁ B₂ y x := by
  induction x using TensorProduct.inductionOn with
  | tmul f₁ f₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul g₁ g₂ =>
      simp only [tensorPoisson_tmul, hB₁.skew f₁ g₁, hB₂.skew f₂ g₂,
        mul_comm g₁ f₁, mul_comm g₂ f₂, TensorProduct.neg_tmul, TensorProduct.tmul_neg]; abel
    | add _ _ ihy₁ ihy₂ => simp only [map_add, LinearMap.add_apply, ihy₁, ihy₂]; abel
  | add _ _ ihx₁ ihx₂ => simp only [map_add, LinearMap.add_apply, ihx₁, ihx₂]; abel

private lemma tensorPoisson_leibniz_right {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) (x y z : P₁ ⊗[R] P₂) :
    tensorPoisson B₁ B₂ x (y * z) =
      tensorPoisson B₁ B₂ x y * z + y * tensorPoisson B₁ B₂ x z := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; ring
  | tmul f₁ f₂ =>
    induction y using TensorProduct.inductionOn with
    | add _ _ ihy₁ ihy₂ => simp only [add_mul, map_add, ihy₁, ihy₂]; ring
    | tmul g₁ g₂ =>
      induction z using TensorProduct.inductionOn with
      | add _ _ ihz₁ ihz₂ => simp only [mul_add, map_add, ihz₁, ihz₂]; ring
      | tmul k₁ k₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorPoisson_tmul,
          hB₁.leibniz_right, hB₂.leibniz_right, TensorProduct.add_tmul, TensorProduct.tmul_add,
          add_mul, mul_add]
        rw [show f₂ * (g₂ * k₂) = f₂ * g₂ * k₂ from (mul_assoc _ _ _).symm,
          show f₁ * (g₁ * k₁) = f₁ * g₁ * k₁ from (mul_assoc _ _ _).symm,
          show (g₁ * B₁ f₁ k₁) ⊗ₜ[R] (f₂ * g₂ * k₂) =
            (g₁ * B₁ f₁ k₁) ⊗ₜ[R] (g₂ * (f₂ * k₂)) by
              rw [show f₂ * g₂ * k₂ = g₂ * (f₂ * k₂) by ring],
          show (f₁ * g₁ * k₁) ⊗ₜ[R] (g₂ * B₂ f₂ k₂) =
            (g₁ * (f₁ * k₁)) ⊗ₜ[R] (g₂ * B₂ f₂ k₂) by
              rw [show f₁ * g₁ * k₁ = g₁ * (f₁ * k₁) by ring]]
        abel

private def tensorHamDer {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) :
    (P₁ ⊗[R] P₂) →ₗ[R] Derivation R (P₁ ⊗[R] P₂) (P₁ ⊗[R] P₂) where
  toFun x := Derivation.mk' (tensorPoisson B₁ B₂ x) fun y z ↦ by
    simp only [smul_eq_mul, tensorPoisson_leibniz_right hB₁ hB₂]; ring
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma commutator_tensorHamDer {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) (x y : P₁ ⊗[R] P₂) :
    ⁅tensorHamDer hB₁ hB₂ x, tensorHamDer hB₁ hB₂ y⁆ =
      tensorHamDer hB₁ hB₂ (tensorPoisson B₁ B₂ x y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ ihx₁ ihx₂ =>
    simp only [map_add, LieRing.add_lie, ihx₁, ihx₂, LinearMap.add_apply]
  | tmul f₁ f₂ =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ ihy₁ ihy₂ =>
      simp only [map_add, LieRing.lie_add, ihy₁, ihy₂]
    | tmul g₁ g₂ =>
      apply Derivation.ext
      intro z
      let S : Set (P₁ ⊗[R] P₂) :=
        Set.range (Algebra.TensorProduct.includeLeft : P₁ →ₐ[R] P₁ ⊗[R] P₂) ∪
          Set.range (Algebra.TensorProduct.includeRight : P₂ →ₐ[R] P₁ ⊗[R] P₂)
      have hz : z ∈ Algebra.adjoin R S := by
        induction z using TensorProduct.inductionOn with
        | add _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
        | tmul a b =>
          have ha : a ⊗ₜ[R] (1 : P₂) ∈ Algebra.adjoin R S :=
            Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
          have hb : (1 : P₁) ⊗ₜ[R] b ∈ Algebra.adjoin R S :=
            Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩)
          simpa using mul_mem ha hb
      refine Derivation.eqOn_adjoin (fun w hw ↦ ?_) hz
      rcases hw with ⟨k₁, rfl⟩ | ⟨k₂, rfl⟩
      · change tensorPoisson B₁ B₂ (f₁ ⊗ₜ[R] f₂) (tensorPoisson B₁ B₂ (g₁ ⊗ₜ[R] g₂) (k₁ ⊗ₜ[R] 1)) -
            tensorPoisson B₁ B₂ (g₁ ⊗ₜ[R] g₂) (tensorPoisson B₁ B₂ (f₁ ⊗ₜ[R] f₂) (k₁ ⊗ₜ[R] 1)) =
          tensorPoisson B₁ B₂ (tensorPoisson B₁ B₂ (f₁ ⊗ₜ[R] f₂) (g₁ ⊗ₜ[R] g₂)) (k₁ ⊗ₜ[R] 1)
        simp only [tensorPoisson_tmul, map_add, LinearMap.add_apply, mul_one,
          hB₁.leibniz_left, hB₂.apply_one_right, TensorProduct.tmul_zero, add_zero,
          TensorProduct.add_tmul]
        have hj : B₁ f₁ (B₁ g₁ k₁) ⊗ₜ[R] (f₂ * g₂) - B₁ g₁ (B₁ f₁ k₁) ⊗ₜ[R] (g₂ * f₂) =
            B₁ (B₁ f₁ g₁) k₁ ⊗ₜ[R] (f₂ * g₂) := by
          rw [mul_comm g₂ f₂, ← TensorProduct.sub_tmul,
            sub_eq_iff_eq_add.mpr (hB₁.leibniz_bracket f₁ g₁ k₁)]
        have hc : (f₁ * B₁ g₁ k₁) ⊗ₜ[R] B₂ f₂ g₂ - (g₁ * B₁ f₁ k₁) ⊗ₜ[R] B₂ g₂ f₂ =
            (f₁ * B₁ g₁ k₁ + B₁ f₁ k₁ * g₁) ⊗ₜ[R] B₂ f₂ g₂ := by
          rw [hB₂.skew g₂ f₂, TensorProduct.tmul_neg, sub_neg_eq_add, mul_comm (B₁ f₁ k₁) g₁,
            TensorProduct.add_tmul]
        calc
          _ = (B₁ f₁ (B₁ g₁ k₁) ⊗ₜ[R] (f₂ * g₂) - B₁ g₁ (B₁ f₁ k₁) ⊗ₜ[R] (g₂ * f₂)) +
              ((f₁ * B₁ g₁ k₁) ⊗ₜ[R] B₂ f₂ g₂ - (g₁ * B₁ f₁ k₁) ⊗ₜ[R] B₂ g₂ f₂) := by abel
          _ = _ := by rw [hj, hc, TensorProduct.add_tmul]
      · change tensorPoisson B₁ B₂ (f₁ ⊗ₜ[R] f₂) (tensorPoisson B₁ B₂ (g₁ ⊗ₜ[R] g₂) (1 ⊗ₜ[R] k₂)) -
            tensorPoisson B₁ B₂ (g₁ ⊗ₜ[R] g₂) (tensorPoisson B₁ B₂ (f₁ ⊗ₜ[R] f₂) (1 ⊗ₜ[R] k₂)) =
          tensorPoisson B₁ B₂ (tensorPoisson B₁ B₂ (f₁ ⊗ₜ[R] f₂) (g₁ ⊗ₜ[R] g₂)) (1 ⊗ₜ[R] k₂)
        simp only [tensorPoisson_tmul, map_add, LinearMap.add_apply, mul_one,
          hB₂.leibniz_left, hB₁.apply_one_right, TensorProduct.zero_tmul, zero_add,
          TensorProduct.tmul_add]
        have hj : (f₁ * g₁) ⊗ₜ[R] B₂ f₂ (B₂ g₂ k₂) - (g₁ * f₁) ⊗ₜ[R] B₂ g₂ (B₂ f₂ k₂) =
            (f₁ * g₁) ⊗ₜ[R] B₂ (B₂ f₂ g₂) k₂ := by
          rw [mul_comm g₁ f₁, ← TensorProduct.tmul_sub,
            sub_eq_iff_eq_add.mpr (hB₂.leibniz_bracket f₂ g₂ k₂)]
        have hc : B₁ f₁ g₁ ⊗ₜ[R] (f₂ * B₂ g₂ k₂) - B₁ g₁ f₁ ⊗ₜ[R] (g₂ * B₂ f₂ k₂) =
            B₁ f₁ g₁ ⊗ₜ[R] (f₂ * B₂ g₂ k₂ + B₂ f₂ k₂ * g₂) := by
          rw [hB₁.skew g₁ f₁, TensorProduct.neg_tmul, sub_neg_eq_add, mul_comm (B₂ f₂ k₂) g₂,
            TensorProduct.tmul_add]
        calc
          _ = (B₁ f₁ g₁ ⊗ₜ[R] (f₂ * B₂ g₂ k₂) - B₁ g₁ f₁ ⊗ₜ[R] (g₂ * B₂ f₂ k₂)) +
              ((f₁ * g₁) ⊗ₜ[R] B₂ f₂ (B₂ g₂ k₂) - (g₁ * f₁) ⊗ₜ[R] B₂ g₂ (B₂ f₂ k₂)) := by abel
          _ = _ := by rw [hc, hj, TensorProduct.tmul_add]

/-- Characteristic-free tensor product Poisson bracket theorem: for any `[CommRing R]` and Poisson
brackets `B₁` on `P₁` and `B₂` on `P₂`, `tensorPoisson B₁ B₂` is a Poisson bracket on
`P₁ ⊗[R] P₂`. -/
theorem IsPoissonBracket.tensorPoisson {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) :
    (LinearMap.tensorPoisson B₁ B₂).IsPoissonBracket := by
  rw [isPoissonBracket_iff]
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, tensorPoisson_leibniz_right hB₁ hB₂⟩
  · induction x using TensorProduct.inductionOn with
    | tmul f₁ f₂ => simp [hB₁.apply_self, hB₂.apply_self]
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [map_add, LinearMap.add_apply, ih₁, ih₂, zero_add, add_zero,
        tensorPoisson_skew hB₁ hB₂ x₁ x₂, add_neg_cancel]
  · have hc := Derivation.congr_fun (commutator_tensorHamDer hB₁ hB₂ x y) z
    change LinearMap.tensorPoisson B₁ B₂ x (LinearMap.tensorPoisson B₁ B₂ y z) -
        LinearMap.tensorPoisson B₁ B₂ y (LinearMap.tensorPoisson B₁ B₂ x z) =
      LinearMap.tensorPoisson B₁ B₂ (LinearMap.tensorPoisson B₁ B₂ x y) z at hc
    rw [tensorPoisson_skew hB₁ hB₂ z x, map_neg,
      tensorPoisson_skew hB₁ hB₂ z (LinearMap.tensorPoisson B₁ B₂ x y)]
    have h0 := sub_eq_zero.mpr hc
    abel_nf at h0 ⊢
    exact h0

/-- Left tensor factor inclusion `Algebra.TensorProduct.includeLeft` is a Poisson algebra morphism
for any bilinear map `B₁` and Poisson bracket `B₂`. -/
theorem isPoissonAlgHom_includeLeft (B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁)
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} (hB₂ : B₂.IsPoissonBracket) :
    IsPoissonAlgHom B₁ (tensorPoisson B₁ B₂)
      (Algebra.TensorProduct.includeLeft : P₁ →ₐ[R] P₁ ⊗[R] P₂) := by
  rw [isPoissonAlgHom_iff]; intro f₁ g₁; simp [hB₂.apply_self]

/-- Right tensor factor inclusion `Algebra.TensorProduct.includeRight` is a Poisson algebra
morphism for any Poisson bracket `B₁` and bilinear map `B₂`. -/
theorem isPoissonAlgHom_includeRight {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} (hB₁ : B₁.IsPoissonBracket)
    (B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂) :
    IsPoissonAlgHom B₂ (tensorPoisson B₁ B₂)
      (Algebra.TensorProduct.includeRight : P₂ →ₐ[R] P₁ ⊗[R] P₂) := by
  rw [isPoissonAlgHom_iff]; intro f₂ g₂; simp [hB₁.apply_self]

/-- Elements from opposite tensor factors Poisson-commute in `tensorPoisson B₁ B₂`. -/
theorem tensorPoisson_includeLeft_includeRight {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket)
    (f₁ : P₁) (g₂ : P₂) :
    tensorPoisson B₁ B₂
      ((Algebra.TensorProduct.includeLeft : P₁ →ₐ[R] P₁ ⊗[R] P₂) f₁)
      ((Algebra.TensorProduct.includeRight : P₂ →ₐ[R] P₁ ⊗[R] P₂) g₂) = 0 := by
  simp [hB₁.apply_one_right, hB₂.apply_one_left]

/-- Universal coproduct property of `(P₁ ⊗[R] P₂, tensorPoisson B₁ B₂)` in the category of
commutative Poisson `R`-algebras: `Algebra.TensorProduct.productMap φ₁ φ₂` is a Poisson algebra
morphism if and only if `φ₁` and `φ₂` are Poisson algebra morphisms whose images Poisson-commute
in `(Q, BQ)`. -/
theorem IsPoissonBracket.isPoissonAlgHom_productMap_iff {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁}
    {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {BQ : Q →ₗ[R] Q →ₗ[R] Q}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) (hBQ : BQ.IsPoissonBracket)
    {φ₁ : P₁ →ₐ[R] Q} {φ₂ : P₂ →ₐ[R] Q} :
    IsPoissonAlgHom (LinearMap.tensorPoisson B₁ B₂) BQ (Algebra.TensorProduct.productMap φ₁ φ₂) ↔
      IsPoissonAlgHom B₁ BQ φ₁ ∧ IsPoissonAlgHom B₂ BQ φ₂ ∧
        ∀ f₁ : P₁, ∀ g₂ : P₂, BQ (φ₁ f₁) (φ₂ g₂) = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, fun f₁ g₂ ↦ ?_⟩, fun ⟨h₁, h₂, hcomm⟩ ↦ ?_⟩
  · simpa only [Algebra.TensorProduct.productMap_left] using
      h.comp (isPoissonAlgHom_includeLeft B₁ hB₂)
  · simpa only [Algebra.TensorProduct.productMap_right] using
      h.comp (isPoissonAlgHom_includeRight hB₁ B₂)
  · have hfg := (isPoissonAlgHom_iff _ _ _).mp h
      ((Algebra.TensorProduct.includeLeft : P₁ →ₐ[R] P₁ ⊗[R] P₂) f₁)
      ((Algebra.TensorProduct.includeRight : P₂ →ₐ[R] P₁ ⊗[R] P₂) g₂)
    rw [tensorPoisson_includeLeft_includeRight hB₁ hB₂, map_zero,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.productMap_left_apply,
      Algebra.TensorProduct.productMap_right_apply] at hfg
    exact hfg.symm
  · rw [isPoissonAlgHom_iff]
    have h₁' := (isPoissonAlgHom_iff B₁ BQ φ₁).mp h₁
    have h₂' := (isPoissonAlgHom_iff B₂ BQ φ₂).mp h₂
    intro x y
    induction x using TensorProduct.inductionOn with
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | tmul f₁ f₂ =>
      induction y using TensorProduct.inductionOn with
      | add _ _ ihy₁ ihy₂ => simp only [map_add, ihy₁, ihy₂]
      | tmul g₁ g₂ =>
        have hc₂₁ : BQ (φ₂ f₂) (φ₁ g₁) = 0 := by rw [hBQ.skew, hcomm g₁ f₂, neg_zero]
        simp only [tensorPoisson_tmul, map_add, Algebra.TensorProduct.productMap_apply_tmul,
          map_mul, h₁' f₁ g₁, h₂' f₂ g₂, hBQ.leibniz_left, hBQ.leibniz_right,
          hcomm f₁ g₂, hc₂₁, zero_mul, mul_zero, add_zero, zero_add]; ring

end ProductsAndTensor

/-! ### `[Nontrivial R]` non-Casimir tensor-square witnesses -/

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Non-Casimir witness on the tensor square of the Heisenberg Lie-Poisson algebra: over
`[Nontrivial R]`, `includeLeft (ι X)` does not lie in the Poisson center and rescaling the tensor
Poisson bracket by `includeLeft (ι X)` violates the Jacobi identity. -/
theorem not_mem_center_and_not_isPoissonBracket_casimirScale :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
      SymmetricAlgebra.isPoissonBracket_liePoissonBracket
    let hBT := hB.tensorPoisson hB
    let z : H ⊗[R] H :=
      (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))
    z ∉ hBT.poissonCenter ∧
      ¬ (casimirScale z
          (tensorPoisson
            (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R))
            (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)))).IsPoissonBracket := by
  intro H hB hBT z
  let x : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
  let y : H := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)
  let φ₁ : TauCeti.heisenberg R →ₗ[R] R :=
    (LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 0 +
      LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 2) ∘ₗ
      (TauCeti.heisenbergEquivFun R).toLinearMap
  let φ₂ : TauCeti.heisenberg R →ₗ[R] R :=
    LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 2 ∘ₗ
      (TauCeti.heisenbergEquivFun R).toLinearMap
  let ψ₁ : H →ₐ[R] R := SymmetricAlgebra.lift φ₁
  let ψ₂ : H →ₐ[R] R := SymmetricAlgebra.lift φ₂
  refine ⟨fun hz ↦ ?_, fun hcs ↦ ?_⟩
  · have hxy := hBT.mem_poissonCenter_iff.mp hz (y ⊗ₜ[R] (1 : H))
    simp only [z, y, Algebra.TensorProduct.includeLeft_apply, tensorPoisson_tmul, hB.apply_self,
      mul_one, TensorProduct.tmul_zero, add_zero, SymmetricAlgebra.liePoissonBracket_ι_ι,
      TauCeti.lie_heisenbergX_heisenbergY] at hxy
    simpa [H, ψ₂, φ₂] using congrArg (Algebra.TensorProduct.productMap ψ₂ ψ₂) hxy
  · have hj := hcs.jacobi (y ⊗ₜ[R] (1 : H)) ((1 : H) ⊗ₜ[R] x) ((1 : H) ⊗ₜ[R] y)
    simp only [z, x, y, Algebra.TensorProduct.includeLeft_apply, casimirScale_apply,
      tensorPoisson_tmul, Algebra.TensorProduct.tmul_mul_tmul, hB.apply_one_left,
      hB.apply_one_right, TensorProduct.zero_tmul, TensorProduct.tmul_zero, mul_zero, map_zero,
      zero_add, add_zero, mul_one, one_mul] at hj
    rw [SymmetricAlgebra.liePoissonBracket_ι_ι, TauCeti.lie_heisenbergY_heisenbergX, map_neg,
      SymmetricAlgebra.liePoissonBracket_ι_ι, TauCeti.lie_heisenbergX_heisenbergY] at hj
    simpa [H, ψ₁, ψ₂, φ₁, φ₂] using congrArg (Algebra.TensorProduct.productMap ψ₁ ψ₂) hj

/-- Over `[Nontrivial R]`, rescaling the tensor square of the Heisenberg Lie-Poisson bracket by the
non-Casimir element `includeLeft (ι X)` explicitly violates the Jacobi identity. -/
theorem not_jacobi_casimirScale_heisenberg_tensor :
    let H := SymmetricAlgebra R (TauCeti.heisenberg R)
    let w : H ⊗[R] H :=
      (Algebra.TensorProduct.includeLeft : H →ₐ[R] H ⊗[R] H)
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R))
    let Bw := casimirScale w
      (tensorPoisson
        (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R))
        (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)))
    ∃ f g h : H ⊗[R] H, Bw f (Bw g h) + Bw g (Bw h f) + Bw h (Bw f g) ≠ 0 := by
  intro H w Bw; by_contra! hjac
  let hB : (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)).IsPoissonBracket :=
    SymmetricAlgebra.isPoissonBracket_liePoissonBracket
  have hBT := hB.tensorPoisson hB
  refine (not_mem_center_and_not_isPoissonBracket_casimirScale R).2 ?_
  rw [isPoissonBracket_iff]
  refine ⟨fun f ↦ by simp [hBT.apply_self], hjac, fun f g h ↦ ?_⟩
  simp only [casimirScale_apply, hBT.leibniz_right]; ring

end Witnesses

end LinearMap
