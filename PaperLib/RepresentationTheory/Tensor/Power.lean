module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Assoc
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
public import TauCeti.RepresentationTheory.Tensor.Power

/-!
# Indexed Tensor Equivalences, Functorial Tensor Powers, and Product Character Formulas

This module develops functorial indexed tensor products and tensor powers of linear representations,
together with their rank and character product formulas:

1. **Indexed tensor equivalences**: factorwise equivalences `Representation.Equiv.piTensorProduct`
   preserving identities, inverses, and compositions, together with canonical empty, subsingleton,
   reindexing, binary `Fin 2`, and initial-slot `Fin.cons` equivalences.
2. **Functorial tensor powers**: factorwise tensor-power maps and equivalences
   (`Representation.IntertwiningMap.tensorPower`, `Representation.Equiv.tensorPower`), bundled
   functors (`Rep.tensorPowerFunctor`, `FDRep.tensorPowerFunctor`), and canonical degree-`0`,
   degree-`1`, degree-`2`, and multiplicative-exponent (`d * e`) equivalences.
3. **Rank and character product formulas**: finite free rank multiplication
   `Representation.finrank_piTensorProduct_asModule`, finite-dimensional power dimension
   `FDRep.finrank_tensorPower`, and the indexed character product formula
   `Representation.char_piTensorProduct`.

## Main declarations

- `Representation.Equiv.piTensorProduct`, `Representation.piTensorProductIsEmptyEquiv`,
  `Representation.piTensorProductSubsingletonEquiv`, `Representation.piTensorProductReindexEquiv`,
  `Representation.piTensorProductFinTwoEquiv`, `Representation.piTensorProductFinConsEquiv`
- `Representation.IntertwiningMap.tensorPower`, `Representation.Equiv.tensorPower`,
  `Rep.tensorPowerFunctor`, `FDRep.tensorPowerFunctor`
- `Representation.tensorPowerZeroEquiv`, `Representation.tensorPowerOneEquiv`,
  `Representation.tensorPowerTwoEquiv`, `Representation.tensorPowerMulEquiv`
- `Representation.finrank_piTensorProduct_asModule`, `FDRep.finrank_tensorPower`,
  `Representation.char_piTensorProduct`

## References

* Hongfei Shu, Peng Zhao, Rui-Dong Zhu, Hao Zou, *A Difference Formula for Tensor-power
  Multiplicities*, arXiv:2512.07586 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

/-! ### Indexed tensor equivalences -/

namespace Representation

section PiTensorProduct

universe u v w w' x y z

variable {R : Type u} {G : Type v} {ι : Type w} {κ : Type w'}
  {M : ι → Type x} {N : ι → Type y} {P : ι → Type z}
  [CommSemiring R] [Monoid G]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
  {ρ : ∀ i, Representation R G (M i)}
  {τ : ∀ i, Representation R G (N i)}
  {υ : ∀ i, Representation R G (P i)}

/-- Factorwise equivalence between indexed tensor-product representations induced by a family of
equivariant equivalences `e : ∀ i, (ρ i).Equiv (τ i)`. -/
noncomputable def Equiv.piTensorProduct (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Representation.piTensorProduct ρ).Equiv (Representation.piTensorProduct τ) :=
  .mk (PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv) fun g ↦ by
    have hmap : (PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv).toLinearMap =
        (IntertwiningMap.piTensorProduct fun i ↦ (e i).toIntertwiningMap).toLinearMap :=
      (IntertwiningMap.piTensorProduct_toLinearMap _).symm
    rw [hmap]
    exact (IntertwiningMap.piTensorProduct fun i ↦ (e i).toIntertwiningMap).isIntertwining' g

/-- Underlying `R`-linear equivalence of `Representation.Equiv.piTensorProduct`. -/
@[simp]
theorem Equiv.piTensorProduct_toLinearEquiv (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Equiv.piTensorProduct e).toLinearEquiv =
      PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv :=
  rfl

/-- Underlying intertwining map of `Representation.Equiv.piTensorProduct`. -/
@[simp]
theorem Equiv.piTensorProduct_toIntertwiningMap (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Equiv.piTensorProduct e).toIntertwiningMap =
      IntertwiningMap.piTensorProduct fun i ↦ (e i).toIntertwiningMap :=
  IntertwiningMap.ext (IntertwiningMap.piTensorProduct_toLinearMap _).symm

/-- Underlying `R`-linear map of `Representation.Equiv.piTensorProduct`. -/
@[simp]
theorem Equiv.piTensorProduct_toLinearMap (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Equiv.piTensorProduct e).toLinearMap = PiTensorProduct.map fun i ↦ (e i).toLinearMap :=
  rfl

/-- Evaluation of `Representation.Equiv.piTensorProduct` on a pure tensor. -/
@[simp, grind =]
theorem Equiv.piTensorProduct_apply_tprod (e : ∀ i, (ρ i).Equiv (τ i)) (m : ∀ i, M i) :
    Equiv.piTensorProduct e (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ e i (m i) :=
  PiTensorProduct.congr_tprod (fun i ↦ (e i).toLinearEquiv) m

/-- Evaluation of the inverse of `Representation.Equiv.piTensorProduct` on a pure tensor. -/
@[simp, grind =]
theorem Equiv.piTensorProduct_symm_apply_tprod (e : ∀ i, (ρ i).Equiv (τ i)) (n : ∀ i, N i) :
    (Equiv.piTensorProduct e).symm (PiTensorProduct.tprod R n) =
      PiTensorProduct.tprod R fun i ↦ (e i).symm (n i) :=
  PiTensorProduct.congr_symm_tprod (fun i ↦ (e i).toLinearEquiv) n

/-- `Representation.Equiv.piTensorProduct` preserves the identity equivalence. -/
@[simp]
theorem Equiv.piTensorProduct_refl :
    Equiv.piTensorProduct (fun i ↦ Equiv.refl (ρ i)) =
      Equiv.refl (Representation.piTensorProduct ρ) :=
  Equiv.toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective PiTensorProduct.map_id

/-- `Representation.Equiv.piTensorProduct` commutes with inverses. -/
@[simp]
theorem Equiv.piTensorProduct_symm (e : ∀ i, (ρ i).Equiv (τ i)) :
    Equiv.piTensorProduct (fun i ↦ (e i).symm) = (Equiv.piTensorProduct e).symm :=
  Equiv.toLinearEquiv_injective rfl

/-- `Representation.Equiv.piTensorProduct` preserves composition of representation equivalences. -/
@[simp]
theorem Equiv.piTensorProduct_trans (e : ∀ i, (ρ i).Equiv (τ i))
    (f : ∀ i, (τ i).Equiv (υ i)) :
    Equiv.piTensorProduct (fun i ↦ (e i).trans (f i)) =
      (Equiv.piTensorProduct e).trans (Equiv.piTensorProduct f) :=
  Equiv.toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective <|
    PiTensorProduct.map_comp _ _

/-- Over an empty index type `ι`, `piTensorProduct ρ` is canonically equivalent to the trivial
representation on `R` via `PiTensorProduct.isEmptyEquiv ι`. -/
noncomputable def piTensorProductIsEmptyEquiv [IsEmpty ι]
    (ρ : ∀ i, Representation R G (M i)) :
    (piTensorProduct ρ).Equiv (trivial R G R) :=
  .mk (PiTensorProduct.isEmptyEquiv ι) fun g ↦ by
    rw [piTensorProduct_apply, TauCeti.PiTensorProduct.map_of_isEmpty]
    ext x
    simp

/-- Underlying `R`-linear equivalence of `Representation.piTensorProductIsEmptyEquiv`. -/
@[simp]
theorem piTensorProductIsEmptyEquiv_toLinearEquiv [IsEmpty ι]
    (ρ : ∀ i, Representation R G (M i)) :
    (piTensorProductIsEmptyEquiv ρ).toLinearEquiv = PiTensorProduct.isEmptyEquiv ι :=
  rfl

/-- Evaluation of `Representation.piTensorProductIsEmptyEquiv` on a pure tensor. -/
@[simp, grind =]
theorem piTensorProductIsEmptyEquiv_apply_tprod [IsEmpty ι]
    (ρ : ∀ i, Representation R G (M i)) (m : ∀ i, M i) :
    piTensorProductIsEmptyEquiv ρ (PiTensorProduct.tprod R m) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod ι m

/-- Evaluation of the inverse of `Representation.piTensorProductIsEmptyEquiv` on a scalar. -/
@[simp, grind =]
theorem piTensorProductIsEmptyEquiv_symm_apply [IsEmpty ι]
    (ρ : ∀ i, Representation R G (M i)) (r : R) :
    (piTensorProductIsEmptyEquiv ρ).symm r = r • PiTensorProduct.tprod R isEmptyElim :=
  PiTensorProduct.isEmptyEquiv_symm_apply ι r

/-- Over a subsingleton index type `ι` containing `i₀ : ι`, `piTensorProduct ρ` is canonically
equivalent to `ρ i₀` via `PiTensorProduct.subsingletonEquiv i₀`. -/
noncomputable def piTensorProductSubsingletonEquiv [Subsingleton ι]
    (ρ : ∀ i, Representation R G (M i)) (i₀ : ι) :
    (piTensorProduct ρ).Equiv (ρ i₀) :=
  .mk (PiTensorProduct.subsingletonEquiv i₀) fun g ↦ by
    ext m
    simp

/-- Underlying `R`-linear equivalence of `Representation.piTensorProductSubsingletonEquiv`. -/
@[simp]
theorem piTensorProductSubsingletonEquiv_toLinearEquiv [Subsingleton ι]
    (ρ : ∀ i, Representation R G (M i)) (i₀ : ι) :
    (piTensorProductSubsingletonEquiv ρ i₀).toLinearEquiv =
      PiTensorProduct.subsingletonEquiv i₀ :=
  rfl

/-- Evaluation of `Representation.piTensorProductSubsingletonEquiv` on a pure tensor. -/
@[simp, grind =]
theorem piTensorProductSubsingletonEquiv_apply_tprod [Subsingleton ι]
    (ρ : ∀ i, Representation R G (M i)) (i₀ : ι) (m : ∀ i, M i) :
    piTensorProductSubsingletonEquiv ρ i₀ (PiTensorProduct.tprod R m) = m i₀ :=
  PiTensorProduct.subsingletonEquiv_apply_tprod i₀ m

/-- Evaluation of the inverse of `Representation.piTensorProductSubsingletonEquiv`. -/
@[simp, grind =]
theorem piTensorProductSubsingletonEquiv_symm_apply [Subsingleton ι] [DecidableEq ι]
    (ρ : ∀ i, Representation R G (M i)) (i₀ : ι) (x : M i₀) :
    (piTensorProductSubsingletonEquiv ρ i₀).symm x =
      PiTensorProduct.tprod R (fun i ↦ Function.update (0 : ∀ j, M j) i₀ x i) := by
  apply (piTensorProductSubsingletonEquiv ρ i₀).injective
  change piTensorProductSubsingletonEquiv ρ i₀ _ = piTensorProductSubsingletonEquiv ρ i₀ _
  rw [Equiv.apply_symm_apply, piTensorProductSubsingletonEquiv_apply_tprod, Function.update_self]

/-- Reindexing an indexed tensor-product representation along `α : ι ≃ κ` defines a canonical
equivariant equivalence `(piTensorProduct fun i ↦ ρ (α i)).Equiv (piTensorProduct ρ)`. -/
noncomputable def piTensorProductReindexEquiv {M' : κ → Type x}
    [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]
    (ρ : ∀ j, Representation R G (M' j)) (α : ι ≃ κ) :
    (piTensorProduct fun i ↦ ρ (α i)).Equiv (piTensorProduct ρ) :=
  .mk (PiTensorProduct.reindex R M' α.symm).symm fun g ↦ by
    simp only [piTensorProduct_apply]
    exact (PiTensorProduct.map_comp_reindex_symm (fun j ↦ ρ j g) α.symm).symm

/-- Underlying `R`-linear equivalence of `Representation.piTensorProductReindexEquiv`. -/
@[simp]
theorem piTensorProductReindexEquiv_toLinearEquiv {M' : κ → Type x}
    [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]
    (ρ : ∀ j, Representation R G (M' j)) (α : ι ≃ κ) :
    (piTensorProductReindexEquiv ρ α).toLinearEquiv =
      (PiTensorProduct.reindex R M' α.symm).symm :=
  rfl

/-- Evaluation of `Representation.piTensorProductReindexEquiv` on a reindexed pure tensor. -/
theorem piTensorProductReindexEquiv_apply_tprod {M' : κ → Type x}
    [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]
    (ρ : ∀ j, Representation R G (M' j)) (α : ι ≃ κ) (f : ∀ j, M' j) :
    piTensorProductReindexEquiv ρ α (PiTensorProduct.tprod R fun i ↦ f (α i)) =
      PiTensorProduct.tprod R f :=
  PiTensorProduct.reindex_symm_symm_tprod α f

/-- Evaluation of the inverse of `Representation.piTensorProductReindexEquiv` on a pure tensor. -/
@[simp, grind =]
theorem piTensorProductReindexEquiv_symm_apply_tprod {M' : κ → Type x}
    [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]
    (ρ : ∀ j, Representation R G (M' j)) (α : ι ≃ κ) (f : ∀ j, M' j) :
    (piTensorProductReindexEquiv ρ α).symm (PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R fun i ↦ f (α i) :=
  PiTensorProduct.reindex_tprod α.symm f

/-- Canonical equivariant equivalence identifying a `Fin 2`-indexed tensor-product representation
`piTensorProduct ρ` with `(ρ 0).tprod (ρ 1)` via `PiTensorProduct.finTwoEquiv`. -/
noncomputable def piTensorProductFinTwoEquiv {M₂ : Fin 2 → Type x}
    [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (ρ : ∀ i : Fin 2, Representation R G (M₂ i)) :
    (piTensorProduct ρ).Equiv ((ρ 0).tprod (ρ 1)) :=
  .mk (PiTensorProduct.finTwoEquiv R M₂) fun g ↦
    LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, piTensorProduct_apply,
          tprod_apply]
      exact PiTensorProduct.finTwoEquiv_map_apply (fun i ↦ ρ i g) z

/-- Underlying `R`-linear equivalence of `Representation.piTensorProductFinTwoEquiv`. -/
@[simp]
theorem piTensorProductFinTwoEquiv_toLinearEquiv {M₂ : Fin 2 → Type x}
    [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (ρ : ∀ i : Fin 2, Representation R G (M₂ i)) :
    (piTensorProductFinTwoEquiv ρ).toLinearEquiv = PiTensorProduct.finTwoEquiv R M₂ :=
  rfl

/-- Evaluation of `Representation.piTensorProductFinTwoEquiv` on a pure `Fin 2` tensor. -/
@[simp, grind =]
theorem piTensorProductFinTwoEquiv_apply_tprod {M₂ : Fin 2 → Type x}
    [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (ρ : ∀ i : Fin 2, Representation R G (M₂ i)) (m : ∀ i : Fin 2, M₂ i) :
    piTensorProductFinTwoEquiv ρ (PiTensorProduct.tprod R m) = m 0 ⊗ₜ[R] m 1 :=
  PiTensorProduct.finTwoEquiv_tprod m

/-- Evaluation of the inverse of `Representation.piTensorProductFinTwoEquiv` on a pure binary
tensor. -/
@[simp, grind =]
theorem piTensorProductFinTwoEquiv_symm_apply_tmul {M₂ : Fin 2 → Type x}
    [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (ρ : ∀ i : Fin 2, Representation R G (M₂ i)) (x₀ : M₂ 0) (x₁ : M₂ 1) :
    (piTensorProductFinTwoEquiv ρ).symm (x₀ ⊗ₜ[R] x₁) =
      ⨂ₜ[R] i, Fin.cases x₀ (Fin.cases x₁ finZeroElim) i :=
  PiTensorProduct.finTwoEquiv_symm_tmul x₀ x₁

/-- Canonical equivariant equivalence splitting off slot `0 : Fin (n + 1)` of a
`Fin (n + 1)`-indexed tensor-product representation via `PiTensorProduct.finConsEquiv`. -/
noncomputable def piTensorProductFinConsEquiv {n : ℕ} {M' : Fin (n + 1) → Type x}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (ρ : ∀ i : Fin (n + 1), Representation R G (M' i)) :
    ((ρ 0).tprod (piTensorProduct fun i : Fin n ↦ ρ i.succ)).Equiv (piTensorProduct ρ) :=
  .mk (PiTensorProduct.finConsEquiv R M') fun g ↦ by
    refine TensorProduct.ext (LinearMap.ext fun x₀ ↦ PiTensorProduct.ext <|
      MultilinearMap.ext fun m ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tprod_apply,
      TensorProduct.map_tmul, piTensorProduct_apply_tprod, PiTensorProduct.finConsEquiv_tmul]
    congr 1
    ext i
    exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Underlying `R`-linear equivalence of `Representation.piTensorProductFinConsEquiv`. -/
@[simp]
theorem piTensorProductFinConsEquiv_toLinearEquiv {n : ℕ} {M' : Fin (n + 1) → Type x}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (ρ : ∀ i : Fin (n + 1), Representation R G (M' i)) :
    (piTensorProductFinConsEquiv ρ).toLinearEquiv = PiTensorProduct.finConsEquiv R M' :=
  rfl

/-- Evaluation of `Representation.piTensorProductFinConsEquiv` on a pure tensor of a head element
and a tail pure tensor. -/
@[simp, grind =]
theorem piTensorProductFinConsEquiv_apply_tmul {n : ℕ} {M' : Fin (n + 1) → Type x}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (ρ : ∀ i : Fin (n + 1), Representation R G (M' i))
    (x₀ : M' 0) (m : ∀ i : Fin n, M' i.succ) :
    piTensorProductFinConsEquiv ρ (x₀ ⊗ₜ[R] PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R (Fin.cons x₀ m) :=
  PiTensorProduct.finConsEquiv_tmul R M' x₀ m

/-- Evaluation of the inverse of `Representation.piTensorProductFinConsEquiv` on a pure tensor. -/
@[simp, grind =]
theorem piTensorProductFinConsEquiv_symm_apply_tprod {n : ℕ} {M' : Fin (n + 1) → Type x}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (ρ : ∀ i : Fin (n + 1), Representation R G (M' i)) (m : ∀ i, M' i) :
    (piTensorProductFinConsEquiv ρ).symm (PiTensorProduct.tprod R m) =
      m 0 ⊗ₜ[R] PiTensorProduct.tprod R (Fin.tail m) :=
  PiTensorProduct.finConsEquiv_symm_tprod R M' m

end PiTensorProduct

/-! ### Functorial tensor powers -/

section TensorPowerFunctoriality

universe u v w x y

variable {R : Type u} {G : Type v} {M : Type w} {N : Type x} {P : Type y}
  [CommSemiring R] [Monoid G]
  [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]
  {ρ : Representation R G M} {σ : Representation R G N} {τ : Representation R G P}

/-- An intertwining map `f : ρ.IntertwiningMap σ` induces an intertwining map `f.tensorPower d`
between the `d`-th tensor-power representations, acting factorwise on pure tensors. -/
noncomputable def IntertwiningMap.tensorPower (f : ρ.IntertwiningMap σ) (d : ℕ) :
    (ρ.tensorPower d).IntertwiningMap (σ.tensorPower d) where
  toLinearMap := PiTensorProduct.map fun _ : Fin d ↦ f.toLinearMap
  isIntertwining' g := by
    ext m
    simp [tensorPower_apply, f.isIntertwining]

/-- Underlying `R`-linear map of `Representation.IntertwiningMap.tensorPower`. -/
@[simp]
theorem IntertwiningMap.tensorPower_toLinearMap (f : ρ.IntertwiningMap σ) (d : ℕ) :
    (f.tensorPower d).toLinearMap = PiTensorProduct.map fun _ : Fin d ↦ f.toLinearMap :=
  rfl

/-- Evaluation of `Representation.IntertwiningMap.tensorPower` on a pure tensor. -/
@[simp, grind =]
theorem IntertwiningMap.tensorPower_apply_tprod (f : ρ.IntertwiningMap σ) (d : ℕ)
    (m : Fin d → M) :
    f.tensorPower d (PiTensorProduct.tprod R m) = PiTensorProduct.tprod R fun i ↦ f (m i) :=
  PiTensorProduct.map_tprod _ m

/-- `Representation.IntertwiningMap.tensorPower` preserves the identity intertwining map. -/
@[simp]
theorem IntertwiningMap.tensorPower_id (d : ℕ) :
    (IntertwiningMap.id ρ).tensorPower d = IntertwiningMap.id (ρ.tensorPower d) :=
  IntertwiningMap.ext PiTensorProduct.map_id

/-- `Representation.IntertwiningMap.tensorPower` preserves composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.tensorPower_comp (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ)
    (d : ℕ) :
    (g.comp f).tensorPower d = (g.tensorPower d).comp (f.tensorPower d) :=
  IntertwiningMap.ext (PiTensorProduct.map_comp _ _)

/-- An equivalence of representations `e : ρ.Equiv σ` induces an equivalence `e.tensorPower d`
between the `d`-th tensor-power representations, acting factorwise on pure tensors. -/
noncomputable def Equiv.tensorPower (e : ρ.Equiv σ) (d : ℕ) :
    (ρ.tensorPower d).Equiv (σ.tensorPower d) :=
  .mk (PiTensorProduct.congr fun _ : Fin d ↦ e.toLinearEquiv)
    (e.toIntertwiningMap.tensorPower d).isIntertwining'

/-- Underlying `R`-linear equivalence of `Representation.Equiv.tensorPower`. -/
@[simp]
theorem Equiv.tensorPower_toLinearEquiv (e : ρ.Equiv σ) (d : ℕ) :
    (e.tensorPower d).toLinearEquiv = PiTensorProduct.congr fun _ : Fin d ↦ e.toLinearEquiv :=
  rfl

/-- Underlying intertwining map of `Representation.Equiv.tensorPower`. -/
@[simp]
theorem Equiv.tensorPower_toIntertwiningMap (e : ρ.Equiv σ) (d : ℕ) :
    (e.tensorPower d).toIntertwiningMap = e.toIntertwiningMap.tensorPower d :=
  rfl

/-- Underlying `R`-linear map of `Representation.Equiv.tensorPower`. -/
@[simp]
theorem Equiv.tensorPower_toLinearMap (e : ρ.Equiv σ) (d : ℕ) :
    (e.tensorPower d).toLinearMap = PiTensorProduct.map fun _ : Fin d ↦ e.toLinearMap :=
  rfl

/-- Evaluation of `Representation.Equiv.tensorPower` on a pure tensor. -/
@[simp, grind =]
theorem Equiv.tensorPower_apply_tprod (e : ρ.Equiv σ) (d : ℕ) (m : Fin d → M) :
    e.tensorPower d (PiTensorProduct.tprod R m) = PiTensorProduct.tprod R fun i ↦ e (m i) :=
  PiTensorProduct.congr_tprod (fun _ : Fin d ↦ e.toLinearEquiv) m

/-- Evaluation of the inverse of `Representation.Equiv.tensorPower` on a pure tensor. -/
@[simp, grind =]
theorem Equiv.tensorPower_symm_apply_tprod (e : ρ.Equiv σ) (d : ℕ) (n : Fin d → N) :
    (e.tensorPower d).symm (PiTensorProduct.tprod R n) =
      PiTensorProduct.tprod R fun i ↦ e.symm (n i) :=
  PiTensorProduct.congr_symm_tprod (fun _ : Fin d ↦ e.toLinearEquiv) n

/-- `Representation.Equiv.tensorPower` preserves the identity equivalence. -/
@[simp]
theorem Equiv.tensorPower_refl (d : ℕ) :
    (Equiv.refl ρ).tensorPower d = Equiv.refl (ρ.tensorPower d) :=
  Equiv.toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective PiTensorProduct.map_id

/-- `Representation.Equiv.tensorPower` commutes with inverses. -/
@[simp]
theorem Equiv.tensorPower_symm (e : ρ.Equiv σ) (d : ℕ) :
    e.symm.tensorPower d = (e.tensorPower d).symm :=
  Equiv.toLinearEquiv_injective rfl

/-- `Representation.Equiv.tensorPower` preserves composition of representation equivalences. -/
@[simp]
theorem Equiv.tensorPower_trans (e : ρ.Equiv σ) (f : σ.Equiv τ) (d : ℕ) :
    (e.trans f).tensorPower d = (e.tensorPower d).trans (f.tensorPower d) :=
  Equiv.toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective <|
    PiTensorProduct.map_comp _ _

/-- Canonical equivariant equivalence between the `0`-th tensor power `ρ.tensorPower 0` and the
trivial representation on `R`. -/
noncomputable def tensorPowerZeroEquiv (ρ : Representation R G M) :
    (ρ.tensorPower 0).Equiv (trivial R G R) :=
  .mk (PiTensorProduct.isEmptyEquiv (Fin 0)) fun g ↦ by
    rw [tensorPower_zero_apply]
    ext x
    simp

/-- Underlying `R`-linear equivalence of `Representation.tensorPowerZeroEquiv`. -/
@[simp]
theorem tensorPowerZeroEquiv_toLinearEquiv (ρ : Representation R G M) :
    ρ.tensorPowerZeroEquiv.toLinearEquiv = PiTensorProduct.isEmptyEquiv (Fin 0) :=
  rfl

/-- Evaluation of `Representation.tensorPowerZeroEquiv` on a pure empty tensor. -/
@[simp, grind =]
theorem tensorPowerZeroEquiv_apply_tprod (ρ : Representation R G M) (m : Fin 0 → M) :
    ρ.tensorPowerZeroEquiv (PiTensorProduct.tprod R m) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) m

/-- Evaluation of the inverse of `Representation.tensorPowerZeroEquiv` on a scalar. -/
@[simp, grind =]
theorem tensorPowerZeroEquiv_symm_apply (ρ : Representation R G M) (r : R) :
    ρ.tensorPowerZeroEquiv.symm r = r • PiTensorProduct.tprod R isEmptyElim :=
  PiTensorProduct.isEmptyEquiv_symm_apply (Fin 0) r

/-- Canonical equivariant equivalence between the `1`-st tensor power `ρ.tensorPower 1` and `ρ`
via `TauCeti.TensorPower.oneEquiv`. -/
noncomputable def tensorPowerOneEquiv (ρ : Representation R G M) :
    (ρ.tensorPower 1).Equiv ρ :=
  .mk (TauCeti.TensorPower.oneEquiv R M) fun g ↦ by
    ext m
    simp

/-- Underlying `R`-linear equivalence of `Representation.tensorPowerOneEquiv`. -/
@[simp]
theorem tensorPowerOneEquiv_toLinearEquiv (ρ : Representation R G M) :
    ρ.tensorPowerOneEquiv.toLinearEquiv = TauCeti.TensorPower.oneEquiv R M :=
  rfl

/-- Evaluation of `Representation.tensorPowerOneEquiv` on a pure `Fin 1` tensor. -/
@[simp, grind =]
theorem tensorPowerOneEquiv_apply_tprod (ρ : Representation R G M) (m : Fin 1 → M) :
    ρ.tensorPowerOneEquiv (PiTensorProduct.tprod R m) = m 0 :=
  TauCeti.TensorPower.oneEquiv_tprod R M m

/-- Evaluation of the inverse of `Representation.tensorPowerOneEquiv`. -/
@[simp, grind =]
theorem tensorPowerOneEquiv_symm_apply (ρ : Representation R G M) (x : M) :
    ρ.tensorPowerOneEquiv.symm x = PiTensorProduct.tprod R (fun _ ↦ x) :=
  TauCeti.TensorPower.oneEquiv_symm_apply R M x

/-- Canonical equivariant equivalence between the `2`-nd tensor power `ρ.tensorPower 2` and the
binary tensor square `ρ.tprod ρ`. -/
noncomputable def tensorPowerTwoEquiv (ρ : Representation R G M) :
    (ρ.tensorPower 2).Equiv (ρ.tprod ρ) :=
  .mk (PiTensorProduct.finTwoEquiv R fun _ : Fin 2 ↦ M) fun g ↦
    LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorPower_apply, tprod_apply]
      exact PiTensorProduct.finTwoEquiv_map_apply (fun _ ↦ ρ g) z

/-- Underlying `R`-linear equivalence of `Representation.tensorPowerTwoEquiv`. -/
@[simp]
theorem tensorPowerTwoEquiv_toLinearEquiv (ρ : Representation R G M) :
    ρ.tensorPowerTwoEquiv.toLinearEquiv = PiTensorProduct.finTwoEquiv R (fun _ : Fin 2 ↦ M) :=
  rfl

/-- Evaluation of `Representation.tensorPowerTwoEquiv` on a pure `Fin 2` tensor. -/
@[simp, grind =]
theorem tensorPowerTwoEquiv_apply_tprod (ρ : Representation R G M) (m : Fin 2 → M) :
    ρ.tensorPowerTwoEquiv (PiTensorProduct.tprod R m) = m 0 ⊗ₜ[R] m 1 :=
  PiTensorProduct.finTwoEquiv_tprod m

/-- Evaluation of the inverse of `Representation.tensorPowerTwoEquiv` on a pure binary tensor. -/
@[simp, grind =]
theorem tensorPowerTwoEquiv_symm_apply_tmul (ρ : Representation R G M) (x y : M) :
    ρ.tensorPowerTwoEquiv.symm (x ⊗ₜ[R] y) =
      ⨂ₜ[R] i, Fin.cases x (Fin.cases y finZeroElim) i := by
  apply ρ.tensorPowerTwoEquiv.injective
  change ρ.tensorPowerTwoEquiv _ = ρ.tensorPowerTwoEquiv _
  rw [Equiv.apply_symm_apply, tensorPowerTwoEquiv_apply_tprod]
  rfl

/-- Canonical equivariant equivalence
`((ρ.tensorPower d).tensorPower e).Equiv (ρ.tensorPower (d * e))` flattening an iterated tensor
power via `PiTensorProduct.prodEquiv` and `finProdFinEquiv.trans (finCongr (Nat.mul_comm e d))`. -/
noncomputable def tensorPowerMulEquiv (ρ : Representation R G M) (d e : ℕ) :
    ((ρ.tensorPower d).tensorPower e).Equiv (ρ.tensorPower (d * e)) :=
  let α : Fin e × Fin d ≃ Fin (d * e) := finProdFinEquiv.trans (finCongr (Nat.mul_comm e d))
  .mk (PiTensorProduct.prodEquiv.trans (PiTensorProduct.reindex R (fun _ ↦ M) α)) fun g ↦ by
    apply PiTensorProduct.ext_sigma_tprod
    intro m
    simp [tensorPower_apply]

/-- Underlying `R`-linear equivalence of `Representation.tensorPowerMulEquiv`. -/
@[simp]
theorem tensorPowerMulEquiv_toLinearEquiv (ρ : Representation R G M) (d e : ℕ) :
    (ρ.tensorPowerMulEquiv d e).toLinearEquiv =
      PiTensorProduct.prodEquiv.trans
        (PiTensorProduct.reindex R (fun _ ↦ M)
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm e d)))) :=
  rfl

/-- Evaluation of `Representation.tensorPowerMulEquiv` on a nested pure tensor. -/
theorem tensorPowerMulEquiv_apply_tprod (ρ : Representation R G M) (d e : ℕ)
    (m : Fin e → Fin d → M) :
    ρ.tensorPowerMulEquiv d e (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R (m i)) =
      PiTensorProduct.tprod R fun k : Fin (d * e) ↦
        m (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm d e) k)).1
          (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm d e) k)).2 := by
  simp [tensorPowerMulEquiv]

/-- Evaluation of the inverse of `Representation.tensorPowerMulEquiv` on a pure tensor. -/
@[simp, grind =]
theorem tensorPowerMulEquiv_symm_apply_tprod (ρ : Representation R G M) (d e : ℕ)
    (f : Fin (d * e) → M) :
    (ρ.tensorPowerMulEquiv d e).symm (PiTensorProduct.tprod R f) =
      PiTensorProduct.tprod R fun i : Fin e ↦
        PiTensorProduct.tprod R fun j : Fin d ↦
          f (Fin.cast (Nat.mul_comm e d) (finProdFinEquiv (i, j))) := by
  apply (ρ.tensorPowerMulEquiv d e).injective
  change ρ.tensorPowerMulEquiv d e _ = ρ.tensorPowerMulEquiv d e _
  rw [Equiv.apply_symm_apply, tensorPowerMulEquiv_apply_tprod]
  congr 1
  ext k
  have hk : Fin.cast (Nat.mul_comm e d)
      (finProdFinEquiv (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm d e) k))) = k := by
    rw [_root_.Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
  exact (congrArg f hk).symm

end TensorPowerFunctoriality

end Representation

namespace Rep

universe u v w

variable {R : Type u} {G : Type v} [CommRing R] [Monoid G]

/-- The `d`-th tensor-power functor `Rep.{w} R G ⥤ Rep.{max u w} R G` sending a bundled
representation `A` to `Rep.of (A.ρ.tensorPower d)` and a morphism `f` to `f.hom.tensorPower d`. -/
noncomputable def tensorPowerFunctor (d : ℕ) : Rep.{w} R G ⥤ Rep.{max u w} R G where
  obj A := Rep.of (A.ρ.tensorPower d)
  map f := Rep.ofHom (f.hom.tensorPower d)
  map_id _ := Rep.hom_ext (Representation.IntertwiningMap.tensorPower_id d)
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.tensorPower_comp g.hom f.hom d)

/-- Object action of `Rep.tensorPowerFunctor`. -/
@[simp]
theorem tensorPowerFunctor_obj (d : ℕ) (A : Rep.{w} R G) :
    (tensorPowerFunctor d).obj A = Rep.of (A.ρ.tensorPower d) :=
  rfl

/-- Morphism action of `Rep.tensorPowerFunctor`. -/
@[simp]
theorem tensorPowerFunctor_map (d : ℕ) {A B : Rep.{w} R G} (f : A ⟶ B) :
    ((tensorPowerFunctor d).map f).hom = f.hom.tensorPower d :=
  rfl

end Rep

namespace FDRep

universe u v

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- The `d`-th tensor-power endofunctor `FDRep k G ⥤ FDRep k G` sending `V` to
`FDRep.of (Representation.tensorPower V.ρ d)` and acting factorwise on morphisms. -/
noncomputable def tensorPowerFunctor (d : ℕ) : FDRep k G ⥤ FDRep k G where
  obj V := FDRep.of (Representation.tensorPower V.ρ d)
  map f :=
    { hom := FGModuleCat.ofHom
        ((Representation.IntertwiningMap.mk f.hom.hom.hom
          (FDRep.hom_hom_hom_comm f)).tensorPower d).toLinearMap
      comm := fun g ↦ FGModuleCat.hom_ext
        (((Representation.IntertwiningMap.mk f.hom.hom.hom
          (FDRep.hom_hom_hom_comm f)).tensorPower d).isIntertwining' g) }
  map_id _ := Action.Hom.ext (FGModuleCat.hom_ext PiTensorProduct.map_id)
  map_comp _ _ := Action.Hom.ext (FGModuleCat.hom_ext (PiTensorProduct.map_comp _ _))

/-- Object action of `FDRep.tensorPowerFunctor`. -/
@[simp]
theorem tensorPowerFunctor_obj (d : ℕ) (V : FDRep k G) :
    (tensorPowerFunctor d).obj V = V.tensorPower d :=
  (FDRep.tensorPower_def V d).symm

/-- Action of `FDRep.tensorPowerFunctor` on a morphism evaluated at a pure tensor. -/
theorem tensorPowerFunctor_map_apply_tprod (d : ℕ) {V W : FDRep k G} (f : V ⟶ W)
    (m : Fin d → V) :
    ((tensorPowerFunctor d).map f).hom.hom.hom (PiTensorProduct.tprod k m) =
      PiTensorProduct.tprod k fun i ↦ f.hom.hom.hom (m i) :=
  PiTensorProduct.map_tprod _ m

/-- Over a field `k`, the dimension of the `d`-th tensor power `V.tensorPower d` of any
`V : FDRep k G` equals `(Module.finrank k V) ^ d`. -/
theorem finrank_tensorPower (V : FDRep k G) (d : ℕ) :
    Module.finrank k (V.tensorPower d) = Module.finrank k V ^ d := by
  rw [FDRep.tensorPower_def]
  change Module.finrank k (⨂[k]^d V) = Module.finrank k V ^ d
  rw [PiTensorProduct.finrank_piTensorProduct]
  simp

end FDRep

/-! ### Rank and character product formulas for indexed tensor products -/

namespace Representation

section RankAndCharacter

universe u v w x

/-- Over a commutative semiring `R` satisfying `StrongRankCondition` and a finite index type `ι`,
the `R`-rank of `(piTensorProduct ρ).asModule` for representations on finite free `R`-modules
equals `∏ i, Module.finrank R (M i)`. -/
theorem finrank_piTensorProduct_asModule {R : Type u} {G : Type v} {ι : Type w} {M : ι → Type x}
    [CommSemiring R] [StrongRankCondition R] [Monoid G] [Fintype ι]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (ρ : ∀ i, Representation R G (M i)) :
    Module.finrank R (piTensorProduct ρ).asModule = ∏ i, Module.finrank R (M i) := by
  rw [(piTensorProduct ρ).asModuleEquiv.finrank_eq, PiTensorProduct.finrank_piTensorProduct]

private theorem char_piTensorProduct_fin {k : Type u} {G : Type v} [Field k] [Monoid G] :
    ∀ (n : ℕ) {M : Fin n → Type x} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
      [∀ i, FiniteDimensional k (M i)] (ρ : ∀ i, Representation k G (M i)) (g : G),
      (piTensorProduct ρ).character g = ∏ i, (ρ i).character g
  | 0, M, _, _, _, ρ, g => by
      rw [congrFun (char_iso (piTensorProductIsEmptyEquiv ρ)) g, char_trivial,
        Module.finrank_self, Nat.cast_one, Fin.prod_univ_zero]
  | n + 1, M, _, _, _, ρ, g => by
      rw [← congrFun (char_iso (piTensorProductFinConsEquiv ρ)) g, char_tensor, Pi.mul_apply,
        char_piTensorProduct_fin n (fun i : Fin n ↦ ρ i.succ) g, Fin.prod_univ_succ]

/-- Over a field `k` and a finite index type `ι`, the character of the indexed tensor-product
representation `Representation.piTensorProduct ρ` on finite-dimensional `k`-vector spaces equals
the pointwise product `∏ i, (ρ i).character g` of the factor characters. -/
@[simp, grind =]
theorem char_piTensorProduct {k : Type u} {G : Type v} {ι : Type w} {M : ι → Type x}
    [Field k] [Monoid G] [Fintype ι]
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)]
    (ρ : ∀ i, Representation k G (M i)) (g : G) :
    (piTensorProduct ρ).character g = ∏ i, (ρ i).character g := by
  let α : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← congrFun (char_iso (piTensorProductReindexEquiv ρ α)) g,
    char_piTensorProduct_fin (Fintype.card ι) (fun i ↦ ρ (α i)) g]
  exact Equiv.prod_comp α fun j ↦ (ρ j).character g

end RankAndCharacter

end Representation
