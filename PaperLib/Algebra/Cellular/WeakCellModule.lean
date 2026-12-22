module

public import PaperLib.Algebra.Cellular.WeakBasis
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FinCases

/-!
# Cell Modules, Tensor Layer Spans, Radical Ranks, and Characteristic-Two Examples

For an `Algebra.WeakCellularBasis` of an associative $R$-algebra $A$ over a preorder $\Lambda$,
each cell $\mu \in \Lambda$ carries a free left cell module $W(\mu)$, an opposite right cell module
$i(W(\mu))$, a symmetric contravariant bilinear form $\varphi_\mu$, and an $A$-invariant cell
radical $\mathrm{rad}(\varphi_\mu) \subseteq W(\mu)$.

This module develops the cell-module calculus and field-level rank formulas for
`Algebra.WeakCellularBasis`:

1. **Left and opposite cell modules and tensor-product cell layers**
   (`CellModule`, `OpCellModule`, `cellLayerSpan`, `cellLayerEquivTensor`): canonical $R$-bases
   `cellBasis` and `opCellBasis`, scalar-tower instances, and the $R$-linear isomorphism
   $W(\mu) \otimes_R i(W(\mu)) \simeq_R \mathrm{span}_R\{C_{s,t}^\mu : s, t \in M(\mu)\}$.
2. **Contravariant cell forms, cell radicals, and simple radical quotients**
   (`cellForm`, `cellRadical`, `SimpleQuotient`, `cellRadical_eq_jacobson`,
   `finrank_simpleQuotient_eq_rank_gramMatrix`): symmetry and anti-involution contravariance of
   $\varphi_\mu$, uniqueness of $\mathrm{rad}(\varphi_\mu)$ as the maximal proper $A$-submodule
   over a field (hence $\mathrm{rad}(\varphi_\mu) = J(W(\mu))$ when $\varphi_\mu \neq 0$), and
   $\dim_K L(\mu) = \mathrm{rank}\, G(\mu)$.
3. **Non-strict characteristic-$2$ example** (`trivSqZeroCharTwo`,
   `trivSqZeroCharTwo_antiInvolution_ne`): on the trivial square-zero extension
   $\mathrm{TrivSqZeroExt}(\mathbb{F}_2, \mathbb{F}_2^2) \cong \mathbb{F}_2[x, y]/(x^2, y^2, xy)$,
   an explicit weakened cellular basis satisfies $i(C^1) \equiv C^1 \pmod{A(< 1)}$ while
   $i(C^1) \neq C^1$, demonstrating that invertibility of $2$ in symmetrization cannot be dropped.

## Main declarations

* `Algebra.WeakCellularBasis.CellModule`, `Algebra.WeakCellularBasis.cellModuleEquiv`,
  `Algebra.WeakCellularBasis.cellBasis`
* `Algebra.WeakCellularBasis.OpCellModule`, `Algebra.WeakCellularBasis.opCellModuleEquiv`,
  `Algebra.WeakCellularBasis.opCellBasis`
* `Algebra.WeakCellularBasis.cellLayerSpan`, `Algebra.WeakCellularBasis.cellLayerBasis`,
  `Algebra.WeakCellularBasis.cellLayerEquivTensor`
* `Algebra.WeakCellularBasis.cellForm`, `Algebra.WeakCellularBasis.isSymm_cellForm`,
  `Algebra.WeakCellularBasis.cellForm_smul`, `Algebra.WeakCellularBasis.basis_smul`
* `Algebra.WeakCellularBasis.cellRadical`, `Algebra.WeakCellularBasis.SimpleQuotient`,
  `Algebra.WeakCellularBasis.simpleQuotientEquivRestrictScalars`
* `Algebra.WeakCellularBasis.isCoatom_cellRadical`,
  `Algebra.WeakCellularBasis.isSimpleModule_simpleQuotient_iff`,
  `Algebra.WeakCellularBasis.cellRadical_eq_jacobson`,
  `Algebra.WeakCellularBasis.finrank_cellRadical_add_finrank_simpleQuotient`,
  `Algebra.WeakCellularBasis.finrank_simpleQuotient_eq_rank_gramMatrix`
* `Algebra.WeakCellularBasis.trivSqZeroCharTwo`,
  `Algebra.WeakCellularBasis.trivSqZeroCharTwo_antiInvolution_ne`,
  `Algebra.WeakCellularBasis.trivSqZeroCharTwo_gramMatrix`

## References

* Yanbo Li, *Radicals of symmetric cellular algebras*, arXiv:0911.3524 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open Module Submodule TensorProduct
open scoped Matrix

namespace Algebra.WeakCellularBasis

section CellModule

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (c : WeakCellularBasis R A M)

/-- The left cell module `W(μ)` of a weakened cellular basis at `μ`, with underlying coordinate
space `M μ → R` and left `A`-action induced by `c.cellRep μ`. -/
@[expose]
def CellModule (_c : WeakCellularBasis R A M) (μ : Λ) : Type _ := M μ → R

/-- Additive commutative group structure on `c.CellModule μ`. -/
instance instAddCommGroupCellModule (μ : Λ) : AddCommGroup (c.CellModule μ) :=
  inferInstanceAs (AddCommGroup (M μ → R))

/-- Base-ring `R`-module structure on `c.CellModule μ`. -/
instance instModuleRCellModule (μ : Λ) : Module R (c.CellModule μ) :=
  inferInstanceAs (Module R (M μ → R))

/-- Left `A`-module structure on `c.CellModule μ` induced by `c.cellRep μ`. -/
noncomputable instance instModuleACellModule (μ : Λ) : Module A (c.CellModule μ) :=
  Module.compHom (M μ → R) (c.cellRep μ).toRingHom

/-- Coordinate `R`-linear isomorphism `c.CellModule μ ≃ₗ[R] (M μ → R)`. -/
def cellModuleEquiv (μ : Λ) : c.CellModule μ ≃ₗ[R] (M μ → R) :=
  LinearEquiv.refl R (M μ → R)

/-- In coordinates, left multiplication by `a : A` on `c.CellModule μ` acts as matrix-vector
multiplication by `c.cellRep μ a`. -/
@[simp]
theorem cellModuleEquiv_smul (μ : Λ) (a : A) (x : c.CellModule μ) :
    c.cellModuleEquiv μ (a • x) = c.cellRep μ a *ᵥ c.cellModuleEquiv μ x :=
  Matrix.smul_eq_mulVec _ _

/-- Compatibility between the `R`-module and `A`-module actions on `c.CellModule μ`. -/
instance instIsScalarTowerCellModule (μ : Λ) : IsScalarTower R A (c.CellModule μ) where
  smul_assoc r a x := by
    apply (c.cellModuleEquiv μ).injective
    simp only [map_smul, cellModuleEquiv_smul, Matrix.smul_mulVec]

/-- Every cell module `c.CellModule μ` is free as an `R`-module. -/
instance instModuleFreeCellModule (μ : Λ) : Module.Free R (c.CellModule μ) :=
  Module.Free.of_equiv (c.cellModuleEquiv μ).symm

/-- Every cell module `c.CellModule μ` is finitely generated as an `R`-module. -/
instance instModuleFiniteCellModule (μ : Λ) : Module.Finite R (c.CellModule μ) :=
  Module.Finite.equiv (c.cellModuleEquiv μ).symm

/-- Standard `R`-basis `{C_s^μ | s ∈ M μ}` of `c.CellModule μ`. -/
noncomputable def cellBasis (μ : Λ) : Basis (M μ) R (c.CellModule μ) :=
  (Pi.basisFun R (M μ)).map (c.cellModuleEquiv μ).symm

@[simp]
theorem cellModuleEquiv_cellBasis (μ : Λ) (s : M μ) :
    c.cellModuleEquiv μ (c.cellBasis μ s) = Pi.single s 1 := by
  simp [cellBasis, Pi.basisFun_apply]

omit [∀ μ, DecidableEq (M μ)] in
@[simp]
theorem cellBasis_repr_apply (μ : Λ) (x : c.CellModule μ) (s : M μ) :
    (c.cellBasis μ).repr x s = c.cellModuleEquiv μ x s := by
  simp [cellBasis]

/-- Left multiplication of a standard cell basis vector `c.cellBasis μ s` by `a : A`. -/
theorem smul_cellBasis (μ : Λ) (a : A) (s : M μ) :
    a • c.cellBasis μ s = ∑ u : M μ, c.cellRep μ a u s • c.cellBasis μ u := by
  apply (c.cellModuleEquiv μ).injective
  ext w
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The opposite (right `A`-module / left `Aᵐᵒᵖ`-module) cell module `i(W(μ))` at `μ`. -/
@[expose]
def OpCellModule (_c : WeakCellularBasis R A M) (μ : Λ) : Type _ := M μ → R

/-- Additive commutative group structure on `c.OpCellModule μ`. -/
instance instAddCommGroupOpCellModule (μ : Λ) : AddCommGroup (c.OpCellModule μ) :=
  inferInstanceAs (AddCommGroup (M μ → R))

/-- Base-ring `R`-module structure on `c.OpCellModule μ`. -/
instance instModuleROpCellModule (μ : Λ) : Module R (c.OpCellModule μ) :=
  inferInstanceAs (Module R (M μ → R))

/-- Left `Aᵐᵒᵖ`-module (right `A`-module) structure on `c.OpCellModule μ` twisted by
`c.antiInvolution.symm`. -/
noncomputable instance instModuleMulOppositeOpCellModule (μ : Λ) :
    Module Aᵐᵒᵖ (c.OpCellModule μ) :=
  Module.compHom (M μ → R)
    ((c.cellRep μ).toRingHom.comp
      ((c.antiInvolution.symm.toRingEquiv : Aᵐᵒᵖ ≃+* A) : Aᵐᵒᵖ →+* A))

/-- Coordinate `R`-linear isomorphism `c.OpCellModule μ ≃ₗ[R] (M μ → R)`. -/
def opCellModuleEquiv (μ : Λ) : c.OpCellModule μ ≃ₗ[R] (M μ → R) :=
  LinearEquiv.refl R (M μ → R)

@[simp]
theorem opCellModuleEquiv_smul (μ : Λ) (a : Aᵐᵒᵖ) (x : c.OpCellModule μ) :
    c.opCellModuleEquiv μ (a • x) =
      c.cellRep μ (c.antiInvolution.symm a) *ᵥ c.opCellModuleEquiv μ x :=
  Matrix.smul_eq_mulVec _ _

/-- Compatibility between the `R`-module and `Aᵐᵒᵖ`-module actions on `c.OpCellModule μ`. -/
instance instIsScalarTowerOpCellModule (μ : Λ) :
    IsScalarTower R Aᵐᵒᵖ (c.OpCellModule μ) where
  smul_assoc r a x := by
    apply (c.opCellModuleEquiv μ).injective
    simp only [map_smul, opCellModuleEquiv_smul, Matrix.smul_mulVec]

/-- Every opposite cell module `c.OpCellModule μ` is free as an `R`-module. -/
instance instModuleFreeOpCellModule (μ : Λ) : Module.Free R (c.OpCellModule μ) :=
  Module.Free.of_equiv (c.opCellModuleEquiv μ).symm

/-- Every opposite cell module `c.OpCellModule μ` is finitely generated as an `R`-module. -/
instance instModuleFiniteOpCellModule (μ : Λ) : Module.Finite R (c.OpCellModule μ) :=
  Module.Finite.equiv (c.opCellModuleEquiv μ).symm

/-- Standard `R`-basis `{C_s^μ | s ∈ M μ}` of `c.OpCellModule μ`. -/
noncomputable def opCellBasis (μ : Λ) : Basis (M μ) R (c.OpCellModule μ) :=
  (Pi.basisFun R (M μ)).map (c.opCellModuleEquiv μ).symm

@[simp]
theorem opCellModuleEquiv_opCellBasis (μ : Λ) (s : M μ) :
    c.opCellModuleEquiv μ (c.opCellBasis μ s) = Pi.single s 1 := by
  simp [opCellBasis, Pi.basisFun_apply]

omit [∀ μ, DecidableEq (M μ)] in
@[simp]
theorem opCellBasis_repr_apply (μ : Λ) (x : c.OpCellModule μ) (s : M μ) :
    (c.opCellBasis μ).repr x s = c.opCellModuleEquiv μ x s := by
  simp [opCellBasis]

/-- The `R`-submodule of `A` spanned by the `μ`-cell basis vectors `{C_{s,t}^μ | s, t ∈ M μ}`. -/
noncomputable def cellLayerSpan (μ : Λ) : Submodule R A :=
  span R (Set.range fun p : M μ × M μ ↦ c.basis ⟨μ, p.1, p.2⟩)

omit [∀ μ, DecidableEq (M μ)] in
/-- Definitional expansion of `Algebra.WeakCellularBasis.cellLayerSpan`. -/
theorem cellLayerSpan_def (μ : Λ) :
    c.cellLayerSpan μ = span R (Set.range fun p : M μ × M μ ↦ c.basis ⟨μ, p.1, p.2⟩) := (rfl)

/-- The `R`-basis `{C_{s,t}^μ | (s, t) ∈ M μ × M μ}` of `c.cellLayerSpan μ`. -/
noncomputable def cellLayerBasis (μ : Λ) : Basis (M μ × M μ) R (c.cellLayerSpan μ) :=
  Basis.mk
    (LinearIndependent.of_comp (c.cellLayerSpan μ).subtype
      (c.basis.linearIndependent.comp (fun p : M μ × M μ ↦ (⟨μ, p⟩ : Σ ν, M ν × M ν))
        fun _ _ h ↦ by simpa using h) :
      LinearIndependent R fun p : M μ × M μ ↦
        (⟨c.basis ⟨μ, p.1, p.2⟩, by rw [cellLayerSpan_def]; exact subset_span ⟨p, rfl⟩⟩ :
          c.cellLayerSpan μ))
    (fun x _ ↦ by
      have hx : (x : A) ∈ span R (Set.range fun p : M μ × M μ ↦ c.basis ⟨μ, p.1, p.2⟩) := by
        rw [← cellLayerSpan_def]
        exact x.property
      obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
      refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨f, Subtype.ext ?_⟩
      rw [Finsupp.sum, Submodule.coe_sum]
      simpa [Finsupp.sum] using hf)

omit [∀ μ, DecidableEq (M μ)] in
@[simp]
theorem coe_cellLayerBasis_apply (μ : Λ) (p : M μ × M μ) :
    ((c.cellLayerBasis μ p : c.cellLayerSpan μ) : A) = c.basis ⟨μ, p.1, p.2⟩ := by
  simp [cellLayerBasis]

/-- Natural `R`-linear isomorphism `W(μ) ⊗[R] i(W(μ)) ≃ₗ[R] cellLayerSpan μ` sending
`C_s^μ ⊗ₜ C_t^μ` to `C_{s,t}^μ`. -/
noncomputable def cellLayerEquivTensor (μ : Λ) :
    (c.CellModule μ ⊗[R] c.OpCellModule μ) ≃ₗ[R] c.cellLayerSpan μ :=
  ((c.cellBasis μ).tensorProduct (c.opCellBasis μ)).equiv (c.cellLayerBasis μ) (Equiv.refl _)

omit [∀ μ, DecidableEq (M μ)] in
@[simp]
theorem coe_cellLayerEquivTensor_tmul (μ : Λ) (s t : M μ) :
    ((c.cellLayerEquivTensor μ (c.cellBasis μ s ⊗ₜ[R] c.opCellBasis μ t) :
        c.cellLayerSpan μ) : A) =
      c.basis ⟨μ, s, t⟩ := by
  rw [cellLayerEquivTensor, ← Basis.tensorProduct_apply, Basis.equiv_apply]
  simp

/-- The canonical symmetric contravariant `R`-bilinear form on `c.CellModule μ` represented by
`c.gramMatrix μ`. -/
noncomputable def cellForm (μ : Λ) : LinearMap.BilinForm R (c.CellModule μ) :=
  (c.gramMatrix μ).toBilin'.comp (c.cellModuleEquiv μ).toLinearMap
    (c.cellModuleEquiv μ).toLinearMap

/-- Definitional expansion of `Algebra.WeakCellularBasis.cellForm`. -/
theorem cellForm_def (μ : Λ) :
    c.cellForm μ = (c.gramMatrix μ).toBilin'.comp (c.cellModuleEquiv μ).toLinearMap
      (c.cellModuleEquiv μ).toLinearMap := (rfl)

/-- Coordinate formula for `c.cellForm μ x y`. -/
theorem cellForm_apply (μ : Λ) (x y : c.CellModule μ) :
    c.cellForm μ x y = c.cellModuleEquiv μ x ⬝ᵥ (c.gramMatrix μ *ᵥ c.cellModuleEquiv μ y) := by
  rw [cellForm_def]
  exact Matrix.toBilin'_apply' _ _ _

@[simp]
theorem cellForm_cellBasis (μ : Λ) (s t : M μ) :
    c.cellForm μ (c.cellBasis μ s) (c.cellBasis μ t) = c.gramMatrix μ s t := by
  simp [cellForm, Matrix.toBilin'_single]

/-- Symmetry of the cell bilinear form `c.cellForm μ`. -/
theorem isSymm_cellForm (μ : Λ) : (c.cellForm μ).IsSymm :=
  ⟨fun x y ↦ by
    rw [cellForm_def]
    exact ((Matrix.isSymm_toBilin'_iff_isSymm).mpr
      (c.isSymm_gramMatrix μ)).eq (c.cellModuleEquiv μ x) (c.cellModuleEquiv μ y)⟩

/-- Contravariance of `c.cellForm μ` with respect to the anti-involution:
`φ_μ(a • x, y) = φ_μ(x, i(a) • y)`. -/
theorem cellForm_smul (μ : Λ) (a : A) (x y : c.CellModule μ) :
    c.cellForm μ (a • x) y = c.cellForm μ x ((c.antiInvolution a).unop • y) := by
  have h : (c.cellRep μ a)ᵀ * c.gramMatrix μ =
      c.gramMatrix μ * c.cellRep μ (c.antiInvolution a).unop := by
    simpa using c.cellRep_transpose_mul_gramMatrix (c.antiInvolution a).unop μ
  simp only [cellForm_apply, cellModuleEquiv_smul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, h, Matrix.vecMul_vecMul]

/-- Each cellular basis element `C_{s,t}^μ` acts on `c.CellModule μ` as the rank-one operator
`x ↦ φ_μ(C_t^μ, x) • C_s^μ`. -/
theorem basis_smul (μ : Λ) (s t : M μ) (x : c.CellModule μ) :
    c.basis ⟨μ, s, t⟩ • x = c.cellForm μ (c.cellBasis μ t) x • c.cellBasis μ s := by
  apply (c.cellModuleEquiv μ).injective
  ext u
  simp [cellForm_apply, Matrix.mulVec, dotProduct, c.cellRep_basis, Pi.single_apply,
    Finset.sum_ite_irrel, ite_mul]

/-- The radical `rad(φ_μ)` of `c.cellForm μ` as a left `A`-submodule of `c.CellModule μ`. -/
noncomputable def cellRadical (μ : Λ) : Submodule A (c.CellModule μ) where
  carrier := {x | ∀ y, c.cellForm μ x y = 0}
  zero_mem' := by simp
  add_mem' hx hy := by intro y; simp [hx y, hy y]
  smul_mem' a x hx := by intro y; rw [c.cellForm_smul]; exact hx _

/-- Membership characterization for `c.cellRadical μ`. -/
theorem mem_cellRadical (μ : Λ) (x : c.CellModule μ) :
    x ∈ c.cellRadical μ ↔ ∀ y, c.cellForm μ x y = 0 := Iff.rfl

/-- Membership in `c.cellRadical μ` tested against the standard cell basis `c.cellBasis μ`. -/
theorem mem_cellRadical_iff_cellBasis (μ : Λ) (x : c.CellModule μ) :
    x ∈ c.cellRadical μ ↔ ∀ t, c.cellForm μ (c.cellBasis μ t) x = 0 := by
  constructor
  · intro hx t
    rw [(c.isSymm_cellForm μ).eq]
    exact (c.mem_cellRadical μ x).mp hx _
  · intro hx
    have hz : (c.cellForm μ).flip x = 0 := (c.cellBasis μ).ext fun t ↦ hx t
    rw [mem_cellRadical]
    intro y
    rw [(c.isSymm_cellForm μ).eq]
    exact LinearMap.congr_fun hz y

/-- Restricting scalars of `c.cellRadical μ` to `R` yields `LinearMap.ker (c.cellForm μ)`. -/
theorem restrictScalars_cellRadical (μ : Λ) :
    (c.cellRadical μ).restrictScalars R = LinearMap.ker (c.cellForm μ) := by
  ext x
  simp [mem_cellRadical, LinearMap.ext_iff]

@[simp]
theorem cellRadical_eq_top_iff (μ : Λ) : c.cellRadical μ = ⊤ ↔ c.cellForm μ = 0 := by
  simp [Submodule.eq_top_iff', mem_cellRadical, LinearMap.ext_iff]

/-- Vanishing of `c.cellForm μ` is equivalent to vanishing of `c.gramMatrix μ`. -/
theorem cellForm_eq_zero_iff_gramMatrix_eq_zero (μ : Λ) :
    c.cellForm μ = 0 ↔ c.gramMatrix μ = 0 := by
  constructor
  · intro h
    ext s t
    simpa [cellForm_cellBasis] using LinearMap.congr_fun₂ h (c.cellBasis μ s) (c.cellBasis μ t)
  · intro h
    ext x y
    simp [cellForm_apply, h]

/-- The radical quotient `L(μ) := W(μ) ⧸ rad(φ_μ)` as a left `A`-module. -/
abbrev SimpleQuotient (μ : Λ) : Type _ := c.CellModule μ ⧸ c.cellRadical μ

/-- `R`-linear isomorphism between `c.SimpleQuotient μ` and the `R`-module quotient
`c.CellModule μ ⧸ (c.cellRadical μ).restrictScalars R`. -/
noncomputable def simpleQuotientEquivRestrictScalars (μ : Λ) :
    c.SimpleQuotient μ ≃ₗ[R] (c.CellModule μ ⧸ (c.cellRadical μ).restrictScalars R) :=
  { toFun := fun x ↦ Quotient.liftOn' x
      (fun m ↦ ((c.cellRadical μ).restrictScalars R).mkQ m)
      fun a b hab ↦ Quotient.sound'
        ((Submodule.quotientRel_def ((c.cellRadical μ).restrictScalars R)).mpr
          ((Submodule.quotientRel_def (c.cellRadical μ)).mp hab))
    invFun := ((c.cellRadical μ).restrictScalars R).liftQ
      ((c.cellRadical μ).mkQ.restrictScalars R) fun _ hx ↦
        (Submodule.Quotient.mk_eq_zero _).mpr hx
    left_inv := fun x ↦ by induction x using Submodule.Quotient.induction_on; rfl
    right_inv := fun x ↦ by induction x using Submodule.Quotient.induction_on; rfl
    map_add' := fun x y ↦ by
      induction x using Submodule.Quotient.induction_on
      induction y using Submodule.Quotient.induction_on
      rfl
    map_smul' := fun r x ↦ by
      induction x using Submodule.Quotient.induction_on
      rfl }

end CellModule

section Field

variable {K B Λ : Type*} [Field K] [Ring B] [Algebra K B] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (d : WeakCellularBasis K B M) (μ : Λ)

/-- Over a field `K`, any `B`-submodule of `d.CellModule μ` not contained in `d.cellRadical μ`
equals `⊤`. -/
theorem eq_top_of_not_le_cellRadical (N : Submodule B (d.CellModule μ))
    (hN : ¬ N ≤ d.cellRadical μ) : N = ⊤ := by
  obtain ⟨x, hx, hxrad⟩ := not_le_iff_exists_mem_notMem.mp hN
  obtain ⟨t, ht⟩ := not_forall.mp (mt (d.mem_cellRadical_iff_cellBasis μ x).mpr hxrad)
  have hb (s : M μ) : d.cellBasis μ s ∈ N := by
    have hs := N.smul_mem (d.basis ⟨μ, s, t⟩) hx
    rw [d.basis_smul] at hs
    simpa [smul_smul, ht] using
      (N.restrictScalars K).smul_mem (d.cellForm μ (d.cellBasis μ t) x)⁻¹ hs
  have htop : N.restrictScalars K = ⊤ := by
    apply top_unique
    rw [← (d.cellBasis μ).span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hb s)
  exact (Submodule.restrictScalars_eq_top_iff K B (d.CellModule μ)).mp htop

/-- Over a field `K`, every proper `B`-submodule of `d.CellModule μ` lies inside
`d.cellRadical μ`. -/
theorem le_cellRadical_of_ne_top (N : Submodule B (d.CellModule μ)) (hN : N ≠ ⊤) :
    N ≤ d.cellRadical μ := by
  by_contra h
  exact hN (d.eq_top_of_not_le_cellRadical μ N h)

/-- Over a field `K`, whenever `d.cellForm μ ≠ 0`, `d.cellRadical μ` is a maximal proper
`B`-submodule (coatom) of `d.CellModule μ`. -/
theorem isCoatom_cellRadical (h : d.cellForm μ ≠ 0) : IsCoatom (d.cellRadical μ) := by
  refine ⟨by simpa using h, fun N hN ↦ ?_⟩
  by_contra htop
  exact (not_le_of_gt hN) (d.le_cellRadical_of_ne_top μ N htop)

/-- Over a field `K`, the radical quotient `d.SimpleQuotient μ` is a simple `B`-module if and only
if `d.cellForm μ ≠ 0`. -/
theorem isSimpleModule_simpleQuotient_iff :
    IsSimpleModule B (d.SimpleQuotient μ) ↔ d.cellForm μ ≠ 0 := by
  rw [isSimpleModule_iff_isCoatom]
  exact ⟨fun h ↦ by simpa using h.ne_top, d.isCoatom_cellRadical μ⟩

/-- Over a field `K`, whenever `d.cellForm μ ≠ 0`, the cell radical `d.cellRadical μ` is the
unique maximal `B`-submodule of `d.CellModule μ` and therefore coincides with its module Jacobson
radical `Module.jacobson B (d.CellModule μ)`. -/
theorem cellRadical_eq_jacobson {μ : Λ} (h : d.cellForm μ ≠ 0) :
    d.cellRadical μ = Module.jacobson B (d.CellModule μ) := by
  have hco := d.isCoatom_cellRadical μ h
  refine le_antisymm (le_sInf fun N hN ↦ ?_) (sInf_le hco)
  have hle : N ≤ d.cellRadical μ := d.le_cellRadical_of_ne_top μ N hN.ne_top
  rcases eq_or_ne N (d.cellRadical μ) with rfl | hne
  · exact le_rfl
  · exact absurd (hN.2 _ (lt_of_le_of_ne hle hne)) hco.1

/-- Over a field `K`, `(d.cellRadical μ).restrictScalars K` corresponds under `d.cellModuleEquiv μ`
to the nullspace `LinearMap.ker (d.gramMatrix μ).mulVecLin`. -/
theorem map_restrictScalars_cellRadical_eq_ker_mulVecLin :
    Submodule.map (d.cellModuleEquiv μ).toLinearMap ((d.cellRadical μ).restrictScalars K) =
      LinearMap.ker (d.gramMatrix μ).mulVecLin := by
  ext v
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, mem_cellRadical,
    LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    ext s
    have h0 := hx (d.cellBasis μ s)
    rw [d.cellForm_apply, d.cellModuleEquiv_cellBasis] at h0
    have hsym : (d.gramMatrix μ *ᵥ d.cellModuleEquiv μ x) s =
        d.cellModuleEquiv μ x ⬝ᵥ (d.gramMatrix μ *ᵥ Pi.single s 1) := by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [d.gramMatrix_symm μ s t, mul_comm]
    rw [hsym, h0]
    rfl
  · intro hv
    refine ⟨(d.cellModuleEquiv μ).symm v, fun y ↦ ?_, by simp⟩
    rw [d.cellForm_apply, LinearEquiv.apply_symm_apply]
    have hdot : v ⬝ᵥ (d.gramMatrix μ *ᵥ d.cellModuleEquiv μ y) =
        (d.gramMatrix μ *ᵥ v) ⬝ᵥ d.cellModuleEquiv μ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (d.isSymm_gramMatrix μ).eq]
    rw [hdot, hv, zero_dotProduct]

/-- Dimension decomposition `finrank K (rad(φ_μ)) + finrank K L(μ) = |M μ|` over a field `K`. -/
theorem finrank_cellRadical_add_finrank_simpleQuotient :
    Module.finrank K ((d.cellRadical μ).restrictScalars K) +
      Module.finrank K (d.SimpleQuotient μ) = Fintype.card (M μ) := by
  have hq := Submodule.finrank_quotient_add_finrank ((d.cellRadical μ).restrictScalars K)
  have heq : Module.finrank K (d.SimpleQuotient μ) =
      Module.finrank K (d.CellModule μ ⧸ (d.cellRadical μ).restrictScalars K) :=
    (d.simpleQuotientEquivRestrictScalars μ).finrank_eq
  have hW : Module.finrank K (d.CellModule μ) = Fintype.card (M μ) := by
    rw [(d.cellModuleEquiv μ).finrank_eq, Module.finrank_fintype_fun_eq_card]
  omega

/-- Over a field `K`, `finrank K L(μ)` equals the matrix rank `(d.gramMatrix μ).rank` for every
cell `μ : Λ`. -/
theorem finrank_simpleQuotient_eq_rank_gramMatrix :
    Module.finrank K (d.SimpleQuotient μ) = (d.gramMatrix μ).rank := by
  have hsum := d.finrank_cellRadical_add_finrank_simpleQuotient μ
  have hker : Module.finrank K ((d.cellRadical μ).restrictScalars K) =
      Module.finrank K (LinearMap.ker (d.gramMatrix μ).mulVecLin) := by
    rw [← d.map_restrictScalars_cellRadical_eq_ker_mulVecLin μ]
    exact (Submodule.equivMapOfInjective (d.cellModuleEquiv μ).toLinearMap
      (d.cellModuleEquiv μ).injective _).finrank_eq
  have hrk := (d.gramMatrix μ).mulVecLin.finrank_range_add_finrank_ker
  have hD : Module.finrank K (M μ → K) = Fintype.card (M μ) :=
    Module.finrank_fintype_fun_eq_card K
  rw [Matrix.finrank_range_mulVecLin, hD] at hrk
  omega

end Field

section CharTwoExample

private abbrev CharTwoExt : Type := TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2)

private def charTwoSwapLin : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun v i := match i with | 0 => v 1 | 1 => v 0
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' r v := by ext i; fin_cases i <;> rfl

@[simp]
private theorem charTwoSwapLin_zero (v : Fin 2 → ZMod 2) : charTwoSwapLin v 0 = v 1 := rfl

@[simp]
private theorem charTwoSwapLin_one (v : Fin 2 → ZMod 2) : charTwoSwapLin v 1 = v 0 := rfl

private theorem charTwoSwapLin_involutive (v : Fin 2 → ZMod 2) :
    charTwoSwapLin (charTwoSwapLin v) = v := by
  ext i; fin_cases i <;> rfl

private noncomputable def charTwoAntiInv : CharTwoExt ≃ₐ[ZMod 2] CharTwoExtᵐᵒᵖ where
  toFun x := MulOpposite.op (TrivSqZeroExt.map charTwoSwapLin x)
  invFun y := TrivSqZeroExt.map charTwoSwapLin y.unop
  left_inv x := TrivSqZeroExt.ext (by simp) (by simp [charTwoSwapLin_involutive])
  right_inv y := MulOpposite.unop_injective <|
    TrivSqZeroExt.ext (by simp) (by simp [charTwoSwapLin_involutive])
  map_mul' x y := MulOpposite.unop_injective <| by simp [mul_comm]
  map_add' x y := MulOpposite.unop_injective <| by simp
  map_smul' r x := MulOpposite.unop_injective <| by simp

@[simp]
private theorem unop_charTwoAntiInv (x : CharTwoExt) :
    (charTwoAntiInv x).unop = TrivSqZeroExt.map charTwoSwapLin x := rfl

private def charTwoE0 : Fin 2 → ZMod 2
  | 0 => 1
  | 1 => 0

@[simp]
private theorem charTwoE0_zero : charTwoE0 0 = 1 := rfl

@[simp]
private theorem charTwoE0_one : charTwoE0 1 = 0 := rfl

private def charTwoBasisFun : Fin 3 → CharTwoExt
  | 0 => TrivSqZeroExt.inr fun _ ↦ 1
  | 1 => TrivSqZeroExt.inr charTwoE0
  | 2 => 1

private def charTwoCoordFun (a : CharTwoExt) : Fin 3 → ZMod 2
  | 0 => a.snd 1
  | 1 => a.snd 0 + a.snd 1
  | 2 => a.fst

private noncomputable def charTwoBasis :
    Basis (Σ _ : Fin 3, Unit × Unit) (ZMod 2) CharTwoExt :=
  (Basis.mk (v := charTwoBasisFun)
    (linearIndependent_iff'.mpr fun s g hg i hi ↦ by
      classical
      let g' : Fin 3 → ZMod 2 := fun x ↦ if x ∈ s then g x else 0
      have hg' : ∑ x : Fin 3, g' x • charTwoBasisFun x = 0 := by
        calc
          ∑ x : Fin 3, g' x • charTwoBasisFun x = ∑ x ∈ s, g' x • charTwoBasisFun x :=
            (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ by simp [g', hx]).symm
          _ = ∑ x ∈ s, g x • charTwoBasisFun x :=
            Finset.sum_congr rfl fun x hx ↦ by simp [g', hx]
          _ = 0 := hg
      have hf := congrArg TrivSqZeroExt.fst hg'
      have hs0 := congrArg (fun x : CharTwoExt ↦ x.snd 0) hg'
      have hs1 := congrArg (fun x : CharTwoExt ↦ x.snd 1) hg'
      simp only [Fin.sum_univ_three, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_smul,
        TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
        TrivSqZeroExt.snd_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, charTwoBasisFun,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_one, smul_eq_mul, charTwoE0_zero, charTwoE0_one, mul_zero, mul_one,
        zero_add, add_zero] at hf hs0 hs1
      have hg0 : g' 0 = 0 := hs1
      have hg1 : g' 1 = 0 := by simpa [hg0] using hs0
      have hg2 : g' 2 = 0 := hf
      have hgi : g' i = g i := by simp [g', hi]
      rw [← hgi]
      fin_cases i <;> assumption)
    (fun a _ ↦ by
      have ha : a = charTwoCoordFun a 0 • charTwoBasisFun 0 +
          charTwoCoordFun a 1 • charTwoBasisFun 1 +
          charTwoCoordFun a 2 • charTwoBasisFun 2 := by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp [charTwoCoordFun, charTwoBasisFun]
        · ext i
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul,
              Pi.add_apply, Pi.smul_apply, charTwoCoordFun, charTwoBasisFun, TrivSqZeroExt.snd_inr,
              TrivSqZeroExt.snd_one, Pi.zero_apply, charTwoE0_zero, smul_eq_mul, mul_one, mul_zero,
              add_zero]
            have hz : a.snd 1 + a.snd 1 = 0 := CharTwo.add_self_eq_zero (a.snd 1)
            calc
              a.snd 0 = a.snd 0 + (a.snd 1 + a.snd 1) := by rw [hz, add_zero]
              _ = a.snd 1 + (a.snd 0 + a.snd 1) := by ring
          · simp [charTwoCoordFun, charTwoBasisFun]
      rw [ha]
      exact add_mem (add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
        (smul_mem _ _ (subset_span ⟨1, rfl⟩))) (smul_mem _ _ (subset_span ⟨2, rfl⟩)))).reindex
    { toFun := fun i ↦ ⟨i, (), ()⟩
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private theorem charTwoBasis_apply (j : Fin 3) :
    charTwoBasis ⟨j, (), ()⟩ = charTwoBasisFun j := by
  dsimp [charTwoBasis]
  erw [Basis.reindex_apply, Basis.mk_apply]
  rfl

/-- Explicit characteristic-`2` weakened cellular basis on the trivial square-zero extension
`TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2)` (`≅ F_2[x, y]/(x^2, y^2, xy)`) over `Λ = Fin 3` with
singleton cells, where `i` swaps the two square-zero generators and `C^0 = x + y`, `C^1 = x`,
`C^2 = 1`. -/
noncomputable def trivSqZeroCharTwo :
    WeakCellularBasis (ZMod 2) (TrivSqZeroExt (ZMod 2) (Fin 2 → ZMod 2))
      (fun _ : Fin 3 ↦ Unit) where
  basis := charTwoBasis
  antiInvolution := charTwoAntiInv
  antiInvolution_involutive a :=
    TrivSqZeroExt.ext (by simp) (by simp [charTwoSwapLin_involutive])
  unop_antiInvolution_basis_sub_mem μ s t := by
    cases s; cases t
    fin_cases μ
    · have h0 :
          (charTwoAntiInv (charTwoBasis ⟨0, (), ()⟩)).unop - charTwoBasis ⟨0, (), ()⟩ = 0 := by
        rw [charTwoBasis_apply]
        refine TrivSqZeroExt.ext (by simp [charTwoBasisFun]) ?_
        ext i; fin_cases i <;> simp [charTwoBasisFun]
      change (charTwoAntiInv (charTwoBasis ⟨0, (), ()⟩)).unop - charTwoBasis ⟨0, (), ()⟩ ∈
        span (ZMod 2) (⇑charTwoBasis '' {i | i.1 < 0})
      rw [h0]; exact zero_mem _
    · have h1 : (charTwoAntiInv (charTwoBasis ⟨1, (), ()⟩)).unop - charTwoBasis ⟨1, (), ()⟩ =
          charTwoBasis ⟨0, (), ()⟩ := by
        rw [charTwoBasis_apply, charTwoBasis_apply]
        refine TrivSqZeroExt.ext (by simp [charTwoBasisFun]) ?_
        ext i; fin_cases i <;> simp [charTwoBasisFun]
      change (charTwoAntiInv (charTwoBasis ⟨1, (), ()⟩)).unop - charTwoBasis ⟨1, (), ()⟩ ∈
        span (ZMod 2) (⇑charTwoBasis '' {i | i.1 < 1})
      rw [h1]
      exact subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩
    · have h2 :
          (charTwoAntiInv (charTwoBasis ⟨2, (), ()⟩)).unop - charTwoBasis ⟨2, (), ()⟩ = 0 := by
        rw [charTwoBasis_apply]
        refine TrivSqZeroExt.ext (by simp [charTwoBasisFun]) ?_
        ext i; fin_cases i <;> simp [charTwoBasisFun]
      change (charTwoAntiInv (charTwoBasis ⟨2, (), ()⟩)).unop - charTwoBasis ⟨2, (), ()⟩ ∈
        span (ZMod 2) (⇑charTwoBasis '' {i | i.1 < 2})
      rw [h2]; exact zero_mem _
  exists_mul_basis a μ s := by
    cases s
    refine ⟨fun _ ↦ a.fst, fun t ↦ ?_⟩
    cases t
    fin_cases μ
    · have h0 : a * charTwoBasis ⟨0, (), ()⟩ - a.fst • charTwoBasis ⟨0, (), ()⟩ = 0 := by
        rw [charTwoBasis_apply]
        refine TrivSqZeroExt.ext (by simp [charTwoBasisFun]) ?_
        ext i; fin_cases i <;> simp [charTwoBasisFun]
      change a * charTwoBasis ⟨0, (), ()⟩ - ∑ _ : Unit, a.fst • charTwoBasis ⟨0, (), ()⟩ ∈
        span (ZMod 2) (⇑charTwoBasis '' {i | i.1 < 0})
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h0, zero_mem]
    · have h1 : a * charTwoBasis ⟨1, (), ()⟩ - a.fst • charTwoBasis ⟨1, (), ()⟩ = 0 := by
        rw [charTwoBasis_apply]
        refine TrivSqZeroExt.ext (by simp [charTwoBasisFun]) ?_
        ext i; fin_cases i <;> simp [charTwoBasisFun]
      change a * charTwoBasis ⟨1, (), ()⟩ - ∑ _ : Unit, a.fst • charTwoBasis ⟨1, (), ()⟩ ∈
        span (ZMod 2) (⇑charTwoBasis '' {i | i.1 < 1})
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h1, zero_mem]
    · have h2 : a * charTwoBasis ⟨2, (), ()⟩ - a.fst • charTwoBasis ⟨2, (), ()⟩ =
          a.snd 1 • charTwoBasis ⟨0, (), ()⟩ +
            (a.snd 0 + a.snd 1) • charTwoBasis ⟨1, (), ()⟩ := by
        rw [charTwoBasis_apply, charTwoBasis_apply, charTwoBasis_apply]
        refine TrivSqZeroExt.ext (by simp [charTwoBasisFun]) ?_
        ext i
        fin_cases i
        · dsimp only
          rw [Fin.zero_eta]
          have hlhs : (a * charTwoBasisFun 2 - a.fst • charTwoBasisFun 2).snd 0 = a.snd 0 := by
            simp [charTwoBasisFun]
          have hrhs :
              (a.snd 1 • charTwoBasisFun 0 + (a.snd 0 + a.snd 1) • charTwoBasisFun 1).snd 0 =
                a.snd 1 + (a.snd 0 + a.snd 1) := by
            simp [charTwoBasisFun]
          rw [hlhs, hrhs]
          have hz : a.snd 1 + a.snd 1 = 0 := CharTwo.add_self_eq_zero (a.snd 1)
          calc
            a.snd 0 = a.snd 0 + (a.snd 1 + a.snd 1) := by rw [hz, add_zero]
            _ = a.snd 1 + (a.snd 0 + a.snd 1) := by ring
        · simp [charTwoBasisFun]
      change a * charTwoBasis ⟨2, (), ()⟩ - ∑ _ : Unit, a.fst • charTwoBasis ⟨2, (), ()⟩ ∈
        span (ZMod 2) (⇑charTwoBasis '' {i | i.1 < 2})
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, h2]
      exact add_mem (smul_mem _ _ (subset_span ⟨⟨0, (), ()⟩, by decide, rfl⟩))
        (smul_mem _ _ (subset_span ⟨⟨1, (), ()⟩, by decide, rfl⟩))

/-- The characteristic-`2` weakened cellular basis `trivSqZeroCharTwo` is non-strict: its middle
basis element is not fixed by `antiInvolution`, even though `i(C^1) - C^1 = C^0 ∈ A(< 1)`. -/
theorem trivSqZeroCharTwo_antiInvolution_ne :
    (trivSqZeroCharTwo.antiInvolution (trivSqZeroCharTwo.basis ⟨1, (), ()⟩)).unop ≠
      trivSqZeroCharTwo.basis ⟨1, (), ()⟩ := by
  intro h
  have hs0 := congrArg (fun x : CharTwoExt ↦ x.snd 0) h
  change (charTwoAntiInv (charTwoBasis ⟨1, (), ()⟩)).unop.snd 0 =
    (charTwoBasis ⟨1, (), ()⟩).snd 0 at hs0
  rw [charTwoBasis_apply] at hs0
  simp [charTwoBasisFun] at hs0

/-- Explicit Gram matrix entries of `trivSqZeroCharTwo`: cells `0` and `1` have zero Gram matrix,
whereas cell `2` has Gram matrix `(1)`. -/
@[simp]
theorem trivSqZeroCharTwo_gramMatrix (μ : Fin 3) (s t : Unit) :
    trivSqZeroCharTwo.gramMatrix μ s t = if μ = 2 then 1 else 0 := by
  cases s; cases t
  rw [gramMatrix_apply, cellRep_apply]
  fin_cases μ
  · have hm : trivSqZeroCharTwo.basis ⟨0, (), ()⟩ * trivSqZeroCharTwo.basis ⟨0, (), ()⟩ = 0 := by
      change charTwoBasis ⟨0, (), ()⟩ * charTwoBasis ⟨0, (), ()⟩ = 0
      rw [charTwoBasis_apply]
      simp [charTwoBasisFun]
    simp [hm]
  · have hm : trivSqZeroCharTwo.basis ⟨1, (), ()⟩ * trivSqZeroCharTwo.basis ⟨1, (), ()⟩ = 0 := by
      change charTwoBasis ⟨1, (), ()⟩ * charTwoBasis ⟨1, (), ()⟩ = 0
      rw [charTwoBasis_apply]
      simp [charTwoBasisFun]
    simp [hm]
  · have hm : trivSqZeroCharTwo.basis ⟨2, (), ()⟩ * trivSqZeroCharTwo.basis ⟨2, (), ()⟩ =
        trivSqZeroCharTwo.basis ⟨2, (), ()⟩ := by
      change charTwoBasis ⟨2, (), ()⟩ * charTwoBasis ⟨2, (), ()⟩ = charTwoBasis ⟨2, (), ()⟩
      rw [charTwoBasis_apply]
      simp [charTwoBasisFun]
    simp [hm]

end CharTwoExample

end Algebra.WeakCellularBasis
