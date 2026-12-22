module

public import PaperLib.RepresentationTheory.Tensor.Power
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite
public import TauCeti.Algebra.Group.Conj.Prod
public import TauCeti.RepresentationTheory.CharacterTable.External.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.FDRep.Basic

import PaperLib.RepresentationTheory.Tensor.InductionCharacter
import TauCeti.RepresentationTheory.Irreducible

/-!
# Indexed External Tensor Products and Product-Group Irreducible Classification

For a family of monoids $(G_i)_{i \in \iota}$ and representations $\rho_i : G_i \to
\mathrm{End}_R(M_i)$ over a commutative semiring $R$, the **indexed external tensor product**
`Representation.externalPiTensor ρ` is the representation of $\prod_{i \in \iota} G_i$ on
$\bigotimes_{i \in \iota} M_i$ acting factorwise on pure tensors by
$(g_i)_i \cdot \bigotimes_i m_i = \bigotimes_i \rho_i(g_i)(m_i)$.

This module develops:
1. Componentwise conjugacy and product conjugacy-class bijections for dependent products
   (`Pi.isConj_iff`, `ConjClasses.piEquiv`, `ConjClasses.natCard_pi`).
2. Construction, functoriality, and structural comparison equivalences for
   `Representation.externalPiTensor` (`IntertwiningMap.externalPiTensor`,
   `Equiv.externalPiTensor`, empty, subsingleton, reindexing, binary `Fin 2`, and initial-slot
   `Fin.cons` decompositions).
3. Finite-dimensional character product and pairing factorization formulas
   (`Representation.char_externalPiTensor`, `Representation.characterPairing_externalPiTensor`),
   preservation of irreducibility over algebraically closed fields
   (`Representation.isIrreducible_externalPiTensor`), factor equivalence characterization
   (`Representation.nonempty_equiv_externalPiTensor_iff`), and complete classification of the
   irreducible representations of a finite product group
   (`Representation.existsUnique_nonempty_equiv_externalPiTensor`,
   `FDRep.externalPiTensor`, `FDRep.externalPiTensor_classification`).

## Main declarations

* `Pi.isConj_iff`, `ConjClasses.piEquiv`, `ConjClasses.natCard_pi`: componentwise conjugacy and
  multiplicativity of conjugacy-class cardinality over finite indexed products.
* `Representation.externalPiTensor`, `Representation.externalPiTensor_comp_diag`,
  `Representation.IntertwiningMap.externalPiTensor`, `Representation.Equiv.externalPiTensor`:
  indexed external tensor products, diagonal restriction comparison, and functoriality.
* `Representation.externalPiTensorIsEmptyEquiv`, `Representation.externalPiTensorSubsingletonEquiv`,
  `Representation.externalPiTensorReindexEquiv`, `Representation.externalPiTensorFinTwoEquiv`,
  `Representation.externalPiTensorFinConsEquiv`: canonical structural equivalences.
* `Representation.char_externalPiTensor`, `Representation.characterPairing_externalPiTensor`,
  `Representation.isIrreducible_externalPiTensor`,
  `Representation.nonempty_equiv_externalPiTensor_iff`,
  `Representation.existsUnique_nonempty_equiv_externalPiTensor`,
  `FDRep.externalPiTensor`, `FDRep.externalPiTensorEquiv`, `FDRep.externalPiTensorIsoOf`,
  `FDRep.externalPiTensor_classification`: character multiplicativity, irreducibility preservation,
  and product-group irreducible classification.

## References

* Prairie Wentworth-Nice, *A duality for nonabelian group codes*, arXiv:2402.17597 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti
open scoped TensorProduct

/-! ### Conjugacy classes of indexed product monoids -/

namespace Pi

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]

/-- Two elements of an indexed product of monoids are conjugate if and only if all of their
coordinates are conjugate. -/
theorem isConj_iff (a b : ∀ i, M i) :
    IsConj a b ↔ ∀ i, IsConj (a i) (b i) := by
  constructor
  · intro h i
    exact (Pi.evalMonoidHom M i).map_isConj h
  · intro h
    choose u hu using h
    let U : (∀ i, M i)ˣ :=
      { val := fun i ↦ (u i : M i)
        inv := fun i ↦ ((u i)⁻¹ : (M i)ˣ)
        val_inv := funext fun i ↦ Units.mul_inv (u i)
        inv_val := funext fun i ↦ Units.inv_mul (u i) }
    refine ⟨U, funext fun i ↦ ?_⟩
    exact (hu i).eq

end Pi

namespace ConjClasses

variable {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)]

/-- Conjugacy classes of an indexed product of monoids are canonically equivalent to tuples of
factor conjugacy classes. -/
noncomputable def piEquiv : ConjClasses (∀ i, M i) ≃ (∀ i, ConjClasses (M i)) :=
  Equiv.ofBijective (fun C i ↦ C.map (Pi.evalMonoidHom M i)) <| by
    constructor
    · intro C D h
      obtain ⟨a, rfl⟩ := mk_surjective C
      obtain ⟨b, rfl⟩ := mk_surjective D
      refine mk_eq_mk_iff_isConj.mpr ((Pi.isConj_iff a b).mpr fun i ↦ ?_)
      exact mk_eq_mk_iff_isConj.mp (congrFun h i)
    · intro C
      have hrep : ∀ i, ∃ a : M i, ConjClasses.mk a = C i := fun i ↦ mk_surjective (C i)
      choose a ha using hrep
      exact ⟨ConjClasses.mk a, funext ha⟩

/-- Evaluating `ConjClasses.piEquiv` on a class representative. -/
@[simp]
theorem piEquiv_mk (a : ∀ i, M i) (i : ι) :
    piEquiv M (ConjClasses.mk a) i = ConjClasses.mk (a i) :=
  rfl

/-- Evaluating the inverse of `ConjClasses.piEquiv` on a constant class tuple
`fun i ↦ mk (a i)`. -/
@[simp]
theorem piEquiv_symm_mk (a : ∀ i, M i) :
    (piEquiv M).symm (fun i ↦ ConjClasses.mk (a i)) = ConjClasses.mk a :=
  (piEquiv M).symm_apply_apply (ConjClasses.mk a)

/-- The carrier of a conjugacy class in `∀ i, M i` is the Cartesian product of its factor
class carriers. -/
@[simp]
theorem carrier_piEquiv_symm (C : ∀ i, ConjClasses (M i)) :
    ((piEquiv M).symm C).carrier = {x : ∀ i, M i | ∀ i, x i ∈ (C i).carrier} := by
  have hrep : ∀ i, ∃ a : M i, ConjClasses.mk a = C i := fun i ↦ mk_surjective (C i)
  choose a ha using hrep
  have hC : C = fun i ↦ ConjClasses.mk (a i) := funext fun i ↦ (ha i).symm
  subst hC
  ext x
  simp [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, Pi.isConj_iff]

/-- Over a finite index set, the number of conjugacy classes of a product monoid equals the
product of the factor conjugacy-class counts. -/
theorem natCard_pi [Finite ι] :
    Nat.card (ConjClasses (∀ i, M i)) = ∏ᶠ i, Nat.card (ConjClasses (M i)) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [Nat.card_congr (piEquiv M), Nat.card_pi, finprod_eq_prod_of_fintype]

end ConjClasses

/-! ### Indexed external tensor products of representations -/

namespace Representation

section Monoid

universe u v w w' x y z

variable {R : Type u} {ι : Type w} {κ : Type w'} {G : ι → Type v} {M : ι → Type x}
  [CommSemiring R] [∀ i, Monoid (G i)] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- **The indexed external tensor product** of a family of representations `ρ i` of monoids `G i`
on `M i`: the representation of `∀ i, G i` on `⨂[R] i, M i` acting coordinatewise on pure
tensors. -/
noncomputable def externalPiTensor (ρ : ∀ i, Representation R (G i) (M i)) :
    Representation R (∀ i, G i) (⨂[R] i, M i) :=
  Representation.piTensorProduct fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)

/-- Definitional unfolding of `Representation.externalPiTensor`. -/
theorem externalPiTensor_def (ρ : ∀ i, Representation R (G i) (M i)) :
    externalPiTensor ρ =
      Representation.piTensorProduct fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i) :=
  rfl

/-- Action of `Representation.externalPiTensor` on `⨂[R] i, M i`. -/
theorem externalPiTensor_apply (ρ : ∀ i, Representation R (G i) (M i)) (g : ∀ i, G i) :
    externalPiTensor ρ g = PiTensorProduct.map fun i ↦ ρ i (g i) := by
  rw [externalPiTensor_def, piTensorProduct_apply]
  rfl

/-- Action of `Representation.externalPiTensor` on a pure tensor. -/
@[simp, grind =]
theorem externalPiTensor_apply_tprod (ρ : ∀ i, Representation R (G i) (M i))
    (g : ∀ i, G i) (m : ∀ i, M i) :
    externalPiTensor ρ g (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ ρ i (g i) (m i) := by
  rw [externalPiTensor_apply, PiTensorProduct.map_tprod]

/-- Pulling an indexed external tensor product back along the diagonal homomorphism `H →* ∀ i, H`
recovers `Representation.piTensorProduct`. -/
@[simp]
theorem externalPiTensor_comp_diag {H : Type v} [Monoid H] {M' : ι → Type x}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (ρ : ∀ i, Representation R H (M' i)) :
    (externalPiTensor ρ).comp (MonoidHom.pi fun _ : ι ↦ MonoidHom.id H) =
      piTensorProduct ρ := by
  ext g : 1
  simp [externalPiTensor_apply, piTensorProduct_apply]

/-- Pulling an indexed external tensor product back along a product of monoid homomorphisms acts
factorwise on the factor representations. -/
@[simp]
theorem externalPiTensor_comp_piMap {G' : ι → Type*} [∀ i, Monoid (G' i)]
    (ρ : ∀ i, Representation R (G i) (M i)) (φ : ∀ i, G' i →* G i) :
    (externalPiTensor ρ).comp (MonoidHom.pi fun i ↦ (φ i).comp (Pi.evalMonoidHom G' i)) =
      externalPiTensor fun i ↦ (ρ i).comp (φ i) := by
  ext g : 1
  simp [externalPiTensor_apply]

section Functoriality

variable {N : ι → Type y} {P : ι → Type z}
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
  {ρ : ∀ i, Representation R (G i) (M i)}
  {τ : ∀ i, Representation R (G i) (N i)}
  {υ : ∀ i, Representation R (G i) (P i)}

/-- Factorwise intertwining map between indexed external tensor products induced by a family of
factorwise intertwining maps `f i : (ρ i).IntertwiningMap (τ i)`. -/
noncomputable def IntertwiningMap.externalPiTensor
    (f : ∀ i, (ρ i).IntertwiningMap (τ i)) :
    (Representation.externalPiTensor ρ).IntertwiningMap (Representation.externalPiTensor τ) where
  toLinearMap := PiTensorProduct.map fun i ↦ (f i).toLinearMap
  isIntertwining' g := by
    ext m
    simp [(f _).isIntertwining]

/-- Underlying `R`-linear map of `Representation.IntertwiningMap.externalPiTensor`. -/
@[simp]
theorem IntertwiningMap.externalPiTensor_toLinearMap
    (f : ∀ i, (ρ i).IntertwiningMap (τ i)) :
    (IntertwiningMap.externalPiTensor f).toLinearMap =
      PiTensorProduct.map fun i ↦ (f i).toLinearMap :=
  rfl

/-- Evaluation of `Representation.IntertwiningMap.externalPiTensor` on a pure tensor. -/
@[simp, grind =]
theorem IntertwiningMap.externalPiTensor_apply_tprod
    (f : ∀ i, (ρ i).IntertwiningMap (τ i)) (m : ∀ i, M i) :
    IntertwiningMap.externalPiTensor f (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ f i (m i) :=
  PiTensorProduct.map_tprod _ m

/-- `Representation.IntertwiningMap.externalPiTensor` preserves identity maps. -/
@[simp]
theorem IntertwiningMap.externalPiTensor_id :
    IntertwiningMap.externalPiTensor (fun i ↦ IntertwiningMap.id (ρ i)) =
      IntertwiningMap.id (Representation.externalPiTensor ρ) :=
  IntertwiningMap.ext PiTensorProduct.map_id

/-- `Representation.IntertwiningMap.externalPiTensor` preserves composition. -/
@[simp]
theorem IntertwiningMap.externalPiTensor_comp
    (g : ∀ i, (τ i).IntertwiningMap (υ i)) (f : ∀ i, (ρ i).IntertwiningMap (τ i)) :
    IntertwiningMap.externalPiTensor (fun i ↦ (g i).comp (f i)) =
      (IntertwiningMap.externalPiTensor g).comp (IntertwiningMap.externalPiTensor f) :=
  IntertwiningMap.ext (PiTensorProduct.map_comp _ _)

/-- Factorwise equivalence between indexed external tensor-product representations induced by a
family of factorwise representation equivalences `e i : (ρ i).Equiv (τ i)`. -/
noncomputable def Equiv.externalPiTensor (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Representation.externalPiTensor ρ).Equiv (Representation.externalPiTensor τ) :=
  .mk (PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv) fun g ↦ by
    have hmap : (PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv).toLinearMap =
        (IntertwiningMap.externalPiTensor fun i ↦ (e i).toIntertwiningMap).toLinearMap :=
      (IntertwiningMap.externalPiTensor_toLinearMap _).symm
    rw [hmap]
    exact (IntertwiningMap.externalPiTensor fun i ↦ (e i).toIntertwiningMap).isIntertwining' g

/-- Underlying `R`-linear equivalence of `Representation.Equiv.externalPiTensor`. -/
@[simp]
theorem Equiv.externalPiTensor_toLinearEquiv (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Equiv.externalPiTensor e).toLinearEquiv = PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv :=
  rfl

/-- Underlying intertwining map of `Representation.Equiv.externalPiTensor`. -/
@[simp]
theorem Equiv.externalPiTensor_toIntertwiningMap (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Equiv.externalPiTensor e).toIntertwiningMap =
      IntertwiningMap.externalPiTensor fun i ↦ (e i).toIntertwiningMap :=
  IntertwiningMap.ext (IntertwiningMap.externalPiTensor_toLinearMap _).symm

/-- Underlying `R`-linear map of `Representation.Equiv.externalPiTensor`. -/
@[simp]
theorem Equiv.externalPiTensor_toLinearMap (e : ∀ i, (ρ i).Equiv (τ i)) :
    (Equiv.externalPiTensor e).toLinearMap = PiTensorProduct.map fun i ↦ (e i).toLinearMap :=
  rfl

/-- Evaluation of `Representation.Equiv.externalPiTensor` on a pure tensor. -/
@[simp, grind =]
theorem Equiv.externalPiTensor_apply_tprod (e : ∀ i, (ρ i).Equiv (τ i)) (m : ∀ i, M i) :
    Equiv.externalPiTensor e (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun i ↦ e i (m i) :=
  PiTensorProduct.congr_tprod (fun i ↦ (e i).toLinearEquiv) m

/-- Evaluation of the inverse of `Representation.Equiv.externalPiTensor` on a pure tensor. -/
@[simp, grind =]
theorem Equiv.externalPiTensor_symm_apply_tprod (e : ∀ i, (ρ i).Equiv (τ i)) (n : ∀ i, N i) :
    (Equiv.externalPiTensor e).symm (PiTensorProduct.tprod R n) =
      PiTensorProduct.tprod R fun i ↦ (e i).symm (n i) :=
  PiTensorProduct.congr_symm_tprod (fun i ↦ (e i).toLinearEquiv) n

/-- `Representation.Equiv.externalPiTensor` preserves the identity equivalence. -/
@[simp]
theorem Equiv.externalPiTensor_refl :
    Equiv.externalPiTensor (fun i ↦ Equiv.refl (ρ i)) =
      Equiv.refl (Representation.externalPiTensor ρ) :=
  Equiv.toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective PiTensorProduct.map_id

/-- `Representation.Equiv.externalPiTensor` commutes with inverses. -/
@[simp]
theorem Equiv.externalPiTensor_symm (e : ∀ i, (ρ i).Equiv (τ i)) :
    Equiv.externalPiTensor (fun i ↦ (e i).symm) = (Equiv.externalPiTensor e).symm :=
  Equiv.toLinearEquiv_injective rfl

/-- `Representation.Equiv.externalPiTensor` preserves composition. -/
@[simp]
theorem Equiv.externalPiTensor_trans (e : ∀ i, (ρ i).Equiv (τ i))
    (f : ∀ i, (τ i).Equiv (υ i)) :
    Equiv.externalPiTensor (fun i ↦ (e i).trans (f i)) =
      (Equiv.externalPiTensor e).trans (Equiv.externalPiTensor f) :=
  Equiv.toLinearEquiv_injective <| LinearEquiv.toLinearMap_injective <|
    PiTensorProduct.map_comp _ _

end Functoriality

section Structural

/-- Over an empty index type `ι`, `externalPiTensor ρ` is canonically equivalent to the trivial
representation on `R`. -/
noncomputable def externalPiTensorIsEmptyEquiv [IsEmpty ι]
    (ρ : ∀ i, Representation R (G i) (M i)) :
    (externalPiTensor ρ).Equiv (trivial R (∀ i, G i) R) :=
  piTensorProductIsEmptyEquiv fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)

/-- Over a subsingleton index type `ι` containing `i₀ : ι`, `externalPiTensor ρ` is canonically
equivalent to the pullback of `ρ i₀` along coordinate evaluation at `i₀`. -/
noncomputable def externalPiTensorSubsingletonEquiv [Subsingleton ι]
    (ρ : ∀ i, Representation R (G i) (M i)) (i₀ : ι) :
    (externalPiTensor ρ).Equiv ((ρ i₀).comp (Pi.evalMonoidHom G i₀)) :=
  piTensorProductSubsingletonEquiv (fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)) i₀

/-- Multiplicative equivalence reindexing a dependent product of monoids along `α : ι ≃ κ`. -/
def mulEquivPiCongrLeft (M' : κ → Type v) [∀ j, Monoid (M' j)] (α : ι ≃ κ) :
    (∀ i, M' (α i)) ≃* (∀ j, M' j) where
  toEquiv := Equiv.piCongrLeft M' α
  map_mul' f g := funext fun j ↦ by
    obtain ⟨i, rfl⟩ := α.surjective j
    simp

/-- Reindexing an indexed external tensor product along `α : ι ≃ κ`. -/
noncomputable def externalPiTensorReindexEquiv {G' : κ → Type v} {M' : κ → Type x}
    [∀ j, Monoid (G' j)] [∀ j, AddCommMonoid (M' j)] [∀ j, Module R (M' j)]
    (ρ : ∀ j, Representation R (G' j) (M' j)) (α : ι ≃ κ) :
    (externalPiTensor fun i ↦ ρ (α i)).Equiv
      ((externalPiTensor ρ).comp (mulEquivPiCongrLeft G' α).toMonoidHom) :=
  .mk (PiTensorProduct.reindex R M' α.symm).symm fun g ↦ by
    rw [externalPiTensor_apply, MonoidHom.comp_apply, externalPiTensor_apply]
    have hg : (fun i ↦ ρ (α i) (g i)) =
        fun i ↦ ρ (α i) (mulEquivPiCongrLeft G' α g (α i)) := by
      ext i
      simp [mulEquivPiCongrLeft]
    rw [hg]
    exact (PiTensorProduct.map_comp_reindex_symm
      (fun j ↦ ρ j (mulEquivPiCongrLeft G' α g j)) α.symm).symm

/-- Multiplicative equivalence splitting `(∀ i : Fin (n + 1), G' i)` into `G' 0 × ∀ j : Fin n,
G' j.succ`. -/
def mulEquivFinCons {n : ℕ} (G' : Fin (n + 1) → Type v) [∀ i, Monoid (G' i)] :
    G' 0 × (∀ j : Fin n, G' j.succ) ≃* (∀ i : Fin (n + 1), G' i) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)
  map_mul' _ _ := funext (Fin.cases rfl fun _ ↦ rfl)

/-- Splitting off slot `0 : Fin (n + 1)` of a `Fin (n + 1)`-indexed external tensor product via
`mulEquivFinCons`. -/
noncomputable def externalPiTensorFinConsEquiv {n : ℕ} {G' : Fin (n + 1) → Type v}
    {M' : Fin (n + 1) → Type x}
    [∀ i, Monoid (G' i)] [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (ρ : ∀ i : Fin (n + 1), Representation R (G' i) (M' i)) :
    ((ρ 0).externalTensor (externalPiTensor fun j : Fin n ↦ ρ j.succ)).Equiv
      ((externalPiTensor ρ).comp (mulEquivFinCons G').toMonoidHom) :=
  .mk (PiTensorProduct.finConsEquiv R M') fun p ↦ by
    refine TensorProduct.ext (LinearMap.ext fun x₀ ↦ PiTensorProduct.ext <|
      MultilinearMap.ext fun m ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      externalTensor_apply_tmul, externalPiTensor_apply_tprod,
      PiTensorProduct.finConsEquiv_tmul, MonoidHom.comp_apply]
    exact congrArg (PiTensorProduct.tprod R) (funext (Fin.cases rfl fun _ ↦ rfl))

/-- Multiplicative equivalence identifying `∀ i : Fin 2, G₂ i` with `G₂ 0 × G₂ 1`. -/
def mulEquivFinTwo (G₂ : Fin 2 → Type v) [∀ i, Monoid (G₂ i)] :
    (∀ i : Fin 2, G₂ i) ≃* G₂ 0 × G₂ 1 where
  toFun f := (f 0, f 1)
  invFun p := Fin.cases p.1 (Fin.cases p.2 finZeroElim)
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := Prod.ext rfl rfl
  map_mul' _ _ := Prod.ext rfl rfl

/-- Canonical equivalence identifying a `Fin 2`-indexed external tensor product with the binary
external tensor product `((ρ 0).externalTensor (ρ 1)).comp (mulEquivFinTwo G₂).toMonoidHom`. -/
noncomputable def externalPiTensorFinTwoEquiv {G₂ : Fin 2 → Type v} {M₂ : Fin 2 → Type x}
    [∀ i, Monoid (G₂ i)] [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
    (ρ : ∀ i : Fin 2, Representation R (G₂ i) (M₂ i)) :
    (externalPiTensor ρ).Equiv
      (((ρ 0).externalTensor (ρ 1)).comp (mulEquivFinTwo G₂).toMonoidHom) :=
  .mk (PiTensorProduct.finTwoEquiv R M₂) fun g ↦
    LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, externalPiTensor_apply,
        MonoidHom.comp_apply, externalTensor_apply]
      exact PiTensorProduct.finTwoEquiv_map_apply (fun i ↦ ρ i (g i)) z

end Structural

end Monoid

/-! ### Characters, irreducibility, and classification for product groups -/

section CharacterAndClassification

universe u v w x y

variable {k : Type u} [Field k]

/-- Over a field `k` and a finite index set `ι`, the trace character of `externalPiTensor ρ` on
finite-dimensional `k`-vector spaces equals the product `∏ i, (ρ i).character (g i)`. -/
@[simp, grind =]
theorem char_externalPiTensor {ι : Type w} {G : ι → Type v} {M : ι → Type x}
    [Fintype ι] [∀ i, Monoid (G i)] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, FiniteDimensional k (M i)]
    (ρ : ∀ i, Representation k (G i) (M i)) (g : ∀ i, G i) :
    (externalPiTensor ρ).character g = ∏ i, (ρ i).character (g i) := by
  rw [Representation.character, externalPiTensor_apply]
  exact PiTensorProduct.trace_map fun i ↦ ρ i (g i)

/-- The character pairing of two finite-dimensional indexed external tensor products factors as the
product of the factorwise character pairings. -/
@[simp]
theorem characterPairing_externalPiTensor {ι : Type w} {G : ι → Type v}
    {M : ι → Type x} {N : ι → Type y}
    [Fintype ι] [DecidableEq ι] [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] [∀ i, FiniteDimensional k (N i)]
    (ρ : ∀ i, Representation k (G i) (M i)) (σ : ∀ i, Representation k (G i) (N i)) :
    ClassFunction.characterPairing (ClassFunction.ofCharacter (externalPiTensor ρ))
        (ClassFunction.ofCharacter (externalPiTensor σ)) =
      ∏ i, ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ i))
        (ClassFunction.ofCharacter (σ i)) := by
  rw [ClassFunction.characterPairing_ofCharacter (externalPiTensor ρ) (externalPiTensor σ)]
  simp_rw [ClassFunction.characterPairing_ofCharacter, char_externalPiTensor,
    Nat.card_pi, Nat.cast_prod, Pi.inv_apply]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, ← Finset.prod_inv_distrib]
  congr 1
  refine Fintype.sum_congr _ _ fun g ↦ ?_
  exact (Finset.prod_mul_distrib).symm

private theorem isIrreducible_of_comp_mulEquiv {G₁ G₂ V : Type*} [Monoid G₁] [Monoid G₂]
    [AddCommGroup V] [Module k V] (ρ : Representation k G₂ V) (e : G₁ ≃* G₂)
    (h : Representation.IsIrreducible (ρ.comp e.toMonoidHom)) : ρ.IsIrreducible := by
  have := h.nontrivial
  refine ⟨fun N ↦ ?_⟩
  let N' : Subrepresentation (ρ.comp e.toMonoidHom) :=
    { toSubmodule := N.toSubmodule
      apply_mem_toSubmodule := fun g _ hv ↦ N.apply_mem_toSubmodule (e g) hv }
  rcases h.eq_bot_or_eq_top N' with hbot | htop
  · left
    exact Subrepresentation.toSubmodule_injective
      (congrArg (fun S : Subrepresentation (ρ.comp e.toMonoidHom) ↦ S.toSubmodule) hbot)
  · right
    exact Subrepresentation.toSubmodule_injective
      (congrArg (fun S : Subrepresentation (ρ.comp e.toMonoidHom) ↦ S.toSubmodule) htop)

private theorem isIrreducible_of_equiv {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (h : ρ.IsIrreducible) : σ.IsIrreducible :=
  isIrreducible_of_linearEquiv e.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) h

private theorem isIrreducible_externalPiTensor_fin [IsAlgClosed k] :
    ∀ (n : ℕ) {G : Fin n → Type v} {M : Fin n → Type x}
      [∀ i, Monoid (G i)] [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
      [∀ i, FiniteDimensional k (M i)]
      (ρ : ∀ i, Representation k (G i) (M i)),
      (∀ i, (ρ i).IsIrreducible) → (externalPiTensor ρ).IsIrreducible
  | 0, _, _, _, _, _, _, ρ, _ =>
      isIrreducible_of_equiv (externalPiTensorIsEmptyEquiv ρ).symm isIrreducible_trivial_self
  | n + 1, G, M, _, _, _, _, ρ, hρ => by
      have htail : (externalPiTensor fun j : Fin n ↦ ρ j.succ).IsIrreducible :=
        isIrreducible_externalPiTensor_fin n (fun j : Fin n ↦ ρ j.succ) (fun j ↦ hρ j.succ)
      have hprod :
          ((ρ 0).externalTensor (externalPiTensor fun j : Fin n ↦ ρ j.succ)).IsIrreducible :=
        isIrreducible_externalTensor _ _ (hρ 0) htail
      exact isIrreducible_of_comp_mulEquiv (externalPiTensor ρ) (mulEquivFinCons G)
        (isIrreducible_of_equiv (externalPiTensorFinConsEquiv ρ) hprod)

/-- **Indexed external tensor products of finite-dimensional irreducibles are irreducible.** Over
an algebraically closed field `k`, the indexed external tensor product of finitely many
finite-dimensional irreducible representations is irreducible. -/
theorem isIrreducible_externalPiTensor [IsAlgClosed k] {ι : Type w} {G : ι → Type v}
    {M : ι → Type x} [Finite ι] [∀ i, Monoid (G i)] [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] [∀ i, FiniteDimensional k (M i)]
    (ρ : ∀ i, Representation k (G i) (M i)) (hρ : ∀ i, (ρ i).IsIrreducible) :
    (externalPiTensor ρ).IsIrreducible := by
  classical
  let _ := Fintype.ofFinite ι
  let α : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin : (externalPiTensor fun i ↦ ρ (α i)).IsIrreducible :=
    isIrreducible_externalPiTensor_fin (Fintype.card ι) (fun i ↦ ρ (α i)) (fun i ↦ hρ (α i))
  exact isIrreducible_of_comp_mulEquiv (externalPiTensor ρ) (mulEquivPiCongrLeft G α)
    (isIrreducible_of_equiv (externalPiTensorReindexEquiv ρ α) hfin)

/-- Over an algebraically closed field in which each finite factor group order `|G i|` is
invertible, two indexed external tensor products of irreducibles are equivalent if and only if
every factor pair is equivalent. -/
@[simp]
theorem nonempty_equiv_externalPiTensor_iff [IsAlgClosed k] {ι : Type w} {G : ι → Type v}
    {M : ι → Type x} {N : ι → Type y}
    [Finite ι] [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Invertible (Nat.card (G i) : k)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
    (ρ : ∀ i, Representation k (G i) (M i)) (σ : ∀ i, Representation k (G i) (N i))
    [∀ i, (ρ i).IsIrreducible] [∀ i, (σ i).IsIrreducible] :
    Nonempty ((externalPiTensor ρ).Equiv (externalPiTensor σ)) ↔
      ∀ i, Nonempty ((ρ i).Equiv (σ i)) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : ∀ i, Fintype (G i) := fun i ↦ Fintype.ofFinite (G i)
  have _ : ∀ i, FiniteDimensional k (M i) := fun i ↦ (ρ i).asModuleEquiv.finiteDimensional
  have _ : ∀ i, FiniteDimensional k (N i) := fun i ↦ (σ i).asModuleEquiv.finiteDimensional
  constructor
  · rintro ⟨e⟩
    have he : ClassFunction.ofCharacter (externalPiTensor ρ) =
        ClassFunction.ofCharacter (externalPiTensor σ) :=
      Subtype.ext (funext fun p ↦ by
        simpa only [ClassFunction.ofCharacter_apply] using congrFun (char_iso e) p)
    have hpair :
        ∏ i : ι, ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ i))
          (ClassFunction.ofCharacter (σ i)) = 1 := by
      calc
        ∏ i : ι, ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ i))
            (ClassFunction.ofCharacter (σ i))
          = ClassFunction.characterPairing (ClassFunction.ofCharacter (externalPiTensor ρ))
              (ClassFunction.ofCharacter (externalPiTensor σ)) :=
            (characterPairing_externalPiTensor ρ σ).symm
        _ = ClassFunction.characterPairing (ClassFunction.ofCharacter (externalPiTensor ρ))
              (ClassFunction.ofCharacter (externalPiTensor ρ)) := by rw [← he]
        _ = ∏ i : ι, ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ i))
              (ClassFunction.ofCharacter (ρ i)) :=
            characterPairing_externalPiTensor ρ ρ
        _ = 1 := by
            simp [ClassFunction.characterPairing_ofCharacter_self]
    intro i
    by_contra h
    have : IsEmpty ((ρ i).Equiv (σ i)) := not_nonempty_iff.mp h
    have hzero := ClassFunction.characterPairing_ofCharacter_eq_zero (σ i) (ρ i) inferInstance
    rw [ClassFunction.characterPairing_symm] at hzero
    have hprod0 :
        ∏ j : ι, ClassFunction.characterPairing (ClassFunction.ofCharacter (ρ j))
          (ClassFunction.ofCharacter (σ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [hprod0] at hpair
    exact zero_ne_one hpair
  · intro h
    exact ⟨Equiv.externalPiTensor fun i ↦ (h i).some⟩

/-- **Classification of irreducibles of a finite indexed product group.** Over an algebraically
closed field in which every factor group order is invertible, every irreducible representation of
`∀ i, G i` is an indexed external tensor product of a unique tuple of canonical irreducible models
`TauCeti.irreducibleRepresentation k (p i)`. -/
theorem existsUnique_nonempty_equiv_externalPiTensor [IsAlgClosed k]
    {ι : Type w} {G : ι → Type v} [Finite ι]
    [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, Invertible (Nat.card (G i) : k)]
    {U : Type*} [AddCommGroup U] [Module k U]
    (τ : Representation k (∀ i, G i) U) [τ.IsIrreducible] :
    ∃! p : ∀ i : ι, Fin (Nat.card (ConjClasses (G i))),
      Nonempty (τ.Equiv (externalPiTensor fun i ↦ irreducibleRepresentation k (p i))) := by
  classical
  let _ := Fintype.ofFinite ι
  let R := fun p : ∀ i : ι, Fin (Nat.card (ConjClasses (G i))) ↦
    externalPiTensor fun i ↦ irreducibleRepresentation k (p i)
  have hirr : ∀ p, (R p).IsIrreducible := fun p ↦
    isIrreducible_externalPiTensor (fun i ↦ irreducibleRepresentation k (p i)) fun _ ↦ inferInstance
  have hinj : ∀ p q, Nonempty ((R p).Equiv (R q)) → p = q := by
    intro p q hpq
    have hfac := (nonempty_equiv_externalPiTensor_iff
      (fun i ↦ irreducibleRepresentation k (p i))
      (fun i ↦ irreducibleRepresentation k (q i))).mp hpq
    funext i
    exact (TauCeti.Representation.nonempty_equiv_iff_eq _
      (pairwise_isEmpty_equiv_irreducibleRepresentation k)).mp (hfac i)
  have hind : Pairwise fun p q ↦ IsEmpty ((R p).Equiv (R q)) :=
    fun p q hpq ↦ not_nonempty_iff.mp fun h ↦ hpq (hinj p q h)
  have hcard :
      Nat.card (∀ i : ι, Fin (Nat.card (ConjClasses (G i)))) =
        Nat.card (ConjClasses (∀ i, G i)) := by
    rw [Nat.card_pi, ConjClasses.natCard_pi, finprod_eq_prod_of_fintype]
    simp
  have hunit : IsUnit (Nat.card (∀ i, G i) : k) := by
    rw [Nat.card_pi, Nat.cast_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun i _ ↦ isUnit_of_invertible (Nat.card (G i) : k)
  let _ : Invertible (Nat.card (∀ i, G i) : k) := hunit.invertible
  obtain ⟨p, hp⟩ := ClassFunction.exists_nonempty_equiv R hind hcard τ
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  exact hinj q p ⟨hq.some.symm.trans hp.some⟩

end CharacterAndClassification

end Representation

namespace FDRep

open CategoryTheory

universe u v w

section

variable {k : Type u} [Field k]
  {ι : Type w} {G : ι → Type v} [Finite ι] [∀ i, Group (G i)]

/-- Bundled finite-dimensional indexed external tensor product in `FDRep k (∀ i, G i)`, obtained
by shrinking `⨂[k] i, (V i).V` into the universe of `k` via `FDRep.ofShrink`. -/
noncomputable def externalPiTensor (V : ∀ i, FDRep k (G i)) : FDRep k (∀ i, G i) :=
  let _ := Fintype.ofFinite ι
  FDRep.ofShrink (Representation.externalPiTensor fun i ↦ (V i).ρ)

/-- Definitional unfolding of `FDRep.externalPiTensor`. -/
theorem externalPiTensor_def (V : ∀ i, FDRep k (G i)) :
    externalPiTensor V =
      (let _ := Fintype.ofFinite ι
      FDRep.ofShrink (Representation.externalPiTensor fun i ↦ (V i).ρ)) :=
  rfl

/-- Canonical representation equivalence between `(FDRep.externalPiTensor V).ρ` and the unbundled
indexed external tensor product `Representation.externalPiTensor fun i ↦ (V i).ρ`. -/
noncomputable def externalPiTensorEquiv (V : ∀ i, FDRep k (G i)) :
    Representation.Equiv (externalPiTensor V).ρ
      (Representation.externalPiTensor fun i ↦ (V i).ρ) :=
  let _ := Fintype.ofFinite ι
  FDRep.ofShrinkEquiv (Representation.externalPiTensor fun i ↦ (V i).ρ)

/-- Bundled `FDRep` classification: every simple representation of `∀ i, G i` is isomorphic to
`FDRep.externalPiTensor V` for a family of simple factor representations `V i : FDRep k (G i)`,
unique up to factorwise isomorphism. -/
theorem externalPiTensor_classification [IsAlgClosed k]
    [∀ i, Finite (G i)] [∀ i, Invertible (Nat.card (G i) : k)]
    (X : FDRep k (∀ i, G i)) [Simple X] :
    ∃ V : ∀ i, FDRep k (G i), (∀ i, Simple (V i)) ∧
      Nonempty (X ≅ externalPiTensor V) ∧
      ∀ W : ∀ i, FDRep k (G i), (∀ i, Simple (W i)) →
        Nonempty (X ≅ externalPiTensor W) →
        ∀ i, Nonempty (V i ≅ W i) := by
  have _ := isIrreducible_of_simple X
  obtain ⟨p, ⟨e⟩, -⟩ := Representation.existsUnique_nonempty_equiv_externalPiTensor X.ρ
  let V : ∀ i, FDRep k (G i) := fun i ↦ FDRep.of (irreducibleRepresentation k (p i))
  have hV : ∀ i, Simple (V i) := fun i ↦ (simple_iff_isIrreducible (V i)).mpr (by
    simpa only [V, of_ρ'] using
      (inferInstance : (irreducibleRepresentation k (p i)).IsIrreducible))
  let eX := e.trans (externalPiTensorEquiv V).symm
  have isoX : X ≅ externalPiTensor V :=
    eX.toLinearEquiv.toFDRepIso fun g x ↦
      LinearMap.congr_fun (eX.toIntertwiningMap.isIntertwining' g) x
  refine ⟨V, hV, ⟨isoX⟩, fun W hW ⟨j⟩ i ↦ ?_⟩
  have _ := fun s ↦ isIrreducible_of_simple (V s)
  have _ := fun s ↦ hW s
  have _ := fun s ↦ isIrreducible_of_simple (W s)
  let eVW :=
    ((externalPiTensorEquiv V).symm.trans (isoToEquiv (isoX.symm ≪≫ j))).trans
      (externalPiTensorEquiv W)
  have hfac :=
    (Representation.nonempty_equiv_externalPiTensor_iff
      (fun s ↦ (V s).ρ) (fun s ↦ (W s).ρ)).mp ⟨eVW⟩ i
  exact ⟨hfac.some.toLinearEquiv.toFDRepIso fun a x ↦
    LinearMap.congr_fun (hfac.some.toIntertwiningMap.isIntertwining' a) x⟩

end

/-- When the index type `ι` lies in the same universe as `k`, `FDRep.externalPiTensor V` is
canonically isomorphic to `FDRep.of (Representation.externalPiTensor fun i ↦ (V i).ρ)`. -/
noncomputable def externalPiTensorIsoOf {k : Type u} [Field k] {ι : Type u} [Finite ι]
    {G : ι → Type v} [∀ i, Group (G i)] (V : ∀ i, FDRep k (G i)) :
    externalPiTensor V ≅ FDRep.of (Representation.externalPiTensor fun i ↦ (V i).ρ) :=
  let _ := Fintype.ofFinite ι
  let e := externalPiTensorEquiv V
  e.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

end FDRep
