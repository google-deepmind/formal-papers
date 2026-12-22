module

public import PaperLib.LinearAlgebra.FreeModule.ModuleWithEndo.InvariantSubmodule
public import Mathlib.LinearAlgebra.Contraction

import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Multiplicative Kronecker Tensor Products, Limits, Duals, and Unipotent Maps

This module constructs the multiplicative Kronecker tensor product on the category of modules with
endomorphism over a commutative ring, together with invariant quotients, products, direct sums,
contragredient duals, internal homomorphism and conjugation objects, unipotent endomorphisms,
indecomposable objects, and standard unipotent Jordan blocks:
1. The multiplicative Kronecker tensor product `kroneckerTensorObj` equipping $M_X \otimes_R M_Y$
   with $f_X \otimes f_Y$, functoriality on morphisms and isomorphisms (`kroneckerTensorHom`,
   `kroneckerTensorIso`), unitors, associator, and braiding (`kroneckerLeftUnitor`,
   `kroneckerRightUnitor`, `kroneckerAssociator`, `kroneckerBraiding`), and preservation of
   freeness, finite generation, and bijectivity.
2. Invariant quotients (`quotientObj`, `mkQHom`), binary and indexed products (`prodObj`, `piObj`),
   and indexed direct sums (`directSumObj`, `directSumComponentHom`,
   `directSumLinearEquivFinitePi`) with bounded-support finiteness and bijectivity criteria.
3. Contragredient duals (`dualInvObj`), internal homomorphism and conjugation objects
   (`internalHomObj`, `endConjObj`), contraction and double-evaluation isomorphisms
   (`dualTensorHomIso`, `evalDualInvIso`), unipotent endomorphisms (`IsUnipotentEndo`),
   indecomposable objects (`IsIndecomposable`), and rank-$n$ unipotent Jordan blocks
   (`nilpotentShift`, `unipotentJordanBlock`).

## Main declarations

- `ModuleWithEndo.kroneckerTensorObj`, `ModuleWithEndo.kroneckerTensorHom`,
  `ModuleWithEndo.kroneckerTensorIso`, `ModuleWithEndo.kroneckerLeftUnitor`,
  `ModuleWithEndo.kroneckerRightUnitor`, `ModuleWithEndo.kroneckerAssociator`,
  `ModuleWithEndo.kroneckerBraiding`: multiplicative Kronecker tensor product and coherence
  isomorphisms.
- `ModuleWithEndo.quotientObj`, `ModuleWithEndo.mkQHom`, `ModuleWithEndo.prodObj`,
  `ModuleWithEndo.piObj`, `ModuleWithEndo.directSumObj`, `ModuleWithEndo.directSumComponentHom`,
  `ModuleWithEndo.directSumLinearEquivFinitePi`: invariant quotients, products, and direct sums.
- `ModuleWithEndo.dualInvObj`, `ModuleWithEndo.internalHomObj`, `ModuleWithEndo.endConjObj`,
  `ModuleWithEndo.dualTensorHomIso`, `ModuleWithEndo.evalDualInvIso`: contragredient dual,
  internal homomorphism, and conjugation objects with canonical isomorphisms.
- `ModuleWithEndo.IsUnipotentEndo`, `ModuleWithEndo.IsIndecomposable`,
  `ModuleWithEndo.nilpotentShift`, `ModuleWithEndo.unipotentJordanBlock`: unipotency,
  indecomposability, nilpotent upper shift, and rank-$n$ unipotent Jordan block.
-/

public section

namespace PaperLib

section KroneckerTensor

universe u

open TensorProduct CategoryTheory

namespace ModuleWithEndo

variable {R : Type u} [CommRing R]

/-- Multiplicative Kronecker tensor product of two objects $X, Y \in \mathrm{Mod}_R^{\mathrm{end}}$,
equipping $X.M \otimes_R Y.M$ with the multiplicative tensor endomorphism $f_X \otimes f_Y$. -/
noncomputable abbrev kroneckerTensorObj (X Y : ModuleWithEndo.{u} R) : ModuleWithEndo.{u} R where
  M := X.M ⊗[R] Y.M
  endo := TensorProduct.map X.endo Y.endo

/-- Equational unfolding of `kroneckerTensorObj`. -/
lemma kroneckerTensorObj_def (X Y : ModuleWithEndo.{u} R) :
    X.kroneckerTensorObj Y = { M := X.M ⊗[R] Y.M, endo := TensorProduct.map X.endo Y.endo } :=
  rfl

/-- Underlying carrier of `X.kroneckerTensorObj Y`. -/
lemma kroneckerTensorObj_M (X Y : ModuleWithEndo.{u} R) :
    (X.kroneckerTensorObj Y).M = (X.M ⊗[R] Y.M) :=
  rfl

/-- Distinguished endomorphism of `X.kroneckerTensorObj Y`. -/
lemma kroneckerTensorObj_endo (X Y : ModuleWithEndo.{u} R) :
    (X.kroneckerTensorObj Y).endo = TensorProduct.map X.endo Y.endo :=
  rfl

/-- Action of `(X.kroneckerTensorObj Y).endo` on a pure tensor $x \otimes y$. -/
lemma kroneckerTensorObj_endo_tmul (X Y : ModuleWithEndo.{u} R) (x : X.M) (y : Y.M) :
    (X.kroneckerTensorObj Y).endo (x ⊗ₜ[R] y) = X.endo x ⊗ₜ[R] Y.endo y :=
  rfl

/-- Freeness of underlying $R$-modules is preserved by `kroneckerTensorObj`. -/
lemma kroneckerTensorObj_free (X Y : ModuleWithEndo.{u} R)
    [Module.Free R X.M] [Module.Free R Y.M] :
    Module.Free R (X.kroneckerTensorObj Y).M :=
  inferInstance

/-- Finite generation of underlying $R$-modules is preserved by `kroneckerTensorObj`. -/
lemma kroneckerTensorObj_finite (X Y : ModuleWithEndo.{u} R)
    [Module.Finite R X.M] [Module.Finite R Y.M] :
    Module.Finite R (X.kroneckerTensorObj Y).M :=
  inferInstance

/-- Bijectivity of the distinguished endomorphism is preserved by `kroneckerTensorObj`. -/
lemma bijective_kroneckerTensorObj_endo {X Y : ModuleWithEndo.{u} R}
    (hX : Function.Bijective X.endo) (hY : Function.Bijective Y.endo) :
    Function.Bijective (X.kroneckerTensorObj Y).endo := by
  let e := TensorProduct.congr (LinearEquiv.ofBijective X.endo hX)
    (LinearEquiv.ofBijective Y.endo hY)
  have he : (X.kroneckerTensorObj Y).endo = e.toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact he ▸ e.bijective

/-- Kronecker tensor product of morphisms $f : X_1 \to Y_1$ and $g : X_2 \to Y_2$ in
`ModuleWithEndo R`, acting as $f \otimes g$ on underlying modules. -/
@[expose]
noncomputable def kroneckerTensorHom {X₁ Y₁ X₂ Y₂ : ModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    X₁.kroneckerTensorObj X₂ ⟶ Y₁.kroneckerTensorObj Y₂ where
  hom := TensorProduct.map f.hom g.hom
  comm := by
    rw [kroneckerTensorObj_endo, kroneckerTensorObj_endo, ← TensorProduct.map_comp, f.comm, g.comm,
      TensorProduct.map_comp]

/-- Equational unfolding of `kroneckerTensorHom`. -/
lemma kroneckerTensorHom_def {X₁ Y₁ X₂ Y₂ : ModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    kroneckerTensorHom f g =
      { hom := TensorProduct.map f.hom g.hom
        comm := by
          rw [kroneckerTensorObj_endo, kroneckerTensorObj_endo, ← TensorProduct.map_comp, f.comm,
            g.comm, TensorProduct.map_comp] } :=
  rfl

/-- Underlying $R$-linear map of `kroneckerTensorHom f g`. -/
@[simp, grind =]
lemma kroneckerTensorHom_hom {X₁ Y₁ X₂ Y₂ : ModuleWithEndo.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (kroneckerTensorHom f g).hom = TensorProduct.map f.hom g.hom :=
  rfl

/-- `kroneckerTensorHom` preserves identity morphisms. -/
@[simp, grind =]
lemma kroneckerTensorHom_id (X Y : ModuleWithEndo.{u} R) :
    kroneckerTensorHom (𝟙 X) (𝟙 Y) = 𝟙 (X.kroneckerTensorObj Y) :=
  Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- `kroneckerTensorHom` preserves composition of morphisms. -/
@[simp, grind =]
lemma kroneckerTensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ModuleWithEndo.{u} R}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    kroneckerTensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) =
      kroneckerTensorHom f₁ f₂ ≫ kroneckerTensorHom g₁ g₂ :=
  Hom.ext (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Functoriality of `kroneckerTensorObj` on categorical isomorphisms in `ModuleWithEndo R`. -/
@[expose]
noncomputable def kroneckerTensorIso {X₁ X₂ Y₁ Y₂ : ModuleWithEndo.{u} R}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) :
    X₁.kroneckerTensorObj Y₁ ≅ X₂.kroneckerTensorObj Y₂ where
  hom := kroneckerTensorHom eX.hom eY.hom
  inv := kroneckerTensorHom eX.inv eY.inv
  hom_inv_id := by
    rw [← kroneckerTensorHom_comp, eX.hom_inv_id, eY.hom_inv_id, kroneckerTensorHom_id]
  inv_hom_id := by
    rw [← kroneckerTensorHom_comp, eX.inv_hom_id, eY.inv_hom_id, kroneckerTensorHom_id]

/-- Equational unfolding of `kroneckerTensorIso`. -/
lemma kroneckerTensorIso_def {X₁ X₂ Y₁ Y₂ : ModuleWithEndo.{u} R}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) :
    kroneckerTensorIso eX eY =
      { hom := kroneckerTensorHom eX.hom eY.hom
        inv := kroneckerTensorHom eX.inv eY.inv
        hom_inv_id := by
          rw [← kroneckerTensorHom_comp, eX.hom_inv_id, eY.hom_inv_id, kroneckerTensorHom_id]
        inv_hom_id := by
          rw [← kroneckerTensorHom_comp, eX.inv_hom_id, eY.inv_hom_id, kroneckerTensorHom_id] } :=
  rfl

/-- Forward morphism of `kroneckerTensorIso eX eY`. -/
@[simp, grind =]
lemma kroneckerTensorIso_hom {X₁ X₂ Y₁ Y₂ : ModuleWithEndo.{u} R}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) :
    (kroneckerTensorIso eX eY).hom = kroneckerTensorHom eX.hom eY.hom :=
  rfl

/-- Inverse morphism of `kroneckerTensorIso eX eY`. -/
@[simp, grind =]
lemma kroneckerTensorIso_inv {X₁ X₂ Y₁ Y₂ : ModuleWithEndo.{u} R}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) :
    (kroneckerTensorIso eX eY).inv = kroneckerTensorHom eX.inv eY.inv :=
  rfl

/-- Left unitor isomorphism $(R, \mathrm{id}_R) \otimes_R X \cong X$ for `kroneckerTensorObj`. -/
@[expose]
noncomputable def kroneckerLeftUnitor (X : ModuleWithEndo.{u} R) :
    (idEndo R).kroneckerTensorObj X ≅ X :=
  isoOfLinearEquiv (TensorProduct.lid R X.M)
    (by apply TensorProduct.ext'; intro _ _; simp [kroneckerTensorObj, idEndo_endo])

/-- Equational unfolding of `kroneckerLeftUnitor`. -/
lemma kroneckerLeftUnitor_def (X : ModuleWithEndo.{u} R) :
    kroneckerLeftUnitor X =
      isoOfLinearEquiv (TensorProduct.lid R X.M)
        (by apply TensorProduct.ext'; intro _ _; simp [kroneckerTensorObj, idEndo_endo]) :=
  rfl

/-- Underlying forward linear map of `kroneckerLeftUnitor X`. -/
@[simp, grind =]
lemma kroneckerLeftUnitor_hom_hom (X : ModuleWithEndo.{u} R) :
    (kroneckerLeftUnitor X).hom.hom = (TensorProduct.lid R X.M).toLinearMap :=
  rfl

/-- Underlying inverse linear map of `kroneckerLeftUnitor X`. -/
@[simp, grind =]
lemma kroneckerLeftUnitor_inv_hom (X : ModuleWithEndo.{u} R) :
    (kroneckerLeftUnitor X).inv.hom = (TensorProduct.lid R X.M).symm.toLinearMap :=
  rfl

/-- Right unitor isomorphism $X \otimes_R (R, \mathrm{id}_R) \cong X$ for `kroneckerTensorObj`. -/
@[expose]
noncomputable def kroneckerRightUnitor (X : ModuleWithEndo.{u} R) :
    X.kroneckerTensorObj (idEndo R) ≅ X :=
  isoOfLinearEquiv (TensorProduct.rid R X.M)
    (by apply TensorProduct.ext'; intro _ _; simp [kroneckerTensorObj, idEndo_endo])

/-- Equational unfolding of `kroneckerRightUnitor`. -/
lemma kroneckerRightUnitor_def (X : ModuleWithEndo.{u} R) :
    kroneckerRightUnitor X =
      isoOfLinearEquiv (TensorProduct.rid R X.M)
        (by apply TensorProduct.ext'; intro _ _; simp [kroneckerTensorObj, idEndo_endo]) :=
  rfl

/-- Underlying forward linear map of `kroneckerRightUnitor X`. -/
@[simp, grind =]
lemma kroneckerRightUnitor_hom_hom (X : ModuleWithEndo.{u} R) :
    (kroneckerRightUnitor X).hom.hom = (TensorProduct.rid R X.M).toLinearMap :=
  rfl

/-- Underlying inverse linear map of `kroneckerRightUnitor X`. -/
@[simp, grind =]
lemma kroneckerRightUnitor_inv_hom (X : ModuleWithEndo.{u} R) :
    (kroneckerRightUnitor X).inv.hom = (TensorProduct.rid R X.M).symm.toLinearMap :=
  rfl

/-- Associativity isomorphism $(X \otimes_R Y) \otimes_R Z \cong X \otimes_R (Y \otimes_R Z)$ for
`kroneckerTensorObj`. -/
@[expose]
noncomputable def kroneckerAssociator (X Y Z : ModuleWithEndo.{u} R) :
    (X.kroneckerTensorObj Y).kroneckerTensorObj Z ≅
      X.kroneckerTensorObj (Y.kroneckerTensorObj Z) :=
  isoOfLinearEquiv (TensorProduct.assoc R X.M Y.M Z.M)
    (by apply TensorProduct.ext_threefold; intro _ _ _; rfl)

/-- Equational unfolding of `kroneckerAssociator`. -/
lemma kroneckerAssociator_def (X Y Z : ModuleWithEndo.{u} R) :
    kroneckerAssociator X Y Z =
      isoOfLinearEquiv (TensorProduct.assoc R X.M Y.M Z.M)
        (by apply TensorProduct.ext_threefold; intro _ _ _; rfl) :=
  rfl

/-- Underlying forward linear map of `kroneckerAssociator X Y Z`. -/
@[simp, grind =]
lemma kroneckerAssociator_hom_hom (X Y Z : ModuleWithEndo.{u} R) :
    (kroneckerAssociator X Y Z).hom.hom = (TensorProduct.assoc R X.M Y.M Z.M).toLinearMap :=
  rfl

/-- Underlying inverse linear map of `kroneckerAssociator X Y Z`. -/
@[simp, grind =]
lemma kroneckerAssociator_inv_hom (X Y Z : ModuleWithEndo.{u} R) :
    (kroneckerAssociator X Y Z).inv.hom = (TensorProduct.assoc R X.M Y.M Z.M).symm.toLinearMap :=
  rfl

/-- Commutativity (braiding) isomorphism $X \otimes_R Y \cong Y \otimes_R X$ for
`kroneckerTensorObj`. -/
@[expose]
noncomputable def kroneckerBraiding (X Y : ModuleWithEndo.{u} R) :
    X.kroneckerTensorObj Y ≅ Y.kroneckerTensorObj X :=
  isoOfLinearEquiv (TensorProduct.comm R X.M Y.M) (by apply TensorProduct.ext'; intro _ _; rfl)

/-- Equational unfolding of `kroneckerBraiding`. -/
lemma kroneckerBraiding_def (X Y : ModuleWithEndo.{u} R) :
    kroneckerBraiding X Y =
      isoOfLinearEquiv (TensorProduct.comm R X.M Y.M)
        (by apply TensorProduct.ext'; intro _ _; rfl) :=
  rfl

/-- Underlying forward linear map of `kroneckerBraiding X Y`. -/
@[simp, grind =]
lemma kroneckerBraiding_hom_hom (X Y : ModuleWithEndo.{u} R) :
    (kroneckerBraiding X Y).hom.hom = (TensorProduct.comm R X.M Y.M).toLinearMap :=
  rfl

/-- Underlying inverse linear map of `kroneckerBraiding X Y`. -/
@[simp, grind =]
lemma kroneckerBraiding_inv_hom (X Y : ModuleWithEndo.{u} R) :
    (kroneckerBraiding X Y).inv.hom = (TensorProduct.comm R X.M Y.M).symm.toLinearMap :=
  rfl

/-- Quotient object $(X.M / N, \overline{f}_X)$ in `ModuleWithEndo R` associated to an invariant
submodule $N \subseteq X.M$. -/
abbrev quotientObj (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) : ModuleWithEndo.{u} R where
  M := X.M ⧸ N
  endo := Submodule.mapQ N N X.endo hN

/-- Equational unfolding of `quotientObj`. -/
lemma quotientObj_def (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    X.quotientObj N hN = { M := X.M ⧸ N, endo := Submodule.mapQ N N X.endo hN } :=
  rfl

/-- Underlying carrier of `X.quotientObj N hN`. -/
lemma quotientObj_M (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    (X.quotientObj N hN).M = (X.M ⧸ N) :=
  rfl

/-- Distinguished endomorphism of `X.quotientObj N hN`. -/
lemma quotientObj_endo (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    (X.quotientObj N hN).endo = Submodule.mapQ N N X.endo hN :=
  rfl

/-- Action of `(X.quotientObj N hN).endo` on a quotient class `N.mkQ x`. -/
lemma quotientObj_endo_mkQ (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) (x : X.M) :
    (X.quotientObj N hN).endo (N.mkQ x) = N.mkQ (X.endo x) :=
  rfl

/-- Canonical quotient morphism $X \to X / N$ in `ModuleWithEndo R` onto `X.quotientObj N hN`. -/
@[expose]
def mkQHom (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) : X ⟶ X.quotientObj N hN where
  hom := N.mkQ
  comm := LinearMap.ext fun _ ↦ rfl

/-- Equational unfolding of `mkQHom`. -/
lemma mkQHom_def (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    X.mkQHom N hN = { hom := N.mkQ, comm := LinearMap.ext fun _ ↦ rfl } :=
  rfl

/-- Underlying $R$-linear map of `X.mkQHom N hN`. -/
@[simp, grind =]
lemma mkQHom_hom (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    (X.mkQHom N hN).hom = N.mkQ :=
  rfl

/-- Surjectivity of the underlying linear map of `X.mkQHom N hN`. -/
lemma mkQHom_hom_surjective (X : ModuleWithEndo.{u} R) (N : Submodule R X.M)
    (hN : X.IsInvariantSubmodule N) :
    Function.Surjective (X.mkQHom N hN).hom :=
  Submodule.mkQ_surjective N

/-- Binary direct sum (biproduct) $(X.M \times Y.M, f_X \times f_Y)$ in `ModuleWithEndo R`. -/
abbrev prodObj (X Y : ModuleWithEndo.{u} R) : ModuleWithEndo.{u} R where
  M := X.M × Y.M
  endo := X.endo.prodMap Y.endo

/-- Equational unfolding of `prodObj`. -/
lemma prodObj_def (X Y : ModuleWithEndo.{u} R) :
    X.prodObj Y = { M := X.M × Y.M, endo := X.endo.prodMap Y.endo } :=
  rfl

/-- Underlying carrier of `X.prodObj Y`. -/
lemma prodObj_M (X Y : ModuleWithEndo.{u} R) :
    (X.prodObj Y).M = (X.M × Y.M) :=
  rfl

/-- Distinguished endomorphism of `X.prodObj Y`. -/
lemma prodObj_endo (X Y : ModuleWithEndo.{u} R) :
    (X.prodObj Y).endo = X.endo.prodMap Y.endo :=
  rfl

/-- Action of `(X.prodObj Y).endo` on a pair `p : X.M × Y.M`. -/
lemma prodObj_endo_apply (X Y : ModuleWithEndo.{u} R) (p : X.M × Y.M) :
    (X.prodObj Y).endo p = (X.endo p.1, Y.endo p.2) :=
  rfl

/-- Indexed product $(\prod_{i \in \iota} X_i.M, \prod_{i \in \iota} f_{X_i})$ in
`ModuleWithEndo R`, modeling finite direct sums when `[Finite ι]`. -/
abbrev piObj {ι : Type u} (X : ι → ModuleWithEndo.{u} R) : ModuleWithEndo.{u} R where
  M := ∀ i : ι, (X i).M
  endo := LinearMap.pi fun i ↦ (X i).endo ∘ₗ LinearMap.proj i

/-- Equational unfolding of `piObj`. -/
lemma piObj_def {ι : Type u} (X : ι → ModuleWithEndo.{u} R) :
    piObj X =
      { M := ∀ i : ι, (X i).M
        endo := LinearMap.pi fun i ↦ (X i).endo ∘ₗ LinearMap.proj i } :=
  rfl

/-- Underlying carrier of `piObj X`. -/
lemma piObj_M {ι : Type u} (X : ι → ModuleWithEndo.{u} R) :
    (piObj X).M = ∀ i : ι, (X i).M :=
  rfl

/-- Distinguished endomorphism of `piObj X`. -/
lemma piObj_endo {ι : Type u} (X : ι → ModuleWithEndo.{u} R) :
    (piObj X).endo = LinearMap.pi fun i ↦ (X i).endo ∘ₗ LinearMap.proj i :=
  rfl

/-- Coordinatewise action of `(piObj X).endo`. -/
lemma piObj_endo_apply {ι : Type u} (X : ι → ModuleWithEndo.{u} R) (v : (piObj X).M) (i : ι) :
    (piObj X).endo v i = (X i).endo (v i) :=
  rfl

/-- Indexed direct sum $(\bigoplus_{i \in \iota} X_i.M, \bigoplus_{i \in \iota} f_{X_i})$ in
`ModuleWithEndo R`. -/
noncomputable abbrev directSumObj {ι : Type u} [DecidableEq ι] (X : ι → ModuleWithEndo.{u} R) :
    ModuleWithEndo.{u} R where
  M := DirectSum ι fun i ↦ (X i).M
  endo := DirectSum.toModule R ι (DirectSum ι fun i ↦ (X i).M)
    fun i ↦ DirectSum.lof R ι (fun j ↦ (X j).M) i ∘ₗ (X i).endo

/-- Equational unfolding of `directSumObj`. -/
lemma directSumObj_def {ι : Type u} [DecidableEq ι] (X : ι → ModuleWithEndo.{u} R) :
    directSumObj X =
      { M := DirectSum ι fun i ↦ (X i).M
        endo := DirectSum.toModule R ι (DirectSum ι fun i ↦ (X i).M)
          fun i ↦ DirectSum.lof R ι (fun j ↦ (X j).M) i ∘ₗ (X i).endo } :=
  rfl

/-- Underlying carrier of `directSumObj X`. -/
lemma directSumObj_M {ι : Type u} [DecidableEq ι] (X : ι → ModuleWithEndo.{u} R) :
    (directSumObj X).M = DirectSum ι fun i ↦ (X i).M :=
  rfl

/-- Distinguished endomorphism of `directSumObj X`. -/
lemma directSumObj_endo {ι : Type u} [DecidableEq ι] (X : ι → ModuleWithEndo.{u} R) :
    (directSumObj X).endo =
      DirectSum.toModule R ι (DirectSum ι fun i ↦ (X i).M)
        fun i ↦ DirectSum.lof R ι (fun j ↦ (X j).M) i ∘ₗ (X i).endo :=
  rfl

/-- Action of `(directSumObj X).endo` on a summand inclusion `DirectSum.lof`. -/
lemma directSumObj_endo_lof {ι : Type u} [DecidableEq ι] (X : ι → ModuleWithEndo.{u} R)
    (i : ι) (x : (X i).M) :
    (directSumObj X).endo (DirectSum.lof R ι (fun j ↦ (X j).M) i x) =
      DirectSum.lof R ι (fun j ↦ (X j).M) i ((X i).endo x) :=
  DirectSum.toModule_lof R (M := fun j ↦ (X j).M) i x

/-- Coordinatewise action of `(directSumObj X).endo`. -/
@[simp, grind =]
lemma directSumObj_endo_apply {ι : Type u} [DecidableEq ι] (X : ι → ModuleWithEndo.{u} R)
    (m : (directSumObj X).M) (i : ι) :
    (directSumObj X).endo m i = (X i).endo (m i) := by
  induction m using DirectSum.induction_on with
  | zero => simp
  | of j x =>
    rw [← DirectSum.lof_eq_of R, directSumObj_endo_lof]
    by_cases hij : i = j
    · subst hij; simp
    · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j i _ hij]
  | add _ _ hx hy => simp [map_add, hx, hy]

/-- Coordinate projection morphism `directSumObj X ⟶ X i` in `ModuleWithEndo R`. -/
@[expose]
noncomputable def directSumComponentHom {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (i : ι) : directSumObj X ⟶ X i where
  hom := DirectSum.component R ι (fun j ↦ (X j).M) i
  comm := LinearMap.ext fun m ↦ directSumObj_endo_apply X m i

/-- Equational unfolding of `directSumComponentHom`. -/
lemma directSumComponentHom_def {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (i : ι) :
    directSumComponentHom X i =
      { hom := DirectSum.component R ι (fun j ↦ (X j).M) i
        comm := LinearMap.ext fun m ↦ directSumObj_endo_apply X m i } :=
  rfl

/-- Underlying $R$-linear map of `directSumComponentHom X i`. -/
@[simp, grind =]
lemma directSumComponentHom_hom {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (i : ι) :
    (directSumComponentHom X i).hom = DirectSum.component R ι (fun j ↦ (X j).M) i :=
  rfl

/-- Surjectivity of the coordinate projection `(directSumComponentHom X i).hom`. -/
lemma directSumComponentHom_surjective {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (i : ι) :
    Function.Surjective (directSumComponentHom X i).hom := fun x ↦
  ⟨DirectSum.lof R ι (fun j ↦ (X j).M) i x, by
    rw [directSumComponentHom_hom]
    exact DirectSum.lof_apply R (M := fun j ↦ (X j).M) i x⟩

/-- Bijectivity of `(directSumObj X).endo` is equivalent to componentwise bijectivity. -/
lemma bijective_directSumObj_endo_iff {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) :
    Function.Bijective (directSumObj X).endo ↔ ∀ i : ι, Function.Bijective (X i).endo := by
  refine ⟨fun ⟨hinj, hsurj⟩ i ↦ ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩,
    fun hbij ↦ ⟨fun m₁ m₂ hm ↦ ?_, fun m ↦ ?_⟩⟩
  · have hlof : (directSumObj X).endo (DirectSum.lof R ι (fun j ↦ (X j).M) i x) =
        (directSumObj X).endo (DirectSum.lof R ι (fun j ↦ (X j).M) i y) := by
      rw [directSumObj_endo_lof, directSumObj_endo_lof, hxy]
    simpa using congr_arg (fun z ↦ z i) (hinj hlof)
  · obtain ⟨m, hm⟩ := hsurj (DirectSum.lof R ι (fun j ↦ (X j).M) i y)
    have hmi := congr_arg (fun z : (directSumObj X).M ↦ z i) hm
    rw [directSumObj_endo_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same] at hmi
    exact ⟨m i, hmi⟩
  · refine DirectSum.ext_component R fun i ↦ (hbij i).1 ?_
    have hmi := congr_arg (fun z : (directSumObj X).M ↦ z i) hm
    rw [directSumObj_endo_apply, directSumObj_endo_apply] at hmi
    exact hmi
  · refine ⟨DFinsupp.mapRange.linearMap
        (fun i ↦ (LinearEquiv.ofBijective _ (hbij i)).symm.toLinearMap) m,
      DirectSum.ext_component R fun i ↦ ?_⟩
    rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component, directSumObj_endo_apply]
    exact (LinearEquiv.ofBijective (X i).endo (hbij i)).apply_symm_apply (m i)

/-- Linear equivalence between a direct sum with finitely many nontrivial summands and the finite
product over its nontrivial support. -/
@[expose]
noncomputable def directSumLinearEquivFinitePi {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (hfin : Set.Finite {i : ι | Nontrivial (X i).M}) :
    (directSumObj X).M ≃ₗ[R] (piObj (fun s : hfin.toFinset ↦ X s.val)).M where
  toFun m s := m s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ∑ s : hfin.toFinset, DirectSum.lof R ι (fun j ↦ (X j).M) s.val (v s)
  left_inv m := DirectSum.ext_component R fun i ↦ by
    rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component, DFinsupp.finsetSum_apply]
    by_cases hi : i ∈ hfin.toFinset
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro s _ hs
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne s.val i _ fun h ↦ hs (Subtype.ext h.symm)]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · have : Subsingleton (X i).M :=
        not_nontrivial_iff_subsingleton.mp (by simpa [Set.Finite.mem_toFinset] using hi)
      exact Subsingleton.elim _ _
  right_inv v := funext fun s ↦ by
    dsimp only
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne t.val s.val _ fun h ↦ hts (Subtype.ext h.symm)]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Equational unfolding of `directSumLinearEquivFinitePi`. -/
lemma directSumLinearEquivFinitePi_def {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (hfin : Set.Finite {i : ι | Nontrivial (X i).M}) :
    directSumLinearEquivFinitePi X hfin =
      { toFun := fun m s ↦ m s.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun v ↦ ∑ s : hfin.toFinset, DirectSum.lof R ι (fun j ↦ (X j).M) s.val (v s)
        left_inv := (directSumLinearEquivFinitePi X hfin).left_inv
        right_inv := (directSumLinearEquivFinitePi X hfin).right_inv } :=
  rfl

/-- Forward coordinate evaluation of `directSumLinearEquivFinitePi`. -/
@[simp, grind =]
lemma directSumLinearEquivFinitePi_apply {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (hfin : Set.Finite {i : ι | Nontrivial (X i).M})
    (m : (directSumObj X).M) (s : hfin.toFinset) :
    directSumLinearEquivFinitePi X hfin m s = m s.val :=
  rfl

/-- Inverse finite-sum evaluation of `directSumLinearEquivFinitePi`. -/
@[simp, grind =]
lemma directSumLinearEquivFinitePi_symm_apply {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (hfin : Set.Finite {i : ι | Nontrivial (X i).M})
    (v : (piObj (fun s : hfin.toFinset ↦ X s.val)).M) :
    (directSumLinearEquivFinitePi X hfin).symm v =
      ∑ s : hfin.toFinset, DirectSum.lof R ι (fun j ↦ (X j).M) s.val (v s) :=
  rfl

/-- A direct sum of finitely generated $R$-modules with finitely many nontrivial summands is
finitely generated. -/
lemma directSumObj_finite_of_bddSupport {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) (hfin : Set.Finite {i : ι | Nontrivial (X i).M})
    [∀ i : ι, Module.Finite R (X i).M] :
    Module.Finite R (directSumObj X).M :=
  Module.Finite.equiv (directSumLinearEquivFinitePi X hfin).symm

/-- Nontriviality of `(directSumObj X).M` is equivalent to nontriviality of at least one summand. -/
lemma nontrivial_directSumObj_iff {ι : Type u} [DecidableEq ι]
    (X : ι → ModuleWithEndo.{u} R) :
    Nontrivial (directSumObj X).M ↔ ∃ i : ι, Nontrivial (X i).M := by
  refine ⟨fun ⟨m₁, m₂, hne⟩ ↦ ?_, fun ⟨i, x, y, hxy⟩ ↦
    ⟨DirectSum.lof R ι _ i x, DirectSum.lof R ι _ i y,
      fun h ↦ hxy (by simpa using congr_arg (· i) h)⟩⟩
  by_contra hall
  have : ∀ i : ι, Subsingleton (X i).M := fun i ↦
    not_nontrivial_iff_subsingleton.mp fun hi ↦ hall ⟨i, hi⟩
  exact hne (DirectSum.ext_component R fun i ↦ Subsingleton.elim _ _)

/-- Contragredient dual object $(M_X^*, (f_X^{-1})^*)$ in `ModuleWithEndo R` associated to an
object $X$ with bijective endomorphism $f_X$. -/
noncomputable abbrev dualInvObj (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo) :
    ModuleWithEndo.{u} R where
  M := Module.Dual R X.M
  endo := Module.Dual.transpose (LinearEquiv.ofBijective X.endo hbij).symm.toLinearMap

/-- Equational unfolding of `dualInvObj`. -/
lemma dualInvObj_def (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo) :
    X.dualInvObj hbij =
      { M := Module.Dual R X.M
        endo := Module.Dual.transpose (LinearEquiv.ofBijective X.endo hbij).symm.toLinearMap } :=
  rfl

/-- Underlying carrier of `X.dualInvObj hbij`. -/
lemma dualInvObj_M (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo) :
    (X.dualInvObj hbij).M = Module.Dual R X.M :=
  rfl

/-- Distinguished endomorphism of `X.dualInvObj hbij`. -/
lemma dualInvObj_endo (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo) :
    (X.dualInvObj hbij).endo =
      Module.Dual.transpose (LinearEquiv.ofBijective X.endo hbij).symm.toLinearMap :=
  rfl

/-- Pointwise evaluation of `(X.dualInvObj hbij).endo`. -/
@[simp, grind =]
lemma dualInvObj_endo_apply (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo)
    (φ : Module.Dual R X.M) (x : X.M) :
    (X.dualInvObj hbij).endo φ x = φ ((LinearEquiv.ofBijective X.endo hbij).symm x) :=
  rfl

/-- The distinguished endomorphism of `X.dualInvObj hbij` is bijective. -/
lemma bijective_dualInvObj_endo {X : ModuleWithEndo.{u} R} (hbij : Function.Bijective X.endo) :
    Function.Bijective (X.dualInvObj hbij).endo := by
  let eX := LinearEquiv.ofBijective X.endo hbij
  refine ⟨fun φ ψ h ↦ LinearMap.ext fun x ↦ ?_,
    fun φ ↦ ⟨φ ∘ₗ eX.toLinearMap, LinearMap.ext fun x ↦ ?_⟩⟩
  · have hx := LinearMap.congr_fun h (eX x)
    rw [dualInvObj_endo_apply, dualInvObj_endo_apply] at hx
    simpa [eX] using hx
  · rw [dualInvObj_endo_apply]
    simp [eX]

/-- Internal homomorphism object $(\mathrm{Hom}_R(M_{X_1}, M_{X_2}),\, T \mapsto f_{X_2} \circ T
\circ f_{X_1}^{-1})$ in `ModuleWithEndo R` for $X_1$ with bijective endomorphism. -/
noncomputable abbrev internalHomObj (X₁ X₂ : ModuleWithEndo.{u} R)
    (hbij₁ : Function.Bijective X₁.endo) : ModuleWithEndo.{u} R where
  M := X₁.M →ₗ[R] X₂.M
  endo :=
    { toFun := fun T ↦ X₂.endo ∘ₗ T ∘ₗ (LinearEquiv.ofBijective X₁.endo hbij₁).symm.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

/-- Equational unfolding of `internalHomObj`. -/
lemma internalHomObj_def (X₁ X₂ : ModuleWithEndo.{u} R)
    (hbij₁ : Function.Bijective X₁.endo) :
    internalHomObj X₁ X₂ hbij₁ =
      { M := X₁.M →ₗ[R] X₂.M
        endo :=
          { toFun := fun T ↦
              X₂.endo ∘ₗ T ∘ₗ (LinearEquiv.ofBijective X₁.endo hbij₁).symm.toLinearMap
            map_add' := fun _ _ ↦ by ext; simp
            map_smul' := fun _ _ ↦ by ext; simp } } :=
  rfl

/-- Underlying carrier of `internalHomObj X₁ X₂ hbij₁`. -/
lemma internalHomObj_M (X₁ X₂ : ModuleWithEndo.{u} R)
    (hbij₁ : Function.Bijective X₁.endo) :
    (internalHomObj X₁ X₂ hbij₁).M = (X₁.M →ₗ[R] X₂.M) :=
  rfl

/-- Action of `(internalHomObj X₁ X₂ hbij₁).endo` on an $R$-linear map $T : X_1.M \toₗ[R] X_2.M$. -/
@[simp, grind =]
lemma internalHomObj_endo_apply (X₁ X₂ : ModuleWithEndo.{u} R)
    (hbij₁ : Function.Bijective X₁.endo) (T : X₁.M →ₗ[R] X₂.M) :
    (internalHomObj X₁ X₂ hbij₁).endo T =
      X₂.endo ∘ₗ T ∘ₗ (LinearEquiv.ofBijective X₁.endo hbij₁).symm.toLinearMap :=
  rfl

/-- When both $f_{X_1}$ and $f_{X_2}$ are bijective, `(internalHomObj X₁ X₂ hbij₁).endo` is
bijective. -/
lemma bijective_internalHomObj_endo {X₁ X₂ : ModuleWithEndo.{u} R}
    (hbij₁ : Function.Bijective X₁.endo) (hbij₂ : Function.Bijective X₂.endo) :
    Function.Bijective (internalHomObj X₁ X₂ hbij₁).endo := by
  let e₁ := LinearEquiv.ofBijective X₁.endo hbij₁
  let e₂ := LinearEquiv.ofBijective X₂.endo hbij₂
  refine ⟨fun T₁ T₂ h ↦ LinearMap.ext fun x ↦ e₂.injective ?_,
    fun S ↦ ⟨e₂.symm.toLinearMap ∘ₗ S ∘ₗ e₁.toLinearMap, LinearMap.ext fun x ↦ ?_⟩⟩
  · have hx := LinearMap.congr_fun h (e₁ x)
    simpa [e₁, e₂] using hx
  · simp [e₁, e₂]

/-- Endomorphism conjugation object $(\mathrm{End}_R(M_X),\, T \mapsto f_X \circ T \circ f_X^{-1})$
in `ModuleWithEndo R`. -/
noncomputable abbrev endConjObj (X : ModuleWithEndo.{u} R)
    (hbij : Function.Bijective X.endo) : ModuleWithEndo.{u} R :=
  internalHomObj X X hbij

/-- Equational unfolding of `endConjObj`. -/
lemma endConjObj_def (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo) :
    endConjObj X hbij = internalHomObj X X hbij :=
  rfl

/-- Underlying carrier of `endConjObj X hbij`. -/
lemma endConjObj_M (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo) :
    (endConjObj X hbij).M = (X.M →ₗ[R] X.M) :=
  rfl

/-- Action of `(endConjObj X hbij).endo` on $T \in \mathrm{End}_R(X.M)$. -/
lemma endConjObj_endo_apply (X : ModuleWithEndo.{u} R) (hbij : Function.Bijective X.endo)
    (T : X.M →ₗ[R] X.M) :
    (endConjObj X hbij).endo T =
      X.endo ∘ₗ T ∘ₗ (LinearEquiv.ofBijective X.endo hbij).symm.toLinearMap :=
  rfl

/-- Canonical isomorphism $X_1^* \otimes_R X_2 \cong \underline{\mathrm{Hom}}_R(X_1, X_2)$ in
`ModuleWithEndo R` when $X_1.M$ is finitely generated and projective over $R$. -/
@[expose]
noncomputable def dualTensorHomIso (X₁ X₂ : ModuleWithEndo.{u} R)
    [Module.Finite R X₁.M] [Module.Projective R X₁.M] (hbij₁ : Function.Bijective X₁.endo) :
    (X₁.dualInvObj hbij₁).kroneckerTensorObj X₂ ≅ internalHomObj X₁ X₂ hbij₁ :=
  isoOfLinearEquiv (dualTensorHomEquiv R X₁.M X₂.M) <| by
    apply TensorProduct.ext'
    intro φ v₂
    ext x₁
    simp [internalHomObj, kroneckerTensorObj, Module.Dual.transpose_apply]

/-- Equational unfolding of `dualTensorHomIso`. -/
lemma dualTensorHomIso_def (X₁ X₂ : ModuleWithEndo.{u} R)
    [Module.Finite R X₁.M] [Module.Projective R X₁.M] (hbij₁ : Function.Bijective X₁.endo) :
    dualTensorHomIso X₁ X₂ hbij₁ =
      isoOfLinearEquiv (dualTensorHomEquiv R X₁.M X₂.M) (dualTensorHomIso X₁ X₂ hbij₁).hom.comm :=
  rfl

/-- Underlying forward linear map of `dualTensorHomIso X₁ X₂ hbij₁`. -/
@[simp, grind =]
lemma dualTensorHomIso_hom_hom (X₁ X₂ : ModuleWithEndo.{u} R)
    [Module.Finite R X₁.M] [Module.Projective R X₁.M] (hbij₁ : Function.Bijective X₁.endo) :
    (dualTensorHomIso X₁ X₂ hbij₁).hom.hom = (dualTensorHomEquiv R X₁.M X₂.M).toLinearMap :=
  rfl

/-- Underlying inverse linear map of `dualTensorHomIso X₁ X₂ hbij₁`. -/
@[simp, grind =]
lemma dualTensorHomIso_inv_hom (X₁ X₂ : ModuleWithEndo.{u} R)
    [Module.Finite R X₁.M] [Module.Projective R X₁.M] (hbij₁ : Function.Bijective X₁.endo) :
    (dualTensorHomIso X₁ X₂ hbij₁).inv.hom = (dualTensorHomEquiv R X₁.M X₂.M).symm.toLinearMap :=
  rfl

/-- Canonical double-contragredient isomorphism $X \cong (X^*)^*$ in `ModuleWithEndo R` for a
reflexive $R$-module $X.M$ with bijective endomorphism. -/
@[expose]
noncomputable def evalDualInvIso (X : ModuleWithEndo.{u} R) [Module.IsReflexive R X.M]
    (hbij : Function.Bijective X.endo) :
    X ≅ (X.dualInvObj hbij).dualInvObj (bijective_dualInvObj_endo hbij) :=
  isoOfLinearEquiv (Module.evalEquiv R X.M) <|
    LinearMap.ext fun x ↦ LinearMap.ext fun ψ ↦ by
      let e₁ := LinearEquiv.ofBijective X.endo hbij
      let e₂ := LinearEquiv.ofBijective (X.dualInvObj hbij).endo (bijective_dualInvObj_endo hbij)
      have he₂ : ψ ∘ₗ e₁.toLinearMap = e₂.symm ψ :=
        e₂.eq_symm_apply.mpr (LinearMap.ext fun y ↦ congr_arg ψ (e₁.apply_symm_apply y))
      exact congr_arg (· x) he₂

/-- Equational unfolding of `evalDualInvIso`. -/
lemma evalDualInvIso_def (X : ModuleWithEndo.{u} R) [Module.IsReflexive R X.M]
    (hbij : Function.Bijective X.endo) :
    evalDualInvIso X hbij =
      isoOfLinearEquiv (Module.evalEquiv R X.M) (evalDualInvIso X hbij).hom.comm :=
  rfl

/-- Underlying forward linear map of `evalDualInvIso X hbij`. -/
@[simp, grind =]
lemma evalDualInvIso_hom_hom (X : ModuleWithEndo.{u} R) [Module.IsReflexive R X.M]
    (hbij : Function.Bijective X.endo) :
    (evalDualInvIso X hbij).hom.hom = (Module.evalEquiv R X.M).toLinearMap :=
  rfl

/-- Underlying inverse linear map of `evalDualInvIso X hbij`. -/
@[simp, grind =]
lemma evalDualInvIso_inv_hom (X : ModuleWithEndo.{u} R) [Module.IsReflexive R X.M]
    (hbij : Function.Bijective X.endo) :
    (evalDualInvIso X hbij).inv.hom = (Module.evalEquiv R X.M).symm.toLinearMap :=
  rfl

/-- A linear endomorphism $f : M \toₗ[R] M$ is *unipotent* if $f - \mathrm{id}_M$ is nilpotent in
`Module.End R M`. -/
@[expose]
def IsUnipotentEndo {M : Type*} [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) : Prop :=
  IsNilpotent (f - LinearMap.id)

/-- Equational unfolding of `IsUnipotentEndo`. -/
lemma isUnipotentEndo_def {M : Type*} [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) :
    IsUnipotentEndo f = IsNilpotent (f - LinearMap.id) :=
  rfl

/-- Unfolding characterization of `IsUnipotentEndo`. -/
@[simp, grind =]
lemma isUnipotentEndo_iff {M : Type*} [AddCommGroup M] [Module R M] {f : M →ₗ[R] M} :
    IsUnipotentEndo f ↔ IsNilpotent (f - LinearMap.id) :=
  Iff.rfl

/-- The identity endomorphism on any $R$-module is unipotent. -/
lemma isUnipotentEndo_id {M : Type*} [AddCommGroup M] [Module R M] :
    IsUnipotentEndo (LinearMap.id : M →ₗ[R] M) :=
  ⟨1, by simp⟩

/-- Invariance of `IsUnipotentEndo` under intertwining linear equivalences. -/
lemma isUnipotentEndo_iff_of_linearEquiv
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {f₁ : M₁ →ₗ[R] M₁} {f₂ : M₂ →ₗ[R] M₂} (e : M₁ ≃ₗ[R] M₂)
    (hcomm : ∀ m : M₁, e (f₁ m) = f₂ (e m)) :
    IsUnipotentEndo f₁ ↔ IsUnipotentEndo f₂ := by
  let d₁ : Module.End R M₁ := f₁ - LinearMap.id
  let d₂ : Module.End R M₂ := f₂ - LinearMap.id
  have hd : ∀ y : M₁, e (d₁ y) = d₂ (e y) := fun y ↦ by simp [d₁, d₂, LinearMap.sub_apply, hcomm]
  have conj : ∀ (k : ℕ) (x : M₁), e ((d₁ ^ k) x) = (d₂ ^ k) (e x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hd, ih]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    have hkx : (d₁ ^ k) x = 0 := LinearMap.congr_fun hk x
    simpa [d₂, hkx] using (conj k x).symm
  · rintro ⟨k, hk⟩
    refine ⟨k, LinearMap.ext fun x ↦ e.injective ?_⟩
    have hkx : (d₂ ^ k) (e x) = 0 := LinearMap.congr_fun hk (e x)
    simpa [d₁, hkx] using conj k x

/-- Every unipotent endomorphism is a unit in `Module.End R M`. -/
lemma isUnit_of_isUnipotentEndo {M : Type*} [AddCommGroup M] [Module R M] {f : M →ₗ[R] M}
    (hf : IsUnipotentEndo f) :
    IsUnit (f : Module.End R M) := by
  have hn : IsNilpotent (f - 1 : Module.End R M) := hf
  simpa [sub_add_cancel] using hn.isUnit_add_one

/-- Every unipotent endomorphism on an $R$-module is bijective. -/
lemma bijective_of_isUnipotentEndo {M : Type*} [AddCommGroup M] [Module R M] {f : M →ₗ[R] M}
    (hf : IsUnipotentEndo f) :
    Function.Bijective f := by
  rcases isUnit_of_isUnipotentEndo hf with ⟨u, hu⟩
  rw [← hu]
  exact Equiv.bijective ⟨u.val, u.inv,
    fun x ↦ LinearMap.congr_fun u.inv_val x,
    fun x ↦ LinearMap.congr_fun u.val_inv x⟩

/-- Non-tautology of `IsUnipotentEndo`: the zero endomorphism on any nontrivial $R$-module $M$ is
not unipotent. -/
lemma not_isUnipotentEndo_zero {M : Type*} [AddCommGroup M] [Module R M] [Nontrivial M] :
    ¬ IsUnipotentEndo (0 : M →ₗ[R] M) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  exact hx ((bijective_of_isUnipotentEndo h).injective (by simp))

/-- An object $X \in \mathrm{Mod}_R^{\mathrm{end}}$ is *indecomposable* if $X.M$ is nontrivial and
cannot be written as the internal direct sum of two nonzero $f_X$-invariant submodules. -/
@[expose]
def IsIndecomposable (X : ModuleWithEndo.{u} R) : Prop :=
  Nontrivial X.M ∧ ∀ N₁ N₂ : Submodule R X.M,
    X.IsInvariantSubmodule N₁ → X.IsInvariantSubmodule N₂ → IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥

/-- Equational unfolding of `IsIndecomposable`. -/
lemma isIndecomposable_def (X : ModuleWithEndo.{u} R) :
    IsIndecomposable X =
      (Nontrivial X.M ∧ ∀ N₁ N₂ : Submodule R X.M,
        X.IsInvariantSubmodule N₁ → X.IsInvariantSubmodule N₂ → IsCompl N₁ N₂ →
          N₁ = ⊥ ∨ N₂ = ⊥) :=
  rfl

/-- Unfolding characterization of `IsIndecomposable`. -/
@[grind =]
lemma isIndecomposable_iff {X : ModuleWithEndo.{u} R} :
    IsIndecomposable X ↔ Nontrivial X.M ∧ ∀ N₁ N₂ : Submodule R X.M,
      X.IsInvariantSubmodule N₁ → X.IsInvariantSubmodule N₂ → IsCompl N₁ N₂ → N₁ = ⊥ ∨ N₂ = ⊥ :=
  Iff.rfl

/-- An object with subsingleton underlying module is not indecomposable. -/
lemma not_isIndecomposable_of_subsingleton (X : ModuleWithEndo.{u} R) [Subsingleton X.M] :
    ¬ IsIndecomposable X :=
  fun h ↦ not_nontrivial X.M h.1

/-- Non-tautology of `IsIndecomposable` on nontrivial carriers: the binary product `X.prodObj Y` of
two objects with nontrivial underlying $R$-modules is not indecomposable. -/
lemma not_isIndecomposable_prodObj (X Y : ModuleWithEndo.{u} R)
    [Nontrivial X.M] [Nontrivial Y.M] :
    ¬ IsIndecomposable (X.prodObj Y) := by
  intro h
  let N₁ : Submodule R (X.M × Y.M) := LinearMap.ker (LinearMap.snd R X.M Y.M)
  let N₂ : Submodule R (X.M × Y.M) := LinearMap.ker (LinearMap.fst R X.M Y.M)
  have hN₁ : (X.prodObj Y).IsInvariantSubmodule N₁ := fun p hp ↦ by
    have hp2 : p.2 = 0 := hp
    simp [N₁, prodObj, hp2]
  have hN₂ : (X.prodObj Y).IsInvariantSubmodule N₂ := fun p hp ↦ by
    have hp1 : p.1 = 0 := hp
    simp [N₂, prodObj, hp1]
  have hcompl : IsCompl N₁ N₂ := by
    refine ⟨disjoint_iff_inf_le.mpr fun p ⟨hp1, hp2⟩ ↦ Prod.ext hp2 hp1,
      codisjoint_iff_le_sup.mpr fun p _ ↦ ?_⟩
    have hpeq : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    rw [hpeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left rfl) (Submodule.mem_sup_right rfl)
  rcases h.2 N₁ N₂ hN₁ hN₂ hcompl with h1 | h2
  · obtain ⟨x, hx⟩ := exists_ne (0 : X.M)
    have hmem : (x, (0 : Y.M)) ∈ N₁ := rfl
    rw [h1, Submodule.mem_bot] at hmem
    exact hx (congr_arg Prod.fst hmem)
  · obtain ⟨y, hy⟩ := exists_ne (0 : Y.M)
    have hmem : ((0 : X.M), y) ∈ N₂ := rfl
    rw [h2, Submodule.mem_bot] at hmem
    exact hy (congr_arg Prod.snd hmem)

/-- Non-vacuity of `IsIndecomposable`: over any field $K$, the rank-$1$ identity object `idEndo K`
is indecomposable. -/
lemma isIndecomposable_idEndo (K : Type u) [Field K] :
    IsIndecomposable (idEndo K) := by
  refine ⟨inferInstance, fun N₁ N₂ _ _ hcompl ↦ ?_⟩
  by_cases h1 : N₁ = ⊥
  · exact Or.inl h1
  · right
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    have hone : (1 : K) ∈ N₁ := by
      simpa [inv_mul_cancel₀ hx_ne] using N₁.smul_mem x⁻¹ hx_mem
    rw [eq_bot_iff]
    intro y hy
    have hy1 : y ∈ N₁ := by simpa using N₁.smul_mem y hone
    exact Disjoint.le_bot hcompl.disjoint ⟨hy1, hy⟩

variable (R) in
/-- The nilpotent upper-shift endomorphism $N_n$ on `Fin n → R` sending $v$ to
$i \mapsto v(i + 1)$ for $i + 1 < n$ and $0$ at the last coordinate. -/
@[expose]
def nilpotentShift (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun v i := if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0
  map_add' _ _ := funext fun i ↦ by by_cases h : i.val + 1 < n <;> simp [h]
  map_smul' _ _ := funext fun i ↦ by by_cases h : i.val + 1 < n <;> simp [h]

variable (R) in
/-- Equational unfolding of `nilpotentShift R n`. -/
lemma nilpotentShift_def (n : ℕ) :
    nilpotentShift R n =
      { toFun := fun v i ↦ if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0
        map_add' := fun _ _ ↦ funext fun i ↦ by by_cases h : i.val + 1 < n <;> simp [h]
        map_smul' := fun _ _ ↦ funext fun i ↦ by by_cases h : i.val + 1 < n <;> simp [h] } :=
  rfl

/-- Coordinatewise evaluation of `nilpotentShift R n`. -/
@[simp, grind =]
lemma nilpotentShift_apply (n : ℕ) (v : Fin n → R) (i : Fin n) :
    nilpotentShift R n v i = if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0 :=
  rfl

variable (R) in
/-- The rank-$n$ unipotent Jordan block
$\mathcal{J}_n(R) = (\mathrm{Fin}\,n \to R,\, \mathrm{id} + N_n)$ in `ModuleWithEndo R`. -/
abbrev unipotentJordanBlock (n : ℕ) : ModuleWithEndo.{u} R where
  M := Fin n → R
  endo := LinearMap.id + nilpotentShift R n

variable (R) in
/-- Equational unfolding of `unipotentJordanBlock R n`. -/
lemma unipotentJordanBlock_def (n : ℕ) :
    unipotentJordanBlock R n =
      { M := Fin n → R, endo := LinearMap.id + nilpotentShift R n } :=
  rfl

variable (R) in
/-- Underlying carrier of `unipotentJordanBlock R n`. -/
lemma unipotentJordanBlock_M (n : ℕ) :
    (unipotentJordanBlock R n).M = (Fin n → R) :=
  rfl

variable (R) in
/-- Distinguished endomorphism of `unipotentJordanBlock R n`. -/
lemma unipotentJordanBlock_endo (n : ℕ) :
    (unipotentJordanBlock R n).endo = LinearMap.id + nilpotentShift R n :=
  rfl

/-- Coordinatewise action of `(unipotentJordanBlock R n).endo`. -/
lemma unipotentJordanBlock_endo_apply (n : ℕ) (v : Fin n → R) (i : Fin n) :
    (unipotentJordanBlock R n).endo v i = v i + nilpotentShift R n v i :=
  rfl

/-- Difference `(unipotentJordanBlock R n).endo - LinearMap.id` equals `nilpotentShift R n`. -/
lemma unipotentJordanBlock_endo_sub_id (n : ℕ) :
    (unipotentJordanBlock R n).endo - LinearMap.id = nilpotentShift R n :=
  add_sub_cancel_left LinearMap.id (nilpotentShift R n)

end ModuleWithEndo

end KroneckerTensor

end PaperLib
