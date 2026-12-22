module

public import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

/-!
# Direct Sums of Representations, Invariants, Coinvariants, Induction, and Tensor Distributivity

This module develops external direct sums of linear monoid and group representations over arbitrary
index sets together with their equivariant summand inclusions, coordinate projections, universal
copairing isomorphism, direct-sum decompositions of invariants and coinvariants, additivity of
compact induction, and equivariant distributivity of binary and finite indexed tensor products over
direct sums:

1. **Equivariant inclusions, projections, copairing, and componentwise equivalence**:
   summand inclusions `Representation.lofIntertwiningMap`, coordinate projections
   `Representation.componentIntertwiningMap`, their Kronecker orthogonality relations, the
   $k$-linear copairing equivalence `Representation.intertwiningMapFromDirectSumEquiv` with
   post-composition naturality, and componentwise functoriality
   `Representation.directSumCongrEquiv`.
2. **Invariants and coinvariants of direct sums**:
   canonical $k$-linear decompositions `Representation.directSumInvariantsEquiv` for group
   representations and `Representation.directSumCoinvariantsEquiv` for monoid representations over
   commutative rings.
3. **Additivity of compact induction and tensor distributivity**:
   canonical $G$-equivariant isomorphisms `Representation.indDirectSumEquiv` for compact induction
   along group homomorphisms $\varphi : H \to G$, `Representation.directSumTensorLeftEquiv` and
   `Representation.directSumTensorRightEquiv` for binary tensor products, and
   `Representation.piTensorProductDirectSumEquiv` for finite indexed tensor products
   `Representation.piTensorProduct`.

## Main declarations

* `Representation.lofIntertwiningMap`: equivariant summand inclusion
  `ρ i → directSum ρ`.
* `Representation.componentIntertwiningMap`: equivariant coordinate projection
  `directSum ρ → ρ i`.
* `Representation.intertwiningMapFromDirectSumEquiv`: universal $k$-linear copairing equivalence
  `((directSum ρ).IntertwiningMap τ) ≃ₗ[k] (∀ i, (ρ i).IntertwiningMap τ)`.
* `Representation.directSumCongrEquiv`: componentwise $G$-equivariant isomorphism
  `(∀ i, (ρ i).Equiv (σ i)) → (directSum ρ).Equiv (directSum σ)`.
* `Representation.directSumInvariantsEquiv`: canonical $k$-linear isomorphism
  `(directSum ρ).invariants ≃ₗ[k] (⨁ i, (ρ i).invariants)`.
* `Representation.Coinvariants.mapEquiv`: $k$-linear isomorphism on coinvariants induced by an
  equivariant isomorphism of representations.
* `Representation.directSumCoinvariantsEquiv`: canonical $k$-linear isomorphism
  `Coinvariants (directSum ρ) ≃ₗ[k] (⨁ i, Coinvariants (ρ i))`.
* `Representation.indDirectSumEquiv`: canonical $G$-equivariant isomorphism
  `(ind φ (directSum ρ)).Equiv (directSum fun i ↦ ind φ (ρ i))`.
* `Representation.directSumTensorLeftEquiv`: canonical $G$-equivariant left tensor distributivity
  `((directSum ρ).tprod τ).Equiv (directSum fun i ↦ (ρ i).tprod τ)`.
* `Representation.directSumTensorRightEquiv`: canonical $G$-equivariant right tensor distributivity
  `(τ.tprod (directSum ρ)).Equiv (directSum fun i ↦ τ.tprod (ρ i))`.
* `Representation.piTensorProductDirectSumEquiv`: canonical $G$-equivariant multi-distributivity
  `(piTensorProduct fun a ↦ directSum (ρ a)).Equiv
    (directSum fun f : ∀ a, κ a ↦ piTensorProduct fun a ↦ ρ a (f a))`.

## References

* Hung Yean Loke, Gordan Savin, *A finiteness result for split exceptional dual pairs*,
  arXiv:2610.38222 (2026) (source licensed under CC BY 4.0).
-/

public section

open DirectSum TensorProduct
open scoped MonoidAlgebra

namespace Representation

/-! ### Equivariant Direct-Sum Inclusions, Projections, Copairing, and Congruence -/

section DirectSumMaps

variable {k G : Type*} [CommSemiring k] [Monoid G]

/-- Equivariant inclusion of the $i$-th summand into an external direct sum of representations. -/
noncomputable def lofIntertwiningMap {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) : (ρ i).IntertwiningMap (directSum ρ) where
  toLinearMap := DirectSum.lof k ι V i
  isIntertwining' g := LinearMap.ext fun v ↦ by simp

/-- Definitional expansion of `Representation.lofIntertwiningMap`. -/
lemma lofIntertwiningMap_def {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) :
    lofIntertwiningMap ρ i =
      ⟨DirectSum.lof k ι V i, fun g ↦ LinearMap.ext fun v ↦ by simp⟩ := by
  rfl

/-- Underlying $k$-linear map of `Representation.lofIntertwiningMap ρ i`. -/
@[simp, grind =]
lemma lofIntertwiningMap_toLinearMap {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) : (lofIntertwiningMap ρ i).toLinearMap = DirectSum.lof k ι V i := by
  rfl

/-- Evaluation formula for `Representation.lofIntertwiningMap ρ i`. -/
@[simp, grind =]
lemma lofIntertwiningMap_apply {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) (v : V i) : lofIntertwiningMap ρ i v = DirectSum.lof k ι V i v := by
  rfl

/-- The equivariant summand inclusion `Representation.lofIntertwiningMap ρ i` is injective. -/
theorem lofIntertwiningMap_injective {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) : Function.Injective (lofIntertwiningMap ρ i) := fun v₁ v₂ h ↦ by
  have hc := congr_arg (fun x : ⨁ j, V j ↦ x i) h
  simpa using hc

/-- Equivariant coordinate projection from an external direct sum of representations onto its
$i$-th summand. -/
noncomputable def componentIntertwiningMap {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) : (directSum ρ).IntertwiningMap (ρ i) where
  toLinearMap := DirectSum.component k ι V i
  isIntertwining' g := by ext x; rfl

/-- Definitional expansion of `Representation.componentIntertwiningMap`. -/
lemma componentIntertwiningMap_def {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) :
    componentIntertwiningMap ρ i =
      ⟨DirectSum.component k ι V i, fun g ↦ by ext x; rfl⟩ := by
  rfl

/-- Underlying $k$-linear map of `Representation.componentIntertwiningMap ρ i`. -/
@[simp, grind =]
lemma componentIntertwiningMap_toLinearMap {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) : (componentIntertwiningMap ρ i).toLinearMap = DirectSum.component k ι V i := by
  rfl

/-- Evaluation formula for `Representation.componentIntertwiningMap ρ i`. -/
@[simp, grind =]
lemma componentIntertwiningMap_apply {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) (x : ⨁ j, V j) : componentIntertwiningMap ρ i x = x i := by
  rfl

/-- The $i$-th coordinate projection `Representation.componentIntertwiningMap ρ i` is surjective. -/
theorem componentIntertwiningMap_surjective {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) : Function.Surjective (componentIntertwiningMap ρ i) := fun v ↦ by
  classical
  exact ⟨DirectSum.lof k ι V i v, DirectSum.lof_apply k i v⟩

/-- Diagonal Kronecker relation $\pi_i \circ \iota_i = \mathrm{id}_{V_i}$ between equivariant
coordinate projections and summand inclusions. -/
@[simp, grind =]
theorem componentIntertwiningMap_comp_lof_same {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) : (componentIntertwiningMap ρ i).comp (lofIntertwiningMap ρ i) = .id (ρ i) := by
  ext v
  simp

/-- Off-diagonal Kronecker vanishing $\pi_i \circ \iota_j = 0$ ($i \ne j$) between equivariant
coordinate projections and summand inclusions. -/
theorem componentIntertwiningMap_comp_lof_of_ne {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    {i j : ι} (hij : i ≠ j) :
    (componentIntertwiningMap ρ i).comp (lofIntertwiningMap ρ j) = 0 := by
  ext v
  change DirectSum.component k ι V i (DirectSum.lof k ι V j v) = 0
  rw [DirectSum.component.of, dite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim]

/-- Two intertwining maps out of an external direct sum of representations coincide whenever their
composites with every summand inclusion coincide. -/
theorem intertwiningMap_directSum_ext {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : ∀ i, Representation k G (V i)} {τ : Representation k G W}
    {f₁ f₂ : (directSum ρ).IntertwiningMap τ}
    (h : ∀ i, f₁.comp (lofIntertwiningMap ρ i) = f₂.comp (lofIntertwiningMap ρ i)) :
    f₁ = f₂ := by
  apply IntertwiningMap.ext
  refine DirectSum.linearMap_ext k fun i ↦ ?_
  exact congr_arg IntertwiningMap.toLinearMap (h i)

private lemma intertwiningMapFromDirectSum_inv_intertwining {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (f : ∀ i, (ρ i).IntertwiningMap τ) (g : G) :
    DirectSum.toModule k ι W (fun i ↦ (f i).toLinearMap) ∘ₗ directSum ρ g =
      τ g ∘ₗ DirectSum.toModule k ι W (fun i ↦ (f i).toLinearMap) := by
  refine DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun v ↦ ?_
  change DirectSum.toModule k ι W (fun j ↦ (f j).toLinearMap)
      (directSum ρ g (DirectSum.lof k ι V i v)) =
    τ g (DirectSum.toModule k ι W (fun j ↦ (f j).toLinearMap) (DirectSum.lof k ι V i v))
  rw [directSum_apply, DirectSum.lmap_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
  exact IntertwiningMap.isIntertwining (ρ i) τ (f i) g v

/-- Universal $k$-linear copairing isomorphism identifying $G$-intertwining maps out of an external
direct sum $\bigoplus_{i \in \iota} V_i$ with families of $G$-intertwining maps out of each summand
$V_i$. -/
noncomputable def intertwiningMapFromDirectSumEquiv {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W) :
    ((directSum ρ).IntertwiningMap τ) ≃ₗ[k] (∀ i, (ρ i).IntertwiningMap τ) := by
  classical
  exact
    { toFun := fun f i ↦ f.comp (lofIntertwiningMap ρ i)
      invFun := fun f ↦
        ⟨DirectSum.toModule k ι W (fun i ↦ (f i).toLinearMap),
          intertwiningMapFromDirectSum_inv_intertwining ρ τ f⟩
      left_inv := fun f ↦ by
        refine intertwiningMap_directSum_ext fun i ↦ ?_
        ext v
        exact DirectSum.toModule_lof (φ := fun j ↦ (f.comp (lofIntertwiningMap ρ j)).toLinearMap)
          k i v
      right_inv := fun f ↦ by
        funext i
        ext v
        exact DirectSum.toModule_lof (φ := fun j ↦ (f j).toLinearMap) k i v
      map_add' := fun f₁ f₂ ↦ by funext i; ext v; rfl
      map_smul' := fun r f ↦ by funext i; ext v; rfl }

/-- Definitional expansion of `Representation.intertwiningMapFromDirectSumEquiv`. -/
lemma intertwiningMapFromDirectSumEquiv_def {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (f : (directSum ρ).IntertwiningMap τ) (i : ι) (v : V i) :
    intertwiningMapFromDirectSumEquiv ρ τ f i v =
      (let _ := Classical.decEq ι; f (DirectSum.lof k ι V i v)) := by
  rfl

/-- Component formula for `Representation.intertwiningMapFromDirectSumEquiv`. -/
@[simp, grind =]
lemma intertwiningMapFromDirectSumEquiv_apply {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (f : (directSum ρ).IntertwiningMap τ) (i : ι) :
    intertwiningMapFromDirectSumEquiv ρ τ f i = f.comp (lofIntertwiningMap ρ i) := by
  ext v
  change intertwiningMapFromDirectSumEquiv ρ τ f i v = f (DirectSum.lof k ι V i v)
  rw [intertwiningMapFromDirectSumEquiv_def]
  congr!

/-- Evaluation of `(Representation.intertwiningMapFromDirectSumEquiv ρ τ).symm f` on a summand
inclusion `DirectSum.lof`. -/
@[simp, grind =]
lemma intertwiningMapFromDirectSumEquiv_symm_apply_lof {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (f : ∀ i, (ρ i).IntertwiningMap τ) (i : ι) (v : V i) :
    (intertwiningMapFromDirectSumEquiv ρ τ).symm f (DirectSum.lof k ι V i v) = f i v := by
  have h := (intertwiningMapFromDirectSumEquiv ρ τ).apply_symm_apply f
  have hi : intertwiningMapFromDirectSumEquiv ρ τ
      ((intertwiningMapFromDirectSumEquiv ρ τ).symm f) i = f i :=
    congr_fun h i
  have hv := DFunLike.congr_fun hi v
  simpa only [intertwiningMapFromDirectSumEquiv_apply, IntertwiningMap.comp_apply,
    lofIntertwiningMap_apply] using hv

/-- Pre-composition of `(Representation.intertwiningMapFromDirectSumEquiv ρ τ).symm f` with the
$i$-th summand inclusion recovers `f i`. -/
@[simp, grind =]
lemma intertwiningMapFromDirectSumEquiv_symm_comp_lof {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (f : ∀ i, (ρ i).IntertwiningMap τ) (i : ι) :
    ((intertwiningMapFromDirectSumEquiv ρ τ).symm f).comp (lofIntertwiningMap ρ i) = f i := by
  ext v
  simp

/-- Post-composition naturality of `Representation.intertwiningMapFromDirectSumEquiv` in the target
representation. -/
@[simp, grind =]
theorem intertwiningMapFromDirectSumEquiv_comp_left {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    {W U : Type*} [AddCommMonoid W] [Module k W] [AddCommMonoid U] [Module k U]
    (ρ : ∀ i, Representation k G (V i)) {τ : Representation k G W} {υ : Representation k G U}
    (h : τ.IntertwiningMap υ) (f : (directSum ρ).IntertwiningMap τ) :
    intertwiningMapFromDirectSumEquiv ρ υ (h.comp f) =
      fun i ↦ h.comp (intertwiningMapFromDirectSumEquiv ρ τ f i) := by
  classical
  funext i
  ext v
  simp

/-- Post-composition naturality of `(Representation.intertwiningMapFromDirectSumEquiv ρ τ).symm` in
the target representation. -/
@[simp, grind =]
theorem intertwiningMapFromDirectSumEquiv_symm_comp_left {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    {W U : Type*} [AddCommMonoid W] [Module k W] [AddCommMonoid U] [Module k U]
    (ρ : ∀ i, Representation k G (V i)) {τ : Representation k G W} {υ : Representation k G U}
    (h : τ.IntertwiningMap υ) (f : ∀ i, (ρ i).IntertwiningMap τ) :
    h.comp ((intertwiningMapFromDirectSumEquiv ρ τ).symm f) =
      (intertwiningMapFromDirectSumEquiv ρ υ).symm (fun i ↦ h.comp (f i)) := by
  classical
  refine (intertwiningMapFromDirectSumEquiv ρ υ).injective ?_
  rw [intertwiningMapFromDirectSumEquiv_comp_left, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- Componentwise $G$-equivariant isomorphism between external direct sums of representations
induced by a family of $G$-equivariant isomorphisms on each summand. -/
noncomputable def directSumCongrEquiv {ι : Type*} {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) : (directSum ρ).Equiv (directSum σ) :=
  Equiv.mk (DirectSum.congrLinearEquiv fun i ↦ (e i).toLinearEquiv) fun g ↦ by
    ext x i
    exact IntertwiningMap.isIntertwining (ρ i) (σ i) (e i).toIntertwiningMap g (x i)

/-- Underlying `LinearEquiv` of `Representation.directSumCongrEquiv`. -/
lemma directSumCongrEquiv_def {ι : Type*} {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) :
    (directSumCongrEquiv e).toLinearEquiv =
      DirectSum.congrLinearEquiv fun i ↦ (e i).toLinearEquiv := by
  rfl

/-- Coordinatewise evaluation of `Representation.directSumCongrEquiv`. -/
@[simp, grind =]
lemma directSumCongrEquiv_apply {ι : Type*} {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) (x : ⨁ j, V j) (i : ι) :
    directSumCongrEquiv e x i = e i (x i) := by
  rfl

/-- Inverse of `Representation.directSumCongrEquiv e` is
`directSumCongrEquiv (fun i ↦ (e i).symm)`. -/
@[simp, grind =]
lemma directSumCongrEquiv_symm {ι : Type*} {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) :
    (directSumCongrEquiv e).symm = directSumCongrEquiv fun i ↦ (e i).symm := by
  ext x i
  rfl

/-- Action of `Representation.directSumCongrEquiv` on a summand generator `DirectSum.lof`. -/
@[simp, grind =]
lemma directSumCongrEquiv_apply_lof {ι : Type*} [DecidableEq ι] {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) (i : ι) (v : V i) :
    directSumCongrEquiv e (DirectSum.lof k ι V i v) = DirectSum.lof k ι W i (e i v) := by
  change DirectSum.lmap (fun j ↦ (e j).toLinearMap) (DirectSum.lof k ι V i v) = _
  rw [DirectSum.lmap_lof]
  rfl

/-- Action of `(Representation.directSumCongrEquiv e).symm` on a summand generator
`DirectSum.lof`. -/
@[grind =]
lemma directSumCongrEquiv_symm_apply_lof {ι : Type*} [DecidableEq ι] {V W : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, (ρ i).Equiv (σ i)) (i : ι) (w : W i) :
    (directSumCongrEquiv e).symm (DirectSum.lof k ι W i w) =
      DirectSum.lof k ι V i ((e i).symm w) := by
  rw [directSumCongrEquiv_symm, directSumCongrEquiv_apply_lof]

/-- Identity law for `Representation.directSumCongrEquiv`. -/
@[simp]
lemma directSumCongrEquiv_refl {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) :
    directSumCongrEquiv (fun i ↦ Equiv.refl (ρ i)) = Equiv.refl (directSum ρ) := by
  ext x i
  rfl

/-- Composition law for `Representation.directSumCongrEquiv`. -/
@[simp]
lemma directSumCongrEquiv_trans {ι : Type*} {V W U : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    [∀ i, AddCommMonoid (U i)] [∀ i, Module k (U i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    {τ : ∀ i, Representation k G (U i)}
    (e₁ : ∀ i, (ρ i).Equiv (σ i)) (e₂ : ∀ i, (σ i).Equiv (τ i)) :
    (directSumCongrEquiv e₁).trans (directSumCongrEquiv e₂) =
      directSumCongrEquiv fun i ↦ (e₁ i).trans (e₂ i) := by
  ext x i
  rfl

end DirectSumMaps

/-! ### Direct-Sum Decompositions of Invariants and Coinvariants -/

section DirectSumInvariants

variable {k G : Type*} [CommRing k] [Group G]

/-- Characterization of $G$-invariant elements of an external direct sum of representations by
coordinatewise $G$-invariance. -/
theorem mem_directSum_invariants_iff {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (x : ⨁ i, V i) :
    x ∈ (directSum ρ).invariants ↔ ∀ i, x i ∈ (ρ i).invariants := by
  simp only [mem_invariants, DirectSum.ext_iff, directSum_apply, DirectSum.lmap_apply]
  exact forall_comm

private lemma directSumInvariantsBwd_mem {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (y : ⨁ i, (ρ i).invariants) :
    DirectSum.lmap (fun i ↦ ((ρ i).invariants).subtype) y ∈ (directSum ρ).invariants :=
  (mem_directSum_invariants_iff ρ _).mpr fun i ↦ (y i).property

private lemma directSumInvariantsBwd_bijective {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) :
    Function.Bijective
      ((DirectSum.lmap fun i ↦ ((ρ i).invariants).subtype).codRestrict
        (directSum ρ).invariants (directSumInvariantsBwd_mem ρ)) := by
  classical
  let fwd : (directSum ρ).invariants → ⨁ i, (ρ i).invariants := fun x ↦
    DirectSum.mk (fun i ↦ (ρ i).invariants) x.val.support fun i ↦
      ⟨x.val i.val, (mem_directSum_invariants_iff ρ x.val).mp x.property i.val⟩
  have hfwd : ∀ (x : (directSum ρ).invariants) (i : ι), (fwd x i : V i) = x.val i := fun x i ↦ by
    dsimp only [fwd]
    by_cases hi : i ∈ x.val.support
    · rw [DirectSum.mk_apply_of_mem hi]
    · rw [DirectSum.mk_apply_of_notMem hi, ZeroMemClass.coe_zero,
        DFinsupp.notMem_support_iff.mp hi]
  refine Function.bijective_iff_has_inverse.mpr ⟨fwd, fun y ↦ ?_, fun x ↦ ?_⟩
  · ext i : 2
    rw [hfwd]
    simp
  · apply Subtype.ext
    ext i
    simp [hfwd]

/-- Canonical $k$-linear isomorphism identifying the $G$-invariant submodule of an external direct
sum of group representations with the external direct sum of their $G$-invariant submodules. -/
noncomputable def directSumInvariantsEquiv {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) :
    (directSum ρ).invariants ≃ₗ[k] (⨁ i, (ρ i).invariants) :=
  (LinearEquiv.ofBijective
    ((DirectSum.lmap fun i ↦ ((ρ i).invariants).subtype).codRestrict
      (directSum ρ).invariants (directSumInvariantsBwd_mem ρ))
    (directSumInvariantsBwd_bijective ρ)).symm

/-- Underlying direct-sum element of `(Representation.directSumInvariantsEquiv ρ).symm y`. -/
lemma directSumInvariantsEquiv_def {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (y : ⨁ i, (ρ i).invariants) :
    ((directSumInvariantsEquiv ρ).symm y : ⨁ i, V i) =
      DirectSum.lmap (fun i ↦ ((ρ i).invariants).subtype) y := by
  rfl

/-- Coordinatewise evaluation of `(Representation.directSumInvariantsEquiv ρ).symm`. -/
@[simp, grind =]
lemma coe_directSumInvariantsEquiv_symm_apply {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (y : ⨁ i, (ρ i).invariants) (i : ι) :
    ((directSumInvariantsEquiv ρ).symm y : ⨁ j, V j) i = (y i : V i) := by
  rfl

/-- Coordinatewise evaluation of `Representation.directSumInvariantsEquiv`. -/
@[simp, grind =]
lemma directSumInvariantsEquiv_apply {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (x : (directSum ρ).invariants) (i : ι) :
    directSumInvariantsEquiv ρ x i =
      ⟨x.val i, (mem_directSum_invariants_iff ρ x.val).mp x.property i⟩ := by
  apply Subtype.ext
  have h := congr_arg (fun z : (directSum ρ).invariants ↦ z.val i)
    ((directSumInvariantsEquiv ρ).symm_apply_apply x)
  rwa [coe_directSumInvariantsEquiv_symm_apply] at h

/-- Action of `(Representation.directSumInvariantsEquiv ρ).symm` on a summand generator
`DirectSum.lof`. -/
@[simp, grind =]
lemma directSumInvariantsEquiv_symm_apply_lof {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) (v : (ρ i).invariants) :
    ((directSumInvariantsEquiv ρ).symm
        (DirectSum.lof k ι (fun j ↦ (ρ j).invariants) i v) : ⨁ j, V j) =
      DirectSum.lof k ι V i v.val := by
  rw [directSumInvariantsEquiv_def, DirectSum.lmap_lof, Submodule.coe_subtype]

end DirectSumInvariants

section DirectSumCoinvariants

variable {k G : Type*} [CommRing k] [Monoid G]

/-- An equivariant isomorphism between monoid representations induces a $k$-linear isomorphism
between their $G$-coinvariants. -/
noncomputable def Coinvariants.mapEquiv {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {τ : Representation k G W}
    (e : ρ.Equiv τ) : Coinvariants ρ ≃ₗ[k] Coinvariants τ :=
  LinearEquiv.ofLinearMap
    (Coinvariants.map ρ τ e.toIntertwiningMap)
    (Coinvariants.map τ ρ e.symm.toIntertwiningMap)
    (Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by simp)
    (Coinvariants.hom_ext <| LinearMap.ext fun w ↦ by simp)

/-- Underlying $k$-linear map of `Representation.Coinvariants.mapEquiv`. -/
lemma Coinvariants.mapEquiv_def {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {τ : Representation k G W}
    (e : ρ.Equiv τ) :
    (Coinvariants.mapEquiv e).toLinearMap = Coinvariants.map ρ τ e.toIntertwiningMap := by
  rfl

/-- Evaluation of `Representation.Coinvariants.mapEquiv` on a coinvariant class
`Coinvariants.mk ρ v`. -/
@[simp, grind =]
lemma Coinvariants.mapEquiv_apply_mk {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {τ : Representation k G W}
    (e : ρ.Equiv τ) (v : V) :
    Coinvariants.mapEquiv e (Coinvariants.mk ρ v) = Coinvariants.mk τ (e v) := by
  rfl

/-- Inverse of `Representation.Coinvariants.mapEquiv e` is `Coinvariants.mapEquiv e.symm`. -/
@[simp, grind =]
lemma Coinvariants.mapEquiv_symm {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {τ : Representation k G W}
    (e : ρ.Equiv τ) :
    (Coinvariants.mapEquiv e).symm = Coinvariants.mapEquiv e.symm := by
  ext x
  rfl

/-- Canonical $k$-linear isomorphism identifying the $G$-coinvariants of an external direct sum of
monoid representations with the external direct sum of their $G$-coinvariants. -/
noncomputable def directSumCoinvariantsEquiv {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) :
    Coinvariants (directSum ρ) ≃ₗ[k] (⨁ i, Coinvariants (ρ i)) := by
  classical
  exact LinearEquiv.ofLinearMap
    (Coinvariants.lift (directSum ρ) (DirectSum.lmap fun i ↦ Coinvariants.mk (ρ i)) fun g ↦ by
      ext x i
      simp)
    (DirectSum.toModule k ι (Coinvariants (directSum ρ)) fun i ↦
      Coinvariants.map (ρ i) (directSum ρ) (lofIntertwiningMap ρ i))
    (by
      refine DirectSum.linearMap_ext k fun i ↦ Coinvariants.hom_ext <| LinearMap.ext fun v ↦ ?_
      simp)
    (by
      refine Coinvariants.hom_ext <| DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun v ↦ ?_
      simp)

/-- Definitional action of `Representation.directSumCoinvariantsEquiv` on a coinvariant class. -/
lemma directSumCoinvariantsEquiv_def {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (x : ⨁ i, V i) :
    directSumCoinvariantsEquiv ρ (Coinvariants.mk (directSum ρ) x) =
      DirectSum.lmap (fun i ↦ Coinvariants.mk (ρ i)) x := by
  rfl

/-- Coordinatewise evaluation of `Representation.directSumCoinvariantsEquiv` on a coinvariant
class. -/
@[simp, grind =]
lemma directSumCoinvariantsEquiv_apply_mk {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (x : ⨁ i, V i) (i : ι) :
    directSumCoinvariantsEquiv ρ (Coinvariants.mk (directSum ρ) x) i =
      Coinvariants.mk (ρ i) (x i) := by
  rfl

/-- Action of `Representation.directSumCoinvariantsEquiv` on the coinvariant class of a summand
generator `DirectSum.lof`. -/
@[simp, grind =]
lemma directSumCoinvariantsEquiv_apply_mk_lof {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) (v : V i) :
    directSumCoinvariantsEquiv ρ
        (Coinvariants.mk (directSum ρ) (DirectSum.lof k ι V i v)) =
      DirectSum.lof k ι (fun j ↦ Coinvariants (ρ j)) i (Coinvariants.mk (ρ i) v) := by
  rw [directSumCoinvariantsEquiv_def, DirectSum.lmap_lof]

/-- Action of `(Representation.directSumCoinvariantsEquiv ρ).symm` on a summand coinvariant
generator. -/
@[simp, grind =]
lemma directSumCoinvariantsEquiv_symm_apply_lof_mk {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (i : ι) (v : V i) :
    (directSumCoinvariantsEquiv ρ).symm
        (DirectSum.lof k ι (fun j ↦ Coinvariants (ρ j)) i (Coinvariants.mk (ρ i) v)) =
      Coinvariants.mk (directSum ρ) (DirectSum.lof k ι V i v) := by
  rw [LinearEquiv.symm_apply_eq, directSumCoinvariantsEquiv_apply_mk_lof]

end DirectSumCoinvariants

/-! ### Equivariant Tensor Distributivity and Additivity of Compact Induction -/

section TensorDirectSum

variable {k G : Type*} [CommSemiring k] [Monoid G]

/-- Canonical $G$-equivariant isomorphism distributing a binary tensor product on the right over an
external direct sum of representations on the left:
$(\bigoplus_{i \in \iota} V_i) \otimes_k W \simeq_G \bigoplus_{i \in \iota} (V_i \otimes_k W)$. -/
noncomputable def directSumTensorLeftEquiv {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W) :
    ((directSum ρ).tprod τ).Equiv (directSum fun i ↦ (ρ i).tprod τ) := by
  classical
  exact Equiv.mk (TensorProduct.directSumLeft k k V W) fun g ↦
    TensorProduct.ext' fun x w ↦ by
      ext i
      simp

/-- Coordinatewise action of `Representation.directSumTensorLeftEquiv` on a pure tensor. -/
@[simp, grind =]
lemma directSumTensorLeftEquiv_tmul {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (x : ⨁ i, V i) (w : W) (i : ι) :
    directSumTensorLeftEquiv ρ τ (x ⊗ₜ[k] w) i = x i ⊗ₜ[k] w := by
  classical
  exact TensorProduct.directSumLeft_tmul k k x w i

/-- Action of `Representation.directSumTensorLeftEquiv` on a pure tensor with `DirectSum.lof`. -/
@[simp, grind =]
lemma directSumTensorLeftEquiv_lof_tmul {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (i : ι) (v : V i) (w : W) :
    directSumTensorLeftEquiv ρ τ (DirectSum.lof k ι V i v ⊗ₜ[k] w) =
      DirectSum.lof k ι (fun j ↦ V j ⊗[k] W) i (v ⊗ₜ[k] w) := by
  ext j
  rw [directSumTensorLeftEquiv_tmul]
  by_cases hj : j = i
  · subst hj
    simp
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hj, TensorProduct.zero_tmul,
      DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hj]

/-- Action of `(Representation.directSumTensorLeftEquiv ρ τ).symm` on a summand generator
`DirectSum.lof`. -/
@[simp, grind =]
lemma directSumTensorLeftEquiv_symm_lof_tmul {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] {W : Type*} [AddCommMonoid W] [Module k W]
    (ρ : ∀ i, Representation k G (V i)) (τ : Representation k G W)
    (i : ι) (v : V i) (w : W) :
    (directSumTensorLeftEquiv ρ τ).symm
        (DirectSum.lof k ι (fun j ↦ V j ⊗[k] W) i (v ⊗ₜ[k] w)) =
      DirectSum.lof k ι V i v ⊗ₜ[k] w := by
  apply (directSumTensorLeftEquiv ρ τ).toLinearEquiv.injective
  change directSumTensorLeftEquiv ρ τ ((directSumTensorLeftEquiv ρ τ).symm _) =
    directSumTensorLeftEquiv ρ τ _
  rw [Equiv.apply_symm_apply, directSumTensorLeftEquiv_lof_tmul]

/-- Canonical $G$-equivariant isomorphism distributing a binary tensor product on the left over an
external direct sum of representations on the right:
$W \otimes_k (\bigoplus_{i \in \iota} V_i) \simeq_G \bigoplus_{i \in \iota} (W \otimes_k V_i)$. -/
noncomputable def directSumTensorRightEquiv {ι : Type*} {W : Type*}
    [AddCommMonoid W] [Module k W] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (τ : Representation k G W) (ρ : ∀ i, Representation k G (V i)) :
    (τ.tprod (directSum ρ)).Equiv (directSum fun i ↦ τ.tprod (ρ i)) := by
  classical
  exact Equiv.mk (TensorProduct.directSumRight k k W V) fun g ↦
    TensorProduct.ext' fun w x ↦ by
      ext i
      simp

/-- Coordinatewise action of `Representation.directSumTensorRightEquiv` on a pure tensor. -/
@[simp, grind =]
lemma directSumTensorRightEquiv_tmul {ι : Type*} {W : Type*}
    [AddCommMonoid W] [Module k W] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (τ : Representation k G W) (ρ : ∀ i, Representation k G (V i))
    (w : W) (x : ⨁ i, V i) (i : ι) :
    directSumTensorRightEquiv τ ρ (w ⊗ₜ[k] x) i = w ⊗ₜ[k] x i := by
  classical
  exact TensorProduct.directSumRight_tmul k k w x i

/-- Action of `Representation.directSumTensorRightEquiv` on a pure tensor with `DirectSum.lof`. -/
@[simp, grind =]
lemma directSumTensorRightEquiv_tmul_lof {ι : Type*} [DecidableEq ι] {W : Type*}
    [AddCommMonoid W] [Module k W] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (τ : Representation k G W) (ρ : ∀ i, Representation k G (V i))
    (w : W) (i : ι) (v : V i) :
    directSumTensorRightEquiv τ ρ (w ⊗ₜ[k] DirectSum.lof k ι V i v) =
      DirectSum.lof k ι (fun j ↦ W ⊗[k] V j) i (w ⊗ₜ[k] v) := by
  ext j
  rw [directSumTensorRightEquiv_tmul]
  by_cases hj : j = i
  · subst hj
    simp
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hj, TensorProduct.tmul_zero,
      DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hj]

/-- Action of `(Representation.directSumTensorRightEquiv τ ρ).symm` on a summand generator
`DirectSum.lof`. -/
@[simp, grind =]
lemma directSumTensorRightEquiv_symm_lof_tmul {ι : Type*} [DecidableEq ι] {W : Type*}
    [AddCommMonoid W] [Module k W] {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (τ : Representation k G W) (ρ : ∀ i, Representation k G (V i))
    (w : W) (i : ι) (v : V i) :
    (directSumTensorRightEquiv τ ρ).symm
        (DirectSum.lof k ι (fun j ↦ W ⊗[k] V j) i (w ⊗ₜ[k] v)) =
      w ⊗ₜ[k] DirectSum.lof k ι V i v := by
  apply (directSumTensorRightEquiv τ ρ).toLinearEquiv.injective
  change directSumTensorRightEquiv τ ρ ((directSumTensorRightEquiv τ ρ).symm _) =
    directSumTensorRightEquiv τ ρ _
  rw [Equiv.apply_symm_apply, directSumTensorRightEquiv_tmul_lof]

/-- Canonical $G$-equivariant isomorphism distributing a finite indexed tensor product
`Representation.piTensorProduct` over arbitrary external direct sums:
$\bigotimes_{a \in \alpha} (\bigoplus_{j \in \kappa(a)} W_{a, j}) \simeq_G
\bigoplus_{f \in \prod_{a \in \alpha} \kappa(a)} \bigotimes_{a \in \alpha} W_{a, f(a)}$. -/
noncomputable def piTensorProductDirectSumEquiv {α : Type*} [Finite α] {κ : α → Type*}
    {W : ∀ a, κ a → Type*} [∀ a j, AddCommMonoid (W a j)] [∀ a j, Module k (W a j)]
    (ρ : ∀ a j, Representation k G (W a j)) :
    (piTensorProduct fun a ↦ directSum (ρ a)).Equiv
      (directSum fun f : ∀ a, κ a ↦ piTensorProduct fun a ↦ ρ a (f a)) :=
  Equiv.mk PiTensorProduct.ofDirectSumEquiv fun g ↦ by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
    ext f : 1
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_toLinearMap, PiTensorProduct.ofDirectSumEquiv_tprod_apply, directSum_apply,
      DirectSum.lmap_apply, piTensorProduct_apply_tprod]

/-- Underlying `LinearEquiv` of `Representation.piTensorProductDirectSumEquiv`. -/
lemma piTensorProductDirectSumEquiv_def {α : Type*} [Finite α] {κ : α → Type*}
    {W : ∀ a, κ a → Type*} [∀ a j, AddCommMonoid (W a j)] [∀ a j, Module k (W a j)]
    (ρ : ∀ a j, Representation k G (W a j)) :
    (piTensorProductDirectSumEquiv ρ).toLinearEquiv = PiTensorProduct.ofDirectSumEquiv := by
  rfl

/-- Coordinatewise action of `Representation.piTensorProductDirectSumEquiv` on a pure
`PiTensorProduct.tprod`. -/
@[simp, grind =]
lemma piTensorProductDirectSumEquiv_tprod_apply {α : Type*} [Finite α] {κ : α → Type*}
    {W : ∀ a, κ a → Type*} [∀ a j, AddCommMonoid (W a j)] [∀ a j, Module k (W a j)]
    (ρ : ∀ a j, Representation k G (W a j)) (x : ∀ a, ⨁ j, W a j) (f : ∀ a, κ a) :
    piTensorProductDirectSumEquiv ρ (PiTensorProduct.tprod k x) f =
      PiTensorProduct.tprod k (fun a ↦ x a (f a)) :=
  PiTensorProduct.ofDirectSumEquiv_tprod_apply x f

/-- Action of `Representation.piTensorProductDirectSumEquiv` on a pure tensor of `DirectSum.lof`
generators. -/
@[simp]
lemma piTensorProductDirectSumEquiv_tprod_lof {α : Type*} [Finite α] {κ : α → Type*}
    [∀ a, DecidableEq (κ a)] [DecidableEq (∀ a, κ a)]
    {W : ∀ a, κ a → Type*} [∀ a j, AddCommMonoid (W a j)] [∀ a j, Module k (W a j)]
    (ρ : ∀ a j, Representation k G (W a j)) (f : ∀ a, κ a) (w : ∀ a, W a (f a)) :
    piTensorProductDirectSumEquiv ρ
        (PiTensorProduct.tprod k fun a ↦ DirectSum.lof k (κ a) (W a) (f a) (w a)) =
      DirectSum.lof k (∀ a, κ a) (fun q ↦ ⨂[k] a, W a (q a)) f (PiTensorProduct.tprod k w) := by
  ext q
  rw [piTensorProductDirectSumEquiv_tprod_apply]
  by_cases hqf : q = f
  · subst hqf
    simp
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne f q _ hqf]
    have hex : ∃ a, q a ≠ f a := by
      by_contra! hall
      exact hqf (funext hall)
    obtain ⟨a₀, ha₀⟩ := hex
    exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod k) a₀
      (by rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne (f a₀) (q a₀) _ ha₀])

/-- Action of `(Representation.piTensorProductDirectSumEquiv ρ).symm` on a summand generator
`DirectSum.lof`. -/
@[simp, grind =]
lemma piTensorProductDirectSumEquiv_symm_lof_tprod {α : Type*} [Finite α] {κ : α → Type*}
    [∀ a, DecidableEq (κ a)] [DecidableEq (∀ a, κ a)]
    {W : ∀ a, κ a → Type*} [∀ a j, AddCommMonoid (W a j)] [∀ a j, Module k (W a j)]
    (ρ : ∀ a j, Representation k G (W a j)) (f : ∀ a, κ a) (w : ∀ a, W a (f a)) :
    (piTensorProductDirectSumEquiv ρ).symm
        (DirectSum.lof k (∀ a, κ a) (fun q ↦ ⨂[k] a, W a (q a)) f (PiTensorProduct.tprod k w)) =
      PiTensorProduct.tprod k fun a ↦ DirectSum.lof k (κ a) (W a) (f a) (w a) := by
  apply (piTensorProductDirectSumEquiv ρ).toLinearEquiv.injective
  change piTensorProductDirectSumEquiv ρ ((piTensorProductDirectSumEquiv ρ).symm _) =
    piTensorProductDirectSumEquiv ρ _
  rw [Equiv.apply_symm_apply, piTensorProductDirectSumEquiv_tprod_lof]

end TensorDirectSum

section InductionDirectSum

variable {k G H : Type*} [CommRing k] [Group G] [Group H]

/-- Compact induction $\mathrm{Ind}_\varphi$ along a group homomorphism $\varphi : H \to G$
commutes $G$-equivariantly with arbitrary external direct sums of $H$-representations:
$\mathrm{Ind}_\varphi(\bigoplus_{i \in \iota} V_i) \simeq_G
\bigoplus_{i \in \iota} \mathrm{Ind}_\varphi(V_i)$. -/
noncomputable def indDirectSumEquiv (φ : H →* G) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k H (V i)) :
    (ind φ (directSum ρ)).Equiv (directSum fun i ↦ ind φ (ρ i)) :=
  Equiv.mk
    ((Coinvariants.mapEquiv (directSumTensorRightEquiv ((leftRegular k G).comp φ) ρ)).trans
      (directSumCoinvariantsEquiv fun i ↦ Representation.tprod ((leftRegular k G).comp φ) (ρ i)))
    fun g₀ ↦ IndV.hom_ext φ (directSum ρ) fun g₁ ↦ LinearMap.ext fun x ↦ by
      ext i
      simp [IndV.mk]

/-- Underlying `LinearEquiv` of `Representation.indDirectSumEquiv`. -/
lemma indDirectSumEquiv_def (φ : H →* G) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k H (V i)) :
    (indDirectSumEquiv φ ρ).toLinearEquiv =
      (Coinvariants.mapEquiv (directSumTensorRightEquiv ((leftRegular k G).comp φ) ρ)).trans
        (directSumCoinvariantsEquiv
          fun i ↦ Representation.tprod ((leftRegular k G).comp φ) (ρ i)) := by
  rfl

/-- Coordinatewise action of `Representation.indDirectSumEquiv` on an induced generator
`IndV.mk`. -/
@[grind =]
lemma indDirectSumEquiv_apply_mk (φ : H →* G) {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k H (V i))
    (g₁ : G) (x : ⨁ i, V i) (i : ι) :
    indDirectSumEquiv φ ρ (IndV.mk φ (directSum ρ) g₁ x) i =
      IndV.mk φ (ρ i) g₁ (x i) := by
  change (indDirectSumEquiv φ ρ).toLinearEquiv (IndV.mk φ (directSum ρ) g₁ x) i = _
  simp [indDirectSumEquiv_def, IndV.mk]

/-- Action of `Representation.indDirectSumEquiv` on a summand generator
`IndV.mk φ (directSum ρ) g₁ (DirectSum.lof k ι V i v)`. -/
@[grind =]
theorem indDirectSumEquiv_apply_mk_lof (φ : H →* G) {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k H (V i))
    (g₁ : G) (i : ι) (v : V i) :
    indDirectSumEquiv φ ρ (IndV.mk φ (directSum ρ) g₁ (DirectSum.lof k ι V i v)) =
      DirectSum.lof k ι (fun j ↦ IndV φ (ρ j)) i (IndV.mk φ (ρ i) g₁ v) := by
  ext j
  rw [indDirectSumEquiv_apply_mk]
  by_cases hj : j = i
  · subst hj
    simp
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hj, map_zero,
      DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i j _ hj]

/-- Coinvariant-class action of `Representation.indDirectSumEquiv` on a summand generator. -/
@[simp, grind =]
lemma indDirectSumEquiv_apply_coinvariantsMk_lof (φ : H →* G) {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k H (V i)) (g₁ : G) (i : ι) (v : V i) :
    indDirectSumEquiv φ ρ
        (Coinvariants.mk (Representation.tprod ((leftRegular k G).comp φ) (directSum ρ))
          (MonoidAlgebra.single g₁ (1 : k) ⊗ₜ[k] DirectSum.lof k ι V i v)) =
      DirectSum.lof k ι (fun j ↦ IndV φ (ρ j)) i (IndV.mk φ (ρ i) g₁ v) :=
  indDirectSumEquiv_apply_mk_lof φ ρ g₁ i v

/-- Action of `(Representation.indDirectSumEquiv φ ρ).symm` on a summand generator
`DirectSum.lof k ι (fun j ↦ IndV φ (ρ j)) i (IndV.mk φ (ρ i) g₁ v)`. -/
@[grind =]
theorem indDirectSumEquiv_symm_apply_lof_mk (φ : H →* G) {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k H (V i)) (g₁ : G) (i : ι) (v : V i) :
    (indDirectSumEquiv φ ρ).symm
        (DirectSum.lof k ι (fun j ↦ IndV φ (ρ j)) i (IndV.mk φ (ρ i) g₁ v)) =
      IndV.mk φ (directSum ρ) g₁ (DirectSum.lof k ι V i v) := by
  apply (indDirectSumEquiv φ ρ).toLinearEquiv.injective
  change indDirectSumEquiv φ ρ ((indDirectSumEquiv φ ρ).symm _) = indDirectSumEquiv φ ρ _
  rw [Equiv.apply_symm_apply, indDirectSumEquiv_apply_mk_lof]

/-- Coinvariant-class action of `(Representation.indDirectSumEquiv φ ρ).symm` on a summand
generator. -/
@[simp, grind =]
lemma indDirectSumEquiv_symm_apply_lof_coinvariantsMk (φ : H →* G) {ι : Type*} [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k H (V i)) (g₁ : G) (i : ι) (v : V i) :
    (indDirectSumEquiv φ ρ).symm
        (DirectSum.lof k ι (fun j ↦ IndV φ (ρ j)) i
          (Coinvariants.mk (Representation.tprod ((leftRegular k G).comp φ) (ρ i))
            (MonoidAlgebra.single g₁ (1 : k) ⊗ₜ[k] v))) =
      IndV.mk φ (directSum ρ) g₁ (DirectSum.lof k ι V i v) :=
  indDirectSumEquiv_symm_apply_lof_mk φ ρ g₁ i v

end InductionDirectSum

/-! ### Domain-Authentic Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The sign representation of `ℤˣ` on `ℤ`, where each unit acts by integer scalar multiplication
(`1` acts trivially and `-1` acts by negation). -/
private def intUnitsSignRep : Representation ℤ ℤˣ ℤ where
  toFun u := (u : ℤ) • LinearMap.id
  map_one' := LinearMap.ext fun n ↦ by simp
  map_mul' u v := LinearMap.ext fun n ↦ by simp [mul_smul]

/-- A nontrivial two-summand family of representations of `ℤˣ` on `ℤ` indexed by `Fin 2`, pairing
the trivial representation at `0` with the sign representation at `1`. -/
private def intUnitsFinTwoFamily : Fin 2 → Representation ℤ ℤˣ ℤ :=
  Fin.cases (Representation.trivial ℤ ℤˣ ℤ) (fun _ ↦ intUnitsSignRep)

/-- Non-vacuity witness for `Representation.directSumInvariantsEquiv`: on the nontrivial direct sum
`ℤ ⊕ ℤ` of the trivial and sign representations of `ℤˣ` over `ℤ`, the first summand supports a
nonzero invariant while the second summand contains a non-invariant vector. -/
theorem exists_nontrivial_directSumInvariants :
    ∃ (ρ : Fin 2 → Representation ℤ ℤˣ ℤ)
      (x : (directSum ρ).invariants) (y : ⨁ _ : Fin 2, ℤ),
      directSumInvariantsEquiv ρ x ≠ 0 ∧ y ∉ (directSum ρ).invariants := by
  refine ⟨intUnitsFinTwoFamily,
    ⟨DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) 0 1, ?_⟩,
    DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) 1 1, ?_, ?_⟩
  · rw [mem_directSum_invariants_iff]
    intro i
    fin_cases i
    · intro g
      simp [intUnitsFinTwoFamily]
    · intro g
      have h0 : (DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) 0 (1 : ℤ)) 1 = 0 := by
        rw [DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne (β := fun _ : Fin 2 ↦ ℤ) 0 1 (1 : ℤ) (by decide)
      simp [h0]
  · intro hzero
    have h0 :=
      congr_arg (fun z : ⨁ i : Fin 2, (intUnitsFinTwoFamily i).invariants ↦ (z 0 : ℤ)) hzero
    simp at h0
  · rw [mem_directSum_invariants_iff]
    intro hall
    have h1 := hall 1 (-1 : ℤˣ)
    have hlof : (DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) 1 (1 : ℤ)) 1 = 1 :=
      DirectSum.lof_apply (M := fun _ : Fin 2 ↦ ℤ) ℤ (1 : Fin 2) (1 : ℤ)
    rw [hlof] at h1
    have hact : intUnitsFinTwoFamily 1 (-1 : ℤˣ) (1 : ℤ) = -1 := by
      change ((-1 : ℤˣ) : ℤ) • (1 : ℤ) = -1
      decide
    rw [hact] at h1
    omega

/-- Non-vacuity witness for `Representation.directSumCoinvariantsEquiv`: on the nontrivial direct
sum `ℤ ⊕ ℤ` of the trivial and sign representations of `ℤˣ` over `ℤ`, the vector `(2, 0)` projects
to a nonzero coinvariant class whereas `(0, 2)` projects to zero in coinvariants. -/
theorem exists_nontrivial_directSumCoinvariants :
    ∃ (ρ : Fin 2 → Representation ℤ ℤˣ ℤ),
      directSumCoinvariantsEquiv ρ
          (Coinvariants.mk (directSum ρ) (DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) 0 2)) ≠ 0 ∧
        directSumCoinvariantsEquiv ρ
          (Coinvariants.mk (directSum ρ) (DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) 1 2)) = 0 := by
  refine ⟨intUnitsFinTwoFamily, ?_, ?_⟩
  · rw [directSumCoinvariantsEquiv_apply_mk_lof]
    intro hzero
    have h0 : Coinvariants.mk (intUnitsFinTwoFamily 0) (2 : ℤ) = 0 := by
      simpa using congr_arg (fun z : ⨁ i : Fin 2, Coinvariants (intUnitsFinTwoFamily i) ↦ z 0) hzero
    have hlift : Coinvariants.lift (intUnitsFinTwoFamily 0) LinearMap.id
        (fun g ↦ LinearMap.ext fun n ↦ by simp [intUnitsFinTwoFamily])
        (Coinvariants.mk (intUnitsFinTwoFamily 0) (2 : ℤ)) = 0 := by
      rw [h0, map_zero]
    simp at hlift
  · rw [directSumCoinvariantsEquiv_apply_mk_lof]
    have hmem : (2 : ℤ) ∈ Coinvariants.ker (intUnitsFinTwoFamily 1) := by
      have hsub : intUnitsFinTwoFamily 1 (-1 : ℤˣ) (-1 : ℤ) - (-1 : ℤ) = 2 := by
        change ((-1 : ℤˣ) : ℤ) • (-1 : ℤ) - (-1 : ℤ) = 2
        decide
      exact Coinvariants.mem_ker_of_eq (-1 : ℤˣ) (-1 : ℤ) 2 hsub
    have hmk0 : Coinvariants.mk (intUnitsFinTwoFamily 1) (2 : ℤ) = 0 :=
      (Coinvariants.mk_eq_zero (intUnitsFinTwoFamily 1)).mpr hmem
    rw [hmk0, map_zero]

/-- Non-vacuity witness for `Representation.directSumTensorLeftEquiv` and
`Representation.piTensorProductDirectSumEquiv` on nontrivial representations of `ℤˣ` over `ℤ`
indexed by `Fin 2`. -/
theorem exists_nontrivial_tensorDirectSumDistributivity :
    ∃ (ρ : Fin 2 → Representation ℤ ℤˣ ℤ)
      (x : (⨁ _ : Fin 2, ℤ) ⊗[ℤ] ℤ)
      (z : ⨂[ℤ] _ : Fin 2, ⨁ _ : Fin 2, ℤ),
      directSumTensorLeftEquiv ρ (ρ 1) x ≠ 0 ∧
        piTensorProductDirectSumEquiv (fun _ : Fin 2 ↦ ρ) z ≠ 0 := by
  refine ⟨intUnitsFinTwoFamily,
    DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) 0 1 ⊗ₜ[ℤ] (1 : ℤ),
    PiTensorProduct.tprod ℤ (fun a : Fin 2 ↦ DirectSum.lof ℤ (Fin 2) (fun _ ↦ ℤ) a 1),
    ?_, ?_⟩
  · rw [directSumTensorLeftEquiv_lof_tmul]
    intro hzero
    have h0 : ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
      simpa using congr_arg (fun y : ⨁ _ : Fin 2, ℤ ⊗[ℤ] ℤ ↦ y 0) hzero
    have hrid := congr_arg (_root_.TensorProduct.rid ℤ ℤ) h0
    simp at hrid
  · rw [piTensorProductDirectSumEquiv_tprod_lof]
    intro hzero
    have hid : PiTensorProduct.tprod ℤ (fun _ : Fin 2 ↦ (1 : ℤ)) = 0 := by
      have happ := congr_arg (fun y : ⨁ _ : Fin 2 → Fin 2, ⨂[ℤ] _ : Fin 2, ℤ ↦ y (fun a ↦ a)) hzero
      simpa using happ
    let mulForm : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 2 ↦ ℤ) ℤ :=
      MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ
    have hmul := congr_arg (PiTensorProduct.lift mulForm) hid
    simp [mulForm] at hmul

end NonVacuityWitnesses

end Representation
