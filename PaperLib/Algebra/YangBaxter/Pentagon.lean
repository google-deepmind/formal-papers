module

public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

import Mathlib.Data.ZMod.Basic

/-!
# Set-Theoretic and Linear Solutions of the Pentagon Equation

This module develops the module-theoretic and set-theoretic pentagon equations, the
Kashaev--Sergeev contravariant linearization on finite function spaces, the Colazzo--Jespers--Kubat
commutativity and cocommutativity theorem for involutive solutions, the universal semigroup
decomposition $s(x, y) = (x \cdot y, \theta_x(y))$ with its structural characterizations, and the
Catino--Mazzotta--Miccoli classification on arbitrary groups via normal subgroups and transversals.

## Main declarations

- `YangBaxter.tensorSwap23`, `YangBaxter.tensorLeg12`, `YangBaxter.tensorLeg23`,
  `YangBaxter.tensorLeg13`, `YangBaxter.IsLinearPentagon`, `YangBaxter.IsLinearPentagon.congr`,
  `YangBaxter.isLinearPentagon_congr_iff`: linear pentagon equation on $V \otimes_R V$.
- `YangBaxter.IsPentagonSolution`, `YangBaxter.IsIdempotentMap`,
  `YangBaxter.SolEquiv.isPentagonSolution_iff`, `YangBaxter.isPentagonSolution_prodSol`,
  `YangBaxter.IsPentagonSolution.isCommutative_of_involutive`,
  `YangBaxter.IsPentagonSolution.isCocommutative_of_involutive`: set-theoretic pentagon solutions.
- `YangBaxter.pullbackMap`, `YangBaxter.funProdTensorEquiv`, `YangBaxter.funTensorEquiv`,
  `YangBaxter.kashaevSergeevOp`, `YangBaxter.IsPentagonSolution.isLinearPentagon_kashaevSergeevOp`,
  `YangBaxter.isLinearPentagon_kashaevSergeevOp_iff`: Kashaev--Sergeev contravariant linearization.
- `YangBaxter.isPentagonSolution_iff_assoc_and_theta`, `YangBaxter.IsPentagonSolution.toSemigroup`,
  `YangBaxter.pentagonMap`, `YangBaxter.IsPentagonTheta`, `YangBaxter.IsNondegenerateTheta`,
  `YangBaxter.isPentagonSolution_pentagonMap_iff`, `YangBaxter.isIdempotentMap_pentagonMap_iff`,
  `YangBaxter.isCommutative_pentagonMap_iff`, `YangBaxter.isCocommutative_pentagonMap_iff`,
  `YangBaxter.IsPentagonThetaIso`: semigroup decomposition and structural characterizations.
- `YangBaxter.forall_mul_inv_mem_iff_exists_mul`, `YangBaxter.groupTheta`,
  `YangBaxter.isPentagonTheta_groupTheta`, `YangBaxter.thetaOneKer`,
  `YangBaxter.instNormalThetaOneKer`, `YangBaxter.IsPentagonTheta.isComplement_thetaOneKer_range`,
  `YangBaxter.isPentagonThetaIso_iff_comp_one`: Catino--Mazzotta--Miccoli group classification.
- `YangBaxter.exists_isPentagonSolution_not_idempotent_not_qybe`,
  `YangBaxter.not_isPentagonSolution_swap`,
  `YangBaxter.exists_isQYBESolution_not_isPentagonSolution`: concrete separation witnesses.

## References

* Marzia Mazzotta, *Idempotent set-theoretical solutions of the pentagon equation*,
  arXiv:2301.01643 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace YangBaxter
open TensorProduct

/-! ### Section 1: Linear Pentagon Equation on Tensor Squares -/

section LinearPentagon
variable {R V W : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

private lemma tensor3_ext {P : Type*} [AddCommMonoid P] [Module R P]
    {f₁ f₂ : ((V ⊗[R] V) ⊗[R] V) →ₗ[R] P}
    (h : ∀ u v w : V, f₁ ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = f₂ ((u ⊗ₜ[R] v) ⊗ₜ[R] w)) : f₁ = f₂ :=
  TensorProduct.ext' fun z w ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul u v => exact h u v w
    | add z₁ z₂ hz₁ hz₂ => simp only [add_tmul, map_add, hz₁, hz₂]

@[elab_as_elim]
private lemma tensor3_induction {motive : (V ⊗[R] V) ⊗[R] V → Prop}
    (htmul : ∀ u v w : V, motive ((u ⊗ₜ[R] v) ⊗ₜ[R] w))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) (z : (V ⊗[R] V) ⊗[R] V) : motive z := by
  induction z using TensorProduct.inductionOn with
  | tmul xy w =>
    induction xy using TensorProduct.inductionOn with
    | tmul u v => exact htmul u v w
    | add x₁ x₂ hx₁ hx₂ => rw [add_tmul]; exact hadd _ _ hx₁ hx₂
  | add z₁ z₂ hz₁ hz₂ => exact hadd _ _ hz₁ hz₂

variable (R V) in
/-- Linear equivalence swapping the second and third factors of $(V \otimes_R V) \otimes_R V$. -/
def tensorSwap23 : ((V ⊗[R] V) ⊗[R] V) ≃ₗ[R] ((V ⊗[R] V) ⊗[R] V) :=
  (TensorProduct.assoc R V V V) ≪≫ₗ (TensorProduct.comm R V V).lTensor V ≪≫ₗ
    (TensorProduct.assoc R V V V).symm

lemma tensorSwap23_def : tensorSwap23 R V =
    (TensorProduct.assoc R V V V) ≪≫ₗ (TensorProduct.comm R V V).lTensor V ≪≫ₗ
      (TensorProduct.assoc R V V V).symm := rfl

@[simp, grind =] lemma tensorSwap23_tmul (u v w : V) :
    tensorSwap23 R V ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = (u ⊗ₜ[R] w) ⊗ₜ[R] v := rfl

/-- First-and-second-leg operator $S_{12} = S \otimes \mathrm{id}_V$. -/
def tensorLeg12 (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    ((V ⊗[R] V) ⊗[R] V) →ₗ[R] ((V ⊗[R] V) ⊗[R] V) := S.rTensor V

lemma tensorLeg12_def (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) : tensorLeg12 S = S.rTensor V := rfl

@[simp, grind =] lemma tensorLeg12_tmul (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) (u v w : V) :
    tensorLeg12 S ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = S (u ⊗ₜ[R] v) ⊗ₜ[R] w := rfl

/-- Second-and-third-leg operator $S_{23} = \alpha^{-1} \circ (\mathrm{id}_V \otimes S) \circ
\alpha$. -/
def tensorLeg23 (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    ((V ⊗[R] V) ⊗[R] V) →ₗ[R] ((V ⊗[R] V) ⊗[R] V) :=
  (TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
    S.lTensor V ∘ₗ (TensorProduct.assoc R V V V).toLinearMap

lemma tensorLeg23_def (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) : tensorLeg23 S =
    (TensorProduct.assoc R V V V).symm.toLinearMap ∘ₗ
      S.lTensor V ∘ₗ (TensorProduct.assoc R V V V).toLinearMap := rfl

@[simp, grind =] lemma tensorLeg23_tmul (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) (u v w : V) :
    tensorLeg23 S ((u ⊗ₜ[R] v) ⊗ₜ[R] w) =
      (TensorProduct.assoc R V V V).symm (u ⊗ₜ[R] S (v ⊗ₜ[R] w)) := rfl

/-- First-and-third-leg operator $S_{13} = \Sigma_{23} \circ S_{12} \circ \Sigma_{23}$. -/
def tensorLeg13 (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    ((V ⊗[R] V) ⊗[R] V) →ₗ[R] ((V ⊗[R] V) ⊗[R] V) :=
  (tensorSwap23 R V).toLinearMap ∘ₗ tensorLeg12 S ∘ₗ (tensorSwap23 R V).toLinearMap

lemma tensorLeg13_def (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) : tensorLeg13 S =
    (tensorSwap23 R V).toLinearMap ∘ₗ tensorLeg12 S ∘ₗ (tensorSwap23 R V).toLinearMap := rfl

@[simp, grind =] lemma tensorLeg13_tmul (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) (u v w : V) :
    tensorLeg13 S ((u ⊗ₜ[R] v) ⊗ₜ[R] w) = tensorSwap23 R V (S (u ⊗ₜ[R] w) ⊗ₜ[R] v) := rfl

/-- Linear pentagon equation $S_{12} \circ S_{13} \circ S_{23} = S_{23} \circ S_{12}$. -/
def IsLinearPentagon (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) : Prop :=
  tensorLeg12 S ∘ₗ tensorLeg13 S ∘ₗ tensorLeg23 S = tensorLeg23 S ∘ₗ tensorLeg12 S

lemma isLinearPentagon_def (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) : IsLinearPentagon S =
    (tensorLeg12 S ∘ₗ tensorLeg13 S ∘ₗ tensorLeg23 S = tensorLeg23 S ∘ₗ tensorLeg12 S) := rfl

@[simp, grind =] lemma isLinearPentagon_iff (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :
    IsLinearPentagon S ↔
      tensorLeg12 S ∘ₗ tensorLeg13 S ∘ₗ tensorLeg23 S = tensorLeg23 S ∘ₗ tensorLeg12 S := Iff.rfl

/-- The identity operator on $V \otimes_R V$ satisfies `YangBaxter.IsLinearPentagon`. -/
theorem isLinearPentagon_id : IsLinearPentagon (LinearMap.id : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :=
  (isLinearPentagon_iff _).mpr (tensor3_ext fun _ _ _ ↦ rfl)

/-- The zero operator on $V \otimes_R V$ satisfies `YangBaxter.IsLinearPentagon`. -/
theorem isLinearPentagon_zero : IsLinearPentagon (0 : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) :=
  (isLinearPentagon_iff _).mpr (tensor3_ext fun _ _ _ ↦ by simp)

/-- Transport of `YangBaxter.IsLinearPentagon` across a linear equivalence $e : V \simeq_R W$. -/
theorem IsLinearPentagon.congr {S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)} (hS : IsLinearPentagon S)
    (e : V ≃ₗ[R] W) : IsLinearPentagon ((TensorProduct.congr e e).toLinearMap ∘ₗ S ∘ₗ
      (TensorProduct.congr e.symm e.symm).toLinearMap) := by
  let S' := (TensorProduct.congr e e).toLinearMap ∘ₗ S ∘ₗ
    (TensorProduct.congr e.symm e.symm).toLinearMap
  let E := TensorProduct.congr (TensorProduct.congr e e) e
  have h12 : ∀ z, tensorLeg12 S' (E z) = E (tensorLeg12 S z) :=
    tensor3_induction (fun _ _ _ ↦ by simp [S', E]; rfl)
      (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  have hassoc : ∀ (u : V) (y : V ⊗[R] V), (TensorProduct.assoc R W W W).symm
      (e u ⊗ₜ[R] TensorProduct.congr e e y) = E ((TensorProduct.assoc R V V V).symm (u ⊗ₜ[R] y)) :=
    fun _ y ↦ TensorProduct.inductionOn y (fun _ _ ↦ rfl)
      (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hx, hy])
  have h23 : ∀ z, tensorLeg23 S' (E z) = E (tensorLeg23 S z) := tensor3_induction
    (fun u v w ↦ by
      change (TensorProduct.assoc R W W W).symm
        (e u ⊗ₜ[R] TensorProduct.congr e e (S (e.symm (e v) ⊗ₜ[R] e.symm (e w)))) = _
      rw [e.symm_apply_apply, e.symm_apply_apply, hassoc]; rfl)
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  have hsw : ∀ z, tensorSwap23 R W (E z) = E (tensorSwap23 R V z) :=
    tensor3_induction (fun _ _ _ ↦ rfl) (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  have h13 : ∀ z, tensorLeg13 S' (E z) = E (tensorLeg13 S z) := fun z ↦ by
    simp only [tensorLeg13_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsw, h12]
  rw [isLinearPentagon_iff] at hS ⊢; refine LinearMap.ext fun w ↦ ?_
  rw [← E.apply_symm_apply w]; simp only [S', LinearMap.comp_apply, h23, h13, h12]
  exact congr_arg E (LinearMap.congr_fun hS (E.symm w))

/-- Equivalence invariance of `YangBaxter.IsLinearPentagon` under conjugation by $e \otimes e$. -/
theorem isLinearPentagon_congr_iff (S : (V ⊗[R] V) →ₗ[R] (V ⊗[R] V)) (e : V ≃ₗ[R] W) :
    IsLinearPentagon ((TensorProduct.congr e e).toLinearMap ∘ₗ S ∘ₗ
      (TensorProduct.congr e.symm e.symm).toLinearMap) ↔ IsLinearPentagon S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.congr e⟩
  have hinv : ∀ y : V ⊗[R] V, TensorProduct.congr e.symm e.symm (TensorProduct.congr e e y) = y :=
    fun y ↦ TensorProduct.inductionOn y (fun _ _ ↦ by simp)
      (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])
  have hcancel : (TensorProduct.congr e.symm e.symm).toLinearMap ∘ₗ
      ((TensorProduct.congr e e).toLinearMap ∘ₗ S ∘ₗ
        (TensorProduct.congr e.symm e.symm).toLinearMap) ∘ₗ
      (TensorProduct.congr e e).toLinearMap = S :=
    LinearMap.ext fun _ ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv]
  simpa only [LinearEquiv.symm_symm, hcancel] using h.congr e.symm

end LinearPentagon

/-! ### Section 2: Set-Theoretic Pentagon Equation, Involutivity, and Kashaev--Sergeev Lift -/

section SetTheoreticPentagon
variable {X X' : Type*}

/-- Set-theoretic pentagon equation $s_{23} \circ s_{13} \circ s_{12} = s_{12} \circ s_{23}$. -/
def IsPentagonSolution (s : X × X → X × X) : Prop :=
  map23 s ∘ map13 s ∘ map12 s = map12 s ∘ map23 s

lemma isPentagonSolution_def (s : X × X → X × X) :
    IsPentagonSolution s = (map23 s ∘ map13 s ∘ map12 s = map12 s ∘ map23 s) := rfl

@[simp, grind =] lemma isPentagonSolution_iff (s : X × X → X × X) :
    IsPentagonSolution s ↔ map23 s ∘ map13 s ∘ map12 s = map12 s ∘ map23 s := Iff.rfl

/-- Pointwise characterization of `YangBaxter.IsPentagonSolution` on $X \times X \times X$. -/
theorem isPentagonSolution_iff_forall (s : X × X → X × X) : IsPentagonSolution s ↔ ∀ x y z : X,
    map23 s (map13 s (map12 s (x, y, z))) = map12 s (map23 s (x, y, z)) :=
  ⟨fun h x y z ↦ congr_fun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- The identity map on $X \times X$ is a set-theoretic pentagon solution. -/
theorem isPentagonSolution_id : IsPentagonSolution (id : X × X → X × X) :=
  (isPentagonSolution_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- A map $f : \alpha \to \alpha$ is idempotent if $f \circ f = f$. -/
def IsIdempotentMap {α : Type*} (f : α → α) : Prop := f ∘ f = f

lemma isIdempotentMap_def {α : Type*} (f : α → α) : IsIdempotentMap f = (f ∘ f = f) := rfl

@[simp, grind =] lemma isIdempotentMap_iff {α : Type*} (f : α → α) :
    IsIdempotentMap f ↔ f ∘ f = f := Iff.rfl

/-- Pointwise characterization of `YangBaxter.IsIdempotentMap`. -/
theorem isIdempotentMap_iff_forall {α : Type*} (f : α → α) :
    IsIdempotentMap f ↔ ∀ x : α, f (f x) = f x :=
  ⟨fun h x ↦ congr_fun h x, fun h ↦ funext h⟩

/-- The identity map on any type is idempotent. -/
theorem isIdempotentMap_id {α : Type*} : IsIdempotentMap (id : α → α) := rfl

namespace SolEquiv
variable {s : X × X → X × X} {s' : X' × X' → X' × X'}

private theorem map_legs (e : SolEquiv s s') (t : X × X × X) :
    map12 s' (Prod.map e (Prod.map e e) t) = Prod.map e (Prod.map e e) (map12 s t) ∧
      map13 s' (Prod.map e (Prod.map e e) t) = Prod.map e (Prod.map e e) (map13 s t) ∧
      map23 s' (Prod.map e (Prod.map e e) t) = Prod.map e (Prod.map e e) (map23 s t) := by
  rcases t with ⟨x, y, z⟩
  simp only [map12_apply, map13_apply, map23_apply, Prod.map_apply, e.map_pair, and_self]

private theorem pre3 (e : SolEquiv s s') (t : X' × X' × X') :
    t = Prod.map e (Prod.map e e) (Prod.map e.symm (Prod.map e.symm e.symm) t) := by
  rcases t with ⟨x', y', z'⟩; simp only [Prod.map_apply, apply_symm_apply]

private theorem isPentagonSolution_mp (e : SolEquiv s s') (hs : IsPentagonSolution s) :
    IsPentagonSolution s' := by
  rw [YangBaxter.isPentagonSolution_iff] at hs ⊢; funext t; rw [e.pre3 t]
  simp only [Function.comp_apply, (e.map_legs _).1, (e.map_legs _).2.1, (e.map_legs _).2.2]
  exact congr_arg (Prod.map e (Prod.map e e)) (congr_fun hs _)

private theorem isIdempotentMap_mp (e : SolEquiv s s') (hs : IsIdempotentMap s) :
    IsIdempotentMap s' := (isIdempotentMap_iff_forall s').mpr fun ⟨x', y'⟩ ↦ by
  have hp : (x', y') = Prod.map e e (SolEquiv.symm e x', SolEquiv.symm e y') := by
    simp only [Prod.map_apply, apply_symm_apply]
  rw [hp, e.map_prod, e.map_prod, (isIdempotentMap_iff_forall s).mp hs]

private theorem isCommutative_mp (e : SolEquiv s s') (hs : IsCommutative s) : IsCommutative s' := by
  rw [YangBaxter.isCommutative_iff] at hs ⊢; funext t; rw [e.pre3 t]
  simp only [Function.comp_apply, (e.map_legs _).1, (e.map_legs _).2.1]
  exact congr_arg (Prod.map e (Prod.map e e)) (congr_fun hs _)

private theorem isCocommutative_mp (e : SolEquiv s s') (hs : IsCocommutative s) :
    IsCocommutative s' := by
  rw [YangBaxter.isCocommutative_iff] at hs ⊢; funext t; rw [e.pre3 t]
  simp only [Function.comp_apply, (e.map_legs _).2.1, (e.map_legs _).2.2]
  exact congr_arg (Prod.map e (Prod.map e e)) (congr_fun hs _)

/-- Invariance of `YangBaxter.IsPentagonSolution` under `YangBaxter.SolEquiv`. -/
theorem isPentagonSolution_iff (e : SolEquiv s s') :
    IsPentagonSolution s ↔ IsPentagonSolution s' :=
  ⟨e.isPentagonSolution_mp, (SolEquiv.symm e).isPentagonSolution_mp⟩

/-- Invariance of `YangBaxter.IsIdempotentMap` under `YangBaxter.SolEquiv`. -/
theorem isIdempotentMap_iff (e : SolEquiv s s') : IsIdempotentMap s ↔ IsIdempotentMap s' :=
  ⟨e.isIdempotentMap_mp, (SolEquiv.symm e).isIdempotentMap_mp⟩

protected theorem isCommutative_iff (e : SolEquiv s s') : IsCommutative s ↔ IsCommutative s' :=
  ⟨e.isCommutative_mp, (SolEquiv.symm e).isCommutative_mp⟩

protected theorem isCocommutative_iff (e : SolEquiv s s') :
    IsCocommutative s ↔ IsCocommutative s' :=
  ⟨e.isCocommutative_mp, (SolEquiv.symm e).isCocommutative_mp⟩

end SolEquiv

/-- Direct products `YangBaxter.prodSol s s'` preserve `YangBaxter.IsPentagonSolution`. -/
theorem isPentagonSolution_prodSol {s : X × X → X × X} {s' : X' × X' → X' × X'}
    (hs : IsPentagonSolution s) (hs' : IsPentagonSolution s') :
    IsPentagonSolution (prodSol s s') := by
  refine (isPentagonSolution_iff_forall _).mpr fun ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩ ↦ ?_
  have h1 := (isPentagonSolution_iff_forall s).mp hs x y z
  have h2 := (isPentagonSolution_iff_forall s').mp hs' x' y' z'
  simp only [map12_apply, map13_apply, map23_apply, prodSol_apply, Prod.mk.injEq] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2, h2.2.2⟩⟩

private lemma legs_involutive {s : X × X → X × X} (hinv : Function.Involutive s) (t : X × X × X) :
    map12 s (map12 s t) = t ∧ map13 s (map13 s t) = t ∧ map23 s (map23 s t) = t := by
  rcases t with ⟨x, y, z⟩
  refine ⟨by simp only [map12_apply, Prod.mk.eta, hinv (x, y)],
    by simp only [map13_apply, Prod.mk.eta, hinv (x, z)], ?_⟩
  rw [map23_def, map23_def]; simp only [hinv (y, z)]

private lemma map12_map13_map23_of_involutive {s : X × X → X × X} (hs : IsPentagonSolution s)
    (hinv : Function.Involutive s) (t : X × X × X) :
    map12 s (map13 s (map23 s t)) = map23 s (map12 s t) := by
  have hp : ∀ q, map23 s (map13 s (map12 s q)) = map12 s (map23 s q) := congr_fun hs
  let u := map12 s (map13 s (map23 s t))
  have hu : map12 s (map23 s u) = t := by
    rw [← hp u]; dsimp only [u]
    rw [(legs_involutive hinv _).1, (legs_involutive hinv _).2.1, (legs_involutive hinv _).2.2]
  calc u = map23 s (map12 s (map12 s (map23 s u))) := by
          rw [(legs_involutive hinv _).1, (legs_involutive hinv _).2.2]
    _ = map23 s (map12 s t) := by rw [hu]

/-- Colazzo--Jespers--Kubat: every involutive set-theoretic pentagon solution is commutative. -/
theorem IsPentagonSolution.isCommutative_of_involutive {s : X × X → X × X}
    (hs : IsPentagonSolution s) (hinv : Function.Involutive s) : IsCommutative s := by
  have hp : ∀ q, map23 s (map13 s (map12 s q)) = map12 s (map23 s q) := congr_fun hs
  rw [isCommutative_iff]; funext t; simp only [Function.comp_apply]
  calc map12 s (map13 s t)
      = map12 s (map13 s (map23 s (map23 s t))) := by rw [(legs_involutive hinv _).2.2]
    _ = map23 s (map12 s (map23 s t)) := map12_map13_map23_of_involutive hs hinv _
    _ = map23 s (map23 s (map13 s (map12 s t))) := by rw [← hp]
    _ = map13 s (map12 s t) := (legs_involutive hinv _).2.2

/-- Colazzo--Jespers--Kubat: every involutive set-theoretic pentagon solution is cocommutative. -/
theorem IsPentagonSolution.isCocommutative_of_involutive {s : X × X → X × X}
    (hs : IsPentagonSolution s) (hinv : Function.Involutive s) : IsCocommutative s := by
  have hp : ∀ q, map23 s (map13 s (map12 s q)) = map12 s (map23 s q) := congr_fun hs
  rw [isCocommutative_iff]; funext t; simp only [Function.comp_apply]
  calc map13 s (map23 s t)
      = map12 s (map12 s (map13 s (map23 s t))) := ((legs_involutive hinv _).1).symm
    _ = map12 s (map23 s (map12 s t)) := by rw [map12_map13_map23_of_involutive hs hinv]
    _ = map23 s (map13 s (map12 s (map12 s t))) := (hp _).symm
    _ = map23 s (map13 s t) := by rw [(legs_involutive hinv _).1]

end SetTheoreticPentagon

section KashaevSergeev

section Pullback
variable (R : Type*) [Semiring R] {X : Type*}

/-- Contravariant linear pullback $f \mapsto f \circ s$ on $(X \times X \to R)$. -/
def pullbackMap (s : X × X → X × X) : (X × X → R) →ₗ[R] (X × X → R) :=
  { toFun := fun f p ↦ f (s p), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

lemma pullbackMap_def (s : X × X → X × X) (f : X × X → R) : pullbackMap R s f = f ∘ s := rfl

@[simp, grind =] lemma pullbackMap_apply (s : X × X → X × X) (f : X × X → R) (p : X × X) :
    pullbackMap R s f p = f (s p) := rfl

@[simp, grind =] lemma pullbackMap_id : pullbackMap R (id : X × X → X × X) = LinearMap.id := rfl

/-- Contravariant functoriality of `YangBaxter.pullbackMap`. -/
theorem pullbackMap_comp (s₁ s₂ : X × X → X × X) :
    pullbackMap R s₁ ∘ₗ pullbackMap R s₂ = pullbackMap R (s₂ ∘ s₁) := rfl
end Pullback

/-- Canonical $R$-linear equivalence $((\alpha \to R) \otimes_R (\beta \to R)) \simeq_R
(\alpha \times \beta \to R)$ for finite $\alpha, \beta$. -/
def funProdTensorEquiv (R α β : Type*) [CommSemiring R] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] : ((α → R) ⊗[R] (β → R)) ≃ₗ[R] (α × β → R) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun g ↦
          { toFun := fun h p ↦ g p.1 * h p.2
            map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
            map_smul' := fun r _ ↦ funext fun _ ↦ mul_left_comm _ r _ }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _ })
    { toFun := fun f ↦ ∑ p : α × β,
        f p • (Pi.single (M := fun _ ↦ R) p.1 1 ⊗ₜ[R] Pi.single (M := fun _ ↦ R) p.2 1)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    (LinearMap.ext fun f ↦ funext fun ⟨x, y⟩ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, TensorProduct.lift.tmul]
      have hterm : ∀ p : α × β,
          f p * (Pi.single (M := fun _ ↦ R) p.1 1 x * Pi.single (M := fun _ ↦ R) p.2 1 y) =
            if p = (x, y) then f (x, y) else 0 := fun ⟨a, b⟩ ↦ by
        by_cases ha : a = x
        · subst ha; by_cases hb : b = y <;> simp [hb, Ne.symm]
        · simp [ha, Ne.symm ha]
      simp [hterm])
    (TensorProduct.ext' fun g h ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul]; rw [Fintype.sum_prod_type]
      have hsmul : ∀ (a : α) (b : β),
          (g a * h b) • (Pi.single (M := fun _ ↦ R) a 1 ⊗ₜ[R] Pi.single (M := fun _ ↦ R) b 1) =
            (g a • Pi.single (M := fun _ ↦ R) a 1) ⊗ₜ[R] (h b • Pi.single (M := fun _ ↦ R) b 1) :=
        fun _ _ ↦ by rw [mul_comm, mul_smul, smul_tmul', ← tmul_smul]
      have hsum_l : (∑ a : α, g a • Pi.single (M := fun _ ↦ R) a 1) = g :=
        funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply]
      have hsum_r : (∑ b : β, h b • Pi.single (M := fun _ ↦ R) b 1) = h :=
        funext fun _ ↦ by simp [Finset.sum_apply, Pi.single_apply]
      simp_rw [hsmul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, hsum_l, hsum_r])

@[simp, grind =] lemma funProdTensorEquiv_tmul {R α β : Type*} [CommSemiring R]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (g : α → R) (h : β → R) :
    funProdTensorEquiv R α β (g ⊗ₜ[R] h) = fun p ↦ g p.1 * h p.2 := rfl

@[simp, grind =] lemma funProdTensorEquiv_symm_apply {R α β : Type*} [CommSemiring R]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (f : α × β → R) :
    (funProdTensorEquiv R α β).symm f = ∑ p : α × β,
      f p • (Pi.single (M := fun _ ↦ R) p.1 1 ⊗ₜ[R] Pi.single (M := fun _ ↦ R) p.2 1) := rfl

section FiniteCarrier
variable (R : Type*) [CommSemiring R] {X : Type*} [Fintype X] [DecidableEq X]

variable (X) in
/-- Canonical $R$-linear equivalence $((X \to R) \otimes_R (X \to R)) \simeq_R (X \times X \to R)$
for finite $X$, sending $g \otimes h \mapsto ((x, y) \mapsto g(x)h(y))$. -/
def funTensorEquiv : ((X → R) ⊗[R] (X → R)) ≃ₗ[R] (X × X → R) := funProdTensorEquiv R X X

variable (X) in
lemma funTensorEquiv_def :
    funTensorEquiv R X = funProdTensorEquiv R X X := rfl

variable (X) in
@[simp, grind =] lemma funTensorEquiv_tmul (g h : X → R) :
    funTensorEquiv R X (g ⊗ₜ[R] h) = fun p ↦ g p.1 * h p.2 := rfl

variable (X) in
@[simp, grind =] lemma funTensorEquiv_symm_apply (f : X × X → R) :
    (funTensorEquiv R X).symm f = ∑ p : X × X, f p •
      (Pi.single (M := fun _ ↦ R) p.1 1 ⊗ₜ[R] Pi.single (M := fun _ ↦ R) p.2 1) := rfl

/-- Kashaev--Sergeev $R$-linear operator conjugating `pullbackMap R s` via `funTensorEquiv R X`. -/
def kashaevSergeevOp (s : X × X → X × X) : ((X → R) ⊗[R] (X → R)) →ₗ[R] ((X → R) ⊗[R] (X → R)) :=
  (funTensorEquiv R X).symm.toLinearMap ∘ₗ pullbackMap R s ∘ₗ (funTensorEquiv R X).toLinearMap

lemma kashaevSergeevOp_def (s : X × X → X × X) : kashaevSergeevOp R s =
    (funTensorEquiv R X).symm.toLinearMap ∘ₗ
      pullbackMap R s ∘ₗ (funTensorEquiv R X).toLinearMap := rfl

@[simp, grind =] lemma funTensorEquiv_kashaevSergeevOp (s : X × X → X × X)
    (z : (X → R) ⊗[R] (X → R)) :
    funTensorEquiv R X (kashaevSergeevOp R s z) = pullbackMap R s (funTensorEquiv R X z) :=
  (funTensorEquiv R X).apply_symm_apply _

@[simp, grind =] lemma kashaevSergeevOp_id :
    kashaevSergeevOp R (id : X × X → X × X) = LinearMap.id :=
  LinearMap.ext fun _ ↦ (funTensorEquiv R X).injective (by simp)

/-- Contravariant functoriality of `YangBaxter.kashaevSergeevOp`. -/
theorem kashaevSergeevOp_comp (s₁ s₂ : X × X → X × X) :
    kashaevSergeevOp R s₁ ∘ₗ kashaevSergeevOp R s₂ = kashaevSergeevOp R (s₂ ∘ s₁) :=
  LinearMap.ext fun _ ↦
    (funTensorEquiv R X).injective (by simp [pullbackMap_def, Function.comp_assoc])

private def funTensorEquiv3 : (((X → R) ⊗[R] (X → R)) ⊗[R] (X → R)) ≃ₗ[R] (X × X × X → R) :=
  TensorProduct.congr (funTensorEquiv R X) (LinearEquiv.refl R (X → R)) ≪≫ₗ
    funProdTensorEquiv R (X × X) X ≪≫ₗ
    LinearEquiv.piCongrLeft R (fun _ ↦ R) (Equiv.prodAssoc X X X)

private lemma funTensorEquiv3_tmul (g h k : X → R) :
    funTensorEquiv3 R ((g ⊗ₜ[R] h) ⊗ₜ[R] k) = fun t ↦ g t.1 * h t.2.1 * k t.2.2 := by
  funext ⟨x, y, z⟩; simp [funTensorEquiv3, funProdTensorEquiv, LinearEquiv.piCongrLeft]

private def pull3 (m : X × X × X → X × X × X) : (X × X × X → R) →ₗ[R] (X × X × X → R) :=
  { toFun := (· ∘ m), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma funTensorEquiv3_legs (s : X × X → X × X)
    (w : ((X → R) ⊗[R] (X → R)) ⊗[R] (X → R)) :
    funTensorEquiv3 R (tensorLeg12 (kashaevSergeevOp R s) w) = funTensorEquiv3 R w ∘ map12 s ∧
      funTensorEquiv3 R (tensorLeg23 (kashaevSergeevOp R s) w) = funTensorEquiv3 R w ∘ map23 s ∧
      funTensorEquiv3 R (tensorLeg13 (kashaevSergeevOp R s) w) = funTensorEquiv3 R w ∘ map13 s := by
  have htmul_l : ∀ (z : (X → R) ⊗[R] (X → R)) (k : X → R) (x y z' : X),
      funTensorEquiv3 R (z ⊗ₜ[R] k) (x, y, z') = funTensorEquiv R X z (x, y) * k z' :=
    fun z _ _ _ _ ↦ TensorProduct.inductionOn z (fun _ _ ↦ by simp [funTensorEquiv3_tmul])
      (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, Pi.add_apply, add_mul, hx, hy])
  have hassoc_r : ∀ (g : X → R) (z : (X → R) ⊗[R] (X → R)) (x y z' : X),
      funTensorEquiv3 R ((TensorProduct.assoc R (X → R) (X → R) (X → R)).symm (g ⊗ₜ[R] z))
        (x, y, z') = g x * funTensorEquiv R X z (y, z') :=
    fun _ z _ _ _ ↦ TensorProduct.inductionOn z
      (fun _ _ ↦ by simp [funTensorEquiv3_tmul, mul_assoc])
      (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, Pi.add_apply, mul_add, hx, hy])
  have hsw : ∀ (u : ((X → R) ⊗[R] (X → R)) ⊗[R] (X → R)) (x y z : X),
      funTensorEquiv3 R (tensorSwap23 R (X → R) u) (x, y, z) = funTensorEquiv3 R u (x, z, y) :=
    fun u x y z ↦ congr_fun (LinearMap.congr_fun
      (tensor3_ext fun _ _ _ ↦ funext fun ⟨_, _, _⟩ ↦ by
          simp [pull3, funTensorEquiv3_tmul, mul_right_comm]
        : (funTensorEquiv3 (X := X) R).toLinearMap ∘ₗ (tensorSwap23 R (X → R)).toLinearMap =
          pull3 R (fun t ↦ (t.1, t.2.2, t.2.1)) ∘ₗ (funTensorEquiv3 R).toLinearMap) u) (x, y, z)
  have h12 : ∀ u, funTensorEquiv3 R (tensorLeg12 (kashaevSergeevOp R s) u) =
      funTensorEquiv3 R u ∘ map12 s := fun u ↦ LinearMap.congr_fun
    (tensor3_ext fun _ _ _ ↦ funext fun ⟨_, _, _⟩ ↦ by simp [pull3, htmul_l, funTensorEquiv3_tmul] :
      (funTensorEquiv3 R).toLinearMap ∘ₗ tensorLeg12 (kashaevSergeevOp R s) =
        pull3 R (map12 s) ∘ₗ (funTensorEquiv3 R).toLinearMap) u
  have h23 : ∀ u, funTensorEquiv3 R (tensorLeg23 (kashaevSergeevOp R s) u) =
      funTensorEquiv3 R u ∘ map23 s := fun u ↦ LinearMap.congr_fun
    (tensor3_ext fun _ _ _ ↦ funext fun ⟨_, _, _⟩ ↦ by
        simp [pull3, hassoc_r, funTensorEquiv3_tmul, mul_assoc] :
      (funTensorEquiv3 R).toLinearMap ∘ₗ tensorLeg23 (kashaevSergeevOp R s) =
        pull3 R (map23 s) ∘ₗ (funTensorEquiv3 R).toLinearMap) u
  refine ⟨h12 w, h23 w, funext fun ⟨x, y, z⟩ ↦ ?_⟩
  rw [tensorLeg13_def]; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hsw, h12]; simp only [Function.comp_apply, map12_apply, hsw, map13_apply]

/-- Kashaev--Sergeev: if $s$ satisfies `YangBaxter.IsPentagonSolution` on finite $X$, then
`YangBaxter.kashaevSergeevOp R s` satisfies `YangBaxter.IsLinearPentagon`. -/
theorem IsPentagonSolution.isLinearPentagon_kashaevSergeevOp {s : X × X → X × X}
    (hs : IsPentagonSolution s) : IsLinearPentagon (kashaevSergeevOp R s) := by
  rw [isLinearPentagon_iff]; refine LinearMap.ext fun w ↦ (funTensorEquiv3 R).injective ?_
  simp only [LinearMap.comp_apply, (funTensorEquiv3_legs R s _).1,
    (funTensorEquiv3_legs R s _).2.2, (funTensorEquiv3_legs R s _).2.1]
  exact congr_arg (funTensorEquiv3 R w ∘ ·) ((isPentagonSolution_iff s).mp hs)

/-- Over a nontrivial commutative semiring $R$, `YangBaxter.kashaevSergeevOp R s` satisfies
`YangBaxter.IsLinearPentagon` if and only if $s$ satisfies `YangBaxter.IsPentagonSolution`. -/
theorem isLinearPentagon_kashaevSergeevOp_iff [Nontrivial R] (s : X × X → X × X) :
    IsLinearPentagon (kashaevSergeevOp R s) ↔ IsPentagonSolution s := by
  refine ⟨fun hS ↦ ?_, fun hs ↦ hs.isLinearPentagon_kashaevSergeevOp R⟩
  rw [isPentagonSolution_iff]; funext t
  let q : X × X × X := (map12 s ∘ map23 s) t
  let ind : X × X × X → R := Pi.single (M := fun _ ↦ R) q 1
  have h1 := LinearMap.congr_fun ((isLinearPentagon_iff _).mp hS) ((funTensorEquiv3 R).symm ind)
  have h2 := congr_fun (congr_arg (funTensorEquiv3 R) h1) t
  simp only [LinearMap.comp_apply, (funTensorEquiv3_legs R s _).1,
    (funTensorEquiv3_legs R s _).2.2, (funTensorEquiv3_legs R s _).2.1,
    LinearEquiv.apply_symm_apply] at h2
  change ind ((map23 s ∘ map13 s ∘ map12 s) t) = ind q at h2
  dsimp only [ind] at h2; rw [Pi.single_eq_same] at h2
  by_contra hne; rw [Pi.single_eq_of_ne hne] at h2; exact zero_ne_one h2

end FiniteCarrier
end KashaevSergeev

/-! ### Section 3: Semigroup Decomposition and `pentagonMap` -/

section SemigroupDecomp

/-- Universal decomposition: $s$ satisfies `YangBaxter.IsPentagonSolution` iff
$m(x, y) := (s(x, y))_1$ is associative and $\theta_x(y) := (s(x, y))_2$ satisfies $(\mathrm{P1})$
and $(\mathrm{P2})$. -/
theorem isPentagonSolution_iff_assoc_and_theta {X : Type*} (s : X × X → X × X) :
    IsPentagonSolution s ↔
      let m (x y : X) : X := (s (x, y)).1
      let θ (x y : X) : X := (s (x, y)).2
      (∀ x y z : X, m (m x y) z = m x (m y z)) ∧
        (∀ x y z : X, m (θ x y) (θ (m x y) z) = θ x (m y z)) ∧
        (∀ x y z : X, θ (θ x y) (θ (m x y) z) = θ y z) := by
  rw [isPentagonSolution_iff_forall]
  simp only [map12_apply, map13_apply, map23_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨fun x y z ↦ (h x y z).1, fun x y z ↦ (h x y z).2.1, fun x y z ↦ (h x y z).2.2⟩,
    fun ⟨h1, h2, h3⟩ x y z ↦ ⟨h1 x y z, h2 x y z, h3 x y z⟩⟩

/-- Every set-theoretic pentagon solution endows $X$ with a semigroup structure $x \cdot y :=
(s(x, y))_1$. -/
@[instance_reducible]
def IsPentagonSolution.toSemigroup {X : Type*} {s : X × X → X × X}
    (hs : IsPentagonSolution s) : Semigroup X where
  mul x y := (s (x, y)).1
  mul_assoc x y z := ((isPentagonSolution_iff_assoc_and_theta s).mp hs).1 x y z

/-- A family $\theta : X \to X \to X$ is non-degenerate if every $\theta_x$ is bijective. -/
def IsNondegenerateTheta {X : Type*} (θ : X → X → X) : Prop := ∀ x : X, Function.Bijective (θ x)

lemma isNondegenerateTheta_def {X : Type*} (θ : X → X → X) :
    IsNondegenerateTheta θ = ∀ x : X, Function.Bijective (θ x) := rfl

@[simp, grind =] lemma isNondegenerateTheta_iff {X : Type*} (θ : X → X → X) :
    IsNondegenerateTheta θ ↔ ∀ x : X, Function.Bijective (θ x) := Iff.rfl

section Mul
variable {X Y : Type*} [Mul X] [Mul Y]

/-- The map $(x, y) \mapsto (x \cdot y, \theta_x(y))$ on $X \times X$. -/
def pentagonMap (θ : X → X → X) (p : X × X) : X × X := (p.1 * p.2, θ p.1 p.2)

lemma pentagonMap_def (θ : X → X → X) (p : X × X) : pentagonMap θ p = (p.1 * p.2, θ p.1 p.2) := rfl

@[simp, grind =] lemma pentagonMap_apply (θ : X → X → X) (x y : X) :
    pentagonMap θ (x, y) = (x * y, θ x y) := rfl

/-- Compatibility conditions $(\mathrm{P1})$ $\theta_x(y)\theta_{xy}(z) = \theta_x(yz)$ and
$(\mathrm{P2})$ $\theta_{\theta_x(y)}(\theta_{xy}(z)) = \theta_y(z)$. -/
def IsPentagonTheta (θ : X → X → X) : Prop :=
  (∀ x y z : X, θ x y * θ (x * y) z = θ x (y * z)) ∧
    (∀ x y z : X, θ (θ x y) (θ (x * y) z) = θ y z)

lemma isPentagonTheta_def (θ : X → X → X) : IsPentagonTheta θ =
    ((∀ x y z : X, θ x y * θ (x * y) z = θ x (y * z)) ∧
      (∀ x y z : X, θ (θ x y) (θ (x * y) z) = θ y z)) := rfl

@[simp, grind =] lemma isPentagonTheta_iff (θ : X → X → X) : IsPentagonTheta θ ↔
    (∀ x y z : X, θ x y * θ (x * y) z = θ x (y * z)) ∧
      (∀ x y z : X, θ (θ x y) (θ (x * y) z) = θ y z) := Iff.rfl

/-- Property $(\mathrm{P1})$: $\theta_x(y) \cdot \theta_{x \cdot y}(z) = \theta_x(y \cdot z)$. -/
theorem IsPentagonTheta.mul_theta_mul {θ : X → X → X} (hθ : IsPentagonTheta θ) (x y z : X) :
    θ x y * θ (x * y) z = θ x (y * z) := hθ.1 x y z

/-- Property $(\mathrm{P2})$: $\theta_{\theta_x(y)}(\theta_{x \cdot y}(z)) = \theta_y(z)$. -/
theorem IsPentagonTheta.theta_theta_eq {θ : X → X → X} (hθ : IsPentagonTheta θ) (x y z : X) :
    θ (θ x y) (θ (x * y) z) = θ y z := hθ.2 x y z

/-- Idempotence of `pentagonMap θ` iff $(\mathrm{I1})$ $(xy)\theta_x(y) = xy$ and
$(\mathrm{I2})$ $\theta_{xy}(\theta_x(y)) = \theta_x(y)$. -/
theorem isIdempotentMap_pentagonMap_iff (θ : X → X → X) : IsIdempotentMap (pentagonMap θ) ↔
    (∀ x y : X, x * y * θ x y = x * y) ∧ (∀ x y : X, θ (x * y) (θ x y) = θ x y) := by
  rw [isIdempotentMap_iff_forall]
  exact ⟨fun h ↦ ⟨fun x y ↦ congr_arg Prod.fst (h (x, y)),
      fun x y ↦ congr_arg Prod.snd (h (x, y))⟩,
    fun ⟨h1, h2⟩ ⟨x, y⟩ ↦ Prod.ext (h1 x y) (h2 x y)⟩

/-- Commutativity of `pentagonMap θ` iff $(\mathrm{C1})$ $(xz)y = (xy)z$ and $(\mathrm{C2})$
$\theta_x = \theta_{xy}$. -/
theorem isCommutative_pentagonMap_iff (θ : X → X → X) : IsCommutative (pentagonMap θ) ↔
    (∀ x y z : X, x * z * y = x * y * z) ∧ (∀ x y : X, θ x = θ (x * y)) := by
  rw [isCommutative_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ congr_arg Prod.fst (congr_fun h (x, y, z)),
      fun x y ↦ funext fun z ↦ congr_arg (fun t ↦ t.2.2) (congr_fun h (x, y, z))⟩, ?_⟩
  rintro ⟨h1, h2⟩; funext ⟨x, y, z⟩
  simp only [Function.comp_apply, map12_apply, map13_apply, pentagonMap_apply, Prod.mk.injEq]
  exact ⟨h1 x y z, (congr_fun (h2 x z) y).symm, congr_fun (h2 x y) z⟩

/-- Cocommutativity of `pentagonMap θ` iff $(\mathrm{CC1})$ $x \theta_y(z) = xz$ and
$(\mathrm{CC2})$ $\theta_x \circ \theta_y = \theta_y \circ \theta_x$. -/
theorem isCocommutative_pentagonMap_iff (θ : X → X → X) : IsCocommutative (pentagonMap θ) ↔
    (∀ x y z : X, x * θ y z = x * z) ∧ (∀ x y : X, θ x ∘ θ y = θ y ∘ θ x) := by
  rw [isCocommutative_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ congr_arg Prod.fst (congr_fun h (x, y, z)),
      fun x y ↦ funext fun z ↦ congr_arg (fun t ↦ t.2.2) (congr_fun h (x, y, z))⟩, ?_⟩
  rintro ⟨h1, h2⟩; funext ⟨x, y, z⟩
  simp only [Function.comp_apply, map13_apply, map23_apply, pentagonMap_apply, Prod.mk.injEq]
  exact ⟨h1 x y z, (h1 y x z).symm, congr_fun (h2 x y) z⟩

/-- Isomorphism condition $f(\theta_x(y)) = \eta_{f(x)}(f(y))$ along $f : X \simeq^* Y$. -/
def IsPentagonThetaIso (θ : X → X → X) (η : Y → Y → Y) (f : X ≃* Y) : Prop :=
  ∀ x y : X, f (θ x y) = η (f x) (f y)

lemma isPentagonThetaIso_def (θ : X → X → X) (η : Y → Y → Y) (f : X ≃* Y) :
    IsPentagonThetaIso θ η f = ∀ x y : X, f (θ x y) = η (f x) (f y) := rfl

@[simp, grind =] lemma isPentagonThetaIso_iff (θ : X → X → X) (η : Y → Y → Y) (f : X ≃* Y) :
    IsPentagonThetaIso θ η f ↔ ∀ x y : X, f (θ x y) = η (f x) (f y) := Iff.rfl

/-- Intertwining characterization of `YangBaxter.IsPentagonThetaIso`. -/
theorem isPentagonThetaIso_iff_map_comp (θ : X → X → X) (η : Y → Y → Y) (f : X ≃* Y) :
    IsPentagonThetaIso θ η f ↔ Prod.map f f ∘ pentagonMap θ = pentagonMap η ∘ Prod.map f f :=
  ⟨fun hf ↦ funext fun ⟨x, y⟩ ↦ by
    simp only [Function.comp_apply, Prod.map_apply, pentagonMap_apply, map_mul, hf x y],
    fun h x y ↦ congr_arg Prod.snd (congr_fun h (x, y))⟩

section Iso
variable {θ : X → X → X} {η : Y → Y → Y} {f : X ≃* Y}

/-- Symmetry of `YangBaxter.IsPentagonThetaIso`. -/
theorem IsPentagonThetaIso.symm (hf : IsPentagonThetaIso θ η f) : IsPentagonThetaIso η θ f.symm :=
  fun x y ↦ f.injective (by simp [hf (f.symm x) (f.symm y)])

/-- `YangBaxter.SolEquiv` induced by `YangBaxter.IsPentagonThetaIso`. -/
def IsPentagonThetaIso.toSolEquiv (hf : IsPentagonThetaIso θ η f) :
    SolEquiv (pentagonMap θ) (pentagonMap η) :=
  { toEquiv := f.toEquiv, map_sol := fun x y ↦ Prod.ext (map_mul f x y).symm (hf x y).symm }

@[simp, grind =] lemma IsPentagonThetaIso.toSolEquiv_apply (hf : IsPentagonThetaIso θ η f)
    (x : X) : hf.toSolEquiv x = f x := rfl

@[simp, grind =] lemma IsPentagonThetaIso.toSolEquiv_symm_apply (hf : IsPentagonThetaIso θ η f)
    (y : Y) : (SolEquiv.symm hf.toSolEquiv) y = f.symm y := rfl

private theorem isPentagonTheta_mp {A B : Type*} [Mul A] [Mul B] {u : A → A → A} {v : B → B → B}
    {g : A ≃* B} (hg : IsPentagonThetaIso u v g) (hu : IsPentagonTheta u) : IsPentagonTheta v := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have h1 := congr_arg g (hu.mul_theta_mul (g.symm x) (g.symm y) (g.symm z))
    rw [map_mul, hg, hg, hg, ← map_mul, ← map_mul] at h1
    simpa only [MulEquiv.apply_symm_apply] using h1
  · have h2 := congr_arg g (hu.theta_theta_eq (g.symm x) (g.symm y) (g.symm z))
    rw [hg, hg, hg, hg, ← map_mul] at h2; simpa only [MulEquiv.apply_symm_apply] using h2

private theorem isNondegenerateTheta_mp {A B : Type*} [Mul A] [Mul B] {u : A → A → A}
    {v : B → B → B} {g : A ≃* B} (hg : IsPentagonThetaIso u v g) (hu : IsNondegenerateTheta u) :
    IsNondegenerateTheta v := fun y ↦ by
  have hc : v y = g ∘ u (g.symm y) ∘ g.symm := funext fun z ↦ by
    simpa [Function.comp_apply] using (hg (g.symm y) (g.symm z)).symm
  rw [hc]; exact g.bijective.comp ((hu (g.symm y)).comp g.symm.bijective)

/-- `YangBaxter.IsPentagonThetaIso` preserves `YangBaxter.IsPentagonTheta`. -/
theorem IsPentagonThetaIso.isPentagonTheta_iff (hf : IsPentagonThetaIso θ η f) :
    IsPentagonTheta θ ↔ IsPentagonTheta η := ⟨isPentagonTheta_mp hf, isPentagonTheta_mp hf.symm⟩

/-- `YangBaxter.IsPentagonThetaIso` preserves `YangBaxter.IsNondegenerateTheta`. -/
theorem IsPentagonThetaIso.isNondegenerateTheta_iff (hf : IsPentagonThetaIso θ η f) :
    IsNondegenerateTheta θ ↔ IsNondegenerateTheta η :=
  ⟨isNondegenerateTheta_mp hf, isNondegenerateTheta_mp hf.symm⟩

/-- `YangBaxter.IsPentagonThetaIso` preserves idempotence of `pentagonMap`. -/
theorem IsPentagonThetaIso.isIdempotentMap_pentagonMap_iff (hf : IsPentagonThetaIso θ η f) :
    IsIdempotentMap (pentagonMap θ) ↔ IsIdempotentMap (pentagonMap η) :=
  hf.toSolEquiv.isIdempotentMap_iff

/-- `YangBaxter.IsPentagonThetaIso` preserves commutativity of `pentagonMap`. -/
theorem IsPentagonThetaIso.isCommutative_pentagonMap_iff (hf : IsPentagonThetaIso θ η f) :
    IsCommutative (pentagonMap θ) ↔ IsCommutative (pentagonMap η) :=
  hf.toSolEquiv.isCommutative_iff

/-- `YangBaxter.IsPentagonThetaIso` preserves cocommutativity of `pentagonMap`. -/
theorem IsPentagonThetaIso.isCocommutative_pentagonMap_iff (hf : IsPentagonThetaIso θ η f) :
    IsCocommutative (pentagonMap θ) ↔ IsCocommutative (pentagonMap η) :=
  hf.toSolEquiv.isCocommutative_iff

end Iso
end Mul

section Semigroup
variable {X : Type*} [Semigroup X]

/-- On a semigroup $X$, `pentagonMap θ` satisfies `IsPentagonSolution` iff `IsPentagonTheta θ`. -/
theorem isPentagonSolution_pentagonMap_iff (θ : X → X → X) :
    IsPentagonSolution (pentagonMap θ) ↔ IsPentagonTheta θ := by
  rw [isPentagonSolution_iff_assoc_and_theta, isPentagonTheta_iff]
  simp only [pentagonMap_apply, mul_assoc, implies_true, true_and]

end Semigroup
end SemigroupDecomp

/-! ### Section 4: Catino--Mazzotta--Miccoli Group Classification -/

section GroupClassification
variable {G H : Type*} [Group G] [Group H]

/-- Equivalence between $\forall x, \mu(x) x^{-1} \in K$ and
$\forall x, \exists k \in K, \mu(x) = k x$. -/
theorem forall_mul_inv_mem_iff_exists_mul (K : Subgroup G) (μ : G → G) :
    (∀ x : G, μ x * x⁻¹ ∈ K) ↔ ∀ x : G, ∃ k ∈ K, μ x = k * x :=
  forall_congr' fun x ↦ ⟨fun h ↦ ⟨μ x * x⁻¹, h, (inv_mul_cancel_right (μ x) x).symm⟩,
    fun ⟨k, hk, hu⟩ ↦ by rw [hu, mul_inv_cancel_right]; exact hk⟩

/-- Catino--Mazzotta--Miccoli family $\theta_x(y) := \mu(x)^{-1} \mu(x y)$ on a group $G$. -/
def groupTheta (μ : G → G) (x y : G) : G := (μ x)⁻¹ * μ (x * y)

lemma groupTheta_def (μ : G → G) (x y : G) : groupTheta μ x y = (μ x)⁻¹ * μ (x * y) := rfl

@[simp, grind =] lemma groupTheta_apply (μ : G → G) (x y : G) :
    groupTheta μ x y = (μ x)⁻¹ * μ (x * y) := rfl

section Forward
variable {K : Subgroup G} {R : Set G} {μ : G → G}

private lemma eq_of_mem_of_mul_inv_mem (hR : Subgroup.IsComplement (K : Set G) R) {r₁ r₂ : G}
    (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hk : r₁ * r₂⁻¹ ∈ K) : r₁ = r₂ := by
  have hk' : r₂ * r₁⁻¹ ∈ K := by simpa [mul_inv_rev] using K.inv_mem hk
  let p₁ : ↥(K : Set G) × ↥R := (⟨r₂ * r₁⁻¹, hk'⟩, ⟨r₁, hr₁⟩)
  let p₂ : ↥(K : Set G) × ↥R := (⟨1, K.one_mem⟩, ⟨r₂, hr₂⟩)
  have hprod : p₁.1.val * p₁.2.val = p₂.1.val * p₂.2.val := by simp [p₁, p₂, inv_mul_cancel_right]
  exact Subtype.ext_iff.mp (Prod.ext_iff.mp (@hR.1 p₁ p₂ hprod)).2

private lemma mu_eq_of_mul_inv_mem (hR : Subgroup.IsComplement (K : Set G) R)
    (hμR : ∀ x, μ x ∈ R) (hμK : ∀ x, μ x * x⁻¹ ∈ K) {u v : G} (huv : u * v⁻¹ ∈ K) : μ u = μ v := by
  apply eq_of_mem_of_mul_inv_mem hR (hμR u) (hμR v)
  have hprod := K.mul_mem (K.mul_mem (hμK u) huv) (K.inv_mem (hμK v))
  have heq : (μ u * u⁻¹) * (u * v⁻¹) * (μ v * v⁻¹)⁻¹ = μ u * (μ v)⁻¹ := by simp [mul_assoc]
  rwa [← heq]

/-- Catino--Mazzotta--Miccoli forward theorem: if $K \trianglelefteq G$, $R$ is a right transversal
of $K$, and $\mu(x) \in R \cap Kx$ for all $x$, then `IsPentagonTheta (groupTheta μ)`. -/
theorem isPentagonTheta_groupTheta [hN : K.Normal] (hR : Subgroup.IsComplement (K : Set G) R)
    (hμR : ∀ x, μ x ∈ R) (hμK : ∀ x, μ x * x⁻¹ ∈ K) : IsPentagonTheta (groupTheta μ) := by
  have hP1 : ∀ x y z : G, groupTheta μ x y * groupTheta μ (x * y) z = groupTheta μ x (y * z) :=
    fun _ _ _ ↦ by simp [mul_assoc]
  have hθK : ∀ x y : G, groupTheta μ x y * y⁻¹ ∈ K := fun x y ↦ by
    have hconj := hN.conj_mem _ (K.mul_mem (K.inv_mem (hμK x)) (hμK (x * y))) x⁻¹
    have heq : x⁻¹ * ((μ x * x⁻¹)⁻¹ * (μ (x * y) * (x * y)⁻¹)) * (x⁻¹)⁻¹ =
        groupTheta μ x y * y⁻¹ := by simp [groupTheta_apply, mul_assoc]
    rwa [← heq]
  refine ⟨hP1, fun x y z ↦ ?_⟩
  calc groupTheta μ (groupTheta μ x y) (groupTheta μ (x * y) z)
      = (μ (groupTheta μ x y))⁻¹ * μ (groupTheta μ x (y * z)) := by
          change (μ (groupTheta μ x y))⁻¹ * μ (groupTheta μ x y * groupTheta μ (x * y) z) = _
          rw [hP1]
    _ = (μ y)⁻¹ * μ (y * z) := by
          rw [mu_eq_of_mul_inv_mem hR hμR hμK (hθK x y),
            mu_eq_of_mul_inv_mem hR hμR hμK (hθK x (y * z))]
    _ = groupTheta μ y z := rfl

/-- `pentagonMap (groupTheta μ)` satisfies `IsPentagonSolution` under the group hypotheses. -/
theorem isPentagonSolution_pentagonMap_groupTheta [K.Normal]
    (hR : Subgroup.IsComplement (K : Set G) R) (hμR : ∀ x, μ x ∈ R) (hμK : ∀ x, μ x * x⁻¹ ∈ K) :
    IsPentagonSolution (pentagonMap (groupTheta μ)) :=
  (isPentagonSolution_pentagonMap_iff _).mpr (isPentagonTheta_groupTheta hR hμR hμK)

/-- If $1 \in R$, any coset selector $\mu : G \to G$ into $R$ satisfies $\mu(1) = 1$. -/
theorem apply_one_eq_one_of_isComplement (hR : Subgroup.IsComplement (K : Set G) R)
    (hμR : ∀ x, μ x ∈ R) (hμK : ∀ x, μ x * x⁻¹ ∈ K) (h1 : (1 : G) ∈ R) : μ 1 = 1 :=
  eq_of_mem_of_mul_inv_mem hR (hμR 1) h1 (hμK 1)

/-- If $1 \in R$, then `groupTheta μ 1 = μ`. -/
theorem groupTheta_one_eq_of_isComplement (hR : Subgroup.IsComplement (K : Set G) R)
    (hμR : ∀ x, μ x ∈ R) (hμK : ∀ x, μ x * x⁻¹ ∈ K) (h1 : (1 : G) ∈ R) : groupTheta μ 1 = μ := by
  funext y; simp [apply_one_eq_one_of_isComplement hR hμR hμK h1]

/-- If $1 \in R$, the range of `groupTheta μ 1` equals $R$. -/
theorem range_groupTheta_one_eq_of_isComplement (hR : Subgroup.IsComplement (K : Set G) R)
    (hμR : ∀ x, μ x ∈ R) (hμK : ∀ x, μ x * x⁻¹ ∈ K) (h1 : (1 : G) ∈ R) :
    Set.range (groupTheta μ 1) = R := by
  rw [groupTheta_one_eq_of_isComplement hR hμR hμK h1]
  refine Set.Subset.antisymm ?_ fun r hr ↦ ⟨r, eq_of_mem_of_mul_inv_mem hR (hμR r) hr (hμK r)⟩
  rintro _ ⟨x, rfl⟩; exact hμR x

end Forward

section Converse
variable {θ : G → G → G}

/-- Converse (1a): $\theta_x(1) = 1$ for every $x \in G$. -/
theorem IsPentagonTheta.apply_one (hθ : IsPentagonTheta θ) (x : G) : θ x 1 = 1 := by
  simpa using hθ.mul_theta_mul x 1 1

/-- Identity $\theta_1(\theta_x(z)) = \theta_1(z)$ on a group $G$. -/
theorem IsPentagonTheta.theta_one_apply_theta (hθ : IsPentagonTheta θ) (x z : G) :
    θ 1 (θ x z) = θ 1 z := by simpa only [hθ.apply_one x, mul_one] using hθ.theta_theta_eq x 1 z

/-- Converse (1b): $\theta_1 : G \to G$ is idempotent. -/
theorem IsPentagonTheta.isIdempotentMap_one (hθ : IsPentagonTheta θ) : IsIdempotentMap (θ 1) :=
  (isIdempotentMap_iff_forall _).mpr fun z ↦ hθ.theta_one_apply_theta 1 z

/-- Converse (2): $\theta_x(y) = \theta_1(x)^{-1} \theta_1(x y)$ for all $x, y \in G$. -/
theorem IsPentagonTheta.apply_eq_inv_mul (hθ : IsPentagonTheta θ) (x y : G) :
    θ x y = (θ 1 x)⁻¹ * θ 1 (x * y) :=
  eq_inv_mul_of_mul_eq (by simpa only [one_mul] using hθ.mul_theta_mul 1 x y)

/-- Functional equality $\theta = \mathrm{groupTheta}(\theta_1)$ on a group $G$. -/
theorem IsPentagonTheta.eq_groupTheta_one (hθ : IsPentagonTheta θ) : θ = groupTheta (θ 1) :=
  funext fun x ↦ funext fun y ↦ hθ.apply_eq_inv_mul x y

/-- Left invariance $\theta_1(a b) = \theta_1(b)$ whenever $\theta_1(a) = 1$. -/
theorem IsPentagonTheta.one_mul_of_eq_one (hθ : IsPentagonTheta θ) {a : G} (ha : θ 1 a = 1)
    (b : G) : θ 1 (a * b) = θ 1 b := by
  have h1 := hθ.theta_theta_eq 1 a b; rw [ha, one_mul, hθ.theta_one_apply_theta a b] at h1
  have h2 := hθ.mul_theta_mul 1 a b; rw [ha, one_mul, one_mul, ← h1] at h2; exact h2.symm

/-- Converse (3): the subgroup $K_\theta := \{x \in G \mid \theta_1(x) = 1\}$. -/
def thetaOneKer (hθ : IsPentagonTheta θ) : Subgroup G where
  carrier := {x : G | θ 1 x = 1}
  one_mem' := hθ.apply_one 1
  mul_mem' {a b} ha hb := (hθ.one_mul_of_eq_one ha b).trans hb
  inv_mem' {a} ha := by
    have haa : θ a a⁻¹ = 1 := by
      rw [hθ.apply_eq_inv_mul, ha, mul_inv_cancel, hθ.apply_one 1, inv_one, one_mul]
    have h := hθ.theta_theta_eq a a⁻¹ a
    rw [haa, mul_inv_cancel, ha, hθ.apply_one 1, hθ.apply_eq_inv_mul a⁻¹ a, inv_mul_cancel,
      hθ.apply_one 1, mul_one] at h; exact inv_eq_one.mp h.symm

@[simp, grind =] lemma mem_thetaOneKer_iff (hθ : IsPentagonTheta θ) (x : G) :
    x ∈ thetaOneKer hθ ↔ θ 1 x = 1 := Iff.rfl

private lemma inv_mul_theta_one_mem (hθ : IsPentagonTheta θ) (u : G) :
    u⁻¹ * θ 1 u ∈ thetaOneKer hθ := by
  let r := θ 1 u; have hr : θ 1 r = r := hθ.theta_one_apply_theta 1 u
  have h1 : θ u (u⁻¹ * r) = 1 := by
    rw [hθ.apply_eq_inv_mul, mul_inv_cancel_left, hr, inv_mul_cancel]
  have h2 : θ r (r⁻¹ * u) = 1 := by
    rw [hθ.apply_eq_inv_mul, mul_inv_cancel_left, hr, inv_mul_cancel]
  have hp := hθ.theta_theta_eq u (u⁻¹ * r) (r⁻¹ * u)
  have hmul : (u⁻¹ * r) * (r⁻¹ * u) = 1 := by simp [mul_assoc]
  rw [h1, mul_inv_cancel_left, h2, hθ.apply_one 1, hθ.apply_eq_inv_mul, hmul,
    hθ.apply_one 1, mul_one] at hp; exact inv_eq_one.mp hp.symm

/-- Converse (3): `YangBaxter.thetaOneKer hθ` is a normal subgroup of $G$. -/
instance instNormalThetaOneKer (hθ : IsPentagonTheta θ) : (thetaOneKer hθ).Normal where
  conj_mem n hn g := by
    have hm1 := inv_mul_theta_one_mem hθ (n⁻¹ * g⁻¹)
    rw [hθ.one_mul_of_eq_one ((thetaOneKer hθ).inv_mem hn) g⁻¹] at hm1
    have hm2 : (θ 1 g⁻¹)⁻¹ * g⁻¹ ∈ thetaOneKer hθ := by
      simpa only [mul_inv_rev, inv_inv] using
        (thetaOneKer hθ).inv_mem (inv_mul_theta_one_mem hθ g⁻¹)
    have hprod := (thetaOneKer hθ).mul_mem hm1 hm2
    have heq : (n⁻¹ * g⁻¹)⁻¹ * θ 1 g⁻¹ * ((θ 1 g⁻¹)⁻¹ * g⁻¹) = g * n * g⁻¹ := by simp [mul_assoc]
    rwa [← heq]

/-- Converse (4a): $1 \in \mathrm{range}(\theta_1)$. -/
theorem IsPentagonTheta.one_mem_range_one (hθ : IsPentagonTheta θ) :
    (1 : G) ∈ Set.range (θ 1) := ⟨1, hθ.apply_one 1⟩

/-- Converse (4b): $\theta_1(x) x^{-1} \in K_\theta$ for every $x \in G$. -/
theorem IsPentagonTheta.theta_one_mul_inv_mem_thetaOneKer (hθ : IsPentagonTheta θ) (x : G) :
    θ 1 x * x⁻¹ ∈ thetaOneKer hθ := by
  have hconj := (instNormalThetaOneKer hθ).conj_mem (x⁻¹ * θ 1 x) (inv_mul_theta_one_mem hθ x) x
  have heq : x * (x⁻¹ * θ 1 x) * x⁻¹ = θ 1 x * x⁻¹ := by simp
  rwa [← heq]

/-- Converse (4c): $\mathrm{range}(\theta_1)$ is a right transversal (`Subgroup.IsComplement`) of
`YangBaxter.thetaOneKer hθ` in $G$. -/
theorem IsPentagonTheta.isComplement_thetaOneKer_range (hθ : IsPentagonTheta θ) :
    Subgroup.IsComplement (thetaOneKer hθ : Set G) (Set.range (θ 1)) := by
  have hrec : ∀ {k r : G}, k ∈ thetaOneKer hθ → r ∈ Set.range (θ 1) → θ 1 (k * r) = r := by
    rintro k _ hk ⟨y, rfl⟩; rw [hθ.one_mul_of_eq_one hk, hθ.theta_one_apply_theta 1 y]
  refine ⟨?_, fun g ↦ ?_⟩
  · rintro ⟨⟨k₁, hk₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨r₂, hr₂⟩⟩ hmul
    change k₁ * r₁ = k₂ * r₂ at hmul
    have hr : r₁ = r₂ := (hrec hk₁ hr₁).symm.trans ((congr_arg (θ 1) hmul).trans (hrec hk₂ hr₂))
    subst hr; exact Prod.ext (Subtype.ext (mul_right_cancel hmul)) rfl
  · have hk : g * (θ 1 g)⁻¹ ∈ thetaOneKer hθ := by
      simpa only [mul_inv_rev, inv_inv] using
        (thetaOneKer hθ).inv_mem (hθ.theta_one_mul_inv_mem_thetaOneKer g)
    exact ⟨(⟨g * (θ 1 g)⁻¹, hk⟩, ⟨θ 1 g, ⟨g, rfl⟩⟩), inv_mul_cancel_right g (θ 1 g)⟩

end Converse

/-- Group isomorphism criterion: for $f : G \simeq^* H$, `IsPentagonThetaIso θ η f` holds iff
$f \circ \theta_1 = \eta_1 \circ f$. -/
theorem isPentagonThetaIso_iff_comp_one {θ : G → G → G} {η : H → H → H}
    (hθ : IsPentagonTheta θ) (hη : IsPentagonTheta η) (f : G ≃* H) :
    IsPentagonThetaIso θ η f ↔ f ∘ θ 1 = η 1 ∘ f := by
  refine ⟨fun hf ↦ funext fun y ↦ by simpa only [Function.comp_apply, map_one] using hf 1 y,
    fun hf x y ↦ ?_⟩
  have hf1 : ∀ z : G, f (θ 1 z) = η 1 (f z) := congr_fun hf
  rw [hθ.apply_eq_inv_mul, map_mul, map_inv, hf1, hf1, map_mul, ← hη.apply_eq_inv_mul]

/-- Under a group solution isomorphism $f : G \simeq^* H$, $f(\mathrm{range}(\theta_1)) =
\mathrm{range}(\eta_1)$. -/
theorem IsPentagonThetaIso.image_range_one {θ : G → G → G} {η : H → H → H}
    (hθ : IsPentagonTheta θ) (hη : IsPentagonTheta η) {f : G ≃* H}
    (hf : IsPentagonThetaIso θ η f) : f '' Set.range (θ 1) = Set.range (η 1) := by
  rw [← Set.range_comp, (isPentagonThetaIso_iff_comp_one hθ hη f).mp hf, f.surjective.range_comp]

end GroupClassification

/-! ### Section 5: Concrete Positive and Negative Separation Witnesses -/

section Witnesses

private abbrev G4 := Multiplicative (ZMod 4)

private def zmod4Subgroup : Subgroup G4 where
  carrier := {x | x.toAdd = 0 ∨ x.toAdd = 2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    change a.toAdd + b.toAdd = 0 ∨ a.toAdd + b.toAdd = 2
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide
  inv_mem' {a} ha := by
    change -a.toAdd = 0 ∨ -a.toAdd = 2; rcases ha with ha | ha <;> rw [ha] <;> decide

private def zmod4Mu (x : G4) : G4 :=
  Multiplicative.ofAdd (if x.toAdd = 0 ∨ x.toAdd = 2 then 0 else 1)

/-- Separation witness: a finite group pentagon solution (on `Multiplicative (ZMod 4)` via
$\{0, 2\}$ and $\{0, 1\}$) that fails idempotence, involutivity, QYBE, and the braid equation. -/
theorem exists_isPentagonSolution_not_idempotent_not_qybe :
    ∃ (X : Type) (s : X × X → X × X), Nontrivial X ∧ IsPentagonSolution s ∧
      ¬ IsIdempotentMap s ∧ ¬ Function.Involutive s ∧ ¬ IsQYBESolution s ∧ ¬ IsYBESolution s := by
  let R4 : Set G4 := {x | x.toAdd = 0 ∨ x.toAdd = 1}
  have hsurj : ∀ c : ZMod 4, ∃ a b : ZMod 4,
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 1) ∧ a + b = c := by decide
  have hcomp : Subgroup.IsComplement (zmod4Subgroup : Set G4) R4 := ⟨by
    rintro ⟨⟨k₁, hk₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨r₂, hr₂⟩⟩ h
    have h' : k₁.toAdd + r₁.toAdd = k₂.toAdd + r₂.toAdd := congr_arg Multiplicative.toAdd h
    have heq : k₁.toAdd = k₂.toAdd ∧ r₁.toAdd = r₂.toAdd := by
      rcases hk₁ with a₁ | a₁ <;> rcases hr₁ with b₁ | b₁ <;>
        rcases hk₂ with a₂ | a₂ <;> rcases hr₂ with b₂ | b₂ <;> rw [a₁, b₁, a₂, b₂] at h' ⊢
      all_goals first | exact ⟨rfl, rfl⟩ | exact False.elim (by revert h'; decide)
    exact Prod.ext (Subtype.ext (Multiplicative.toAdd.injective heq.1))
      (Subtype.ext (Multiplicative.toAdd.injective heq.2)), fun g ↦ by
    obtain ⟨a, b, ha, hb, hab⟩ := hsurj g.toAdd
    exact ⟨(⟨Multiplicative.ofAdd a, ha⟩, ⟨Multiplicative.ofAdd b, hb⟩),
      Multiplicative.toAdd.injective hab⟩⟩
  have hcoset : ∀ c : ZMod 4, (if c = 0 ∨ c = 2 then (0 : ZMod 4) else 1) + -c = 0 ∨
      (if c = 0 ∨ c = 2 then (0 : ZMod 4) else 1) + -c = 2 := by decide
  have hp := isPentagonSolution_pentagonMap_groupTheta hcomp
    (fun x ↦ by
      change (if x.toAdd = 0 ∨ x.toAdd = 2 then (0 : ZMod 4) else 1) = 0 ∨
        (if x.toAdd = 0 ∨ x.toAdd = 2 then (0 : ZMod 4) else 1) = 1; split_ifs <;> simp)
    (fun x ↦ by
      change (zmod4Mu x * x⁻¹).toAdd = 0 ∨ (zmod4Mu x * x⁻¹).toAdd = 2
      rw [toAdd_mul, toAdd_inv]; exact hcoset x.toAdd)
  have hnt : Nontrivial G4 := ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
    have h' : (0 : ZMod 4) = 1 := congr_arg Multiplicative.toAdd h; revert h'; decide⟩
  refine ⟨G4, _, hnt, hp, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h := congr_arg (·.1.toAdd) ((isIdempotentMap_iff_forall _).mp h0
      (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)); revert h; decide
  · have h := congr_arg (·.1.toAdd) (h0 (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1))
    revert h; decide
  · have h := congr_arg (·.1.toAdd) ((isQYBESolution_iff_forall _).mp h0
      (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)); revert h; decide
  · have h := congr_arg (·.1.toAdd) ((isYBESolution_iff_forall _).mp h0
      (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)); revert h; decide

/-- On any nontrivial type, `Prod.swap` is not a set-theoretic pentagon solution. -/
theorem not_isPentagonSolution_swap {X : Type*} [Nontrivial X] :
    ¬ IsPentagonSolution (Prod.swap : X × X → X × X) := fun hs ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (congr_arg (·.2.1) ((isPentagonSolution_iff_forall _).mp hs x y x)).symm

/-- Separation witness: `Prod.swap` on a nontrivial type is QYBE and braid, yet not pentagon. -/
theorem exists_isQYBESolution_not_isPentagonSolution : ∃ (X : Type) (r : X × X → X × X),
    Nontrivial X ∧ IsQYBESolution r ∧ IsYBESolution r ∧ ¬ IsPentagonSolution r :=
  ⟨Bool, Prod.swap, inferInstance, (isQYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl,
    isYBESolution_swap, not_isPentagonSolution_swap⟩

/-- Positive witness: nontrivial, non-identity, involutive, non-degenerate pentagon solution. -/
theorem exists_nontrivial_involutive_isPentagonSolution :
    ∃ (G : Type) (_ : Group G) (θ : G → G → G), Nontrivial G ∧ pentagonMap θ ≠ id ∧
      Function.Involutive (pentagonMap θ) ∧ IsPentagonTheta θ ∧ IsNondegenerateTheta θ := by
  have hadd : ∀ a b : ZMod 2, (a + b) + b = a := by decide
  refine ⟨Multiplicative (ZMod 2), inferInstance, fun _ y ↦ y, ⟨Multiplicative.ofAdd 0,
    Multiplicative.ofAdd 1, fun h ↦ by
      have h' := congr_arg Multiplicative.toAdd h; revert h'; decide⟩,
    fun h ↦ ?_, fun ⟨x, y⟩ ↦ Prod.ext (Multiplicative.toAdd.injective (hadd x.toAdd y.toAdd)) rfl,
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ ↦ Function.bijective_id⟩
  have h1 := congr_arg (·.1.toAdd) (congr_fun h (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1))
  revert h1; decide
end Witnesses
end YangBaxter
