module

public import PaperLib.Algebra.HopfAlgebra.Maschke

import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Drinfeld Twists and the AEGN Antipode–Coproduct Identities

Over a commutative semiring $R$ and an $R$-bialgebra or $R$-Hopf algebra $H$, this module develops
Drinfeld's theory of normalized $2$-cocycle twists $J \in (H \otimes_R H)^\times$, the
antipode-twist unit $Q_J \in H^\times$, and the five
Altschuler–Coste–Enriquez–Etingof–Gelaki–Nikshych (AEGN) identities:

1. **Normalized Drinfeld twists**: `HopfAlgebra.IsDrinfeldTwist`, bundled
   `HopfAlgebra.TwistCocycle`, `HopfAlgebra.TwistCocycle.trivial`, and inversion laws
   `counit_left_inv`, `counit_right_inv`, and `cocycle_inv`.
2. **Antipode-twist unit and AEGN identities**: `HopfAlgebra.twistQMap`,
   `HopfAlgebra.twistQInvMap`, `HopfAlgebra.TwistCocycle.qElem`,
   `HopfAlgebra.TwistCocycle.qInvElem`, `HopfAlgebra.TwistCocycle.qUnit`, counitality, and the
   five AEGN antipode–coproduct identities `comul_left_antipode_mul_eq`,
   `comul_left_mul_antipode_inv_eq`, `qInvElem_comm_antipode_eq`, `comul_qInvElem`, and
   `comul_qElem`.
3. **Sharpness witness**: `HopfAlgebra.not_isDrinfeldTwist_neg_one`, showing that $-1$ in
   $(\mathbb{Q}[\mathbb{Z}/2\mathbb{Z}] \otimes_{\mathbb{Q}}
   \mathbb{Q}[\mathbb{Z}/2\mathbb{Z}])^\times$ satisfies the $2$-cocycle identity yet fails counit
   normalization.

## Main declarations

- `HopfAlgebra.IsDrinfeldTwist`, `HopfAlgebra.isDrinfeldTwist_iff`, `HopfAlgebra.TwistCocycle`,
  `HopfAlgebra.isDrinfeldTwist_one`, `HopfAlgebra.TwistCocycle.trivial`,
  `HopfAlgebra.TwistCocycle.counit_left_inv`, `HopfAlgebra.TwistCocycle.counit_right_inv`,
  `HopfAlgebra.TwistCocycle.cocycle_inv`.
- `HopfAlgebra.twistQMap`, `HopfAlgebra.twistQInvMap`, `HopfAlgebra.TwistCocycle.qElem`,
  `HopfAlgebra.TwistCocycle.qInvElem`, `HopfAlgebra.TwistCocycle.qUnit`,
  `HopfAlgebra.TwistCocycle.counit_qElem`, `HopfAlgebra.TwistCocycle.counit_qInvElem`,
  `HopfAlgebra.TwistCocycle.comul_left_antipode_mul_eq`,
  `HopfAlgebra.TwistCocycle.comul_left_mul_antipode_inv_eq`,
  `HopfAlgebra.TwistCocycle.qInvElem_comm_antipode_eq`,
  `HopfAlgebra.TwistCocycle.comul_qInvElem`, `HopfAlgebra.TwistCocycle.comul_qElem`.
- `HopfAlgebra.not_isDrinfeldTwist_neg_one`.

## Formalization notes

None.

## References

* Zhihua Wang, Gongxiang Liu, Libin Li, *Invariants from the Sweedler power maps on integrals*,
  arXiv:2201.10710 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Coalgebra TensorProduct
open PaperLib.Algebra.TensorProduct (include12 include12_tmul)

namespace HopfAlgebra

/-! ### 1. Normalized Drinfeld twists -/

section DrinfeldTwistDefs

variable (R : Type*) {H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- A normalized Drinfeld twist on an $R$-bialgebra $H$: an invertible tensor $J \in
(H \otimes_R H)^\times$ satisfying left/right counitality and the twist $2$-cocycle equation. -/
class IsDrinfeldTwist (J : (H ⊗[R] H)ˣ) : Prop where
  /-- Left counit normalization $(\varepsilon \otimes \mathrm{id})(J) = 1$. -/
  counit_left : (TensorProduct.lid R H).toLinearMap
    (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id J.val) = 1
  /-- Right counit normalization $(\mathrm{id} \otimes \varepsilon)(J) = 1$. -/
  counit_right : (TensorProduct.rid R H).toLinearMap
    (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) J.val) = 1
  /-- Drinfeld twist $2$-cocycle equation
  $(\Delta \otimes \mathrm{id})(J)(J \otimes 1) = (\mathrm{id} \otimes \Delta)(J)(1 \otimes J)$
  in $H \otimes_R (H \otimes_R H)$. -/
  cocycle : Algebra.TensorProduct.assoc R R R H H H
      ((Coalgebra.comul (R := R)).rTensor H J.val * (J.val ⊗ₜ[R] (1 : H))) =
    (Coalgebra.comul (R := R)).lTensor H J.val * ((1 : H) ⊗ₜ[R] J.val)

variable {R} in
/-- Equational characterization of `HopfAlgebra.IsDrinfeldTwist`. -/
@[grind =] theorem isDrinfeldTwist_iff (J : (H ⊗[R] H)ˣ) : IsDrinfeldTwist R J ↔
    (TensorProduct.lid R H).toLinearMap
        (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id J.val) = 1 ∧
      (TensorProduct.rid R H).toLinearMap
        (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) J.val) = 1 ∧
      Algebra.TensorProduct.assoc R R R H H H
          ((Coalgebra.comul (R := R)).rTensor H J.val * (J.val ⊗ₜ[R] (1 : H))) =
        (Coalgebra.comul (R := R)).lTensor H J.val * ((1 : H) ⊗ₜ[R] J.val) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

variable (H) in
/-- A bundled normalized Drinfeld twist on an $R$-bialgebra $H$. -/
structure TwistCocycle where
  /-- Underlying unit in $(H \otimes_R H)^\times$. -/
  val : (H ⊗[R] H)ˣ
  /-- Proof that `val` satisfies the normalized Drinfeld twist axioms. -/
  isDrinfeldTwist : IsDrinfeldTwist R val

end DrinfeldTwistDefs

section DrinfeldTwistBasic

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- Two Drinfeld twists are equal iff their underlying units in `(H ⊗[R] H)ˣ` agree. -/
@[ext] theorem TwistCocycle.ext {J K : TwistCocycle R H} (h : J.val = K.val) : J = K := by
  cases J; cases K; congr

/-- Every bundled `TwistCocycle` satisfies the `IsDrinfeldTwist` typeclass. -/
instance TwistCocycle.instIsDrinfeldTwist (J : TwistCocycle R H) : IsDrinfeldTwist R J.val :=
  J.isDrinfeldTwist

/-- The trivial unit $1 \otimes 1 \in (H \otimes_R H)^\times$ is a normalized Drinfeld twist. -/
instance instIsDrinfeldTwistOne : IsDrinfeldTwist R (1 : (H ⊗[R] H)ˣ) where
  counit_left := by simp [Algebra.TensorProduct.one_def]
  counit_right := by simp [Algebra.TensorProduct.one_def]
  cocycle := by simp [Algebra.TensorProduct.one_def]

/-- Predicate form of `instIsDrinfeldTwistOne`. -/
theorem isDrinfeldTwist_one : IsDrinfeldTwist R (1 : (H ⊗[R] H)ˣ) := inferInstance

variable (R H) in
/-- The trivial normalized Drinfeld twist $1 \otimes 1$ on any $R$-bialgebra $H$. -/
def TwistCocycle.trivial : TwistCocycle R H := ⟨1, inferInstance⟩

/-- Default `Inhabited` witness given by `TwistCocycle.trivial`. -/
instance TwistCocycle.instInhabited : Inhabited (TwistCocycle R H) :=
  ⟨TwistCocycle.trivial R H⟩

/-- Underlying unit of `TwistCocycle.trivial` is `1`. -/
@[simp, grind =] theorem TwistCocycle.val_trivial :
    (TwistCocycle.trivial R H).val = 1 := rfl

variable (R H) in
private def counitLeftAlgHom : H ⊗[R] H →ₐ[R] H :=
  (Algebra.TensorProduct.lid R H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R H) (AlgHom.id R H))

variable (R H) in
private def counitRightAlgHom : H ⊗[R] H →ₐ[R] H :=
  (Algebra.TensorProduct.rid R R H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.counitAlgHom R H))

variable (R H) in
private def comulRTensorAlgHom : H ⊗[R] H →ₐ[R] (H ⊗[R] H) ⊗[R] H :=
  Algebra.TensorProduct.map (Bialgebra.comulAlgHom R H) (AlgHom.id R H)

variable (R H) in
private def comulLTensorAlgHom : H ⊗[R] H →ₐ[R] H ⊗[R] (H ⊗[R] H) :=
  Algebra.TensorProduct.map (AlgHom.id R H) (Bialgebra.comulAlgHom R H)

private lemma counitLeftAlgHom_apply (z : H ⊗[R] H) :
    counitLeftAlgHom R H z =
      (TensorProduct.lid R H).toLinearMap
        (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id z) := rfl

private lemma counitRightAlgHom_apply (z : H ⊗[R] H) :
    counitRightAlgHom R H z =
      (TensorProduct.rid R H).toLinearMap
        (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) z) := rfl

private lemma comulRTensorAlgHom_apply (z : H ⊗[R] H) :
    comulRTensorAlgHom R H z = (Coalgebra.comul (R := R)).rTensor H z := rfl

private lemma comulLTensorAlgHom_apply (z : H ⊗[R] H) :
    comulLTensorAlgHom R H z = (Coalgebra.comul (R := R)).lTensor H z := rfl

namespace TwistCocycle

variable (J : TwistCocycle R H)

/-- Left counit normalization for a bundled `TwistCocycle`. -/
theorem counit_left :
    (TensorProduct.lid R H).toLinearMap
      (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id J.val.val) = 1 :=
  IsDrinfeldTwist.counit_left

/-- Right counit normalization for a bundled `TwistCocycle`. -/
theorem counit_right :
    (TensorProduct.rid R H).toLinearMap
      (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) J.val.val) = 1 :=
  IsDrinfeldTwist.counit_right

/-- Twist $2$-cocycle equation for a bundled `TwistCocycle`. -/
theorem cocycle :
    Algebra.TensorProduct.assoc R R R H H H
        ((Coalgebra.comul (R := R)).rTensor H J.val.val * (J.val.val ⊗ₜ[R] (1 : H))) =
      (Coalgebra.comul (R := R)).lTensor H J.val.val * ((1 : H) ⊗ₜ[R] J.val.val) :=
  IsDrinfeldTwist.cocycle

/-- Left counit normalization for the inverse twist:
$(\varepsilon \otimes \mathrm{id})(J^{-1}) = 1$. -/
theorem counit_left_inv :
    (TensorProduct.lid R H).toLinearMap
      (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id J.val.inv) = 1 := by
  have h : counitLeftAlgHom R H J.val.val * counitLeftAlgHom R H J.val.inv = 1 := by
    rw [← map_mul, J.val.val_inv, map_one]
  simpa only [counitLeftAlgHom_apply, counit_left, one_mul] using h

/-- Right counit normalization for the inverse twist:
$(\mathrm{id} \otimes \varepsilon)(J^{-1}) = 1$. -/
theorem counit_right_inv :
    (TensorProduct.rid R H).toLinearMap
      (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) J.val.inv) = 1 := by
  have h : counitRightAlgHom R H J.val.val * counitRightAlgHom R H J.val.inv = 1 := by
    rw [← map_mul, J.val.val_inv, map_one]
  simpa only [counitRightAlgHom_apply, counit_right, one_mul] using h

/-- Inverse $2$-cocycle identity:
$(J^{-1} \otimes 1)(\Delta \otimes \mathrm{id})(J^{-1}) =
(1 \otimes J^{-1})(\mathrm{id} \otimes \Delta)(J^{-1})$
after reassociating into $H \otimes_R (H \otimes_R H)$. -/
theorem cocycle_inv :
    Algebra.TensorProduct.assoc R R R H H H
        ((J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H J.val.inv) =
      ((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H J.val.inv := by
  let L : H ⊗[R] (H ⊗[R] H) := Algebra.TensorProduct.assoc R R R H H H
    ((J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H J.val.inv)
  let M : H ⊗[R] (H ⊗[R] H) := Algebra.TensorProduct.assoc R R R H H H
    ((Coalgebra.comul (R := R)).rTensor H J.val.val * (J.val.val ⊗ₜ[R] (1 : H)))
  let Rhs : H ⊗[R] (H ⊗[R] H) :=
    ((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H J.val.inv
  have h_left : L * M = 1 := by
    dsimp only [L, M]
    rw [← map_mul]
    have hmul : ((J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H J.val.inv) *
        ((Coalgebra.comul (R := R)).rTensor H J.val.val * (J.val.val ⊗ₜ[R] (1 : H))) = 1 := by
      have h1 : (Coalgebra.comul (R := R)).rTensor H J.val.inv *
          (Coalgebra.comul (R := R)).rTensor H J.val.val = 1 := by
        rw [← comulRTensorAlgHom_apply, ← comulRTensorAlgHom_apply, ← map_mul, J.val.inv_val,
          map_one]
      have h2 : (J.val.inv ⊗ₜ[R] (1 : H)) * (J.val.val ⊗ₜ[R] (1 : H)) = 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, J.val.inv_val, mul_one,
          ← Algebra.TensorProduct.one_def]
      calc ((J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H J.val.inv) *
            ((Coalgebra.comul (R := R)).rTensor H J.val.val * (J.val.val ⊗ₜ[R] (1 : H)))
          = (J.val.inv ⊗ₜ[R] (1 : H)) *
              ((Coalgebra.comul (R := R)).rTensor H J.val.inv *
                (Coalgebra.comul (R := R)).rTensor H J.val.val) *
              (J.val.val ⊗ₜ[R] (1 : H)) := by simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one, h2]
    rw [hmul, map_one]
  have h_right : M * Rhs = 1 := by
    dsimp only [M, Rhs]
    rw [J.cocycle]
    have h1 : ((1 : H) ⊗ₜ[R] J.val.val) * ((1 : H) ⊗ₜ[R] J.val.inv) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, J.val.val_inv,
        ← Algebra.TensorProduct.one_def]
    have h2 : (Coalgebra.comul (R := R)).lTensor H J.val.val *
        (Coalgebra.comul (R := R)).lTensor H J.val.inv = 1 := by
      rw [← comulLTensorAlgHom_apply, ← comulLTensorAlgHom_apply, ← map_mul, J.val.val_inv,
        map_one]
    calc ((Coalgebra.comul (R := R)).lTensor H J.val.val * ((1 : H) ⊗ₜ[R] J.val.val)) *
          (((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H J.val.inv)
        = (Coalgebra.comul (R := R)).lTensor H J.val.val *
            (((1 : H) ⊗ₜ[R] J.val.val) * ((1 : H) ⊗ₜ[R] J.val.inv)) *
            (Coalgebra.comul (R := R)).lTensor H J.val.inv := by simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, h2]
  exact left_inv_eq_right_inv h_left h_right

end TwistCocycle

end DrinfeldTwistBasic

/-! ### 2. Antipode-twist unit $Q_J$ and the five AEGN identities -/

section AntipodeTwist

variable (R H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- Basis-free contraction $H \otimes_R H \to_R H$ sending $a \otimes b \mapsto S(a) b$. -/
def twistQMap : H ⊗[R] H →ₗ[R] H :=
  LinearMap.mul' R H ∘ₗ (antipode R).rTensor H

/-- Basis-free contraction $H \otimes_R H \to_R H$ sending $a \otimes b \mapsto a S(b)$. -/
def twistQInvMap : H ⊗[R] H →ₗ[R] H :=
  LinearMap.mul' R H ∘ₗ (antipode R).lTensor H

variable {R H}

/-- Equational unfolding of `HopfAlgebra.twistQMap`. -/
theorem twistQMap_def : twistQMap R H = LinearMap.mul' R H ∘ₗ (antipode R).rTensor H := rfl

/-- Pure-tensor action of `HopfAlgebra.twistQMap`: $a \otimes b \mapsto S(a) b$. -/
@[simp, grind =] theorem twistQMap_tmul (a b : H) :
    twistQMap R H (a ⊗ₜ[R] b) = antipode R a * b := rfl

/-- Equational unfolding of `HopfAlgebra.twistQInvMap`. -/
theorem twistQInvMap_def : twistQInvMap R H = LinearMap.mul' R H ∘ₗ (antipode R).lTensor H := rfl

/-- Pure-tensor action of `HopfAlgebra.twistQInvMap`: $a \otimes b \mapsto a S(b)$. -/
@[simp, grind =] theorem twistQInvMap_tmul (a b : H) :
    twistQInvMap R H (a ⊗ₜ[R] b) = a * antipode R b := rfl

namespace TwistCocycle

variable (J : TwistCocycle R H)

/-- The antipode-twist element $Q_J = S(J^{(1)}) J^{(2)} \in H$ associated to a Drinfeld twist. -/
def qElem : H := twistQMap R H J.val.val

/-- The inverse antipode-twist element $Q_J^{-1} = J^{-(1)} S(J^{-(2)}) \in H$. -/
def qInvElem : H := twistQInvMap R H J.val.inv

/-- Equational unfolding of `TwistCocycle.qElem`. -/
theorem qElem_def : J.qElem = twistQMap R H J.val.val := rfl

/-- Equational unfolding of `TwistCocycle.qInvElem`. -/
theorem qInvElem_def : J.qInvElem = twistQInvMap R H J.val.inv := rfl

/-- On the trivial twist $1 \otimes 1$, `qElem` evaluates to $1$. -/
@[simp, grind =] theorem qElem_trivial : (TwistCocycle.trivial R H).qElem = 1 := by
  change twistQMap R H (1 ⊗ₜ[R] 1) = 1
  simp

/-- On the trivial twist $1 \otimes 1$, `qInvElem` evaluates to $1$. -/
@[simp, grind =] theorem qInvElem_trivial : (TwistCocycle.trivial R H).qInvElem = 1 := by
  change twistQInvMap R H (1 ⊗ₜ[R] 1) = 1
  simp

private lemma counit_twistQMap (z : H ⊗[R] H) :
    Coalgebra.counit (R := R) (twistQMap R H z) =
      Coalgebra.counit (R := R)
        ((TensorProduct.lid R H).toLinearMap
          (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id z)) :=
  TensorProduct.inductionOn z
    (fun a b ↦ by simp [smul_eq_mul])
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])

private lemma counit_twistQInvMap (z : H ⊗[R] H) :
    Coalgebra.counit (R := R) (twistQInvMap R H z) =
      Coalgebra.counit (R := R)
        ((TensorProduct.rid R H).toLinearMap
          (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) z)) :=
  TensorProduct.inductionOn z
    (fun a b ↦ by simp [smul_eq_mul, mul_comm])
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])

/-- Counitality of $Q_J$: $\varepsilon(Q_J) = 1$. -/
@[simp] theorem counit_qElem : Coalgebra.counit (R := R) J.qElem = 1 := by
  rw [qElem_def, counit_twistQMap, J.counit_left, Bialgebra.counit_one]

/-- Counitality of $Q_J^{-1}$: $\varepsilon(Q_J^{-1}) = 1$. -/
@[simp] theorem counit_qInvElem : Coalgebra.counit (R := R) J.qInvElem = 1 := by
  rw [qInvElem_def, counit_twistQInvMap, J.counit_right_inv, Bialgebra.counit_one]

private lemma rTensor_contract {M : Type*} [AddCommMonoid M] [Module R M]
    (Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] M) (ψ : H ⊗[R] H →ₗ[R] H) (τ : H → H → M)
    (hadd : ∀ u₁ u₂ b, τ (u₁ + u₂) b = τ u₁ b + τ u₂ b)
    (htmul : ∀ p q b, Φ (p ⊗ₜ[R] (q ⊗ₜ[R] b)) = τ (ψ (p ⊗ₜ[R] q)) b) (a b : H) :
    Φ (Algebra.TensorProduct.assoc R R R H H H (Coalgebra.comul (R := R) a ⊗ₜ[R] b)) =
      τ (ψ (Coalgebra.comul (R := R) a)) b :=
  TensorProduct.inductionOn (Coalgebra.comul (R := R) a) (fun p q ↦ htmul p q b)
    (fun _ _ hx hy ↦ by simp only [add_tmul, map_add, hadd, hx, hy])

private lemma lTensor_contract {M : Type*} [AddCommMonoid M] [Module R M]
    (Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] M) (ψ : H ⊗[R] H →ₗ[R] H) (τ : H → H → M)
    (hadd : ∀ a v₁ v₂, τ a (v₁ + v₂) = τ a v₁ + τ a v₂)
    (htmul : ∀ a p q, Φ (a ⊗ₜ[R] (p ⊗ₜ[R] q)) = τ a (ψ (p ⊗ₜ[R] q))) (a b : H) :
    Φ (a ⊗ₜ[R] Coalgebra.comul (R := R) b) = τ a (ψ (Coalgebra.comul (R := R) b)) :=
  TensorProduct.inductionOn (Coalgebra.comul (R := R) b) (fun p q ↦ htmul a p q)
    (fun _ _ hx hy ↦ by simp only [tmul_add, map_add, hadd, hx, hy])

private lemma assoc_rTensor_isolate :
    Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H J.val.val) =
      ((Coalgebra.comul (R := R)).lTensor H J.val.val * ((1 : H) ⊗ₜ[R] J.val.val)) *
        include12 H J.val.inv := by
  have hi : Algebra.TensorProduct.assoc R R R H H H (J.val.val ⊗ₜ[R] (1 : H)) =
      include12 H J.val.val := rfl
  have hmul : include12 H J.val.val *
      include12 H J.val.inv = (1 : H ⊗[R] (H ⊗[R] H)) := by
    rw [← map_mul, J.val.val_inv, map_one]
  calc Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H J.val.val)
      = Algebra.TensorProduct.assoc R R R H H H
          ((Coalgebra.comul (R := R)).rTensor H J.val.val * (J.val.val ⊗ₜ[R] (1 : H))) *
          include12 H J.val.inv := by
        rw [map_mul, hi, mul_assoc, hmul, mul_one]
    _ = ((Coalgebra.comul (R := R)).lTensor H J.val.val * ((1 : H) ⊗ₜ[R] J.val.val)) *
          include12 H J.val.inv := by
        rw [J.cocycle]

private lemma assoc_rTensor_inv_isolate :
    Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H J.val.inv) =
      include12 H J.val.val *
        (((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H J.val.inv) := by
  have hi : Algebra.TensorProduct.assoc R R R H H H (J.val.inv ⊗ₜ[R] (1 : H)) =
      include12 H J.val.inv := rfl
  have hmul : include12 H J.val.val *
      include12 H J.val.inv = (1 : H ⊗[R] (H ⊗[R] H)) := by
    rw [← map_mul, J.val.val_inv, map_one]
  calc Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H J.val.inv)
      = include12 H J.val.val *
          Algebra.TensorProduct.assoc R R R H H H
            ((J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H J.val.inv) := by
        rw [map_mul, hi, ← mul_assoc, hmul, one_mul]
    _ = include12 H J.val.val *
          (((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H J.val.inv) := by
        rw [J.cocycle_inv]

private lemma tmul_mul_one_tmul (a : H) (z w : H ⊗[R] H) :
    (a ⊗ₜ[R] z) * ((1 : H) ⊗ₜ[R] w) = (LinearMap.mulRight R w).lTensor H (a ⊗ₜ[R] z) :=
  TensorProduct.inductionOn z (fun z₁ z₂ ↦ by
      simp [Algebra.TensorProduct.tmul_mul_tmul, mul_one])
    fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, map_add, h₁, h₂]

private lemma one_tmul_mul_tmul (w : H ⊗[R] H) (a : H) (z : H ⊗[R] H) :
    ((1 : H) ⊗ₜ[R] w) * (a ⊗ₜ[R] z) = (LinearMap.mulLeft R w).lTensor H (a ⊗ₜ[R] z) :=
  TensorProduct.inductionOn z (fun z₁ z₂ ↦ by
      simp [Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, h₁, h₂]

private lemma tmul_one_mul_rTensor_tmul (w z : H ⊗[R] H) (b : H) :
    (w ⊗ₜ[R] (1 : H)) * (z ⊗ₜ[R] b) = (LinearMap.mulLeft R w).rTensor H (z ⊗ₜ[R] b) :=
  TensorProduct.inductionOn z (fun z₁ z₂ ↦ by
      simp [Algebra.TensorProduct.tmul_mul_tmul, one_mul])
    fun _ _ h₁ h₂ ↦ by simp only [add_tmul, mul_add, map_add, h₁, h₂]

/-- First AEGN identity:
$J^{(1)}_{(1)} \otimes S(J^{(1)}_{(2)}) J^{(2)} = J^{-(1)} \otimes S(J^{-(2)}) Q_J$. -/
theorem comul_left_antipode_mul_eq :
    ((twistQMap R H).lTensor H) (Algebra.TensorProduct.assoc R R R H H H
        ((Coalgebra.comul (R := R)).rTensor H J.val.val)) =
      (antipode R).lTensor H J.val.inv * ((1 : H) ⊗ₜ[R] J.qElem) := by
  let Ψ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := (twistQMap R H).lTensor H
  have hrmul_tmul : ∀ (u : H ⊗[R] (H ⊗[R] H)) (a b : H),
      Ψ (u * include12 H (a ⊗ₜ[R] b)) =
        ((1 : H) ⊗ₜ[R] antipode R b) * Ψ u * (a ⊗ₜ[R] (1 : H)) := by
    intro u a b
    refine TensorProduct.inductionOn u (fun p uv ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, mul_add, map_add, h₁, h₂]
    refine TensorProduct.inductionOn uv (fun q r ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, mul_add, map_add, h₁, h₂]
    simp only [Ψ, include12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, LinearMap.lTensor_tmul, twistQMap_tmul, antipode_mul_antidistrib,
      mul_assoc]
  have hrmul_one : ∀ (u : H ⊗[R] (H ⊗[R] H)) (q₀ : H),
      Ψ u = (1 : H) ⊗ₜ[R] q₀ →
        ∀ w : H ⊗[R] H,
          Ψ (u * include12 H w) =
            (antipode R).lTensor H w * ((1 : H) ⊗ₜ[R] q₀) := by
    intro u q₀ hu w
    refine TensorProduct.inductionOn w (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_mul, h₁, h₂]
    rw [hrmul_tmul, hu]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, one_mul, mul_one]
  have hleft_comul : ∀ w₁ w₂ : H ⊗[R] H,
      Ψ ((Coalgebra.comul (R := R)).lTensor H w₁ * ((1 : H) ⊗ₜ[R] w₂)) =
        (TensorProduct.rid R H).toLinearMap
          (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) w₁) ⊗ₜ[R]
          twistQMap R H w₂ := by
    intro w₁ w₂
    refine TensorProduct.inductionOn w₂ (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, h₁, h₂]
    refine TensorProduct.inductionOn w₁ (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, add_tmul, h₁, h₂]
    change Ψ ((a ⊗ₜ[R] Coalgebra.comul (R := R) b) * ((1 : H) ⊗ₜ[R] (c ⊗ₜ[R] d))) = _
    rw [tmul_mul_one_tmul]
    let Φ' : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
      Ψ ∘ₗ (LinearMap.mulRight R (c ⊗ₜ[R] d)).lTensor H
    have hΦ' : Φ' (a ⊗ₜ[R] Coalgebra.comul (R := R) b) =
        (Coalgebra.counit (R := R) b • a) ⊗ₜ[R] twistQMap R H (c ⊗ₜ[R] d) := by
      rw [lTensor_contract Φ' (LinearMap.mul' R H ∘ₗ (antipode R).rTensor H)
        (fun x y ↦ x ⊗ₜ[R] (antipode R c * (y * d)))
        (fun _ _ _ ↦ by rw [add_mul, mul_add, tmul_add]) (fun x p q ↦ by
          simp only [Φ', Ψ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
            LinearMap.mulRight_apply, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
            twistQMap_tmul, antipode_mul_antidistrib, mul_assoc])]
      rw [LinearMap.comp_apply, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_smul_comm, tmul_smul, smul_tmul']
      rfl
    simpa only [Φ', LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] using hΦ'
  have hu : Ψ ((Coalgebra.comul (R := R)).lTensor H J.val.val * ((1 : H) ⊗ₜ[R] J.val.val)) =
      (1 : H) ⊗ₜ[R] J.qElem := by
    rw [hleft_comul, J.counit_right, ← qElem_def]
  have hmain := congrArg Ψ J.assoc_rTensor_isolate
  change Ψ (Algebra.TensorProduct.assoc R R R H H H
      ((Coalgebra.comul (R := R)).rTensor H J.val.val)) =
    Ψ (((Coalgebra.comul (R := R)).lTensor H J.val.val * ((1 : H) ⊗ₜ[R] J.val.val)) *
      include12 H J.val.inv) at hmain
  rw [hrmul_one _ J.qElem hu J.val.inv] at hmain
  exact hmain

/-- Second AEGN identity:
$J^{-(1)}_{(1)} \otimes J^{-(1)}_{(2)} S(J^{-(2)}) = J^{(1)} \otimes J^{(2)} Q_J^{-1}$. -/
theorem comul_left_mul_antipode_inv_eq :
    ((twistQInvMap R H).lTensor H) (Algebra.TensorProduct.assoc R R R H H H
        ((Coalgebra.comul (R := R)).rTensor H J.val.inv)) =
      J.val.val * ((1 : H) ⊗ₜ[R] J.qInvElem) := by
  let Ψ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H := (twistQInvMap R H).lTensor H
  have hleft_mul : ∀ w u : H ⊗[R] (H ⊗[R] H),
      w = include12 H J.val.val →
        Ψ (w * u) = J.val.val * Ψ u := by
    intro w u hw; subst hw
    refine TensorProduct.inductionOn u (fun p uv ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]
    refine TensorProduct.inductionOn uv (fun q r ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, h₁, h₂]
    refine TensorProduct.inductionOn J.val.val (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂]
    simp only [Ψ, include12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, LinearMap.lTensor_tmul, twistQInvMap_tmul, mul_assoc]
  have hright_comul : ∀ w₁ w₂ : H ⊗[R] H,
      Ψ (((1 : H) ⊗ₜ[R] w₂) * (Coalgebra.comul (R := R)).lTensor H w₁) =
        (TensorProduct.rid R H).toLinearMap
          (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)) w₁) ⊗ₜ[R]
          twistQInvMap R H w₂ := by
    intro w₁ w₂
    refine TensorProduct.inductionOn w₂ (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, map_add, h₁, h₂]
    refine TensorProduct.inductionOn w₁ (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_tmul, h₁, h₂]
    change Ψ (((1 : H) ⊗ₜ[R] (c ⊗ₜ[R] d)) * (a ⊗ₜ[R] Coalgebra.comul (R := R) b)) = _
    rw [one_tmul_mul_tmul]
    let Φ' : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
      Ψ ∘ₗ (LinearMap.mulLeft R (c ⊗ₜ[R] d)).lTensor H
    have hΦ' : Φ' (a ⊗ₜ[R] Coalgebra.comul (R := R) b) =
        (Coalgebra.counit (R := R) b • a) ⊗ₜ[R] twistQInvMap R H (c ⊗ₜ[R] d) := by
      rw [lTensor_contract Φ' (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H)
        (fun x y ↦ x ⊗ₜ[R] (c * (y * antipode R d)))
        (fun _ _ _ ↦ by rw [add_mul, mul_add, tmul_add]) (fun x p q ↦ by
          simp only [Φ', Ψ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
            LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul, twistQInvMap_tmul,
            antipode_mul_antidistrib, mul_assoc])]
      rw [LinearMap.comp_apply, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_smul_comm, tmul_smul, smul_tmul']
      rfl
    simpa only [Φ', LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul] using hΦ'
  have hmain := congrArg Ψ J.assoc_rTensor_inv_isolate
  change Ψ (Algebra.TensorProduct.assoc R R R H H H
      ((Coalgebra.comul (R := R)).rTensor H J.val.inv)) =
    Ψ (include12 H J.val.val *
      (((1 : H) ⊗ₜ[R] J.val.inv) * (Coalgebra.comul (R := R)).lTensor H J.val.inv)) at hmain
  rw [hleft_mul _ _ rfl, hright_comul, J.counit_right_inv, ← qInvElem_def] at hmain
  exact hmain

/-- Left inverse identity $Q_J^{-1} Q_J = 1$. -/
@[simp] theorem qInvElem_mul_qElem : J.qInvElem * J.qElem = 1 := by
  have hlhs (z : H ⊗[R] H) :
      LinearMap.mul' R H (((twistQMap R H).lTensor H)
          (Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H z))) =
        (TensorProduct.lid R H).toLinearMap
          (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id z) := by
    refine TensorProduct.inductionOn z (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
    let Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H := LinearMap.mul' R H ∘ₗ (twistQMap R H).lTensor H
    have hΦ : Φ (Algebra.TensorProduct.assoc R R R H H H (Coalgebra.comul (R := R) a ⊗ₜ[R] b)) =
        Coalgebra.counit (R := R) a • b := by
      rw [rTensor_contract Φ (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) (fun x y ↦ x * y)
        (fun _ _ _ ↦ add_mul _ _ _) (fun p q y ↦ by
          simp only [Φ, LinearMap.comp_apply, LinearMap.lTensor_tmul, twistQMap_tmul,
            LinearMap.mul'_apply, mul_assoc])]
      rw [LinearMap.comp_apply, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
    simpa only [Φ, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul] using hΦ
  have hrhs (z : H ⊗[R] H) :
      LinearMap.mul' R H ((antipode R).lTensor H z * ((1 : H) ⊗ₜ[R] J.qElem)) =
        twistQInvMap R H z * J.qElem :=
    TensorProduct.inductionOn z
      (fun a b ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂]
  have h := congrArg (LinearMap.mul' R H) J.comul_left_antipode_mul_eq
  rw [hlhs, J.counit_left, hrhs, ← qInvElem_def] at h
  exact h.symm

/-- Right inverse identity $Q_J Q_J^{-1} = 1$. -/
@[simp] theorem qElem_mul_qInvElem : J.qElem * J.qInvElem = 1 := by
  have hlhs (z : H ⊗[R] H) :
      twistQMap R H (((twistQInvMap R H).lTensor H)
          (Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H z))) =
        antipode R ((TensorProduct.lid R H).toLinearMap
          (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id z)) := by
    refine TensorProduct.inductionOn z (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
    let Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H := twistQMap R H ∘ₗ (twistQInvMap R H).lTensor H
    have hΦ : Φ (Algebra.TensorProduct.assoc R R R H H H (Coalgebra.comul (R := R) a ⊗ₜ[R] b)) =
        antipode R (Coalgebra.counit (R := R) a • b) := by
      rw [rTensor_contract Φ (LinearMap.mul' R H ∘ₗ (antipode R).rTensor H)
        (fun x y ↦ x * antipode R y)
        (fun _ _ _ ↦ add_mul _ _ _) (fun p q y ↦ by
          simp only [Φ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
            LinearMap.mul'_apply, twistQInvMap_tmul, twistQMap_tmul, mul_assoc])]
      rw [LinearMap.comp_apply, mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul]
    simpa only [Φ, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul] using hΦ
  have hrhs (z : H ⊗[R] H) :
      twistQMap R H (z * ((1 : H) ⊗ₜ[R] J.qInvElem)) =
        twistQMap R H z * J.qInvElem :=
    TensorProduct.inductionOn z
      (fun a b ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc])
      fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂]
  have h := congrArg (twistQMap R H) J.comul_left_mul_antipode_inv_eq
  rw [hlhs, J.counit_left_inv, antipode_one, hrhs, ← qElem_def] at h
  exact h.symm

/-- The antipode-twist element $Q_J$ packaged as a unit `J.qUnit : Hˣ` with inverse `J.qInvElem`. -/
def qUnit : Hˣ := ⟨J.qElem, J.qInvElem, J.qElem_mul_qInvElem, J.qInvElem_mul_qElem⟩

/-- Definitional unfolding of `TwistCocycle.qUnit`. -/
theorem qUnit_def :
    J.qUnit = ⟨J.qElem, J.qInvElem, J.qElem_mul_qInvElem, J.qInvElem_mul_qElem⟩ :=
  rfl

/-- Underlying value of `TwistCocycle.qUnit`. -/
@[simp, grind =] theorem val_qUnit : (J.qUnit : H) = J.qElem := rfl

/-- Underlying value of `(TwistCocycle.qUnit)⁻¹`. -/
@[simp, grind =] theorem val_inv_qUnit : (↑J.qUnit⁻¹ : H) = J.qInvElem := rfl

variable (R H) in
private def antipodeSwapMap : H ⊗[R] H →ₗ[R] H ⊗[R] H :=
  TensorProduct.map (antipode R) (antipode R) ∘ₗ (TensorProduct.comm R H H).toLinearMap

private lemma antipodeSwapMap_apply (z : H ⊗[R] H) :
    antipodeSwapMap R H z =
      TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H z) := rfl

private lemma antipodeSwapMap_mul (u v : H ⊗[R] H) :
    antipodeSwapMap R H (u * v) = antipodeSwapMap R H v * antipodeSwapMap R H u :=
  TensorProduct.inductionOn u (fun a₁ b₁ ↦ TensorProduct.inductionOn v (fun a₂ b₂ ↦ by
      simp [antipodeSwapMap, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib])
    fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, add_mul, h₁, h₂])
    fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, mul_add, h₁, h₂]

private lemma antipodeSwapMap_one : antipodeSwapMap R H 1 = 1 := by
  change TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H (1 ⊗ₜ[R] 1)) =
    1 ⊗ₜ[R] 1
  simp

private lemma antipodeSwapMap_inv_mul_self :
    antipodeSwapMap R H J.val.inv * antipodeSwapMap R H J.val.val = 1 := by
  rw [← antipodeSwapMap_mul, J.val.val_inv, antipodeSwapMap_one]

/-- Third AEGN identity:
$(1 \otimes Q_J^{-1}) (S \otimes S)(\tau(J)) =
\sum (1 \otimes S(J^{-(2)})_{(1)}) (J^{-(1)} \otimes S(J^{-(2)})_{(2)})$. -/
theorem qInvElem_comm_antipode_eq :
    ((1 : H) ⊗ₜ[R] J.qInvElem) *
        TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H J.val.val) =
      (LinearMap.mul' R (H ⊗[R] H) ∘ₗ
        TensorProduct.map (TensorProduct.mk R H H 1) (Coalgebra.comul ∘ₗ antipode R))
          J.val.inv := by
  let Ψ : (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
    TensorProduct.map (antipode R) (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H) ∘ₗ
      (TensorProduct.comm R (H ⊗[R] H) H).toLinearMap
  have hΨ : ∀ x y z : H, Ψ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = antipode R z ⊗ₜ[R] (x * antipode R y) := by
    intro x y z; rfl
  let Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
    Ψ ∘ₗ (Algebra.TensorProduct.assoc R R R H H H).symm.toLinearMap
  have hΦ : ∀ x y z : H, Φ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = antipode R z ⊗ₜ[R] (x * antipode R y) := by
    intro x y z; rfl
  have hL : ∀ w₁ w₂ : H ⊗[R] H,
      Ψ ((w₂ ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H w₁) =
        antipode R ((TensorProduct.lid R H).toLinearMap
          (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id w₁)) ⊗ₜ[R]
          twistQInvMap R H w₂ := by
    intro w₁ w₂
    refine TensorProduct.inductionOn w₂ (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [add_tmul, add_mul, map_add, tmul_add, h₁, h₂]
    refine TensorProduct.inductionOn w₁ (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_tmul, h₁, h₂]
    change Ψ (((c ⊗ₜ[R] d) ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R) a ⊗ₜ[R] b)) = _
    rw [tmul_one_mul_rTensor_tmul]
    let Θ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
      Ψ ∘ₗ (LinearMap.mulLeft R (c ⊗ₜ[R] d)).rTensor H ∘ₗ
        (Algebra.TensorProduct.assoc R R R H H H).symm.toLinearMap
    have hΘ : Θ (Algebra.TensorProduct.assoc R R R H H H
          (Coalgebra.comul (R := R) a ⊗ₜ[R] b)) =
        antipode R (Coalgebra.counit (R := R) a • b) ⊗ₜ[R] twistQInvMap R H (c ⊗ₜ[R] d) := by
      rw [rTensor_contract Θ (LinearMap.mul' R H ∘ₗ (antipode R).lTensor H)
        (fun u v ↦ antipode R v ⊗ₜ[R] (c * (u * antipode R d)))
        (fun _ _ _ ↦ by rw [add_mul, mul_add, tmul_add]) (fun p q v ↦ by
          simp only [Θ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
            Algebra.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
            LinearMap.mulLeft_apply, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul, hΨ,
            antipode_mul_antidistrib, mul_assoc])]
      rw [LinearMap.comp_apply, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_smul_comm, tmul_smul, smul_tmul', ← map_smul]
      rfl
    simpa only [Θ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul]
      using hΘ
  have hR : ∀ w₁ w₂ : H ⊗[R] H,
      Φ (((1 : H) ⊗ₜ[R] w₂) * (Coalgebra.comul (R := R)).lTensor H w₁) =
        (LinearMap.mul' R (H ⊗[R] H) ∘ₗ
          TensorProduct.map (TensorProduct.mk R H H 1) (Coalgebra.comul ∘ₗ antipode R)) w₁ *
          antipodeSwapMap R H w₂ := by
    intro w₁ w₂
    refine TensorProduct.inductionOn w₂ (fun e f ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, map_add, mul_add, h₁, h₂]
    refine TensorProduct.inductionOn w₁ (fun c d ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_mul, h₁, h₂]
    change Φ (((1 : H) ⊗ₜ[R] (e ⊗ₜ[R] f)) * (c ⊗ₜ[R] Coalgebra.comul (R := R) d)) = _
    rw [one_tmul_mul_tmul]
    have hLmul : ∀ z : H ⊗[R] H,
        Φ ((LinearMap.mulLeft R (e ⊗ₜ[R] f)).lTensor H (c ⊗ₜ[R] z)) =
          (((1 : H) ⊗ₜ[R] c) * TensorProduct.map (antipode R) (antipode R)
            (TensorProduct.comm R H H z)) * antipodeSwapMap R H (e ⊗ₜ[R] f) := by
      intro z
      refine TensorProduct.inductionOn z (fun d₁ d₂ ↦ ?_)
        fun _ _ h₁ h₂ ↦ by simp only [tmul_add, map_add, mul_add, add_mul, h₁, h₂]
      simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
        Algebra.TensorProduct.tmul_mul_tmul, hΦ, antipode_mul_antidistrib,
        TensorProduct.comm_tmul, TensorProduct.map_tmul, one_mul, antipodeSwapMap_apply,
        mul_assoc]
    rw [hLmul (Coalgebra.comul (R := R) d), ← TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
    rfl
  have hc := congrArg Φ J.cocycle_inv
  have hLval : Φ (Algebra.TensorProduct.assoc R R R H H H
      ((J.val.inv ⊗ₜ[R] (1 : H)) * (Coalgebra.comul (R := R)).rTensor H J.val.inv)) =
      (1 : H) ⊗ₜ[R] J.qInvElem := by
    dsimp only [Φ]
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply, hL,
      J.counit_left_inv, antipode_one, ← qInvElem_def]
  rw [hLval, hR] at hc
  calc ((1 : H) ⊗ₜ[R] J.qInvElem) *
        TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H J.val.val)
      = (((LinearMap.mul' R (H ⊗[R] H) ∘ₗ
          TensorProduct.map (TensorProduct.mk R H H 1) (Coalgebra.comul ∘ₗ antipode R))
            J.val.inv * antipodeSwapMap R H J.val.inv) * antipodeSwapMap R H J.val.val) := by
        rw [hc]; rfl
    _ = (LinearMap.mul' R (H ⊗[R] H) ∘ₗ
          TensorProduct.map (TensorProduct.mk R H H 1) (Coalgebra.comul ∘ₗ antipode R))
            J.val.inv := by
        rw [mul_assoc, J.antipodeSwapMap_inv_mul_self, mul_one]

/-- Fourth AEGN identity:
$\Delta(Q_J^{-1}) = J (Q_J^{-1} \otimes Q_J^{-1}) (S \otimes S)(\tau(J))$. -/
theorem comul_qInvElem :
    Coalgebra.comul (R := R) J.qInvElem =
      J.val.val * (J.qInvElem ⊗ₜ[R] J.qInvElem) *
        TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H J.val.val) := by
  let tcMap : H ⊗[R] H →ₗ[R] H ⊗[R] H :=
    LinearMap.mul' R (H ⊗[R] H) ∘ₗ
      TensorProduct.map (TensorProduct.mk R H H 1) (Coalgebra.comul ∘ₗ antipode R)
  let Φ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
    LinearMap.mul' R (H ⊗[R] H) ∘ₗ TensorProduct.map LinearMap.id (Coalgebra.comul ∘ₗ antipode R) ∘ₗ
      (Algebra.TensorProduct.assoc R R R H H H).symm.toLinearMap
  have hΦ : ∀ a b c : H, Φ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) =
      (a ⊗ₜ[R] b) * Coalgebra.comul (R := R) (antipode R c) := by
    intro a b c; rfl
  have hΦ_assoc : ∀ (z : H ⊗[R] H) (b : H),
      Φ (Algebra.TensorProduct.assoc R R R H H H (z ⊗ₜ[R] b)) =
        z * Coalgebra.comul (R := R) (antipode R b) := by
    intro z b
    refine TensorProduct.inductionOn z (fun a₁ a₂ ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [add_tmul, map_add, add_mul, h₁, h₂]
    simp only [Algebra.TensorProduct.assoc_tmul, hΦ]
  have hLHS : ∀ z : H ⊗[R] H,
      Φ (Algebra.TensorProduct.assoc R R R H H H ((Coalgebra.comul (R := R)).rTensor H z)) =
        Coalgebra.comul (R := R) (twistQInvMap R H z) := by
    intro z
    refine TensorProduct.inductionOn z (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]
    rw [LinearMap.rTensor_tmul, hΦ_assoc, twistQInvMap_tmul, Bialgebra.comul_mul]
  have hmul12 : ∀ (w : H ⊗[R] H) (u : H ⊗[R] (H ⊗[R] H)),
      Φ (include12 H w * u) = w * Φ u := by
    intro w u
    refine TensorProduct.inductionOn w (fun p q ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, add_mul, h₁, h₂]
    refine TensorProduct.inductionOn u (fun a bc ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]
    refine TensorProduct.inductionOn bc (fun b c ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, h₁, h₂]
    rw [include12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hΦ, hΦ, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul]
  have hmid : ∀ w₁ w₂ : H ⊗[R] H,
      Φ (((1 : H) ⊗ₜ[R] w₂) * (Coalgebra.comul (R := R)).lTensor H w₁) =
        (twistQInvMap R H w₁ ⊗ₜ[R] (1 : H)) * tcMap w₂ := by
    intro w₁ w₂
    refine TensorProduct.inductionOn w₂ (fun x y ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [tmul_add, add_mul, map_add, mul_add, h₁, h₂]
    refine TensorProduct.inductionOn w₁ (fun a b ↦ ?_)
      fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_tmul, add_mul, h₁, h₂]
    let M : (H ⊗[R] H) ⊗[R] H →ₗ[R] H ⊗[R] H :=
      TensorProduct.map (LinearMap.mulLeft R a ∘ₗ antipode R)
        (LinearMap.mulLeft R x ∘ₗ twistQInvMap R H) ∘ₗ
        (TensorProduct.comm R (H ⊗[R] H) H).toLinearMap
    let M₁ : H ⊗[R] (H ⊗[R] H) →ₗ[R] H ⊗[R] H :=
      M ∘ₗ (Algebra.TensorProduct.assoc R R R H H H).symm.toLinearMap
    have hM₁_eq : ∀ z : H ⊗[R] H,
        M₁ (Algebra.TensorProduct.assoc R R R H H H
            ((Coalgebra.comul (R := R)).rTensor H z)) =
          (a * antipode R ((TensorProduct.lid R H).toLinearMap
            (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id z))) ⊗ₜ[R] x := by
      intro z
      refine TensorProduct.inductionOn z (fun u v ↦ ?_)
        fun _ _ h₁ h₂ ↦ by simp only [map_add, mul_add, add_tmul, h₁, h₂]
      rw [LinearMap.rTensor_tmul, rTensor_contract M₁ (twistQInvMap R H)
        (fun w t ↦ (a * antipode R t) ⊗ₜ[R] (x * w))
        (fun _ _ _ ↦ by rw [mul_add, tmul_add]) (fun p q t ↦ by
          simp only [M₁, M, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
            Algebra.TensorProduct.assoc_symm_tmul, LinearEquiv.coe_toLinearMap,
                TensorProduct.comm_tmul,
            TensorProduct.map_tmul, LinearMap.mulLeft_apply])]
      rw [twistQInvMap_def, LinearMap.comp_apply, mul_antipode_lTensor_comul_apply,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, tmul_smul, smul_tmul',
        ← mul_smul_comm, ← map_smul]
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul]
    have hM_coassoc : M₁ ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) b)) =
        (a * antipode R b) ⊗ₜ[R] x := by
      have hca : (Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) b) =
          Algebra.TensorProduct.assoc R R R H H H
            ((Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) b)) :=
        (Coalgebra.coassoc_apply b).symm
      rw [hca, hM₁_eq]
      change (a * antipode R ((TensorProduct.lid R H).toLinearMap
        ((Coalgebra.counit (R := R)).rTensor H (Coalgebra.comul (R := R) b)))) ⊗ₜ[R] x = _
      rw [Coalgebra.rTensor_counit_comul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
          one_smul]
    have hG : ∀ z : H ⊗[R] H,
        Φ (((1 : H) ⊗ₜ[R] (x ⊗ₜ[R] y)) * (a ⊗ₜ[R] z)) =
          M₁ ((Coalgebra.comul (R := R)).lTensor H z) *
            Coalgebra.comul (R := R) (antipode R y) := by
      intro z
      refine TensorProduct.inductionOn z (fun b₁ b₂ ↦ ?_)
        fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, add_mul, h₁, h₂]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.tmul_mul_tmul, hΦ,
        antipode_mul_antidistrib, Bialgebra.comul_mul, ← mul_assoc]
      congr 1
      rw [LinearMap.lTensor_tmul, TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply]
      refine TensorProduct.inductionOn (Coalgebra.comul (R := R) b₂) (fun c d ↦ ?_)
        fun _ _ h₁ h₂ ↦ by simp only [tmul_add, mul_add, map_add, h₁, h₂]
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, M₁, M, LinearMap.comp_apply,
        AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.assoc_symm_tmul,
            LinearEquiv.coe_toLinearMap,
        LinearMap.mulLeft_apply, twistQInvMap_tmul, mul_assoc]
    change Φ (((1 : H) ⊗ₜ[R] (x ⊗ₜ[R] y)) * (a ⊗ₜ[R] Coalgebra.comul (R := R) b)) =
      (twistQInvMap R H (a ⊗ₜ[R] b) ⊗ₜ[R] (1 : H)) * tcMap (x ⊗ₜ[R] y)
    rw [hG, hM_coassoc]
    change ((a * antipode R b) ⊗ₜ[R] x) * Coalgebra.comul (R := R) (antipode R y) =
      ((a * antipode R b) ⊗ₜ[R] (1 : H)) *
        (((1 : H) ⊗ₜ[R] x) * Coalgebra.comul (R := R) (antipode R y))
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hmain := congrArg Φ J.assoc_rTensor_inv_isolate
  rw [hLHS, ← qInvElem_def, hmul12, hmid, ← qInvElem_def] at hmain
  have htc : tcMap J.val.inv =
      ((1 : H) ⊗ₜ[R] J.qInvElem) * antipodeSwapMap R H J.val.val :=
    J.qInvElem_comm_antipode_eq.symm
  rw [htc] at hmain
  calc Coalgebra.comul (R := R) J.qInvElem
      = J.val.val * (((J.qInvElem ⊗ₜ[R] (1 : H)) * ((1 : H) ⊗ₜ[R] J.qInvElem)) *
          antipodeSwapMap R H J.val.val) := by
        rw [hmain, mul_assoc]
    _ = J.val.val * (J.qInvElem ⊗ₜ[R] J.qInvElem) *
          TensorProduct.map (antipode R) (antipode R)
            (TensorProduct.comm R H H J.val.val) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← mul_assoc,
          antipodeSwapMap_apply]

/-- Fifth AEGN identity:
$\Delta(Q_J) = (S \otimes S)(\tau(J^{-1})) (Q_J \otimes Q_J) J^{-1}$. -/
theorem comul_qElem :
    Coalgebra.comul (R := R) J.qElem =
      TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H J.val.inv) *
        (J.qElem ⊗ₜ[R] J.qElem) * J.val.inv := by
  let L : H ⊗[R] H :=
    TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R H H J.val.inv) *
      (J.qElem ⊗ₜ[R] J.qElem) * J.val.inv
  let Rhs : H ⊗[R] H := Coalgebra.comul (R := R) J.qInvElem
  have h_left : L * Rhs = 1 := by
    dsimp only [L, Rhs]
    rw [J.comul_qInvElem]
    have hq : (J.qElem ⊗ₜ[R] J.qElem) * (J.qInvElem ⊗ₜ[R] J.qInvElem) = (1 : H ⊗[R] H) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
    calc (antipodeSwapMap R H J.val.inv * (J.qElem ⊗ₜ[R] J.qElem) * J.val.inv) *
          (J.val.val * (J.qInvElem ⊗ₜ[R] J.qInvElem) * antipodeSwapMap R H J.val.val)
        = antipodeSwapMap R H J.val.inv *
            ((J.qElem ⊗ₜ[R] J.qElem) * ((J.val.inv * J.val.val) *
              (J.qInvElem ⊗ₜ[R] J.qInvElem))) *
            antipodeSwapMap R H J.val.val := by simp only [mul_assoc]
      _ = 1 := by
        rw [J.val.inv_val, one_mul, hq, mul_one, J.antipodeSwapMap_inv_mul_self]
  have h_right : Rhs * Coalgebra.comul (R := R) J.qElem = 1 := by
    dsimp only [Rhs]
    rw [← Bialgebra.comul_mul, J.qInvElem_mul_qElem, Bialgebra.comul_one]
  exact (left_inv_eq_right_inv h_left h_right).symm

end TwistCocycle

end AntipodeTwist

/-! ### 3. Sharpness witness -/

section SharpnessWitness

/-- Negative sharpness witness: `-1` in `(ℚ[ℤ/2ℤ] ⊗[ℚ] ℚ[ℤ/2ℤ])ˣ` is an involutive unit
satisfying the twist $2$-cocycle equation yet violating counit normalization, so it is not a
normalized Drinfeld twist. -/
theorem not_isDrinfeldTwist_neg_one :
    ¬ IsDrinfeldTwist ℚ
      (-1 : (MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ⊗[ℚ]
        MonoidAlgebra ℚ (Multiplicative (ZMod 2)))ˣ) := by
  intro h
  have hc := congrArg (Coalgebra.counit (R := ℚ)) h.counit_left
  have hval : ((-1 : (MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ⊗[ℚ]
      MonoidAlgebra ℚ (Multiplicative (ZMod 2)))ˣ).val) = -(1 ⊗ₜ[ℚ] 1) := by
    simp [Algebra.TensorProduct.one_def]
  rw [hval, map_neg, map_neg, map_neg, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, Bialgebra.counit_one, one_smul,
    Bialgebra.counit_one] at hc
  norm_num at hc

end SharpnessWitness

end HopfAlgebra
