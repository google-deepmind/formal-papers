module
public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.RingTheory.OreLocalization.HopfModuleAlgebra
public import Mathlib.RingTheory.Coalgebra.MulOpposite
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
/-!
# Smash Products of Module Algebras, Sweedler Realization, and Blattner–Montgomery Duality
Smash product $A \# H$ (`Bialgebra.SmashProduct k A H`), universal covariant lifting, Sweedler
realization $D \# R[\mathbb{Z}/2\mathbb{Z}] \simeq_R H_4(R)$, and Blattner–Montgomery finite duality
$H \# (H^*)^{\mathrm{op}} \simeq_k \mathrm{End}_k(H)$.

## Main declarations
- `Bialgebra.SmashProduct`, `Bialgebra.SmashProduct.smash`, `Bialgebra.SmashProduct.liftEquiv`,
  `HopfAlgebra.SweedlerFour.smashDualNumberAlgEquiv`, `HopfAlgebra.OppositeConvolutionDual`,
  `HopfAlgebra.blattnerMontgomeryAlgEquiv`.
-/
@[expose] public section
open scoped Coalgebra TensorProduct
private lemma sum_right_counit_smul {k C ι : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C]
    [Coalgebra k C] {x : C} (r : Coalgebra.Repr k x ι) : ∑ i ∈ r.index, Coalgebra.counit (R := k)
    (r.right i) • r.left i = x := by
  simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
    congrArg (_root_.TensorProduct.rid k C) (Coalgebra.sum_tmul_counit_eq (R := k) r)

private lemma sum_coassoc_smul {k C M ι : Type*} [CommSemiring k] [AddCommMonoid C] [Module k C]
    [Coalgebra k C] [AddCommMonoid M] [Module k M] (ψ : C →ₗ[k] k) (F : C →ₗ[k] C →ₗ[k] M) {x : C}
    (r : Coalgebra.Repr k x ι) : ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.left i)).index,
      ψ ((ℛ k (r.left i)).left j) • F ((ℛ k (r.left i)).right j) (r.right i) = ∑ i ∈ r.index,
      ∑ j ∈ (ℛ k (r.right i)).index, ψ (r.left i) • F ((ℛ k (r.right i)).left j)
        ((ℛ k (r.right i)).right j) := by
  let T : C ⊗[k] (C ⊗[k] C) →ₗ[k] M := TensorProduct.lift <| LinearMap.mk₂ k
    (fun c₁ yz ↦ ψ c₁ • TensorProduct.lift F yz) (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_assoc]) (fun _ _ _ ↦ by rw [map_add, smul_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_comm])
  simpa [T, map_sum] using
    congrArg T (Coalgebra.sum_tmul_tmul_eq r (fun i ↦ ℛ k (r.left i)) (fun i ↦ ℛ k (r.right i)))

private def mulRepr {k B ι₁ ι₂ : Type*} [CommSemiring k] [Semiring B] [Bialgebra k B] {x y : B} (rx
    : Coalgebra.Repr k x ι₁) (ry : Coalgebra.Repr k y ι₂) : Coalgebra.Repr k (x * y) (ι₁ × ι₂) := {
    index := rx.index ×ˢ ry.index, left := fun p ↦ rx.left p.1 * ry.left p.2, right := fun p ↦
    rx.right p.1 * ry.right p.2, eq := by
      rw [Bialgebra.comul_mul, ← rx.eq, ← ry.eq, Finset.sum_mul_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm }

private lemma sum_smul_counit_cancel {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] (ψ
    : Module.Dual k H) (u x : H) (f : H → H → H) (hf : ∀ z : H, ∑ j ∈ (ℛ k z).index, f ((ℛ k z).left
    j) ((ℛ k z).right j) = Coalgebra.counit (R := k) z • (1 : H)) : ∑ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k
    ((ℛ k x).right i)).index, ψ ((ℛ k x).left i) • (u * f ((ℛ k ((ℛ k x).right i)).left j) ((ℛ k ((ℛ
    k x).right i)).right j)) = ψ x • u := by
  have h1 : ∀ i ∈ (ℛ k x).index, ∑ j ∈ (ℛ k ((ℛ k x).right i)).index, ψ ((ℛ k x).left i) •
      (u * f ((ℛ k ((ℛ k x).right i)).left j) ((ℛ k ((ℛ k x).right i)).right j)) =
      ψ (Coalgebra.counit (R := k) ((ℛ k x).right i) • (ℛ k x).left i) • u := fun i _ ↦ by
    rw [← Finset.smul_sum, ← Finset.mul_sum, hf ((ℛ k x).right i), Algebra.mul_smul_comm, mul_one,
      map_smul, smul_eq_mul, mul_comm, smul_smul]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, ← map_sum, sum_right_counit_smul (ℛ k x)]
namespace Bialgebra
/-- The **smash product** $A \# H$ of $k$-modules $A$ and $H$, realized on $A \otimes_k H$. -/
def SmashProduct (k A H : Type*) [CommSemiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid H]
    [Module k H] : Type _ := A ⊗[k] H
namespace SmashProduct
section Module
variable {k A H : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid H] [Module k
    H]
/-- Additive commutative monoid structure on `Bialgebra.SmashProduct k A H`. -/
instance instAddCommMonoid : AddCommMonoid (SmashProduct k A H) :=
  inferInstanceAs (AddCommMonoid (A ⊗[k] H))

/-- Left scalar module structure on `Bialgebra.SmashProduct k A H` inherited from `A`. -/
instance instModule {S : Type*} [Semiring S] [Module S A] [SMulCommClass k S A] : Module S
    (SmashProduct k A H) := inferInstanceAs (Module S (A ⊗[k] H))

/-- Scalar-tower compatibility on `Bialgebra.SmashProduct k A H`. -/
instance instIsScalarTower {S T : Type*} [Semiring S] [Semiring T] [Module S T] [Module S A] [Module
    T A] [SMulCommClass k S A] [SMulCommClass k T A] [IsScalarTower S T A] : IsScalarTower S T
    (SmashProduct k A H) := inferInstanceAs (IsScalarTower S T (A ⊗[k] H))

variable (k A H) in
/-- Canonical $k$-linear equivalence `SmashProduct k A H ≃ₗ[k] A ⊗[k] H`. -/
def toTensorLinearEquiv : SmashProduct k A H ≃ₗ[k] A ⊗[k] H := LinearEquiv.refl k (A ⊗[k] H)

/-- Unfolding equation for `Bialgebra.SmashProduct.toTensorLinearEquiv`. -/
theorem toTensorLinearEquiv_def : toTensorLinearEquiv k A H = LinearEquiv.refl k (A ⊗[k] H) := rfl

variable (k) in
/-- Pure smash tensor $a \# h \in A \# H$ corresponding to $a \otimes_k h$. -/
def smash (a : A) (h : H) : SmashProduct k A H := (toTensorLinearEquiv k A H).symm (a ⊗ₜ[k] h)

/-- Unfolding equation for `Bialgebra.SmashProduct.smash`. -/
theorem smash_def (a : A) (h : H) :
    smash k a h = (toTensorLinearEquiv k A H).symm (a ⊗ₜ[k] h) := rfl

/-- Forward evaluation of `toTensorLinearEquiv` on a pure smash tensor `smash k a h`. -/
@[simp, grind =] theorem toTensorLinearEquiv_smash (a : A) (h : H) :
    toTensorLinearEquiv k A H (smash k a h) = a ⊗ₜ[k] h := rfl

/-- Inverse evaluation of `toTensorLinearEquiv` on a pure tensor `a ⊗ₜ h`. -/
@[simp, grind =] theorem toTensorLinearEquiv_symm_tmul (a : A) (h : H) : (toTensorLinearEquiv k A
    H).symm (a ⊗ₜ[k] h) = smash k a h := rfl

/-- Pure-tensor and additive induction principle on `SmashProduct k A H`. -/
@[elab_as_elim] theorem inductionOn {motive : SmashProduct k A H → Prop} (z : SmashProduct k A H)
    (hsmash : ∀ (a : A) (h : H), motive (smash k a h)) (hadd : ∀ x y, motive x → motive y →
    motive (x + y)) : motive z := (toTensorLinearEquiv k A H).symm_apply_apply z ▸
  TensorProduct.inductionOn (toTensorLinearEquiv k A H z) hsmash fun _ _ hx hy ↦
    (map_add (toTensorLinearEquiv k A H).symm _ _).symm ▸ hadd _ _ hx hy

/-- Two $k$-linear maps out of `SmashProduct k A H` agree iff they agree on `smash k a x`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M] {f g : SmashProduct k A H →ₗ[k] M}
    (h : ∀ (a : A) (x : H), f (smash k a x) = g (smash k a x)) : f = g := LinearMap.ext fun z ↦
  inductionOn z h fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy]

/-- Additivity of `smash` in its right argument. -/
@[simp, grind =] theorem smash_add (a : A) (h₁ h₂ : H) : smash k a (h₁ + h₂) = smash k a h₁ + smash
    k a h₂ := TensorProduct.tmul_add a h₁ h₂

/-- Additivity of `smash` in its left argument. -/
@[simp, grind =] theorem add_smash (a₁ a₂ : A) (h : H) : smash k (a₁ + a₂) h = smash k a₁ h + smash
    k a₂ h := TensorProduct.add_tmul a₁ a₂ h

/-- `smash` vanishes when its left argument is `0`. -/
@[simp, grind =] theorem zero_smash (h : H) : smash k (0 : A) h = 0 := by simp [smash_def]

/-- `smash` vanishes when its right argument is `0`. -/
@[simp, grind =] theorem smash_zero (a : A) : smash k a (0 : H) = 0 := by simp [smash_def]

/-- Scalar multiplication pulls into the left argument of `smash`. -/
@[simp, grind =] theorem smul_smash (c : k) (a : A) (h : H) :
    c • smash k a h = smash k (c • a) h := TensorProduct.smul_tmul' c a h

/-- Scalar multiplication transfers from the right argument to the left argument of `smash`. -/
@[simp, grind =] theorem smash_smul (a : A) (c : k) (h : H) :
    smash k a (c • h) = smash k (c • a) h := TensorProduct.tmul_smul c a h

/-- Finite sums distribute in the left argument of `smash`. -/
theorem sum_smash {ι : Type*} (s : Finset ι) (f : ι → A) (h : H) : smash k (∑ i ∈ s, f i) h = ∑ i ∈
    s, smash k (f i) h := TensorProduct.sum_tmul s f h

/-- Finite sums distribute in the right argument of `smash`. -/
theorem smash_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → H) : smash k a (∑ i ∈ s, f i) = ∑ i ∈
    s, smash k a (f i) := TensorProduct.tmul_sum a s f
end Module
section AddCommGroup
variable {k A H : Type*} [CommSemiring k] [AddCommGroup A] [Module k A] [AddCommGroup H]
  [Module k H]
/-- Additive commutative group structure on `Bialgebra.SmashProduct k A H`. -/
instance instAddCommGroup : AddCommGroup (SmashProduct k A H) :=
  inferInstanceAs (AddCommGroup (A ⊗[k] H))

/-- Negation pulls into the left argument of `smash`. -/
@[simp, grind =] theorem neg_smash (a : A) (h : H) : -smash k a h = smash k (-a) h :=
  (TensorProduct.neg_tmul a h).symm

/-- Negation transfers from the right argument to the left argument of `smash`. -/
@[simp, grind =] theorem smash_neg (a : A) (h : H) : smash k a (-h) = smash k (-a) h :=
    (TensorProduct.tmul_neg a h).trans (TensorProduct.neg_tmul a h).symm
end AddCommGroup
section CounitRetract
variable {k A H : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A] [AddCommMonoid H] [Module k
    H] [CoalgebraStruct k H]
/-- $k$-linear left retraction $a \# h \mapsto \varepsilon(h) \cdot a$ via `TensorProduct.rid`. -/
noncomputable def counitRetract : SmashProduct k A H →ₗ[k] A := (_root_.TensorProduct.rid k
    A).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ (toTensorLinearEquiv k A
    H).toLinearMap

/-- Unfolding equation for `Bialgebra.SmashProduct.counitRetract`. -/
theorem counitRetract_def : (counitRetract : SmashProduct k A H →ₗ[k] A) = (_root_.TensorProduct.rid
    k A).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ (toTensorLinearEquiv k A
    H).toLinearMap := rfl

/-- Evaluation of `Bialgebra.SmashProduct.counitRetract` on a pure smash tensor `smash k a h`. -/
@[simp, grind =] theorem counitRetract_smash (a : A) (h : H) : counitRetract (smash k a h) =
    Coalgebra.counit (R := k) h • a := rfl
end CounitRetract
section One
variable {k A H : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring H] [Algebra k H]
/-- Multiplicative identity $1_A \# 1_H$ of `Bialgebra.SmashProduct k A H`. -/
instance instOne : One (SmashProduct k A H) := ⟨smash k 1 1⟩

/-- Unfolding equation for `1 : SmashProduct k A H`. -/
theorem one_def : (1 : SmashProduct k A H) = smash k 1 1 := rfl
end One
section MulAux
variable {k A H : Type*} [CommSemiring k] [Semiring H] [Algebra k H] [Semiring A] [Algebra k A]
    [Module H A] [IsScalarTower k H A]
private noncomputable def smashProdAux :
    (H ⊗[k] H) →ₗ[k] A →ₗ[k] A →ₗ[k] H →ₗ[k] SmashProduct k A H :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun h₁ h₂ ↦ LinearMap.mk₂ k
      (fun a b ↦ { toFun := fun g ↦ smash k (a * (h₁ • b)) (h₂ * g)
                   map_add' := fun _ _ ↦ by rw [mul_add, smash_add]
                   map_smul' := fun _ _ ↦ by simp [Algebra.mul_smul_comm] })
      (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp [Algebra.smul_mul_assoc])
      (fun _ _ _ ↦ by ext; simp [smul_add, mul_add])
      (fun _ _ _ ↦ by ext; simp [smul_algebra_smul_comm, Algebra.mul_smul_comm]))
    (fun _ _ _ ↦ by ext; simp [add_smul, mul_add])
    (fun _ _ _ ↦ by ext; simp [smul_assoc, Algebra.mul_smul_comm])
    (fun _ _ _ ↦ by ext; simp [add_mul]) (fun _ _ _ ↦ by ext; simp [Algebra.smul_mul_assoc])
end MulAux
section MulPreBialgebra
variable {k A H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]
    [Module H A] [IsScalarTower k H A]
/-- Basis-free $k$-bilinear smash multiplication on `Bialgebra.SmashProduct k A H`. -/
@[no_expose] noncomputable def mulLinearMap :
    SmashProduct k A H →ₗ[k] SmashProduct k A H →ₗ[k] SmashProduct k A H :=
  (TensorProduct.lift <| LinearMap.mk₂ k (fun a h ↦ TensorProduct.lift (smashProdAux (k := k)
      (Coalgebra.comul h) a) ∘ₗ (toTensorLinearEquiv k A H).toLinearMap)
    (fun _ _ h ↦ linearMap_ext fun b g ↦ by change smashProdAux (Coalgebra.comul h) _ b g = _; simp)
    (fun _ _ h ↦ linearMap_ext fun b g ↦ by change smashProdAux (Coalgebra.comul h) _ b g = _; simp)
    (fun a _ _ ↦ linearMap_ext fun b g ↦ by change smashProdAux (Coalgebra.comul _) a b g = _; simp)
    (fun _ a _ ↦ linearMap_ext fun b g ↦ by
      change smashProdAux (Coalgebra.comul _) a b g = _; simp)) ∘ₗ
    (toTensorLinearEquiv k A H).toLinearMap

/-- Smash multiplication on `Bialgebra.SmashProduct k A H`. -/
noncomputable instance instMul : Mul (SmashProduct k A H) := ⟨fun x y ↦ mulLinearMap x y⟩

/-- Sweedler sum formula $(a \# h)(b \# g) = \sum_i (a (h_{(1), i} \cdot b)) \# (h_{(2), i} g)$. -/
theorem smash_mul_smash {ι : Type*} (a b : A) {h : H} (r : Coalgebra.Repr k h ι) (g : H) : smash k a
    h * smash k b g = ∑ i ∈ r.index, smash k (a * (r.left i • b)) (r.right i * g) := by
  change smashProdAux (Coalgebra.comul h) a b g = _
  rw [← r.eq, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]; rfl

/-- Multiplication of `smash k a 1` on the left with `smash k b g`. -/
@[simp, grind =] theorem smash_one_mul_smash (a b : A) (g : H) : smash k a (1 : H) * smash k b g =
    smash k (a * b) g := by
  change smashProdAux (Coalgebra.comul (1 : H)) a b g = smash k (a * b) g
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  change smash k (a * ((1 : H) • b)) (1 * g) = smash k (a * b) g; rw [one_smul, one_mul]

/-- On a group-like element $h \in H$, $(a \# h)(b \# g) = (a (h \cdot b)) \# (h g)$. -/
theorem smash_mul_smash_of_isGroupLikeElem (a b : A) {h : H} (hh : IsGroupLikeElem k h) (g : H) :
    smash k a h * smash k b g = smash k (a * (h • b)) (h * g) := by
  simpa using smash_mul_smash a b ⟨{()}, fun _ ↦ h, fun _ ↦ h, by simp [hh.comul_eq_tmul_self]⟩ g

/-- Non-unital non-associative semiring structure on `Bialgebra.SmashProduct k A H`. -/
noncomputable instance instNonUnitalNonAssocSemiring : NonUnitalNonAssocSemiring (SmashProduct k A
    H) where
  left_distrib x := map_add (mulLinearMap x); mul_zero x := map_zero (mulLinearMap x)
  right_distrib x y z := by
    change mulLinearMap (x + y) z = mulLinearMap x z + mulLinearMap y z; rw [map_add]; rfl
  zero_mul x := by change mulLinearMap 0 x = 0; rw [map_zero, LinearMap.zero_apply]

private noncomputable def assocTripleInner (a b c : A) (g₁ g₂ l x₁ : H) :
    H ⊗[k] H →ₗ[k] SmashProduct k A H := TensorProduct.lift <| LinearMap.mk₂ k
  (fun x₂ x₃ ↦ smash k (a * (x₁ • b) * ((x₂ * g₁) • c)) (x₃ * g₂ * l))
  (fun _ _ _ ↦ by rw [add_mul, add_smul, mul_add, add_smash])
  (fun _ _ _ ↦ by rw [Algebra.smul_mul_assoc, smul_assoc, Algebra.mul_smul_comm, smul_smash])
  (fun _ _ _ ↦ by rw [add_mul, add_mul, smash_add])
  (fun _ _ _ ↦ by rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, smash_smul, ← smul_smash])

private noncomputable def assocTripleMap (a b c : A) (g₁ g₂ l : H) :
    H ⊗[k] (H ⊗[k] H) →ₗ[k] SmashProduct k A H :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun x₁ yz ↦ assocTripleInner (k := k) a b c g₁ g₂ l x₁ yz)
    (fun _ _ yz ↦ TensorProduct.inductionOn yz (fun _ _ ↦ by
        change smash k _ _ = smash k _ _ + smash k _ _; rw [add_smul, mul_add, add_mul, add_smash])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, add_add_add_comm])
    (fun r₀ _ yz ↦ TensorProduct.inductionOn yz (fun _ _ ↦ by
        change smash k _ _ = r₀ • smash k _ _
        rw [smul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smash])
      fun _ _ h₁ h₂ ↦ by simp only [map_add, smul_add, h₁, h₂])
    (fun x₁ y₁ y₂ ↦ map_add (assocTripleInner (k := k) a b c g₁ g₂ l x₁) y₁ y₂)
    (fun r₀ x₁ yz ↦ map_smul (assocTripleInner (k := k) a b c g₁ g₂ l x₁) r₀ yz)
end MulPreBialgebra
section Semiring
variable {k A H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]
    [Module H A] [IsScalarTower k H A] [LeftModuleAlgebra k H A]
/-- Multiplication of `smash k a h` on the right with `smash k 1 g`. -/
@[simp, grind =] theorem smash_mul_one_smash (a : A) (h g : H) : smash k a h * smash k (1 : A) g =
    smash k a (h * g) := by
  rw [smash_mul_smash a 1 (ℛ k h) g]
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ k h), Finset.sum_mul, smash_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [LeftModuleAlgebra.smul_one (k := k), Algebra.mul_smul_comm, mul_one,
      Algebra.smul_mul_assoc, smash_smul]

/-- Associative unital semiring structure on `Bialgebra.SmashProduct k A H`. -/
noncomputable instance instSemiring : Semiring (SmashProduct k A H) where
  one_mul x := inductionOn x (fun _ _ ↦ by rw [one_def, smash_one_mul_smash, one_mul])
    fun _ _ hx hy ↦ by rw [mul_add, hx, hy]
  mul_one x := inductionOn x (fun _ _ ↦ by rw [one_def, smash_mul_one_smash, mul_one])
    fun _ _ hx hy ↦ by rw [add_mul, hx, hy]
  mul_assoc x y z := by induction x using inductionOn with
    | hadd _ _ hx₁ hx₂ => rw [add_mul, add_mul, hx₁, hx₂, ← add_mul]
    | hsmash a h => induction y using inductionOn with
      | hadd _ _ hy₁ hy₂ => rw [mul_add, add_mul, add_mul, hy₁, hy₂, ← mul_add]
      | hsmash b g => induction z using inductionOn with
        | hadd _ _ hz₁ hz₂ => rw [mul_add, mul_add, hz₁, hz₂, ← mul_add]
        | hsmash c l =>
          let rh := ℛ k h; let rg := ℛ k g
          rw [smash_mul_smash a b rh g, Finset.sum_mul, smash_mul_smash b c rg l, Finset.mul_sum]
          have hL : ∑ i ∈ rh.index, smash k (a * (rh.left i • b)) (rh.right i * g) * smash k c l =
              ∑ j ∈ rg.index, ∑ i ∈ rh.index, ∑ m ∈ (ℛ k (rh.right i)).index,
                smash k (a * (rh.left i • b) * (((ℛ k (rh.right i)).left m * rg.left j) • c))
                  (((ℛ k (rh.right i)).right m * rg.right j) * l) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smash_mul_smash _ c (mulRepr (ℛ k (rh.right i)) rg) l]
            change ∑ p ∈ (ℛ k (rh.right i)).index ×ˢ rg.index, _ = _
            rw [Finset.sum_product, Finset.sum_comm]; rfl
          have hR : ∑ j ∈ rg.index, smash k a h * smash k (b * (rg.left j • c)) (rg.right j * l) = ∑
            j ∈ rg.index, ∑ i ∈ rh.index, ∑ m ∈ (ℛ k (rh.left i)).index, smash k (a * ((ℛ k (rh.left
            i)).left m • b) * (((ℛ k (rh.left i)).right m * rg.left j) • c)) (rh.right i * rg.right
            j * l) := Finset.sum_congr rfl fun j _ ↦ by
              rw [smash_mul_smash a _ rh _]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [LeftModuleAlgebra.smul_mul_eq_sum (ℛ k (rh.left i)), Finset.mul_sum, sum_smash]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc a, mul_smul, mul_assoc]
          rw [hL, hR]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hco := congrArg (assocTripleMap (k := k) a b c (rg.left j) (rg.right j) l)
            (Coalgebra.sum_tmul_tmul_eq rh (fun i ↦ ℛ k (rh.left i)) (fun i ↦ ℛ k (rh.right i)))
          simpa only [assocTripleMap, assocTripleInner, map_sum, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply] using hco.symm

/-- Associative unital $k$-algebra structure on `Bialgebra.SmashProduct k A H`. -/
noncomputable instance instAlgebra : Algebra k (SmashProduct k A H) := Algebra.ofModule
  (fun r x y ↦ by change mulLinearMap (r • x) y = r • _; rw [map_smul]; rfl)
  fun r x y ↦ map_smul (mulLinearMap x) r y

/-- Evaluation of `algebraMap k (SmashProduct k A H)` on a scalar `c : k`. -/
@[simp] theorem algebraMap_apply (c : k) : algebraMap k (SmashProduct k A H) c = smash k (algebraMap
    k A c) (1 : H) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_smash, ← Algebra.algebraMap_eq_smul_one]

/-- Canonical left-factor $k$-algebra homomorphism $\iota_A : A \to_k A \# H$. -/
noncomputable def includeLeft : A →ₐ[k] SmashProduct k A H := AlgHom.ofLinearMap
    ((toTensorLinearEquiv k A H).symm.toLinearMap ∘ₗ (TensorProduct.mk k A H).flip 1) rfl fun a b ↦
    (smash_one_mul_smash (k := k) a b (1 : H)).symm

/-- Unfolding equation for `Bialgebra.SmashProduct.includeLeft`. -/
theorem includeLeft_def : (includeLeft : A →ₐ[k] SmashProduct k A H) = AlgHom.ofLinearMap
    ((toTensorLinearEquiv k A H).symm.toLinearMap ∘ₗ (TensorProduct.mk k A H).flip 1) rfl (fun a b ↦
    (smash_one_mul_smash (k := k) a b (1 : H)).symm) := rfl

/-- Evaluation of `Bialgebra.SmashProduct.includeLeft` at `a : A`. -/
@[simp, grind =] theorem includeLeft_apply (a : A) : includeLeft (H := H) a = smash k a 1 := rfl

/-- Canonical right-factor $k$-algebra homomorphism $\iota_H : H \to_k A \# H$. -/
noncomputable def includeRight : H →ₐ[k] SmashProduct k A H := AlgHom.ofLinearMap
    ((toTensorLinearEquiv k A H).symm.toLinearMap ∘ₗ TensorProduct.mk k A H 1) rfl fun h g ↦
    (smash_mul_one_smash (k := k) (1 : A) h g).symm

/-- Unfolding equation for `Bialgebra.SmashProduct.includeRight`. -/
theorem includeRight_def : (includeRight : H →ₐ[k] SmashProduct k A H) = AlgHom.ofLinearMap
    ((toTensorLinearEquiv k A H).symm.toLinearMap ∘ₗ TensorProduct.mk k A H 1) rfl (fun h g ↦
    (smash_mul_one_smash (k := k) (1 : A) h g).symm) := rfl

/-- Evaluation of `Bialgebra.SmashProduct.includeRight` at `h : H`. -/
@[simp, grind =] theorem includeRight_apply (h : H) : includeRight (A := A) h = smash k 1 h := rfl

/-- Pointwise left retraction identity `counitRetract (includeLeft a) = a`. -/
@[grind =] theorem counitRetract_includeLeft (a : A) :
    counitRetract (includeLeft (k := k) (H := H) a) = a := by simp

/-- Linear-map left retraction identity `counitRetract ∘ₗ includeLeft = LinearMap.id`. -/
@[simp] theorem counitRetract_comp_includeLeft : (counitRetract : SmashProduct k A H →ₗ[k] A) ∘ₗ
    includeLeft.toLinearMap = LinearMap.id := LinearMap.ext counitRetract_includeLeft

/-- Unconditional injectivity of the canonical left embedding $\iota_A : A \to_k A \# H$. -/
theorem includeLeft_injective : Function.Injective (includeLeft : A →ₐ[k] SmashProduct k A H) :=
  Function.LeftInverse.injective counitRetract_includeLeft

/-- Factor decomposition $(a \# 1_H)(1_A \# h) = a \# h$ in $A \# H$. -/
theorem includeLeft_mul_includeRight (a : A) (h : H) :
    includeLeft a * includeRight h = smash k a h := by simp

/-- Straightening law $(1_A \# h)(a \# 1_H) = \sum_i (h_{(1), i} \cdot a) \# h_{(2), i}$. -/
theorem includeRight_mul_includeLeft {ι : Type*} {h : H} (r : Coalgebra.Repr k h ι) (a : A) :
    includeRight h * includeLeft a = ∑ i ∈ r.index, smash k (r.left i • a) (r.right i) := by
  rw [includeRight_apply, includeLeft_apply, smash_mul_smash 1 a r 1]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_mul, mul_one]
end Semiring
section Ring
variable {k A H : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A] [Module H A]
    [IsScalarTower k H A] [LeftModuleAlgebra k H A]
/-- Associative unital ring structure on `Bialgebra.SmashProduct k A H` over a commutative ring. -/
noncomputable instance instRing : Ring (SmashProduct k A H) :=
  { instAddCommGroup, instSemiring with }
end Ring
section HopfAdjoint
variable {k A H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Semiring A] [Algebra k A]
    [Module H A] [IsScalarTower k H A] [LeftModuleAlgebra k H A]
/-- Hopf adjoint recovery formula in `Bialgebra.SmashProduct k A H`. -/
theorem sum_includeRight_mul_includeLeft_mul_antipode {ι : Type*} {h : H} (r : Coalgebra.Repr k h ι)
    (a : A) : ∑ i ∈ r.index, includeRight (r.left i) * includeLeft a * includeRight
    (HopfAlgebra.antipode k (r.right i)) = includeLeft (k := k) (H := H) (h • a) := by
  have hL : ∑ i ∈ r.index, includeRight (r.left i) * includeLeft a * includeRight
    (HopfAlgebra.antipode k (r.right i)) = ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.left i)).index, smash k ((ℛ
    k (r.left i)).left j • a) ((ℛ k (r.left i)).right j * HopfAlgebra.antipode k (r.right i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [includeRight_mul_includeLeft (ℛ k (r.left i)) a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [includeRight_apply, smash_mul_one_smash]
  let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] SmashProduct k A H := TensorProduct.lift <| LinearMap.mk₂ k
    (fun x₁ yz ↦ smash k (x₁ • a) (LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H yz)))
    (fun _ _ _ ↦ by rw [add_smul, add_smash]) (fun _ _ _ ↦ by rw [smul_assoc, smul_smash])
    (fun _ _ _ ↦ by rw [map_add, map_add, smash_add])
    (fun _ _ _ ↦ by rw [map_smul, map_smul, smash_smul, ← smul_smash])
  have hco := congrArg G
    (Coalgebra.sum_tmul_tmul_eq r (fun i ↦ ℛ k (r.left i)) (fun i ↦ ℛ k (r.right i)))
  simp only [G, map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply] at hco; rw [hL, hco, includeLeft_apply]
  conv_rhs => rw [← sum_right_counit_smul r, Finset.sum_smul, sum_smash]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← smash_sum, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k (r.right i)), smash_smul,
      ← smul_assoc]
end HopfAdjoint
section CovariantDef
variable {k A H B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]
    [Module H A] [Semiring B] [Algebra k B]
/-- Covariance condition $g(h) f(a) = \sum_{(h)} f(h_{(1)} \cdot a) g(h_{(2)})$. -/
def IsCovariantPair (f : A →ₐ[k] B) (g : H →ₐ[k] B) : Prop := ∀ (h : H) (a : A), g h * f a = ∑ i ∈
    (ℛ k h).index, f ((ℛ k h).left i • a) * g ((ℛ k h).right i)

/-- Equivalence expanding `Bialgebra.SmashProduct.IsCovariantPair` along the chosen coproduct. -/
@[grind =] theorem isCovariantPair_iff {f : A →ₐ[k] B} {g : H →ₐ[k] B} : IsCovariantPair f g ↔
    ∀ (h : H) (a : A), g h * f a = ∑ i ∈ (ℛ k h).index, f ((ℛ k h).left i • a) * g ((ℛ k h).right i)
    := Iff.rfl
section Tower
variable [IsScalarTower k H A]
private noncomputable def covariantRhsMap (f : A →ₐ[k] B) (g : H →ₐ[k] B) (a : A) :
    H ⊗[k] H →ₗ[k] B := TensorProduct.lift <| LinearMap.mk₂ k (fun h₁ h₂ ↦ f (h₁ • a) * g h₂)
  (fun _ _ _ ↦ by rw [add_smul, map_add, add_mul])
  (fun _ _ _ ↦ by rw [smul_assoc, map_smul, Algebra.smul_mul_assoc])
  (fun _ _ _ ↦ by rw [map_add, mul_add])
  (fun c _ h₂ ↦ by rw [AlgHom.map_smul_of_tower g c h₂, Algebra.mul_smul_comm])

private lemma covariantRhsMap_comul_eq_sum {ι : Type*} (f : A →ₐ[k] B) (g : H →ₐ[k] B) {h : H}
    (r : Coalgebra.Repr k h ι) (a : A) : covariantRhsMap f g a (Coalgebra.comul h) =
      ∑ i ∈ r.index, f (r.left i • a) * g (r.right i) := by rw [← r.eq, map_sum]; rfl

/-- Covariance evaluated along an arbitrary coproduct representation `r` of `h`. -/
theorem IsCovariantPair.mul_eq_sum {f : A →ₐ[k] B} {g : H →ₐ[k] B} (hfg : IsCovariantPair f g) {ι :
    Type*} {h : H} (r : Coalgebra.Repr k h ι) (a : A) : g h * f a = ∑ i ∈ r.index, f (r.left i • a)
    * g (r.right i) := by
  rw [hfg h a, ← covariantRhsMap_comul_eq_sum f g (ℛ k h) a, covariantRhsMap_comul_eq_sum f g r a]

/-- Characterization of `IsCovariantPair` by arbitrary coproduct representations of `h`. -/
theorem isCovariantPair_iff_sum {f : A →ₐ[k] B} {g : H →ₐ[k] B} : IsCovariantPair f g ↔ ∀ (h : H) (r
    : Coalgebra.Repr k h (H × H)) (a : A), g h * f a = ∑ i ∈ r.index, f (r.left i • a) * g (r.right
    i) := ⟨fun hfg _ r a ↦ hfg.mul_eq_sum r a, fun h h₀ a ↦ h h₀ (ℛ k h₀) a⟩
end Tower
end CovariantDef
section UniversalProperty
variable {k A H B : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A]
    [Module H A] [IsScalarTower k H A] [LeftModuleAlgebra k H A] [Semiring B] [Algebra k B]
/-- The canonical factor embeddings `includeLeft` and `includeRight` form a covariant pair. -/
theorem isCovariantPair_includeLeft_includeRight :
    IsCovariantPair (includeLeft : A →ₐ[k] SmashProduct k A H) includeRight := fun h a ↦ by
  rw [includeRight_mul_includeLeft (ℛ k h) a]
  exact Finset.sum_congr rfl fun _ _ ↦ (includeLeft_mul_includeRight _ _).symm

/-- Universal $k$-algebra homomorphism $A \# H \to_k B$ sending $a \# h \mapsto f(a) g(h)$. -/
noncomputable def lift (f : A →ₐ[k] B) (g : H →ₐ[k] B) (hfg : IsCovariantPair f g) :
    SmashProduct k A H →ₐ[k] B :=
  let L : SmashProduct k A H →ₗ[k] B := TensorProduct.lift (LinearMap.mk₂ k (fun a h ↦ f a * g h)
    (fun _ _ _ ↦ by rw [map_add, add_mul])
    (fun c a _ ↦ by rw [AlgHom.map_smul_of_tower f c a, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add])
    (fun c _ h ↦ by rw [AlgHom.map_smul_of_tower g c h, Algebra.mul_smul_comm])) ∘ₗ
    (toTensorLinearEquiv k A H).toLinearMap
  AlgHom.ofLinearMap L (by change f 1 * g 1 = 1; rw [map_one, map_one, one_mul]) fun x y ↦ by
    induction x using inductionOn with
    | hadd _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
    | hsmash a h => induction y using inductionOn with
      | hadd _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | hsmash b l =>
        rw [smash_mul_smash a b (ℛ k h) l, map_sum]; change ∑ i ∈ (ℛ k h).index,
          f (a * ((ℛ k h).left i • b)) * g ((ℛ k h).right i * l) = (f a * g h) * (f b * g l)
        calc ∑ i ∈ (ℛ k h).index, f (a * ((ℛ k h).left i • b)) * g ((ℛ k h).right i * l)
            = f a * (∑ i ∈ (ℛ k h).index, f ((ℛ k h).left i • b) * g ((ℛ k h).right i)) * g l := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [map_mul, map_mul]; simp only [mul_assoc]
          _ = (f a * g h) * (f b * g l) := by rw [← hfg h b]; simp only [mul_assoc]

/-- Evaluation of `Bialgebra.SmashProduct.lift` on a pure smash tensor `smash k a h`. -/
@[simp, grind =] theorem lift_smash (f : A →ₐ[k] B) (g : H →ₐ[k] B) (hfg : IsCovariantPair f g) (a :
    A) (h : H) : lift f g hfg (smash k a h) = f a * g h := rfl

/-- Evaluation of `Bialgebra.SmashProduct.lift` on the left factor embedding `includeLeft a`. -/
@[grind =] theorem lift_includeLeft (f : A →ₐ[k] B) (g : H →ₐ[k] B) (hfg : IsCovariantPair f g)
    (a : A) : lift f g hfg (includeLeft a) = f a := by simp

/-- Evaluation of `Bialgebra.SmashProduct.lift` on the right factor embedding `includeRight h`. -/
@[grind =] theorem lift_includeRight (f : A →ₐ[k] B) (g : H →ₐ[k] B) (hfg : IsCovariantPair f g)
    (h : H) : lift f g hfg (includeRight h) = g h := by simp

/-- Composition of `Bialgebra.SmashProduct.lift` with `includeLeft` recovers `f`. -/
@[simp, grind =] theorem lift_comp_includeLeft (f : A →ₐ[k] B) (g : H →ₐ[k] B)
    (hfg : IsCovariantPair f g) : (lift f g hfg).comp includeLeft = f := AlgHom.ext fun _ ↦ by simp

/-- Composition of `Bialgebra.SmashProduct.lift` with `includeRight` recovers `g`. -/
@[simp, grind =] theorem lift_comp_includeRight (f : A →ₐ[k] B) (g : H →ₐ[k] B)
    (hfg : IsCovariantPair f g) : (lift f g hfg).comp includeRight = g := AlgHom.ext fun _ ↦ by simp

/-- Two $k$-algebra maps out of `SmashProduct k A H` agree if they agree on both factors. -/
@[ext] theorem algHom_ext {Φ Ψ : SmashProduct k A H →ₐ[k] B} (hL : Φ.comp includeLeft = Ψ.comp
    includeLeft) (hR : Φ.comp includeRight = Ψ.comp includeRight) : Φ = Ψ := by
  apply AlgHom.toLinearMap_injective; refine linearMap_ext fun a h ↦ ?_
  have ha : Φ (includeLeft a) = Ψ (includeLeft a) := DFunLike.congr_fun hL a
  have hh : Φ (includeRight h) = Ψ (includeRight h) := DFunLike.congr_fun hR h
  change Φ (smash k a h) = Ψ (smash k a h)
  rw [← includeLeft_mul_includeRight, map_mul, map_mul, ha, hh]

/-- Any $k$-algebra map out of `SmashProduct k A H` restricts to a covariant pair. -/
theorem isCovariantPair_comp (Φ : SmashProduct k A H →ₐ[k] B) :
    IsCovariantPair (Φ.comp includeLeft) (Φ.comp includeRight) := fun h a ↦ by
  simp only [AlgHom.comp_apply]; rw [← map_mul, includeRight_mul_includeLeft (ℛ k h) a, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← includeLeft_mul_includeRight, map_mul]

/-- Universal property bijection onto the subtype of covariant pairs $(f, g)$. -/
noncomputable def liftEquiv : (SmashProduct k A H →ₐ[k] B) ≃ {fg : (A →ₐ[k] B) × (H →ₐ[k] B) //
    IsCovariantPair fg.1 fg.2} where
  toFun Φ := ⟨(Φ.comp includeLeft, Φ.comp includeRight), isCovariantPair_comp Φ⟩
  invFun fg := lift fg.val.1 fg.val.2 fg.property
  left_inv _ := algHom_ext (lift_comp_includeLeft _ _ _) (lift_comp_includeRight _ _ _)
  right_inv fg := Subtype.ext <| Prod.ext
    (lift_comp_includeLeft fg.val.1 fg.val.2 fg.property)
        (lift_comp_includeRight fg.val.1 fg.val.2 fg.property)

/-- Unfolding equation for `Bialgebra.SmashProduct.liftEquiv`. -/
theorem liftEquiv_def (Φ : SmashProduct k A H →ₐ[k] B) : liftEquiv Φ = ⟨(Φ.comp includeLeft, Φ.comp
    includeRight), isCovariantPair_comp Φ⟩ := rfl

/-- Underlying pair of `Bialgebra.SmashProduct.liftEquiv Φ`. -/
@[simp, grind =] theorem coe_liftEquiv_apply (Φ : SmashProduct k A H →ₐ[k] B) : (liftEquiv Φ).val =
    (Φ.comp includeLeft, Φ.comp includeRight) := rfl

/-- Evaluation of the inverse equivalence `Bialgebra.SmashProduct.liftEquiv.symm`. -/
@[simp, grind =] theorem liftEquiv_symm_apply (fg : {fg : (A →ₐ[k] B) × (H →ₐ[k] B) //
    IsCovariantPair fg.1 fg.2}) : liftEquiv.symm fg = lift fg.val.1 fg.val.2 fg.property := rfl
end UniversalProperty
end SmashProduct
end Bialgebra
private noncomputable def liftZModTwo {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (u : B) (hu : u * u = 1) : MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] B :=
  MonoidAlgebra.lift R B (Multiplicative (ZMod 2))
    { toFun := fun m ↦ if Multiplicative.toAdd m = (0 : ZMod 2) then 1 else u, map_one' := rfl
      map_mul' := fun m₁ m₂ ↦ by
        have h11 : (1 + 1 : ZMod 2) = 0 := rfl
        have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
        change (if Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂ = 0 then 1 else u) = _
        rcases h2 (Multiplicative.toAdd m₁) with h₁ | h₁ <;>
          rcases h2 (Multiplicative.toAdd m₂) with h₂ | h₂ <;> rw [h₁, h₂] <;> simp [h11, hu] }

private lemma liftZModTwo_single_one_elem {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] (u : B) (hu : u * u = 1) (c : R) :
    liftZModTwo u hu (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) c) =
      algebraMap R B c := by simp [liftZModTwo, Algebra.algebraMap_eq_smul_one]

private lemma liftZModTwo_single_zero {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (u : B)
    (hu : u * u = 1) (c : R) : liftZModTwo u hu
      (MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod 2)) c) = algebraMap R B c :=
  liftZModTwo_single_one_elem u hu c

private lemma liftZModTwo_single_one {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (u : B) (hu : u * u = 1) (c : R) :
    liftZModTwo u hu (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) c) =
      c • u := by simp [liftZModTwo]
namespace DualNumber
section ZModTwoAction
variable {R : Type*} [CommRing R]
variable (R) in
/-- Parity $\mathbb{Z}/2\mathbb{Z}$-action on `DualNumber R`. -/
def zmodTwoParityAlgHom (g : ZMod 2) : DualNumber R →ₐ[R] DualNumber R := if g = 0 then AlgHom.id R
    (DualNumber R) else (conjAlgEquiv R R).toAlgHom

/-- Unfolding equation for `DualNumber.zmodTwoParityAlgHom`. -/
theorem zmodTwoParityAlgHom_def (g : ZMod 2) : zmodTwoParityAlgHom R g = if g = 0 then AlgHom.id R
    (DualNumber R) else (conjAlgEquiv R R).toAlgHom := rfl

/-- The trivial element `0 : ZMod 2` acts by the identity automorphism on `DualNumber R`. -/
@[simp, grind =] theorem zmodTwoParityAlgHom_zero : zmodTwoParityAlgHom R (0 : ZMod 2) = AlgHom.id R
    (DualNumber R) := rfl

/-- The generator `1 : ZMod 2` acts by conjugation on `DualNumber R`. -/
@[simp, grind =] theorem zmodTwoParityAlgHom_one : zmodTwoParityAlgHom R (1 : ZMod 2) =
    (conjAlgEquiv R R).toAlgHom := rfl

variable (R) in
private noncomputable def zmodTwoRep :
    MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] Module.End R (DualNumber R) :=
  liftZModTwo (conjAlgEquiv R R).toLinearMap (LinearMap.ext conj_conj)

/-- Left `MonoidAlgebra R (Multiplicative (ZMod 2))`-module structure on `DualNumber R`. -/
@[no_expose] noncomputable scoped instance instModuleZModTwo :
    Module (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) :=
  Module.compHom (DualNumber R) (zmodTwoRep R).toRingHom

/-- Scalar-tower compatibility on `DualNumber R`. -/
scoped instance instIsScalarTowerZModTwo :
    IsScalarTower R (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) :=
  IsScalarTower.of_algebraMap_smul fun c z ↦ by
    change zmodTwoRep R (algebraMap R _ c) z = c • z
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl

/-- Action of a basis element `MonoidAlgebra.single g c` on `DualNumber R`. -/
@[simp, grind =] theorem monoidAlgebra_single_smul (g : Multiplicative (ZMod 2)) (c : R) (z :
    DualNumber R) : MonoidAlgebra.single g c • z = c • zmodTwoParityAlgHom R (Multiplicative.toAdd
    g) z := by
  change zmodTwoRep R (MonoidAlgebra.single g c) z = _
  obtain ⟨m, rfl⟩ : ∃ m : ZMod 2, Multiplicative.ofAdd m = g := ⟨Multiplicative.toAdd g, rfl⟩
  rcases (by fin_cases m <;> [left; right] <;> rfl : m = 0 ∨ m = 1) with rfl | rfl <;>
    simp [zmodTwoRep, liftZModTwo_single_one_elem, liftZModTwo_single_one,
      Module.algebraMap_end_apply]

/-- `DualNumber R` is a left $R[\mathbb{Z}/2\mathbb{Z}]$-module algebra. -/
scoped instance instLeftModuleAlgebraZModTwo :
    Bialgebra.LeftModuleAlgebra R (MonoidAlgebra R (Multiplicative (ZMod 2))) (DualNumber R) :=
  MonoidAlgebra.leftModuleAlgebra_of_single (fun _ _ _ ↦ by simp [map_mul]) (fun _ ↦ by simp)
end ZModTwoAction
end DualNumber
namespace Bialgebra.SmashProduct
section Witnesses
open scoped DualNumber
/-- Positive `[Nontrivial]` witness for `IsCovariantPair`. -/
theorem exists_isCovariantPair : ∃ (k A H B : Type) (_ : CommRing k) (_ : Ring H) (_ : Bialgebra k
    H) (_ : Ring A) (_ : Nontrivial A) (_ : Algebra k A) (_ : Module H A) (_ : IsScalarTower k H A)
    (_ : LeftModuleAlgebra k H A) (_ : Ring B) (_ : Nontrivial B) (_ : Algebra k B) (f : A →ₐ[k] B)
    (g : H →ₐ[k] B), Function.Injective f ∧ Function.Injective g ∧ IsCovariantPair f g := by
  refine ⟨ℤ, DualNumber ℤ, MonoidAlgebra ℤ (Multiplicative (ZMod 2)), SmashProduct ℤ (DualNumber ℤ)
    (MonoidAlgebra ℤ (Multiplicative (ZMod 2))), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, includeLeft_injective.nontrivial, inferInstance, includeLeft, includeRight,
    includeLeft_injective, fun h₁ h₂ heq ↦ ?_, isCovariantPair_includeLeft_includeRight⟩
  let p : SmashProduct ℤ (DualNumber ℤ) (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) →ₗ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (ZMod 2)) := (_root_.TensorProduct.lid ℤ _).toLinearMap ∘ₗ
    (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap.rTensor _ ∘ₗ (toTensorLinearEquiv ℤ _ _).toLinearMap
  simpa [p] using congrArg p heq

/-- Negative `[Nontrivial]` witness for `IsCovariantPair`. -/
theorem exists_not_isCovariantPair : ∃ (k A H B : Type) (_ : CommRing k) (_ : Ring H) (_ : Bialgebra
    k H) (_ : Ring A) (_ : Nontrivial A) (_ : Algebra k A) (_ : Module H A) (_ : IsScalarTower k H
    A) (_ : LeftModuleAlgebra k H A) (_ : Ring B) (_ : Nontrivial B) (_ : Algebra k B) (f : A →ₐ[k]
    B) (g : H →ₐ[k] B), ¬ IsCovariantPair f g := by
  refine ⟨ℤ, DualNumber ℤ, MonoidAlgebra ℤ (Multiplicative (ZMod 2)), DualNumber ℤ, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    AlgHom.id ℤ (DualNumber ℤ), (Algebra.ofId ℤ (DualNumber ℤ)).comp
      (Bialgebra.counitAlgHom ℤ (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))), fun hcov ↦ ?_⟩
  let δ₁ : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1
  have hsnd := congrArg TrivSqZeroExt.snd (hcov.mul_eq_sum
    (⟨{()}, fun _ ↦ δ₁, fun _ ↦ δ₁, by simp [δ₁]⟩ : Coalgebra.Repr ℤ δ₁ Unit) DualNumber.eps)
  simp [δ₁] at hsnd
end Witnesses
end Bialgebra.SmashProduct
namespace HopfAlgebra.SweedlerFour
section SmashRealization
open Bialgebra.SmashProduct
open scoped DualNumber
variable (R : Type*) [CommRing R]
/-- Canonical $R$-algebra homomorphism `DualNumber R →ₐ[R] SweedlerFour R` (`eps ↦ x`). -/
def fromDualNumberAlgHom : DualNumber R →ₐ[R] SweedlerFour R := DualNumber.lift ⟨(Algebra.ofId R
    (SweedlerFour R), x), x_mul_x, fun r ↦ (Algebra.commutes r x).symm⟩

/-- Unfolding equation for `HopfAlgebra.SweedlerFour.fromDualNumberAlgHom`. -/
theorem fromDualNumberAlgHom_def : fromDualNumberAlgHom R = DualNumber.lift ⟨(Algebra.ofId R
    (SweedlerFour R), x), x_mul_x, fun r ↦ (Algebra.commutes r x).symm⟩ := rfl

/-- Image of the dual number generator `DualNumber.eps` under `fromDualNumberAlgHom R`. -/
@[simp, grind =] theorem fromDualNumberAlgHom_eps : fromDualNumberAlgHom R DualNumber.eps = x :=
    DualNumber.lift_apply_eps _

/-- Image of a scalar `TrivSqZeroExt.inl r` under `fromDualNumberAlgHom R`. -/
@[simp, grind =] theorem fromDualNumberAlgHom_inl (r : R) : fromDualNumberAlgHom R
    (TrivSqZeroExt.inl r) = algebraMap R (SweedlerFour R) r := by simp [fromDualNumberAlgHom_def]

/-- Canonical $R$-algebra homomorphism sending $\delta_1 \mapsto g$ in `SweedlerFour R`. -/
@[no_expose] noncomputable def fromZModTwoAlgHom :
    MonoidAlgebra R (Multiplicative (ZMod 2)) →ₐ[R] SweedlerFour R := liftZModTwo g g_mul_g

/-- Image of the identity basis element `MonoidAlgebra.single 1 c` under `fromZModTwoAlgHom R`. -/
@[simp, grind =] theorem fromZModTwoAlgHom_single_one_elem (c : R) : fromZModTwoAlgHom R
    (MonoidAlgebra.single (1 : Multiplicative (ZMod 2)) c) = algebraMap R (SweedlerFour R) c :=
    liftZModTwo_single_one_elem (g : SweedlerFour R) g_mul_g c

/-- Image of `MonoidAlgebra.single (Multiplicative.ofAdd 0) c` under `fromZModTwoAlgHom R`. -/
@[grind =] theorem fromZModTwoAlgHom_single_zero (c : R) : fromZModTwoAlgHom R (MonoidAlgebra.single
    (Multiplicative.ofAdd (0 : ZMod 2)) c) = algebraMap R (SweedlerFour R) c :=
    liftZModTwo_single_zero (g : SweedlerFour R) g_mul_g c

/-- Image of `MonoidAlgebra.single (Multiplicative.ofAdd 1) c` under `fromZModTwoAlgHom R`. -/
@[simp, grind =] theorem fromZModTwoAlgHom_single_one (c : R) : fromZModTwoAlgHom R
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) c) = c • (g : SweedlerFour R) :=
    liftZModTwo_single_one (g : SweedlerFour R) g_mul_g c

/-- `fromDualNumberAlgHom R` and `fromZModTwoAlgHom R` form a covariant pair into $H_4(R)$. -/
theorem isCovariantPair_fromDualNumber_fromZModTwo : IsCovariantPair (fromDualNumberAlgHom R)
    (fromZModTwoAlgHom R) := by
  rw [isCovariantPair_iff]; intro h z; induction h using MonoidAlgebra.induction_linear with
  | zero =>
    rw [← covariantRhsMap_comul_eq_sum _ _ (ℛ R _) z, covariantRhsMap_comul_eq_sum _ _
      (⟨∅, Empty.elim, Empty.elim, by simp⟩ : Coalgebra.Repr R _ Empty) z]; simp
  | add h₁ h₂ ih₁ ih₂ =>
    rw [map_add, add_mul, ih₁, ih₂, ← covariantRhsMap_comul_eq_sum _ _ (ℛ R h₁) z,
      ← covariantRhsMap_comul_eq_sum _ _ (ℛ R h₂) z,
      ← covariantRhsMap_comul_eq_sum _ _ (ℛ R (h₁ + h₂)) z, map_add, map_add]
  | single m c =>
    rw [← covariantRhsMap_comul_eq_sum _ _ (ℛ R _) z, covariantRhsMap_comul_eq_sum _ _
      (⟨{()}, fun _ ↦ MonoidAlgebra.single m 1, fun _ ↦ MonoidAlgebra.single m c,
        by simp [MonoidAlgebra.comul_single]⟩ : Coalgebra.Repr R _ Unit) z, Finset.sum_singleton]
    have hz : z = TrivSqZeroExt.inl z.fst + z.snd • DualNumber.eps := by
      rw [← DualNumber.inr_eq_smul_eps, TrivSqZeroExt.inl_fst_add_inr_snd_eq]
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = m := ⟨Multiplicative.toAdd m, rfl⟩
    rw [hz]
    rcases (by fin_cases a <;> [left; right] <;> rfl : a = 0 ∨ a = 1) with rfl | rfl <;>
      (ext <;> simp <;> ring)

/-- Explicit inverse $R$-algebra homomorphism out of `SweedlerFour R` via `liftAlgHom`. -/
noncomputable def toSmashDualNumberAlgHom : SweedlerFour R →ₐ[R]
    Bialgebra.SmashProduct R (DualNumber R) (MonoidAlgebra R (Multiplicative (ZMod 2))) :=
  liftAlgHom (includeRight (k := R) (A := DualNumber R)
      (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R)))
    (includeLeft (k := R) (H := MonoidAlgebra R (Multiplicative (ZMod 2)))
      (DualNumber.eps : DualNumber R))
    (by rw [includeRight_apply, includeLeft_apply, smash_one_mul_smash,
          smash_mul_smash_of_isGroupLikeElem 1 DualNumber.eps
            (MonoidAlgebra.isGroupLikeElem_single_one _) 1]; simp)
    (by have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := rfl
        rw [sq, ← map_mul, MonoidAlgebra.single_mul_single, h11, mul_one,
          ← MonoidAlgebra.one_def, map_one])
    (by rw [sq, ← map_mul, DualNumber.eps_mul_eps, map_zero])

/-- Image of the group-like generator `g` under `toSmashDualNumberAlgHom R`. -/
@[simp, grind =] theorem toSmashDualNumberAlgHom_g : toSmashDualNumberAlgHom R g = includeRight
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : R)) := liftAlgHom_g _ _ _ _ _

/-- Image of the skew-primitive generator `x` under `toSmashDualNumberAlgHom R`. -/
@[simp, grind =] theorem toSmashDualNumberAlgHom_x : toSmashDualNumberAlgHom R x = includeLeft
    (DualNumber.eps : DualNumber R) := liftAlgHom_x _ _ _ _ _

/-- Explicit smash realization $R[\varepsilon] \# R[\mathbb{Z}/2\mathbb{Z}] \simeq_R H_4(R)$. -/
noncomputable def smashDualNumberAlgEquiv : Bialgebra.SmashProduct R (DualNumber R) (MonoidAlgebra R
    (Multiplicative (ZMod 2))) ≃ₐ[R] SweedlerFour R := AlgEquiv.ofAlgHom
    (Bialgebra.SmashProduct.lift (fromDualNumberAlgHom R) (fromZModTwoAlgHom R)
    (isCovariantPair_fromDualNumber_fromZModTwo R)) (toSmashDualNumberAlgHom R) (algHom_ext (by
    simp) (by simp)) (Bialgebra.SmashProduct.algHom_ext (DualNumber.algHom_ext (by simp)) (by
      apply AlgHom.toLinearMap_injective; ext m : 1
      obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = m := ⟨Multiplicative.toAdd m, rfl⟩
      rcases (by fin_cases a <;> [left; right] <;> rfl : a = 0 ∨ a = 1) with rfl | rfl
      · ext1; change (toSmashDualNumberAlgHom R) ((Bialgebra.SmashProduct.lift
          (fromDualNumberAlgHom R) (fromZModTwoAlgHom R)
          (isCovariantPair_fromDualNumber_fromZModTwo R)) (includeRight 1)) = includeRight 1
        rw [map_one, map_one, map_one]
      · ext1; simp))

/-- Unfolding equation for the underlying algebra homomorphism of `smashDualNumberAlgEquiv R`. -/
theorem smashDualNumberAlgEquiv_def : (smashDualNumberAlgEquiv R : Bialgebra.SmashProduct R
    (DualNumber R) (MonoidAlgebra R (Multiplicative (ZMod 2))) →ₐ[R] SweedlerFour R) =
    Bialgebra.SmashProduct.lift (fromDualNumberAlgHom R) (fromZModTwoAlgHom R)
    (isCovariantPair_fromDualNumber_fromZModTwo R) := rfl

/-- Evaluation of `smashDualNumberAlgEquiv R` on a pure smash tensor `smash R z h`. -/
@[simp, grind =] theorem smashDualNumberAlgEquiv_smash (z : DualNumber R) (h : MonoidAlgebra R
    (Multiplicative (ZMod 2))) : smashDualNumberAlgEquiv R (smash R z h) = fromDualNumberAlgHom R z
    * fromZModTwoAlgHom R h := rfl

/-- Image of `smash R DualNumber.eps 1` under `smashDualNumberAlgEquiv R`. -/
@[grind =] theorem smashDualNumberAlgEquiv_eps_one :
    smashDualNumberAlgEquiv R (smash R DualNumber.eps 1) = x := by simp

/-- Image of `smash R 1 δ₁` under `smashDualNumberAlgEquiv R`. -/
@[grind =] theorem smashDualNumberAlgEquiv_one_single_one : smashDualNumberAlgEquiv R (smash R 1
    (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1)) = g := by simp

/-- Evaluation of the inverse equivalence `(smashDualNumberAlgEquiv R).symm`. -/
@[simp, grind =] theorem smashDualNumberAlgEquiv_symm_apply (w : SweedlerFour R) :
    (smashDualNumberAlgEquiv R).symm w = toSmashDualNumberAlgHom R w := rfl
end SmashRealization
end HopfAlgebra.SweedlerFour
namespace HopfAlgebra
/-- The **opposite convolution dual** $(H^*)^{\mathrm{op}}$ on `(ConvolutionDual k H)ᵐᵒᵖ`. -/
def OppositeConvolutionDual (k H : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H] :
    Type _ := (TauCeti.ConvolutionDual k H)ᵐᵒᵖ
namespace OppositeConvolutionDual
section Module
variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H]
/-- Additive commutative monoid structure on `OppositeConvolutionDual k H`. -/
instance instAddCommMonoid : AddCommMonoid (OppositeConvolutionDual k H) :=
  inferInstanceAs (AddCommMonoid (TauCeti.ConvolutionDual k H)ᵐᵒᵖ)

/-- $k$-module structure on `OppositeConvolutionDual k H`. -/
instance instModule : Module k (OppositeConvolutionDual k H) :=
  inferInstanceAs (Module k (TauCeti.ConvolutionDual k H)ᵐᵒᵖ)

/-- Canonical element $\mathrm{op}(\varphi) \in (H^*)^{\mathrm{op}}$. -/
def op (φ : TauCeti.ConvolutionDual k H) : OppositeConvolutionDual k H := MulOpposite.op φ

/-- Underlying element $\mathrm{unop}(x) \in \mathrm{ConvolutionDual}\;k\;H$. -/
def unop (x : OppositeConvolutionDual k H) : TauCeti.ConvolutionDual k H := MulOpposite.unop x

/-- Unfolding equation for `HopfAlgebra.OppositeConvolutionDual.op`. -/
theorem op_def (φ : TauCeti.ConvolutionDual k H) : op φ = MulOpposite.op φ := rfl

/-- Unfolding equation for `HopfAlgebra.OppositeConvolutionDual.unop`. -/
theorem unop_def (x : OppositeConvolutionDual k H) : unop x = MulOpposite.unop x := rfl

/-- Left inverse cancellation `unop (op φ) = φ`. -/
@[simp, grind =] theorem unop_op (φ : TauCeti.ConvolutionDual k H) : unop (op φ) = φ := rfl

/-- Right inverse cancellation `op (unop x) = x`. -/
@[simp, grind =] theorem op_unop (x : OppositeConvolutionDual k H) : op (unop x) = x := rfl

/-- Extensionality for `OppositeConvolutionDual k H` via underlying linear functionals. -/
@[ext] theorem ext {x y : OppositeConvolutionDual k H} (h : (unop x).ofConv = (unop y).ofConv) : x =
    y := MulOpposite.unop_injective (WithConv.ofConv_injective h)

/-- Additivity of `HopfAlgebra.OppositeConvolutionDual.op`. -/
@[simp, grind =] theorem op_add (φ ψ : TauCeti.ConvolutionDual k H) :
    op (φ + ψ) = op φ + op ψ := rfl

/-- Zero preservation of `HopfAlgebra.OppositeConvolutionDual.op`. -/
@[simp, grind =] theorem op_zero : op (0 : TauCeti.ConvolutionDual k H) = 0 := rfl

/-- Scalar-multiplication compatibility of `HopfAlgebra.OppositeConvolutionDual.op`. -/
@[simp, grind =] theorem op_smul (c : k) (φ : TauCeti.ConvolutionDual k H) :
    op (c • φ) = c • op φ := rfl

variable (k H) in
/-- $k$-linear equivalence onto `OppositeConvolutionDual k H`. -/
def opLinearEquiv : TauCeti.ConvolutionDual k H ≃ₗ[k] OppositeConvolutionDual k H :=
    MulOpposite.opLinearEquiv k

/-- Evaluation of `HopfAlgebra.OppositeConvolutionDual.opLinearEquiv`. -/
@[simp, grind =] theorem opLinearEquiv_apply (φ : TauCeti.ConvolutionDual k H) : opLinearEquiv k H φ
    = op φ := rfl

/-- Evaluation of the inverse equivalence `(OppositeConvolutionDual.opLinearEquiv k H).symm`. -/
@[simp, grind =] theorem opLinearEquiv_symm_apply (x : OppositeConvolutionDual k H) : (opLinearEquiv
    k H).symm x = unop x := rfl

variable (k H) in
/-- $k$-linear equivalence `OppositeConvolutionDual k H ≃ₗ[k] Module.Dual k H`. -/
def toDualLinearEquiv : OppositeConvolutionDual k H ≃ₗ[k] Module.Dual k H := (opLinearEquiv k
    H).symm.trans (WithConv.linearEquiv k (Module.Dual k H))

/-- Unfolding equation for `HopfAlgebra.OppositeConvolutionDual.toDualLinearEquiv`. -/
theorem toDualLinearEquiv_def : toDualLinearEquiv k H = (opLinearEquiv k H).symm.trans
    (WithConv.linearEquiv k (Module.Dual k H)) := rfl

/-- Evaluation of `HopfAlgebra.OppositeConvolutionDual.toDualLinearEquiv`. -/
@[simp, grind =] theorem toDualLinearEquiv_apply (x : OppositeConvolutionDual k H) :
    toDualLinearEquiv k H x = (unop x).ofConv := rfl

/-- Evaluation of the inverse equivalence `(OppositeConvolutionDual.toDualLinearEquiv k H).symm`. -/
@[simp, grind =] theorem toDualLinearEquiv_symm_apply (f : Module.Dual k H) : (toDualLinearEquiv k
    H).symm f = op (WithConv.toConv f) := rfl
end Module
section AddCommGroup
variable {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H]
/-- Additive commutative group structure on `OppositeConvolutionDual k H`. -/
instance instAddCommGroup : AddCommGroup (OppositeConvolutionDual k H) := inferInstanceAs
    (AddCommGroup (TauCeti.ConvolutionDual k H)ᵐᵒᵖ)
end AddCommGroup
section CoalgebraAction
variable {k H : Type*} [CommSemiring k] [AddCommMonoid H] [Module k H] [Coalgebra k H]
/-- Opposite convolution semiring structure on `OppositeConvolutionDual k H`. -/
noncomputable instance instSemiring : Semiring (OppositeConvolutionDual k H) := inferInstanceAs
    (Semiring (TauCeti.ConvolutionDual k H)ᵐᵒᵖ)

/-- Opposite convolution $k$-algebra structure on `OppositeConvolutionDual k H`. -/
noncomputable instance instAlgebra : Algebra k (OppositeConvolutionDual k H) := inferInstanceAs
    (Algebra k (TauCeti.ConvolutionDual k H)ᵐᵒᵖ)

/-- Opposite multiplication law `op φ * op ψ = op (ψ * φ)`. -/
@[simp, grind =] theorem op_mul (φ ψ : TauCeti.ConvolutionDual k H) :
    op φ * op ψ = op (ψ * φ) := rfl

/-- Unit preservation `op 1 = 1` in `OppositeConvolutionDual k H`. -/
@[simp, grind =] theorem op_one : op (1 : TauCeti.ConvolutionDual k H) = 1 := rfl

private lemma map_op_mul (u v : TauCeti.ConvolutionDual k H ⊗[k] TauCeti.ConvolutionDual k H) :
    TensorProduct.map (opLinearEquiv k H).toLinearMap (opLinearEquiv k H).toLinearMap (u * v) =
    TensorProduct.map (opLinearEquiv k H).toLinearMap (opLinearEquiv k H).toLinearMap v *
    TensorProduct.map (opLinearEquiv k H).toLinearMap (opLinearEquiv k H).toLinearMap u := by
  let _ : Semiring (TauCeti.ConvolutionDual k H) := inferInstance
  let _ : Algebra k (TauCeti.ConvolutionDual k H) := inferInstance
  let _ : Semiring (TauCeti.ConvolutionDual k H ⊗[k] TauCeti.ConvolutionDual k H) := inferInstance
  refine TensorProduct.inductionOn u (fun a b ↦ TensorProduct.inductionOn v (fun c d ↦ ?_)
    fun _ _ hv₁ hv₂ ↦ by rw [mul_add, map_add, map_add, add_mul, hv₁, hv₂])
    fun _ _ hu₁ hu₂ ↦ by rw [add_mul, map_add, map_add, mul_add, hu₁, hu₂]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul]; rfl

private lemma lid_rTensor_comul_eq_sum {ι : Type*} (f : Module.Dual k H) {x : H} (r : Coalgebra.Repr
    k x ι) : _root_.TensorProduct.lid k H (f.rTensor H (Coalgebra.comul x)) = ∑ i ∈ r.index, f
    (r.left i) • r.right i := by
  rw [← r.eq, map_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

variable (k H) in
/-- Left representation $(H^*)^{\mathrm{op}} \to_k \mathrm{End}_k(H)$. -/
noncomputable def actionAlgHom : OppositeConvolutionDual k H →ₐ[k] Module.End k H :=
  AlgHom.ofLinearMap
    { toFun := fun φ ↦ (_root_.TensorProduct.lid k H).toLinearMap ∘ₗ
        ((unop φ).ofConv).rTensor H ∘ₗ Coalgebra.comul
      map_add' := fun φ ψ ↦ LinearMap.ext fun x ↦ by
        change _root_.TensorProduct.lid k H (((unop φ).ofConv + (unop ψ).ofConv).rTensor H _) = _
        rw [LinearMap.rTensor_add, LinearMap.add_apply, map_add]; rfl
      map_smul' := fun c φ ↦ LinearMap.ext fun x ↦ by
        change _root_.TensorProduct.lid k H ((c • (unop φ).ofConv).rTensor H _) = _
        rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul]; rfl }
    (LinearMap.ext fun x ↦ by
      change _root_.TensorProduct.lid k H (Coalgebra.counit.rTensor H _) = x; simp)
    (fun φ ψ ↦ LinearMap.ext fun x ↦ by
      change _root_.TensorProduct.lid k H (((unop ψ * unop φ).ofConv).rTensor H (Coalgebra.comul x))
        = _root_.TensorProduct.lid k H (((unop φ).ofConv).rTensor H (Coalgebra.comul
          (_root_.TensorProduct.lid k H (((unop ψ).ofConv).rTensor H (Coalgebra.comul x)))))
      let r := ℛ k x; rw [lid_rTensor_comul_eq_sum _ r, lid_rTensor_comul_eq_sum _ r,
        map_sum, map_sum, map_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        ((sum_coassoc_smul ((unop ψ).ofConv) (LinearMap.mk₂ k (fun a b ↦ (unop φ).ofConv a • b)
          (fun _ _ _ ↦ by rw [map_add, add_smul]) (fun _ _ _ ↦ by rw [map_smul, smul_assoc])
          (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _)) r).trans
          (Finset.sum_congr rfl fun i _ ↦ ?_))
      · simp [(ℛ k (r.left i)).convMul_apply, Finset.sum_smul, smul_smul]
      · rw [map_smul, map_smul, map_smul, lid_rTensor_comul_eq_sum _ (ℛ k (r.right i)),
          Finset.smul_sum]; rfl)

/-- Unfolding equation for `HopfAlgebra.OppositeConvolutionDual.actionAlgHom`. -/
theorem actionAlgHom_def (φ : OppositeConvolutionDual k H) (x : H) : actionAlgHom k H φ x =
    _root_.TensorProduct.lid k H (((unop φ).ofConv).rTensor H (Coalgebra.comul x)) := rfl

/-- Left `OppositeConvolutionDual k H`-module structure on $H$. -/
noncomputable instance instModuleSelf : Module (OppositeConvolutionDual k H) H := Module.compHom H
    (actionAlgHom k H).toRingHom

/-- Scalar-tower compatibility of $k$ and `OppositeConvolutionDual k H` on $H$. -/
instance instIsScalarTowerSelf : IsScalarTower k (OppositeConvolutionDual k H) H :=
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    change actionAlgHom k H (algebraMap k _ c) x = c • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; rfl

/-- Unfolding equation for the left hit action of `OppositeConvolutionDual k H` on `H`. -/
theorem smul_def (φ : OppositeConvolutionDual k H) (x : H) : φ • x = _root_.TensorProduct.lid k H
    (((unop φ).ofConv).rTensor H (Coalgebra.comul x)) := rfl

/-- Sweedler sum formula for the left hit action of `OppositeConvolutionDual k H` on $H$. -/
theorem smul_eq_sum {ι : Type*} (φ : OppositeConvolutionDual k H) {x : H} (r : Coalgebra.Repr k x ι)
    : φ • x = ∑ i ∈ r.index, (unop φ).ofConv (r.left i) • r.right i := lid_rTensor_comul_eq_sum
    (unop φ).ofConv r
end CoalgebraAction
section Ring
variable {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
/-- Opposite convolution ring structure on `OppositeConvolutionDual k H`. -/
noncomputable instance instRing : Ring (OppositeConvolutionDual k H) := inferInstanceAs (Ring
    (TauCeti.ConvolutionDual k H)ᵐᵒᵖ)
end Ring
section AlgebraCoalgebra
variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H] [Module.Finite k H]
    [Module.Projective k H]
/-- Coalgebra structure on `OppositeConvolutionDual k H` inherited from `MulOpposite`. -/
noncomputable instance instCoalgebra : Coalgebra k (OppositeConvolutionDual k H) := inferInstanceAs
    (Coalgebra k (TauCeti.ConvolutionDual k H)ᵐᵒᵖ)

/-- Comultiplication on `OppositeConvolutionDual k H` evaluated at `op φ`. -/
@[simp, grind =] theorem comul_op (φ : TauCeti.ConvolutionDual k H) : Coalgebra.comul (R := k) (op
    φ) = TensorProduct.map (opLinearEquiv k H).toLinearMap (opLinearEquiv k H).toLinearMap
    (Coalgebra.comul φ) := rfl

private lemma counit_op (φ : TauCeti.ConvolutionDual k H) : Coalgebra.counit (op φ) =
  Coalgebra.counit (R := k) φ := rfl

/-- Counit of `OppositeConvolutionDual k H` evaluated as evaluation at `1 : H`. -/
@[simp, grind =] theorem counit_apply (x : OppositeConvolutionDual k H) : Coalgebra.counit (R := k)
    x = (unop x).ofConv 1 := TauCeti.ConvolutionDual.counit_apply k H (unop x)

private lemma comul_op_eq_sum {ι : Type*} {φ : TauCeti.ConvolutionDual k H} (r : Coalgebra.Repr k φ
    ι) : Coalgebra.comul (R := k) (op φ) = ∑ i ∈ r.index, op (r.left i) ⊗ₜ[k] op (r.right i) := by
  rw [comul_op, ← r.eq, map_sum]; rfl
end AlgebraCoalgebra
section Bialgebra
variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [Module.Finite k H]
    [Module.Projective k H]
/-- Opposite bialgebra structure on `OppositeConvolutionDual k H`. -/
noncomputable instance instBialgebra : Bialgebra k (OppositeConvolutionDual k H) :=
  Bialgebra.mk' k (OppositeConvolutionDual k H) (by rw [← op_one, counit_op, Bialgebra.counit_one])
    (fun {x y} ↦ by rw [← op_unop x, ← op_unop y, op_mul, counit_op, counit_op, counit_op,
      Bialgebra.counit_mul, mul_comm])
    (by rw [← op_one, comul_op, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul]; rfl)
    (fun {x y} ↦ by rw [← op_unop x, ← op_unop y, op_mul, comul_op, Bialgebra.comul_mul,
      map_op_mul, comul_op, comul_op])

/-- Any finite projective $k$-bialgebra $H$ is a left $(H^*)^{\mathrm{op}}$-module algebra. -/
instance instLeftModuleAlgebraSelf : Bialgebra.LeftModuleAlgebra k (OppositeConvolutionDual k H) H
    where
  smul_mul_eq Φ x y := by
    obtain ⟨φ, rfl⟩ : ∃ φ, op φ = Φ := ⟨unop Φ, op_unop Φ⟩; let rx := ℛ k x; let ry := ℛ k y
    let rφ := ℛ k φ; rw [smul_eq_sum (op φ) (mulRepr rx ry)]
    change ∑ p ∈ rx.index ×ˢ ry.index, φ.ofConv (rx.left p.1 * ry.left p.2) •
        (rx.right p.1 * ry.right p.2) =
      Bialgebra.actMulLinearMap k (OppositeConvolutionDual k H) H (Coalgebra.comul (op φ)) x y
    rw [comul_op_eq_sum rφ, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_product]
    have hφ (a b : H) : φ.ofConv (a * b) =
        ∑ m ∈ rφ.index, (rφ.left m).ofConv a * (rφ.right m).ofConv b := by
      rw [← TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply k H φ a b, ← rφ.eq, map_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦
        TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply k H _ _ a b
    calc ∑ i ∈ rx.index, ∑ j ∈ ry.index,
            φ.ofConv (rx.left i * ry.left j) • (rx.right i * ry.right j)
        = ∑ i ∈ rx.index, ∑ j ∈ ry.index, ∑ m ∈ rφ.index, (((rφ.left m).ofConv (rx.left i) •
          rx.right i) * ((rφ.right m).ofConv (ry.left j) • ry.right j)) := Finset.sum_congr rfl fun
          _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [hφ, Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      _ = ∑ m ∈ rφ.index, (op (rφ.left m) • x) * (op (rφ.right m) • y) := by
          rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [smul_eq_sum (op (rφ.left m)) rx, smul_eq_sum (op (rφ.right m)) ry,
            Finset.sum_mul_sum, Finset.sum_comm]; rfl
      _ = _ := Finset.sum_congr rfl fun m _ ↦ (Bialgebra.actMulLinearMap_tmul _ _ x y).symm
  smul_one_eq Φ := by
    rw [← op_unop Φ, smul_eq_sum _ ⟨{()}, fun _ ↦ 1, fun _ ↦ 1,
      by simp [Algebra.TensorProduct.one_def]⟩, Finset.sum_singleton, counit_apply, unop_op]
end Bialgebra
end OppositeConvolutionDual
section FiniteCoevaluation
variable (k H : Type*) [CommSemiring k] [AddCommMonoid H] [Module k H] [Module.Finite k H]
    [Module.Projective k H]
private noncomputable def coevDualLeft : Module.Dual k H ⊗[k] H :=
  (dualTensorHomEquiv k H H).symm LinearMap.id

/-- Finite projective coevaluation tensor $\sum_i e_i \otimes e^i \in H \otimes_k H^*$. -/
noncomputable def finiteCoevaluation : H ⊗[k] Module.Dual k H :=
  TensorProduct.comm k (Module.Dual k H) H ((dualTensorHomEquiv k H H).symm LinearMap.id)

/-- Unfolding equation for `HopfAlgebra.finiteCoevaluation`. -/
theorem finiteCoevaluation_def : finiteCoevaluation k H =
    TensorProduct.comm k (Module.Dual k H) H ((dualTensorHomEquiv k H H).symm LinearMap.id) := rfl

private lemma dualTensorHom_coevDualLeft (x : H) : dualTensorHom k H H (coevDualLeft k H) x = x :=
  by simp [coevDualLeft]
end FiniteCoevaluation
section BlattnerMontgomeryHom
open Bialgebra.SmashProduct OppositeConvolutionDual
variable (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] [Module.Finite k H]
    [Module.Projective k H]
/-- Left multiplication on $H$ and `actionAlgHom k H` form a covariant pair into `End k H`. -/
theorem isCovariantPair_lsmul_oppositeConvolutionDual :
    IsCovariantPair (Algebra.lsmul k k H : H →ₐ[k] Module.End k H) (actionAlgHom k H) :=
  fun Φ a ↦ LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, LinearMap.sum_apply]
    exact Bialgebra.LeftModuleAlgebra.smul_mul_eq_sum (k := k) (ℛ k Φ) a x

/-- Canonical Blattner–Montgomery map $H \# (H^*)^{\mathrm{op}} \to_k \mathrm{End}_k(H)$. -/
noncomputable def blattnerMontgomeryHom : Bialgebra.SmashProduct k H (OppositeConvolutionDual k H)
    →ₐ[k] Module.End k H := Bialgebra.SmashProduct.lift (Algebra.lsmul k k H : H →ₐ[k] Module.End k
    H) (actionAlgHom k H) (isCovariantPair_lsmul_oppositeConvolutionDual k H)

/-- Unfolding equation for `HopfAlgebra.blattnerMontgomeryHom`. -/
theorem blattnerMontgomeryHom_def : blattnerMontgomeryHom k H = Bialgebra.SmashProduct.lift
    (Algebra.lsmul k k H : H →ₐ[k] Module.End k H) (actionAlgHom k H)
    (isCovariantPair_lsmul_oppositeConvolutionDual k H) := rfl

/-- Evaluation of `HopfAlgebra.blattnerMontgomeryHom` on a pure smash tensor `smash k a Φ`. -/
@[simp, grind =] theorem blattnerMontgomeryHom_smash_apply (a : H) (Φ : OppositeConvolutionDual k H)
    (x : H) : blattnerMontgomeryHom k H (smash k a Φ) x = a * (Φ • x) := rfl
end BlattnerMontgomeryHom
section BmBilinearInv
open Bialgebra.SmashProduct OppositeConvolutionDual
variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H]
private noncomputable def bmRankOneStep (ψ : Module.Dual k H) (u : H) : H ⊗[k] Module.Dual k H →ₗ[k]
    Bialgebra.SmashProduct k H (OppositeConvolutionDual k H) := (toTensorLinearEquiv k H
    (OppositeConvolutionDual k H)).symm.toLinearMap ∘ₗ TensorProduct.map (LinearMap.mulLeft k u ∘ₗ
    antipode k) ((opLinearEquiv k H).toLinearMap ∘ₗ LinearMap.mulLeft k (WithConv.toConv ψ) ∘ₗ
    (WithConv.linearEquiv k (Module.Dual k H)).symm.toLinearMap)

/-- Bilinear coevaluation-antipode pairing underlying `blattnerMontgomeryInvLinearMap`. -/
@[no_expose] noncomputable def bmBilinearInv :
    (Module.Dual k H ⊗[k] H) →ₗ[k] H ⊗[k] Module.Dual k H →ₗ[k]
    Bialgebra.SmashProduct k H (OppositeConvolutionDual k H) :=
  TensorProduct.lift <| LinearMap.mk₂ k (bmRankOneStep k H)
    (fun ψ₁ ψ₂ _ ↦ by ext v φ; simp [bmRankOneStep, add_mul])
    (fun c ψ u ↦ TensorProduct.ext' fun v φ ↦ by
      let _ : Algebra k (TauCeti.ConvolutionDual k H) := inferInstance
      change smash k (u * antipode k v) (op ((c • WithConv.toConv ψ) * WithConv.toConv φ)) =
        c • smash k (u * antipode k v) (op (WithConv.toConv ψ * WithConv.toConv φ))
      rw [Algebra.smul_mul_assoc, op_smul, smash_smul, smul_smash])
    (fun _ u₁ u₂ ↦ by ext v φ; simp [bmRankOneStep, add_mul])
    (fun c _ u ↦ by ext v φ; simp [bmRankOneStep, Algebra.smul_mul_assoc])

/-- Evaluation of `HopfAlgebra.bmBilinearInv` on pure tensors `ψ ⊗ₜ u` and `v ⊗ₜ φ`. -/
@[simp, grind =] theorem bmBilinearInv_tmul (ψ φ : Module.Dual k H) (u v : H) : bmBilinearInv k H
    (ψ ⊗ₜ[k] u) (v ⊗ₜ[k] φ) = smash k (u * antipode k v) (op (WithConv.toConv ψ *
      WithConv.toConv φ)) := by rfl
end BmBilinearInv
section BlattnerMontgomery
open Bialgebra.SmashProduct OppositeConvolutionDual
variable (k H : Type*) [CommSemiring k] [Semiring H] [HopfAlgebra k H] [Module.Finite k H]
    [Module.Projective k H]
/-- Explicit $k$-linear inverse $\Xi : \mathrm{End}_k(H) \to_k H \# (H^*)^{\mathrm{op}}$. -/
noncomputable def blattnerMontgomeryInvLinearMap : Module.End k H →ₗ[k] Bialgebra.SmashProduct k H
    (OppositeConvolutionDual k H) := LinearMap.flip (bmBilinearInv k H) (finiteCoevaluation k H) ∘ₗ
    (dualTensorHomEquiv k H H).symm.toLinearMap

/-- Unfolding equation for `HopfAlgebra.blattnerMontgomeryInvLinearMap`. -/
theorem blattnerMontgomeryInvLinearMap_def (T : Module.End k H) : blattnerMontgomeryInvLinearMap k H
    T = LinearMap.flip (bmBilinearInv k H) (finiteCoevaluation k H) ((dualTensorHomEquiv k H H).symm
    T) := rfl

private noncomputable def smashEvalEquiv : Bialgebra.SmashProduct k H (OppositeConvolutionDual k H)
    ≃ₗ[k] Module.End k H := ((toTensorLinearEquiv k H (OppositeConvolutionDual k H)).trans
    (TensorProduct.congr (LinearEquiv.refl k H) (toDualLinearEquiv k H))).trans ((TensorProduct.comm
    k H (Module.Dual k H)).trans (dualTensorHomEquiv k H H))

private lemma sum_apply_coevDualLeft {ι M : Type*} [AddCommMonoid M] [Module k M] (s : Finset ι) (c
    : ι → k) (z : ι → H) (L : ι → H →ₗ[k] M) (F : Module.Dual k H ⊗[k] H →ₗ[k] M) (hF : ∀ (φ :
    Module.Dual k H) (v : H), F (φ ⊗ₜ[k] v) = ∑ i ∈ s, c i • (φ (z i) • L i v)) : F (coevDualLeft k
    H) = ∑ i ∈ s, c i • L i (z i) := by
  have hEq : F = ∑ i ∈ s, c i • (L i ∘ₗ LinearMap.applyₗ (z i) ∘ₗ dualTensorHom k H H) :=
    TensorProduct.ext' fun φ v ↦ by
      rw [hF φ v, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_smul]
  rw [hEq, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [dualTensorHom_coevDualLeft]

/-- `blattnerMontgomeryInvLinearMap k H` is a right inverse to `blattnerMontgomeryHom k H`. -/
theorem blattnerMontgomery_right_inv (T : Module.End k H) : blattnerMontgomeryHom k H
    (blattnerMontgomeryInvLinearMap k H T) = T := by
  obtain ⟨w, rfl⟩ : ∃ w, dualTensorHomEquiv k H H w = T := (dualTensorHomEquiv k H H).surjective T
  rw [blattnerMontgomeryInvLinearMap_def, LinearEquiv.symm_apply_apply]
  suffices hAll : ((blattnerMontgomeryHom k H).toLinearMap ∘ₗ LinearMap.flip (bmBilinearInv k H)
    (finiteCoevaluation k H)) = dualTensorHom k H H from LinearMap.congr_fun hAll w
  refine TensorProduct.ext' fun ψ u ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, dualTensorHom_apply]; let rx := ℛ k x
  let evalEnd : Module.Dual k H ⊗[k] H →ₗ[k] H := LinearMap.applyₗ x ∘ₗ
    (blattnerMontgomeryHom k H).toLinearMap ∘ₗ bmRankOneStep k H ψ u ∘ₗ
      (TensorProduct.comm k (Module.Dual k H) H).toLinearMap; change evalEnd (coevDualLeft k H) = _
  have hStep : evalEnd (coevDualLeft k H) = ∑ i ∈ rx.index, ∑ j ∈ (ℛ k (rx.left i)).index,
      ψ ((ℛ k (rx.left i)).left j) • (u * antipode k ((ℛ k (rx.left i)).right j) * rx.right i) := by
    simpa [Finset.sum_sigma] using sum_apply_coevDualLeft k H (rx.index.sigma fun i ↦ (ℛ k (rx.left
      i)).index) (fun p ↦ ψ ((ℛ k (rx.left p.1)).left p.2)) (fun p ↦ (ℛ k (rx.left p.1)).right p.2)
      (fun p ↦ LinearMap.mulRight k (rx.right p.1) ∘ₗ LinearMap.mulLeft k u ∘ₗ antipode k) evalEnd
      fun φ v ↦ by
        rw [Finset.sum_sigma]; change (u * antipode k v) *
          (op (WithConv.toConv ψ * WithConv.toConv φ) • x) = _
        rw [smul_eq_sum _ rx, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [unop_op, (ℛ k (rx.left i)).convMul_apply, Finset.sum_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.mul_smul_comm, smul_smul]
  have hCo := sum_coassoc_smul ψ (LinearMap.mk₂ k (fun x₂ x₃ ↦ u * antipode k x₂ * x₃)
    (fun _ _ _ ↦ by rw [map_add, mul_add, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ Algebra.mul_smul_comm _ _ _)) rx
  simp only [LinearMap.mk₂_apply] at hCo; rw [hStep, hCo]
  simpa only [mul_assoc] using sum_smul_counit_cancel ψ u x
    (fun z₁ z₂ ↦ antipode k z₁ * z₂) (fun z ↦ sum_antipode_mul_eq_smul (ℛ k z))

private lemma smashEvalEquiv_invLinearMap_apply (T : Module.End k H) (y : H) : smashEvalEquiv k H
    (blattnerMontgomeryInvLinearMap k H T) y = ∑ i ∈ (ℛ k y).index, T ((ℛ k y).left i) * antipode k
    ((ℛ k y).right i) := by
  let ry := ℛ k y; have hEq : (LinearMap.applyₗ y ∘ₗ (smashEvalEquiv k H).toLinearMap ∘ₗ
      LinearMap.flip (bmBilinearInv k H) (finiteCoevaluation k H)) =
      ∑ i ∈ ry.index, LinearMap.mulRight k (antipode k (ry.right i)) ∘ₗ
        LinearMap.applyₗ (ry.left i) ∘ₗ dualTensorHom k H H := by
    apply TensorProduct.ext'; intro ψ u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.sum_apply, LinearMap.mulRight_apply,
      dualTensorHom_apply]
    simpa [bmBilinearInv, finiteCoevaluation, coevDualLeft, Algebra.smul_mul_assoc] using
      sum_apply_coevDualLeft k H ry.index (fun i ↦ ψ (ry.left i)) ry.right
        (fun _ ↦ LinearMap.mulLeft k u ∘ₗ antipode k)
        (LinearMap.applyₗ y ∘ₗ (smashEvalEquiv k H).toLinearMap ∘ₗ bmRankOneStep k H ψ u ∘ₗ
          (TensorProduct.comm k (Module.Dual k H) H).toLinearMap) fun φ v ↦ by
          change ((WithConv.toConv ψ * WithConv.toConv φ).ofConv y) • (u * antipode k v) = _
          rw [ry.convMul_apply, Finset.sum_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_smul]
  simpa [blattnerMontgomeryInvLinearMap_def, LinearMap.sum_apply] using
    LinearMap.congr_fun hEq ((dualTensorHomEquiv k H H).symm T)

/-- `blattnerMontgomeryInvLinearMap k H` is a left inverse to `blattnerMontgomeryHom k H`. -/
theorem blattnerMontgomery_left_inv (z : Bialgebra.SmashProduct k H (OppositeConvolutionDual k H)) :
    blattnerMontgomeryInvLinearMap k H (blattnerMontgomeryHom k H z) = z := by
  refine LinearMap.congr_fun (f := blattnerMontgomeryInvLinearMap k H ∘ₗ
    (blattnerMontgomeryHom k H).toLinearMap) (g := LinearMap.id) (linearMap_ext fun a Φ ↦ ?_) z
  obtain ⟨φ, rfl⟩ : ∃ φ, op φ = Φ := ⟨unop Φ, op_unop Φ⟩
  apply (smashEvalEquiv k H).injective; ext y; dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [AlgHom.toLinearMap_apply, smashEvalEquiv_invLinearMap_apply]
  change ∑ i ∈ (ℛ k y).index, blattnerMontgomeryHom k H (smash k a (op φ)) ((ℛ k y).left i) *
    antipode k ((ℛ k y).right i) = φ.ofConv y • a; let ry := ℛ k y
  have hExp : ∑ i ∈ ry.index, blattnerMontgomeryHom k H (smash k a (op φ)) (ry.left i) *
      antipode k (ry.right i) = ∑ i ∈ ry.index, ∑ j ∈ (ℛ k (ry.left i)).index,
        φ.ofConv ((ℛ k (ry.left i)).left j) •
          (a * (ℛ k (ry.left i)).right j * antipode k (ry.right i)) := Finset.sum_congr rfl
    fun i _ ↦ by
      rw [blattnerMontgomeryHom_smash_apply, smul_eq_sum _ (ℛ k (ry.left i)), unop_op,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hCo := sum_coassoc_smul φ.ofConv (LinearMap.mk₂ k
    (fun y₂ y₃ ↦ a * y₂ * antipode k y₃) (fun _ _ _ ↦ by rw [mul_add, add_mul])
    (fun _ _ _ ↦ by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add]) (fun _ _ _ ↦ by rw [map_smul, Algebra.mul_smul_comm])) ry
  simp only [LinearMap.mk₂_apply] at hCo; rw [hExp, hCo]
  simpa only [mul_assoc] using sum_smul_counit_cancel φ.ofConv a y
    (fun z₁ z₂ ↦ z₁ * antipode k z₂) (fun z ↦ sum_mul_antipode_eq_smul (ℛ k z))

/-- **Blattner–Montgomery finite duality** $H \# (H^*)^{\mathrm{op}} \simeq_k \mathrm{End}_k(H)$. -/
noncomputable def blattnerMontgomeryAlgEquiv : Bialgebra.SmashProduct k H (OppositeConvolutionDual k
    H) ≃ₐ[k] Module.End k H := AlgEquiv.ofLinearEquiv (LinearEquiv.ofLinearMap
    (blattnerMontgomeryHom k H).toLinearMap (blattnerMontgomeryInvLinearMap k H) (LinearMap.ext
    (blattnerMontgomery_right_inv k H)) (LinearMap.ext (blattnerMontgomery_left_inv k H)))
    (map_mul (blattnerMontgomeryHom k H))

/-- Unfolding equation for the underlying algebra homomorphism of `blattnerMontgomeryAlgEquiv`. -/
theorem blattnerMontgomeryAlgEquiv_def : (blattnerMontgomeryAlgEquiv k H : Bialgebra.SmashProduct k
    H (OppositeConvolutionDual k H) →ₐ[k] Module.End k H) = blattnerMontgomeryHom k H :=
  AlgHom.ext fun _ ↦ rfl

/-- Evaluation of `HopfAlgebra.blattnerMontgomeryAlgEquiv` via `blattnerMontgomeryHom`. -/
@[simp, grind =] theorem blattnerMontgomeryAlgEquiv_apply
    (z : Bialgebra.SmashProduct k H (OppositeConvolutionDual k H)) :
    blattnerMontgomeryAlgEquiv k H z = blattnerMontgomeryHom k H z := rfl

/-- Evaluation of `HopfAlgebra.blattnerMontgomeryAlgEquiv` on a pure smash tensor `smash k a Φ`. -/
@[grind =] theorem blattnerMontgomeryAlgEquiv_smash_apply (a : H) (Φ : OppositeConvolutionDual k H)
    (x : H) : blattnerMontgomeryAlgEquiv k H (smash k a Φ) x = a * (Φ • x) := rfl

/-- Evaluation of the inverse equivalence `(HopfAlgebra.blattnerMontgomeryAlgEquiv k H).symm`. -/
@[simp, grind =] theorem blattnerMontgomeryAlgEquiv_symm_apply (T : Module.End k H) :
    (blattnerMontgomeryAlgEquiv k H).symm T = blattnerMontgomeryInvLinearMap k H T := rfl
end BlattnerMontgomery
end HopfAlgebra
