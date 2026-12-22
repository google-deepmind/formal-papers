module

public import PaperLib.LinearAlgebra.TensorCoalgebra.ZinbielShuffle
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The Commutative Shuffle Bialgebra and Shuffle Hopf Algebra

This module introduces the type synonym `TauCeti.ShuffleTensorWords R M` ($T^{\mathrm{sh}}_R(M)$)
for `TauCeti.TensorWords R M` equipped with the unital shuffle product `TensorWords.shuffleMul`,
establishes its commutative $R$-semiring, $R$-algebra, deconcatenation $R$-coalgebra, and
commutative $R$-bialgebra structures together with functorial bialgebra morphisms over any
commutative semiring $R$, and over any commutative ring $R$ proves shuffle multiplicativity and
two-sided convolution
cancellation of the signed word-reversal antipode, registering the commutative $R$-Hopf algebra
instance and involutive $R$-algebra automorphism on `ShuffleTensorWords R M`.

## Main declarations

- `TauCeti.ShuffleTensorWords`, `TauCeti.ShuffleTensorWords.toShuffle`:
  the shuffle tensor-word carrier $T^{\mathrm{sh}}_R(M)$ and its canonical $R$-linear isomorphism
  from `TensorWords R M`.
- `TauCeti.ShuffleTensorWords.instCommSemiring`, `TauCeti.ShuffleTensorWords.instCommRing`,
  `TauCeti.ShuffleTensorWords.instAlgebra`, `TauCeti.ShuffleTensorWords.instCoalgebra`,
  `TauCeti.ShuffleTensorWords.instBialgebra`, `TauCeti.ShuffleTensorWords.mapBialgHom`:
  commutative shuffle $R$-bialgebra structure and functorial bialgebra homomorphisms
  $T^{\mathrm{sh}}_R(f)$.
- `TauCeti.ShuffleTensorWords.antipode`, `TauCeti.ShuffleTensorWords.antipode_mul`,
  `TauCeti.TensorWords.antipode_shuffleMul`,
  `TauCeti.TensorWords.sum_antipode_shuffleMul_deconcatenation`,
  `TauCeti.TensorWords.sum_shuffleMul_antipode_deconcatenation`:
  transported signed word-reversal antipode, shuffle multiplicativity, and two-sided convolution
  cancellation laws.
- `TauCeti.ShuffleTensorWords.instHopfAlgebra`,
  `TauCeti.ShuffleTensorWords.hopfAlgebra_antipode_eq`,
  `TauCeti.ShuffleTensorWords.antipodeAlgEquiv`:
  commutative $R$-Hopf algebra instance on `ShuffleTensorWords R M` and its involutive
  $R$-algebra automorphism.

## References

* Pierre J. Clavier, Douglas Modesto, *Coalgebras, bialgebras and Rota-Baxter algebras from
  shuffles of rooted forests*, arXiv:2501.02557 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace TauCeti

/-! ### 1. Type synonym `ShuffleTensorWords R M` and commutative shuffle bialgebra -/

/-- Type synonym of `TauCeti.TensorWords R M` equipped with the commutative shuffle algebra,
shuffle bialgebra, and (over commutative rings) shuffle Hopf algebra structures, realizing
$T^{\mathrm{sh}}_R(M)$. -/
structure ShuffleTensorWords (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] where
  /-- Wraps an element of `TensorWords R M` in `ShuffleTensorWords R M`. -/
  mk ::
  /-- Extracts the underlying tensor word in `TensorWords R M`. -/
  ofShuffle : TensorWords R M

namespace ShuffleTensorWords

section ModuleAndAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two elements of `ShuffleTensorWords R M` are equal if their underlying tensor words agree. -/
@[ext]
theorem ext {x y : ShuffleTensorWords R M} (h : x.ofShuffle = y.ofShuffle) : x = y := by
  cases x; cases y; cases h; rfl

/-- Additive commutative monoid structure on `ShuffleTensorWords R M` transported from
`TensorWords R M`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (ShuffleTensorWords R M) where
  add x y := ⟨x.ofShuffle + y.ofShuffle⟩
  zero := ⟨0⟩
  nsmul n x := ⟨n • x.ofShuffle⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_smul ℕ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  add_comm _ _ := ext (add_comm _ _)

/-- $R$-module structure on `ShuffleTensorWords R M` transported from `TensorWords R M`. -/
noncomputable instance instModule : Module R (ShuffleTensorWords R M) where
  smul r x := ⟨r • x.ofShuffle⟩
  one_smul _ := ext (one_smul R _)
  mul_smul r s _ := ext (mul_smul r s _)
  smul_zero r := ext (smul_zero r)
  smul_add r _ _ := ext (smul_add r _ _)
  add_smul r s _ := ext (add_smul r s _)
  zero_smul _ := ext (zero_smul R _)

variable (R M) in
/-- Canonical $R$-linear isomorphism from `TensorWords R M` to `ShuffleTensorWords R M`. -/
@[expose]
noncomputable def toShuffle : TensorWords R M ≃ₗ[R] ShuffleTensorWords R M where
  toFun := mk
  invFun := ofShuffle
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unpacking of `toShuffle R M` as a `LinearEquiv` between `mk` and `ofShuffle`. -/
theorem toShuffle_def :
    toShuffle R M =
      LinearEquiv.mk ⟨⟨mk, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ ofShuffle
        (fun _ ↦ rfl) (fun x ↦ by cases x; rfl) := rfl

/-- Extracting the underlying tensor word of `toShuffle R M w` recovers `w`. -/
@[simp, grind =]
theorem ofShuffle_toShuffle (w : TensorWords R M) : (toShuffle R M w).ofShuffle = w := rfl

/-- Wrapping `x.ofShuffle` via `toShuffle R M` recovers `x`. -/
@[simp, grind =]
theorem toShuffle_ofShuffle (x : ShuffleTensorWords R M) : toShuffle R M x.ofShuffle = x := by
  cases x; rfl

/-- Inverse evaluation of `toShuffle R M` extracts `x.ofShuffle`. -/
@[simp, grind =]
theorem toShuffle_symm_apply (x : ShuffleTensorWords R M) :
    (toShuffle R M).symm x = x.ofShuffle := rfl

/-- The underlying tensor word of `0 : ShuffleTensorWords R M` is `0`. -/
@[simp, grind =]
theorem ofShuffle_zero : (0 : ShuffleTensorWords R M).ofShuffle = 0 := rfl

/-- `ofShuffle` preserves addition. -/
@[simp, grind =]
theorem ofShuffle_add (x y : ShuffleTensorWords R M) :
    (x + y).ofShuffle = x.ofShuffle + y.ofShuffle := rfl

/-- `ofShuffle` preserves scalar multiplication by `r : R`. -/
@[simp, grind =]
theorem ofShuffle_smul (r : R) (x : ShuffleTensorWords R M) :
    (r • x).ofShuffle = r • x.ofShuffle := rfl

/-- Commutative semiring structure on `ShuffleTensorWords R M` with multiplication given by the
shuffle product `TensorWords.shuffleMul` and unit `toShuffle R M 1`. -/
noncomputable instance instCommSemiring : CommSemiring (ShuffleTensorWords R M) where
  __ := instAddCommMonoid
  mul x y := toShuffle R M (TensorWords.shuffleMul R M x.ofShuffle y.ofShuffle)
  one := toShuffle R M 1
  mul_assoc x y z := ext (TensorWords.shuffleMul_assoc x.ofShuffle y.ofShuffle z.ofShuffle)
  one_mul x := ext (TensorWords.one_shuffleMul x.ofShuffle)
  mul_one x := ext (TensorWords.shuffleMul_one x.ofShuffle)
  zero_mul x := ext (by
    change TensorWords.shuffleMul R M 0 x.ofShuffle = 0
    rw [map_zero, LinearMap.zero_apply])
  mul_zero x := ext (map_zero (TensorWords.shuffleMul R M x.ofShuffle))
  left_distrib x y z := ext (map_add (TensorWords.shuffleMul R M x.ofShuffle)
    y.ofShuffle z.ofShuffle)
  right_distrib x y z := ext (by
    change TensorWords.shuffleMul R M (x.ofShuffle + y.ofShuffle) z.ofShuffle =
      TensorWords.shuffleMul R M x.ofShuffle z.ofShuffle +
        TensorWords.shuffleMul R M y.ofShuffle z.ofShuffle
    rw [map_add, LinearMap.add_apply])
  mul_comm x y := ext (TensorWords.shuffleMul_comm x.ofShuffle y.ofShuffle)

/-- The underlying tensor word of `1 : ShuffleTensorWords R M` is `1`. -/
@[simp, grind =]
theorem ofShuffle_one : (1 : ShuffleTensorWords R M).ofShuffle = 1 := rfl

/-- `toShuffle R M` sends the empty word `1` to `1 : ShuffleTensorWords R M`. -/
@[simp, grind =]
theorem toShuffle_one : toShuffle R M 1 = 1 := rfl

/-- Multiplication in `ShuffleTensorWords R M` unwinds under `ofShuffle` to
`TensorWords.shuffleMul R M`. -/
@[simp, grind =]
theorem ofShuffle_mul (x y : ShuffleTensorWords R M) :
    (x * y).ofShuffle = TensorWords.shuffleMul R M x.ofShuffle y.ofShuffle := rfl

/-- `toShuffle R M` sends `TensorWords.shuffleMul R M x y` to `toShuffle R M x * toShuffle R M y`.
-/
@[simp, grind =]
theorem toShuffle_shuffleMul (x y : TensorWords R M) :
    toShuffle R M (TensorWords.shuffleMul R M x y) = toShuffle R M x * toShuffle R M y := rfl

/-- $R$-algebra structure on `ShuffleTensorWords R M` whose structure map embeds scalars onto
scalar multiples of the empty word `1`. -/
noncomputable instance instAlgebra : Algebra R (ShuffleTensorWords R M) :=
  Algebra.ofModule
    (fun _ _ _ ↦ ext (by simp only [ofShuffle_mul, ofShuffle_smul, map_smul,
      LinearMap.smul_apply]))
    (fun _ _ _ ↦ ext (by simp only [ofShuffle_mul, ofShuffle_smul, map_smul]))

/-- `ofShuffle` intertwines `algebraMap R (ShuffleTensorWords R M)` with
`algebraMap R (TensorWords R M)`. -/
@[simp, grind =]
theorem ofShuffle_algebraMap (r : R) :
    (algebraMap R (ShuffleTensorWords R M) r).ofShuffle = algebraMap R (TensorWords R M) r := by
  rw [Algebra.algebraMap_eq_smul_one, ofShuffle_smul, ofShuffle_one,
    Algebra.algebraMap_eq_smul_one]

/-- `toShuffle R M` intertwines `algebraMap R (TensorWords R M)` with
`algebraMap R (ShuffleTensorWords R M)`. -/
@[simp, grind =]
theorem toShuffle_algebraMap (r : R) :
    toShuffle R M (algebraMap R (TensorWords R M) r) = algebraMap R (ShuffleTensorWords R M) r :=
  ext (ofShuffle_algebraMap r).symm

/-- `CoalgebraStruct` on `ShuffleTensorWords R M` transported from `TensorWords R M` along
`toShuffle R M`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (ShuffleTensorWords R M) :=
  (toShuffle R M).symm.coalgebraStruct R

/-- Deconcatenation coalgebra structure on `ShuffleTensorWords R M` transported from
`TensorWords R M` along `toShuffle R M`. -/
noncomputable instance instCoalgebra : Coalgebra R (ShuffleTensorWords R M) :=
  (toShuffle R M).symm.coalgebra R

/-- Evaluating `Coalgebra.counit` on `toShuffle R M w` recovers `TensorWords.counit R M w`. -/
@[simp, grind =]
theorem counit_toShuffle (w : TensorWords R M) :
    Coalgebra.counit (R := R) (toShuffle R M w) = TensorWords.counit R M w := rfl

/-- Evaluating `Coalgebra.counit` on `x : ShuffleTensorWords R M` unpacks
`TensorWords.counit R M x.ofShuffle`. -/
@[grind =]
theorem counit_apply_ofShuffle (x : ShuffleTensorWords R M) :
    Coalgebra.counit (R := R) x = TensorWords.counit R M x.ofShuffle := rfl

/-- Comultiplication on `ShuffleTensorWords R M` is full deconcatenation transported along
`toShuffle R M`. -/
theorem comul_toShuffle (w : TensorWords R M) :
    Coalgebra.comul (R := R) (toShuffle R M w) =
      TensorProduct.map (toShuffle R M).toLinearMap (toShuffle R M).toLinearMap
        (TensorWords.deconcatenation R M w) := rfl

private noncomputable def shufflePrepend :
    M →ₗ[R] ShuffleTensorWords R M →ₗ[R] ShuffleTensorWords R M where
  toFun a := (toShuffle R M).toLinearMap ∘ₗ TensorWords.reducedInclusion R M ∘ₗ
    TensorWords.prepend R M a ∘ₗ (toShuffle R M).symm.toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ ext (by
    simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      toShuffle_symm_apply, ofShuffle_add, ofShuffle_toShuffle])
  map_smul' _ _ := LinearMap.ext fun _ ↦ ext (by
    simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      RingHom.id_apply, toShuffle_symm_apply, ofShuffle_smul, ofShuffle_toShuffle])

private lemma shufflePrepend_mul_shufflePrepend (a b : M) (u v : ShuffleTensorWords R M) :
    shufflePrepend a u * shufflePrepend b v =
      shufflePrepend a (u * shufflePrepend b v) + shufflePrepend b (shufflePrepend a u * v) :=
  ext (TensorWords.shuffleMul_reducedInclusion_prepend a b u.ofShuffle v.ofShuffle)

private lemma comul_shufflePrepend (a : M) (u : ShuffleTensorWords R M) :
    Coalgebra.comul (R := R) (shufflePrepend a u) =
      (1 : ShuffleTensorWords R M) ⊗ₜ[R] shufflePrepend a u +
        (shufflePrepend a).rTensor (ShuffleTensorWords R M) (Coalgebra.comul (R := R) u) := by
  change TensorProduct.map (toShuffle R M).symm.symm.toLinearMap
      (toShuffle R M).symm.symm.toLinearMap
      (TensorWords.deconcatenation R M
        (TensorWords.reducedInclusion R M (TensorWords.prepend R M a u.ofShuffle))) =
    (1 : ShuffleTensorWords R M) ⊗ₜ[R] shufflePrepend a u +
      (shufflePrepend a).rTensor (ShuffleTensorWords R M)
        (TensorProduct.map (toShuffle R M).symm.symm.toLinearMap
          (toShuffle R M).symm.symm.toLinearMap
          (TensorWords.deconcatenation R M u.ofShuffle))
  rw [← TensorWords.cons_apply, TensorWords.deconcatenation_cons, map_add, TensorProduct.map_tmul]
  congr 1
  · exact congrArg (1 ⊗ₜ[R] ·) (ext (TensorWords.cons_apply a u.ofShuffle))
  · generalize TensorWords.deconcatenation R M u.ofShuffle = t
    induction t using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      exact congrArg (· ⊗ₜ[R] _) (ext (TensorWords.cons_apply a w₁))
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]

private lemma rTensor_shufflePrepend_mul_one_tmul (a : M)
    (z : ShuffleTensorWords R M ⊗[R] ShuffleTensorWords R M) (y : ShuffleTensorWords R M) :
    ((shufflePrepend a).rTensor (ShuffleTensorWords R M) z) *
        ((1 : ShuffleTensorWords R M) ⊗ₜ[R] y) =
      (shufflePrepend a).rTensor (ShuffleTensorWords R M)
        (z * ((1 : ShuffleTensorWords R M) ⊗ₜ[R] y)) := by
  induction z using TensorProduct.inductionOn with
  | tmul z₁ z₂ => simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add s₁ s₂ hs₁ hs₂ => simp only [map_add, add_mul, hs₁, hs₂]

private lemma one_tmul_mul_rTensor_shufflePrepend (b : M)
    (x : ShuffleTensorWords R M) (z : ShuffleTensorWords R M ⊗[R] ShuffleTensorWords R M) :
    ((1 : ShuffleTensorWords R M) ⊗ₜ[R] x) *
        ((shufflePrepend b).rTensor (ShuffleTensorWords R M) z) =
      (shufflePrepend b).rTensor (ShuffleTensorWords R M)
        (((1 : ShuffleTensorWords R M) ⊗ₜ[R] x) * z) := by
  induction z using TensorProduct.inductionOn with
  | tmul z₁ z₂ => simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add s₁ s₂ hs₁ hs₂ => simp only [map_add, mul_add, hs₁, hs₂]

private lemma rTensor_shufflePrepend_mul_rTensor_shufflePrepend (a b : M)
    (z w : ShuffleTensorWords R M ⊗[R] ShuffleTensorWords R M) :
    ((shufflePrepend a).rTensor (ShuffleTensorWords R M) z) *
        ((shufflePrepend b).rTensor (ShuffleTensorWords R M) w) =
      (shufflePrepend a).rTensor (ShuffleTensorWords R M)
        (z * ((shufflePrepend b).rTensor (ShuffleTensorWords R M) w)) +
      (shufflePrepend b).rTensor (ShuffleTensorWords R M)
        (((shufflePrepend a).rTensor (ShuffleTensorWords R M) z) * w) := by
  induction z using TensorProduct.inductionOn with
  | tmul z₁ z₂ =>
    induction w using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        shufflePrepend_mul_shufflePrepend, TensorProduct.add_tmul]
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, mul_add, ht₁, ht₂]; abel
  | add s₁ s₂ hs₁ hs₂ => simp only [map_add, add_mul, hs₁, hs₂]; abel

private lemma comul_mul_tprod :
    ∀ (s : ℕ) (p q : ℕ), p + q = s →
      ∀ (fx : Fin p → M) (fy : Fin q → M),
        Coalgebra.comul (R := R)
          (toShuffle R M (TensorWords.of R M p (PiTensorProduct.tprod R fx)) *
            toShuffle R M (TensorWords.of R M q (PiTensorProduct.tprod R fy))) =
        Coalgebra.comul (R := R)
            (toShuffle R M (TensorWords.of R M p (PiTensorProduct.tprod R fx))) *
          Coalgebra.comul (R := R)
            (toShuffle R M (TensorWords.of R M q (PiTensorProduct.tprod R fy))) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro p q hs fx fy
    have hcomul_one : Coalgebra.comul (R := R) (1 : ShuffleTensorWords R M) = 1 := by
      change TensorProduct.map _ _ (TensorWords.deconcatenation R M 1) = 1
      rw [TensorWords.deconcatenation_one, TensorProduct.map_tmul]; rfl
    have hzero_tprod (f0 : Fin 0 → M) :
        toShuffle R M (TensorWords.of R M 0 (PiTensorProduct.tprod R f0)) = 1 := by
      apply ext
      rw [ofShuffle_toShuffle, ofShuffle_one, TensorWords.one_eq_of_zero]
      exact TensorWords.of_tprod_congr R M fun i ↦ i.elim0
    have hsucc_tprod {k : ℕ} (fk : Fin (k + 1) → M) :
        toShuffle R M (TensorWords.of R M (k + 1) (PiTensorProduct.tprod R fk)) =
          shufflePrepend (fk 0)
            (toShuffle R M (TensorWords.of R M k (PiTensorProduct.tprod R (Fin.tail fk)))) := by
      apply ext
      simp only [shufflePrepend, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, toShuffle_symm_apply, ofShuffle_toShuffle,
        TensorWords.prepend_of_tprod, TensorWords.reducedInclusion_of R M ⟨k + 1, by omega⟩]
      exact TensorWords.of_tprod_congr R M fun i ↦ congrFun (Fin.cons_self_tail fk).symm i
    rcases p with _ | p
    · rw [hzero_tprod, one_mul, hcomul_one, one_mul]
    · rcases q with _ | q
      · rw [hzero_tprod, mul_one, hcomul_one, mul_one]
      · set u := toShuffle R M (TensorWords.of R M p (PiTensorProduct.tprod R (Fin.tail fx)))
        set v := toShuffle R M (TensorWords.of R M q (PiTensorProduct.tprod R (Fin.tail fy)))
        have hx := hsucc_tprod fx
        have hy := hsucc_tprod fy
        have ih_uy : Coalgebra.comul (R := R) (u * shufflePrepend (fy 0) v) =
            Coalgebra.comul (R := R) u * Coalgebra.comul (R := R) (shufflePrepend (fy 0) v) := by
          rw [← hy]; exact ih (p + (q + 1)) (by omega) p (q + 1) rfl (Fin.tail fx) fy
        have ih_xv : Coalgebra.comul (R := R) (shufflePrepend (fx 0) u * v) =
            Coalgebra.comul (R := R) (shufflePrepend (fx 0) u) * Coalgebra.comul (R := R) v := by
          rw [← hx]; exact ih ((p + 1) + q) (by omega) (p + 1) q rfl fx (Fin.tail fy)
        rw [hx, hy]
        conv_lhs => rw [shufflePrepend_mul_shufflePrepend]
        rw [map_add, comul_shufflePrepend (fx 0) (u * shufflePrepend (fy 0) v),
          comul_shufflePrepend (fy 0) (shufflePrepend (fx 0) u * v),
          ih_uy, ih_xv, comul_shufflePrepend (fx 0) u, comul_shufflePrepend (fy 0) v]
        simp only [add_mul, mul_add, map_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          rTensor_shufflePrepend_mul_one_tmul, one_tmul_mul_rTensor_shufflePrepend,
          rTensor_shufflePrepend_mul_rTensor_shufflePrepend]
        rw [shufflePrepend_mul_shufflePrepend, TensorProduct.tmul_add]
        abel

private lemma map_mul_of_tprod {E : Type*} [Semiring E] [Algebra R E]
    (F : ShuffleTensorWords R M →ₗ[R] E)
    (hpure : ∀ p (fx : Fin p → M) q (fy : Fin q → M),
      F (toShuffle R M (TensorWords.of R M p (PiTensorProduct.tprod R fx)) *
          toShuffle R M (TensorWords.of R M q (PiTensorProduct.tprod R fy))) =
        F (toShuffle R M (TensorWords.of R M p (PiTensorProduct.tprod R fx))) *
          F (toShuffle R M (TensorWords.of R M q (PiTensorProduct.tprod R fy))))
    (x y : ShuffleTensorWords R M) : F (x * y) = F x * F y := by
  let lhs := LinearMap.mk₂ R (fun w₁ w₂ ↦ F (toShuffle R M w₁ * toShuffle R M w₂))
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm])
  let rhs := LinearMap.mk₂ R (fun w₁ w₂ ↦ F (toShuffle R M w₁) * F (toShuffle R M w₂))
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm])
  have h_eq : lhs = rhs := TensorWords.linearMap_ext R M fun p fx ↦
    TensorWords.linearMap_ext R M fun q fy ↦ hpure p fx q fy
  simpa only [lhs, rhs, LinearMap.mk₂_apply, toShuffle_ofShuffle] using
    LinearMap.congr_fun (LinearMap.congr_fun h_eq x.ofShuffle) y.ofShuffle

/-- Commutative shuffle $R$-bialgebra structure on `ShuffleTensorWords R M`, combining the unital
shuffle multiplication `TensorWords.shuffleMul` with full deconcatenation and counit. -/
noncomputable instance instBialgebra : Bialgebra R (ShuffleTensorWords R M) :=
  Bialgebra.mk' R (ShuffleTensorWords R M)
    (TensorWords.counit_one R M)
    (fun {x y} ↦ TensorWords.counit_shuffleMul x.ofShuffle y.ofShuffle)
    (by
      change TensorProduct.map _ _ (TensorWords.deconcatenation R M 1) = 1
      rw [TensorWords.deconcatenation_one, TensorProduct.map_tmul]; rfl)
    (fun {x y} ↦ by
      exact map_mul_of_tprod Coalgebra.comul
        (fun p fx q fy ↦ comul_mul_tprod (p + q) p q rfl fx fy) x y)

end ModuleAndAlgebra

section Functoriality

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Functorial $R$-bialgebra homomorphism $T^{\mathrm{sh}}_R(f) : T^{\mathrm{sh}}_R(M) \to
T^{\mathrm{sh}}_R(N)$ induced by an $R$-linear map $f : M \to_R N$. -/
@[expose]
noncomputable def mapBialgHom (f : M →ₗ[R] N) :
    ShuffleTensorWords R M →ₐc[R] ShuffleTensorWords R N where
  toLinearMap := (toShuffle R N).toLinearMap ∘ₗ TensorWords.map f ∘ₗ
    (toShuffle R M).symm.toLinearMap
  counit_comp := by
    ext x
    change (TensorWords.counit R N ∘ₗ TensorWords.map f) x.ofShuffle =
      TensorWords.counit R M x.ofShuffle
    rw [TensorWords.counit_comp_map]
  map_comp_comul := by
    ext x
    have hnat := LinearMap.congr_fun (TensorWords.deconcatenation_natural f) x.ofShuffle
    simp only [LinearMap.comp_apply] at hnat
    change TensorProduct.map
        ((toShuffle R N).toLinearMap ∘ₗ TensorWords.map f ∘ₗ (toShuffle R M).symm.toLinearMap)
        ((toShuffle R N).toLinearMap ∘ₗ TensorWords.map f ∘ₗ (toShuffle R M).symm.toLinearMap)
        (TensorProduct.map (toShuffle R M).symm.symm.toLinearMap
          (toShuffle R M).symm.symm.toLinearMap
          (TensorWords.deconcatenation R M x.ofShuffle)) =
      TensorProduct.map (toShuffle R N).symm.symm.toLinearMap
        (toShuffle R N).symm.symm.toLinearMap
        (TensorWords.deconcatenation R N (TensorWords.map f x.ofShuffle))
    rw [hnat]
    generalize TensorWords.deconcatenation R M x.ofShuffle = t
    induction t using TensorProduct.inductionOn with
    | tmul w₁ w₂ => rfl
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]
  map_one' := ext (TensorWords.map_one f)
  map_mul' x y := ext (TensorWords.map_shuffleMul f x.ofShuffle y.ofShuffle)

/-- Definitional underlying linear map of `ShuffleTensorWords.mapBialgHom f`. -/
theorem mapBialgHom_def (f : M →ₗ[R] N) :
    (mapBialgHom f).toLinearMap =
      (toShuffle R N).toLinearMap ∘ₗ TensorWords.map f ∘ₗ (toShuffle R M).symm.toLinearMap := rfl

/-- Extracting the underlying tensor word of `mapBialgHom f x` yields
`TensorWords.map f x.ofShuffle`. -/
@[simp, grind =]
theorem ofShuffle_mapBialgHom_apply (f : M →ₗ[R] N) (x : ShuffleTensorWords R M) :
    (mapBialgHom f x).ofShuffle = TensorWords.map f x.ofShuffle := rfl

/-- Evaluating `mapBialgHom f` on `toShuffle R M w` yields `toShuffle R N (TensorWords.map f w)`.
-/
@[simp, grind =]
theorem mapBialgHom_toShuffle (f : M →ₗ[R] N) (w : TensorWords R M) :
    mapBialgHom f (toShuffle R M w) = toShuffle R N (TensorWords.map f w) := rfl

end Functoriality

section FunctorialityId

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Identity functoriality of `ShuffleTensorWords.mapBialgHom`. -/
@[simp, grind =]
theorem mapBialgHom_id :
    mapBialgHom (LinearMap.id : M →ₗ[R] M) = BialgHom.id R (ShuffleTensorWords R M) :=
  BialgHom.ext fun x ↦ ext (by
    rw [ofShuffle_mapBialgHom_apply, TensorWords.map_id, LinearMap.id_apply]; rfl)

end FunctorialityId

section FunctorialityComp

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Composition functoriality of `ShuffleTensorWords.mapBialgHom`. -/
@[simp, grind =]
theorem mapBialgHom_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    mapBialgHom (g ∘ₗ f) = (mapBialgHom g).comp (mapBialgHom f) :=
  BialgHom.ext fun x ↦ ext (by
    rw [ofShuffle_mapBialgHom_apply, TensorWords.map_comp, LinearMap.comp_apply]
    rfl)

end FunctorialityComp

end ShuffleTensorWords

/-! ### 2. Convolution cancellation and commutative shuffle Hopf algebra -/

namespace TensorWords

section AntipodeCancellation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Left convolution cancellation of `TensorWords.antipode` with respect to `shuffleMul`:
$\sum_{(w)} S^c(w_{(1)}) \sqcup w_{(2)} = \eta(\varepsilon(w))$. -/
theorem sum_antipode_shuffleMul_deconcatenation :
    TensorProduct.lift (shuffleMul R M) ∘ₗ
        (antipode R M).rTensor (TensorWords R M) ∘ₗ deconcatenation R M =
      Algebra.linearMap R (TensorWords R M) ∘ₗ counit R M := by
  refine linearMap_ext R M fun n v ↦ ?_
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
  rcases n with _ | n
  · have hone : of R M 0 (PiTensorProduct.tprod R v) = 1 :=
      one_eq_of_zero R M ▸ of_tprod_congr R M fun i ↦ i.elim0
    rw [hone, deconcatenation_one, LinearMap.rTensor_tmul, TensorProduct.lift.tmul,
      antipode_one, one_shuffleMul, counit_one, RingHom.map_one]
  · rw [counit_of_of_ne_zero R M (Nat.succ_ne_zero n), RingHom.map_zero,
      of_tprod_eq_subword R v, deconcatenation_subword R v, map_sum, map_sum]
    simp only [LinearMap.rTensor_tmul, TensorProduct.lift.tmul, Nat.zero_add]
    let F : ℕ → TensorWords R M := fun k ↦
      if hk : k < n + 1 then
        reducedInclusion R M
          (prepend R M (v ⟨k, hk⟩)
            (shuffleMul R M (antipode R M (subword R v 0 k)) (subword R v (k + 1) (n - k))))
      else 0
    have hF0 : F 0 = subword R v 0 (n + 1) := by
      dsimp only [F]
      rw [dite_eq_left (Nat.succ_pos n), subword_length_zero R v (Nat.zero_le _), antipode_one,
        one_shuffleMul, Nat.sub_zero, prepend_subword v (Nat.succ_pos n) n,
        reducedInclusion_subword R v (Nat.succ_pos n)]
    have hFn : F n = -antipode R M (subword R v 0 (n + 1)) := by
      dsimp only [F]
      rw [dite_eq_left (Nat.lt_succ_self n), Nat.sub_self,
        subword_length_zero R v (le_refl (n + 1)), shuffleMul_one,
        antipode_subword_pos_eq_prepend v (Nat.succ_pos n) (by omega : 0 + (n + 1) ≤ n + 1),
        neg_neg]
      have hidx : (0 + (n + 1) - 1 : ℕ) = n := by omega
      exact congrArg (reducedInclusion R M)
        (congrArg₂ (fun m z ↦ prepend R M m z) (congrArg v (Fin.ext hidx.symm))
          (congrArg (fun k ↦ antipode R M (subword R v 0 k)) (Nat.succ_sub_one n).symm))
    have ht0 : shuffleMul R M (antipode R M (subword R v 0 0)) (subword R v 0 (n + 1 - 0)) = F 0 :=
      by rw [subword_length_zero R v (Nat.zero_le _), antipode_one, one_shuffleMul, Nat.sub_zero,
        hF0]
    have htn :
        shuffleMul R M (antipode R M (subword R v 0 (n + 1)))
          (subword R v (n + 1) (n + 1 - (n + 1))) = -F n := by
      rw [Nat.sub_self, subword_length_zero R v (le_refl (n + 1)), shuffleMul_one, hFn, neg_neg]
    have htm (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
        shuffleMul R M (antipode R M (subword R v 0 k)) (subword R v k (n + 1 - k)) =
          F k - F (k - 1) := by
      have hpre : antipode R M (subword R v 0 k) =
          -reducedInclusion R M
            (prepend R M (v ⟨k - 1, by omega⟩) (antipode R M (subword R v 0 (k - 1)))) := by
        simpa only [Nat.zero_add] using
          antipode_subword_pos_eq_prepend v (a := 0) (k := k) (by omega) (by omega)
      have hsuf : subword R v k (n + 1 - k) =
          reducedInclusion R M
            (prepend R M (v ⟨k, by omega⟩) (subword R v (k + 1) (n - k))) := by
        rw [prepend_subword (R := R) v (a := k) (by omega : k < n + 1) (n - k),
          reducedInclusion_subword R v (a := k) (b := n - k + 1) (by omega)]
        congr 1; omega
      rw [hpre, hsuf, map_neg, LinearMap.neg_apply, shuffleMul_reducedInclusion_prepend]
      have hFk : F k = reducedInclusion R M
          (prepend R M (v ⟨k, by omega⟩)
            (shuffleMul R M (antipode R M (subword R v 0 k)) (subword R v (k + 1) (n - k)))) := by
        dsimp only [F]; rw [dite_eq_left (by omega)]
      have hFkm1 : F (k - 1) = reducedInclusion R M
          (prepend R M (v ⟨k - 1, by omega⟩)
            (shuffleMul R M (antipode R M (subword R v 0 (k - 1)))
              (subword R v k (n + 1 - k)))) := by
        dsimp only [F]; rw [dite_eq_left (by omega)]
        exact congrArg (reducedInclusion R M)
          (congrArg (prepend R M (v ⟨k - 1, by omega⟩))
            (congrArg (shuffleMul R M (antipode R M (subword R v 0 (k - 1))))
              (congrArg₂ (subword R v) (by omega) (by omega))))
      rw [hFk, hpre, map_neg, LinearMap.neg_apply, map_neg, map_neg, hFkm1, hsuf]; abel
    rw [Finset.sum_range_succ, htn, Finset.sum_range_succ', ht0]
    have hmid :
        ∑ i ∈ Finset.range n,
          shuffleMul R M (antipode R M (subword R v 0 (i + 1)))
            (subword R v (i + 1) (n + 1 - (i + 1))) =
        ∑ i ∈ Finset.range n, (F (i + 1) - F i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simpa only [Nat.add_sub_cancel] using htm (i + 1) (by omega) (by omega)
    rw [hmid, Finset.sum_range_sub (fun i ↦ F i) n]; abel

private lemma sum_shuffleMul_antipode_subword :
    ∀ (n : ℕ) (v : Fin (n + 1) → M),
      ∑ k ∈ Finset.range (n + 2),
        shuffleMul R M (subword R v 0 k) (antipode R M (subword R v k (n + 1 - k))) = 0
  | 0, v => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : subword R v 0 0 = 1 := subword_length_zero R v (Nat.zero_le _)
    have h1 : subword R v 1 0 = 1 := subword_length_zero R v (le_refl 1)
    have hv1 : subword R v 0 1 = of R M 1 (PiTensorProduct.tprod R v) :=
      (of_tprod_eq_subword R v).symm
    rw [h0, Nat.sub_zero, one_shuffleMul, Nat.sub_self, h1, antipode_one, shuffleMul_one, hv1,
      antipode_of, pow_one, neg_one_smul, PiTensorProduct.reindex_tprod]
    have hrev : of R M 1 (PiTensorProduct.tprod R fun i ↦ v (Fin.revPerm.symm i)) =
        of R M 1 (PiTensorProduct.tprod R v) :=
      of_tprod_congr R M fun i ↦ congrArg v (Fin.ext (by omega))
    rw [hrev, neg_add_cancel]
  | n + 1, v => by
    have hpre_sub (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 2) :
        subword R v 0 k =
          reducedInclusion R M (prepend R M (v 0) (subword R (Fin.tail v) 0 (k - 1))) := by
      have h1 := prepend_subword (R := R) v (a := 0) (Nat.succ_pos (n + 1)) (k - 1)
      have h2 := reducedInclusion_subword R v (a := 0) (b := k - 1 + 1) (Nat.succ_pos (k - 1))
      have hk_eq : k - 1 + 1 = k := by omega
      have htail : subword R v 1 (k - 1) = subword R (Fin.tail v) 0 (k - 1) := by
        rw [subword_eq_of_tprod R v (by omega), subword_eq_of_tprod R (Fin.tail v) (by omega)]
        exact of_tprod_congr R M fun j ↦ congrArg v (Fin.ext (by simp [Nat.add_comm]))
      rw [← htail, ← hk_eq, ← h2, ← h1]
      rfl
    have hanti_sub (k : ℕ) (hkn : k ≤ n + 1) :
        antipode R M (subword R v k (n + 2 - k)) =
          -reducedInclusion R M
            (prepend R M (v ⟨n + 1, by omega⟩)
              (antipode R M (subword R (Fin.init v) k (n + 1 - k)))) := by
      have h1 := antipode_subword_pos_eq_prepend (R := R) v (a := k) (k := n + 2 - k)
        (by omega) (by omega)
      have hinit : subword R v k (n + 2 - k - 1) = subword R (Fin.init v) k (n + 1 - k) := by
        have hlen : n + 2 - k - 1 = n + 1 - k := by omega
        rw [hlen, subword_eq_of_tprod R v (by omega), subword_eq_of_tprod R (Fin.init v) (by omega)]
        exact of_tprod_congr R M fun _ ↦ rfl
      have hidx : (⟨k + (n + 2 - k) - 1, by omega⟩ : Fin (n + 2)) = ⟨n + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1, hinit, hidx]
    have htail_anti (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 2) :
        subword R v k (n + 2 - k) = subword R (Fin.tail v) (k - 1) (n + 1 - (k - 1)) := by
      have hlen : n + 2 - k = n + 1 - (k - 1) := by omega
      rw [hlen, subword_eq_of_tprod R v (by omega), subword_eq_of_tprod R (Fin.tail v) (by omega)]
      exact of_tprod_congr R M fun j ↦
        congrArg v (Fin.ext (by simp only [Fin.val_succ]; omega))
    have hinit_pre (k : ℕ) (hkn : k ≤ n + 1) :
        subword R v 0 k = subword R (Fin.init v) 0 k := by
      rw [subword_eq_of_tprod R v (by omega), subword_eq_of_tprod R (Fin.init v) (by omega)]
      exact of_tprod_congr R M fun _ ↦ rfl
    have hmid (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
        shuffleMul R M (subword R v 0 k) (antipode R M (subword R v k (n + 2 - k))) =
          reducedInclusion R M (prepend R M (v 0)
            (shuffleMul R M (subword R (Fin.tail v) 0 (k - 1))
              (antipode R M (subword R (Fin.tail v) (k - 1) (n + 1 - (k - 1)))))) -
          reducedInclusion R M (prepend R M (v ⟨n + 1, by omega⟩)
            (shuffleMul R M (subword R (Fin.init v) 0 k)
              (antipode R M (subword R (Fin.init v) k (n + 1 - k))))) := by
      conv_lhs => rw [hpre_sub k hk1 (by omega), hanti_sub k hkn]
      rw [map_neg, shuffleMul_reducedInclusion_prepend, neg_add, ← map_neg, ← map_neg,
        ← map_neg, ← hanti_sub k hkn, ← hpre_sub k hk1 (by omega), htail_anti k hk1 (by omega),
        hinit_pre k hkn, sub_eq_add_neg]
    have ht0 : shuffleMul R M (subword R v 0 0) (antipode R M (subword R v 0 (n + 2 - 0))) =
        -reducedInclusion R M (prepend R M (v ⟨n + 1, by omega⟩)
          (shuffleMul R M (subword R (Fin.init v) 0 0)
            (antipode R M (subword R (Fin.init v) 0 (n + 1 - 0))))) := by
      rw [subword_length_zero R v (Nat.zero_le _), one_shuffleMul, Nat.sub_zero,
        subword_length_zero R (Fin.init v) (Nat.zero_le _), one_shuffleMul, Nat.sub_zero]
      exact hanti_sub 0 (Nat.zero_le _)
    have httop : shuffleMul R M (subword R v 0 (n + 2))
          (antipode R M (subword R v (n + 2) (n + 2 - (n + 2)))) =
        reducedInclusion R M (prepend R M (v 0)
          (shuffleMul R M (subword R (Fin.tail v) 0 (n + 1))
            (antipode R M (subword R (Fin.tail v) (n + 1) (n + 1 - (n + 1)))))) := by
      rw [Nat.sub_self, subword_length_zero R v (le_refl _), antipode_one, shuffleMul_one,
        Nat.sub_self, subword_length_zero R (Fin.tail v) (le_refl _), antipode_one, shuffleMul_one]
      exact hpre_sub (n + 2) (by omega) (le_refl _)
    rw [Finset.sum_range_succ, Finset.sum_range_succ', ht0, httop]
    have hsum_mid :
        ∑ i ∈ Finset.range (n + 1),
          shuffleMul R M (subword R v 0 (i + 1))
            (antipode R M (subword R v (i + 1) (n + 2 - (i + 1)))) =
        (∑ i ∈ Finset.range (n + 1),
          reducedInclusion R M (prepend R M (v 0)
            (shuffleMul R M (subword R (Fin.tail v) 0 i)
              (antipode R M (subword R (Fin.tail v) i (n + 1 - i)))))) -
        (∑ i ∈ Finset.range (n + 1),
          reducedInclusion R M (prepend R M (v ⟨n + 1, by omega⟩)
            (shuffleMul R M (subword R (Fin.init v) 0 (i + 1))
              (antipode R M (subword R (Fin.init v) (i + 1) (n + 1 - (i + 1))))))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simpa only [Nat.add_sub_cancel] using hmid (i + 1) (by omega) (by omega)
    rw [hsum_mid]
    have hIH_tail :
        (∑ i ∈ Finset.range (n + 1),
          reducedInclusion R M (prepend R M (v 0)
            (shuffleMul R M (subword R (Fin.tail v) 0 i)
              (antipode R M (subword R (Fin.tail v) i (n + 1 - i)))))) +
        reducedInclusion R M (prepend R M (v 0)
          (shuffleMul R M (subword R (Fin.tail v) 0 (n + 1))
            (antipode R M (subword R (Fin.tail v) (n + 1) (n + 1 - (n + 1)))))) = 0 := by
      rw [← Finset.sum_range_succ, ← map_sum, ← map_sum,
        sum_shuffleMul_antipode_subword n (Fin.tail v), map_zero, map_zero]
    have hIH_init :
        (∑ i ∈ Finset.range (n + 1),
          reducedInclusion R M (prepend R M (v ⟨n + 1, by omega⟩)
            (shuffleMul R M (subword R (Fin.init v) 0 (i + 1))
              (antipode R M (subword R (Fin.init v) (i + 1) (n + 1 - (i + 1))))))) +
        reducedInclusion R M (prepend R M (v ⟨n + 1, by omega⟩)
          (shuffleMul R M (subword R (Fin.init v) 0 0)
            (antipode R M (subword R (Fin.init v) 0 (n + 1 - 0))))) = 0 := by
      rw [← map_sum, ← map_sum, ← map_add, ← map_add,
        ← Finset.sum_range_succ' (fun k ↦ shuffleMul R M (subword R (Fin.init v) 0 k)
          (antipode R M (subword R (Fin.init v) k (n + 1 - k)))),
        sum_shuffleMul_antipode_subword n (Fin.init v), map_zero, map_zero]
    calc _ = ((∑ i ∈ Finset.range (n + 1),
                reducedInclusion R M (prepend R M (v 0)
                  (shuffleMul R M (subword R (Fin.tail v) 0 i)
                    (antipode R M (subword R (Fin.tail v) i (n + 1 - i)))))) +
              reducedInclusion R M (prepend R M (v 0)
                (shuffleMul R M (subword R (Fin.tail v) 0 (n + 1))
                  (antipode R M (subword R (Fin.tail v) (n + 1) (n + 1 - (n + 1))))))) -
            ((∑ i ∈ Finset.range (n + 1),
                reducedInclusion R M (prepend R M (v ⟨n + 1, by omega⟩)
                  (shuffleMul R M (subword R (Fin.init v) 0 (i + 1))
                    (antipode R M (subword R (Fin.init v) (i + 1) (n + 1 - (i + 1))))))) +
              reducedInclusion R M (prepend R M (v ⟨n + 1, by omega⟩)
                (shuffleMul R M (subword R (Fin.init v) 0 0)
                  (antipode R M (subword R (Fin.init v) 0 (n + 1 - 0)))))) := by abel
      _ = 0 := by rw [hIH_tail, hIH_init, sub_self]

/-- Right convolution cancellation of `TensorWords.antipode` with respect to `shuffleMul`:
$\sum_{(w)} w_{(1)} \sqcup S^c(w_{(2)}) = \eta(\varepsilon(w))$. -/
theorem sum_shuffleMul_antipode_deconcatenation :
    TensorProduct.lift (shuffleMul R M) ∘ₗ
        (antipode R M).lTensor (TensorWords R M) ∘ₗ deconcatenation R M =
      Algebra.linearMap R (TensorWords R M) ∘ₗ counit R M := by
  refine linearMap_ext R M fun n v ↦ ?_
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
  rcases n with _ | n
  · have hone : of R M 0 (PiTensorProduct.tprod R v) = 1 :=
      one_eq_of_zero R M ▸ of_tprod_congr R M fun i ↦ i.elim0
    rw [hone, deconcatenation_one, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
      antipode_one, one_shuffleMul, counit_one, RingHom.map_one]
  · rw [counit_of_of_ne_zero R M (Nat.succ_ne_zero n), RingHom.map_zero,
      of_tprod_eq_subword R v, deconcatenation_subword R v, map_sum, map_sum]
    simp only [LinearMap.lTensor_tmul, TensorProduct.lift.tmul, Nat.zero_add]
    exact sum_shuffleMul_antipode_subword n v

end AntipodeCancellation

end TensorWords

namespace ShuffleTensorWords

section HopfRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Additive commutative group structure on `ShuffleTensorWords R M` over a commutative ring $R$. -/
noncomputable instance instAddCommGroup : AddCommGroup (ShuffleTensorWords R M) where
  __ := instAddCommMonoid
  neg x := ⟨-x.ofShuffle⟩
  sub x y := ⟨x.ofShuffle - y.ofShuffle⟩
  zsmul z x := ⟨z • x.ofShuffle⟩
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)

/-- `ofShuffle` preserves negation. -/
@[simp, grind =]
theorem ofShuffle_neg (x : ShuffleTensorWords R M) : (-x).ofShuffle = -x.ofShuffle := rfl

/-- `ofShuffle` preserves subtraction. -/
@[simp, grind =]
theorem ofShuffle_sub (x y : ShuffleTensorWords R M) :
    (x - y).ofShuffle = x.ofShuffle - y.ofShuffle := rfl

/-- Commutative ring structure on `ShuffleTensorWords R M` over a commutative ring $R$. -/
noncomputable instance instCommRing : CommRing (ShuffleTensorWords R M) where
  __ := instCommSemiring
  __ := instAddCommGroup

variable (R M) in
/-- Signed word-reversal antipode on `ShuffleTensorWords R M`, transported from
`TensorWords.antipode R M` along `toShuffle R M`. -/
@[expose]
noncomputable def antipode : ShuffleTensorWords R M →ₗ[R] ShuffleTensorWords R M :=
  (toShuffle R M).toLinearMap ∘ₗ TensorWords.antipode R M ∘ₗ (toShuffle R M).symm.toLinearMap

/-- Definitional transport formula for `ShuffleTensorWords.antipode R M`. -/
theorem antipode_def :
    antipode R M =
      (toShuffle R M).toLinearMap ∘ₗ TensorWords.antipode R M ∘ₗ
        (toShuffle R M).symm.toLinearMap := rfl

/-- Extracting the underlying tensor word of `antipode R M x` yields
`TensorWords.antipode R M x.ofShuffle`. -/
@[simp, grind =]
theorem ofShuffle_antipode (x : ShuffleTensorWords R M) :
    (antipode R M x).ofShuffle = TensorWords.antipode R M x.ofShuffle := rfl

/-- Evaluating `antipode R M` on `toShuffle R M w` yields
`toShuffle R M (TensorWords.antipode R M w)`. -/
@[simp, grind =]
theorem antipode_toShuffle (w : TensorWords R M) :
    antipode R M (toShuffle R M w) = toShuffle R M (TensorWords.antipode R M w) := rfl

/-- `ShuffleTensorWords.antipode R M` fixes `1`. -/
@[simp, grind =]
theorem antipode_one : antipode R M 1 = 1 := ext TensorWords.antipode_one

/-- `ShuffleTensorWords.antipode R M` fixes every scalar `algebraMap R (ShuffleTensorWords R M) r`.
-/
@[simp, grind =]
theorem antipode_algebraMap (r : R) :
    antipode R M (algebraMap R (ShuffleTensorWords R M) r) =
      algebraMap R (ShuffleTensorWords R M) r :=
  ext (by rw [ofShuffle_antipode, ofShuffle_algebraMap, TensorWords.antipode_algebraMap])

/-- `Coalgebra.counit` is invariant under `ShuffleTensorWords.antipode R M`. -/
@[grind =]
theorem counit_antipode (x : ShuffleTensorWords R M) :
    Coalgebra.counit (R := R) (antipode R M x) = Coalgebra.counit (R := R) x :=
  TensorWords.counit_antipode x.ofShuffle

/-- `ShuffleTensorWords.antipode R M` is an involution as a linear map. -/
@[simp, grind =]
theorem antipode_comp_antipode :
    ShuffleTensorWords.antipode R M ∘ₗ ShuffleTensorWords.antipode R M = LinearMap.id :=
  LinearMap.ext fun x ↦ ext (TensorWords.antipode_antipode x.ofShuffle)

/-- Pointwise involution law for `ShuffleTensorWords.antipode R M`. -/
@[simp, grind =]
theorem antipode_antipode (x : ShuffleTensorWords R M) : antipode R M (antipode R M x) = x :=
  LinearMap.congr_fun antipode_comp_antipode x

/-- Coalgebra anti-endomorphism law on `ShuffleTensorWords R M`:
`comul ∘ₗ antipode = comm ∘ₗ (antipode ⊗ antipode) ∘ₗ comul`. -/
theorem comul_comp_antipode :
    Coalgebra.comul ∘ₗ antipode R M =
      (TensorProduct.comm R (ShuffleTensorWords R M) (ShuffleTensorWords R M)).toLinearMap ∘ₗ
        TensorProduct.map (antipode R M) (antipode R M) ∘ₗ Coalgebra.comul := by
  apply LinearMap.ext; intro x
  have hΔ := LinearMap.congr_fun (TensorWords.deconcatenation_comp_antipode (R := R) (M := M))
    x.ofShuffle
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hΔ
  change TensorProduct.map (toShuffle R M).symm.symm.toLinearMap
      (toShuffle R M).symm.symm.toLinearMap
      (TensorWords.deconcatenation R M (TensorWords.antipode R M x.ofShuffle)) =
    TensorProduct.comm R _ _
      (TensorProduct.map (antipode R M) (antipode R M)
        (TensorProduct.map (toShuffle R M).symm.symm.toLinearMap
          (toShuffle R M).symm.symm.toLinearMap
          (TensorWords.deconcatenation R M x.ofShuffle)))
  rw [hΔ]
  generalize TensorWords.deconcatenation R M x.ofShuffle = t
  induction t using TensorProduct.inductionOn with
  | tmul w₁ w₂ => rfl
  | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂]

/-- Functoriality of `ShuffleTensorWords.antipode` with respect to `mapBialgHom f`. -/
theorem mapBialgHom_comp_antipode {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (mapBialgHom f).toLinearMap ∘ₗ antipode R M =
      antipode R N ∘ₗ (mapBialgHom f).toLinearMap :=
  LinearMap.ext fun x ↦ ext (TensorWords.map_antipode f x.ofShuffle)

/-- Pointwise naturality of `ShuffleTensorWords.antipode` under `mapBialgHom f`. -/
@[simp, grind =]
theorem mapBialgHom_antipode {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : ShuffleTensorWords R M) :
    mapBialgHom f (antipode R M x) = antipode R N (mapBialgHom f x) :=
  LinearMap.congr_fun (mapBialgHom_comp_antipode f) x

private lemma toConv_mul_eq_one {f g : TensorWords R M →ₗ[R] TensorWords R M}
    (hfg : TensorProduct.lift (TensorWords.shuffleMul R M) ∘ₗ
      TensorProduct.map f g ∘ₗ TensorWords.deconcatenation R M =
        Algebra.linearMap R (TensorWords R M) ∘ₗ TensorWords.counit R M) :
    WithConv.toConv ((toShuffle R M).toLinearMap ∘ₗ f ∘ₗ (toShuffle R M).symm.toLinearMap) *
      WithConv.toConv ((toShuffle R M).toLinearMap ∘ₗ g ∘ₗ (toShuffle R M).symm.toLinearMap) =
        1 := by
  apply WithConv.ext; apply LinearMap.ext; intro x; apply ext
  have hx := LinearMap.congr_fun hfg x.ofShuffle
  simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at hx
  change (LinearMap.mul' R (ShuffleTensorWords R M)
      (TensorProduct.map ((toShuffle R M).toLinearMap ∘ₗ f ∘ₗ (toShuffle R M).symm.toLinearMap)
        ((toShuffle R M).toLinearMap ∘ₗ g ∘ₗ (toShuffle R M).symm.toLinearMap)
        (TensorProduct.map (toShuffle R M).symm.symm.toLinearMap
          (toShuffle R M).symm.symm.toLinearMap
          (TensorWords.deconcatenation R M x.ofShuffle)))).ofShuffle =
    (algebraMap R (ShuffleTensorWords R M) (TensorWords.counit R M x.ofShuffle)).ofShuffle
  rw [ofShuffle_algebraMap, ← hx]
  generalize TensorWords.deconcatenation R M x.ofShuffle = t
  induction t using TensorProduct.inductionOn with
  | tmul w₁ w₂ => rfl
  | add s₁ s₂ hs₁ hs₂ => simp only [map_add, ofShuffle_add, hs₁, hs₂]

/-- Left convolution inverse law on `ShuffleTensorWords R M`: `toConv antipode * toConv id = 1`. -/
theorem antipode_convMul_id :
    WithConv.toConv (antipode R M) * WithConv.toConv LinearMap.id = 1 := by
  have hid : (LinearMap.id : ShuffleTensorWords R M →ₗ[R] ShuffleTensorWords R M) =
      (toShuffle R M).toLinearMap ∘ₗ LinearMap.id ∘ₗ (toShuffle R M).symm.toLinearMap := by
    ext x; rfl
  rw [hid]
  exact toConv_mul_eq_one TensorWords.sum_antipode_shuffleMul_deconcatenation

/-- Right convolution inverse law on `ShuffleTensorWords R M`: `toConv id * toConv antipode = 1`. -/
theorem id_convMul_antipode :
    WithConv.toConv LinearMap.id * WithConv.toConv (antipode R M) = 1 := by
  have hid : (LinearMap.id : ShuffleTensorWords R M →ₗ[R] ShuffleTensorWords R M) =
      (toShuffle R M).toLinearMap ∘ₗ LinearMap.id ∘ₗ (toShuffle R M).symm.toLinearMap := by
    ext x; rfl
  rw [hid]
  exact toConv_mul_eq_one TensorWords.sum_shuffleMul_antipode_deconcatenation

/-- Commutative shuffle $R$-Hopf algebra instance on `ShuffleTensorWords R M` over any commutative
ring $R$, with antipode `ShuffleTensorWords.antipode R M`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (ShuffleTensorWords R M) :=
  HopfAlgebra.ofConvInverse (antipode R M) antipode_convMul_id id_convMul_antipode

/-- The `HopfAlgebra.antipode` of `ShuffleTensorWords R M` coincides with
`ShuffleTensorWords.antipode R M`. -/
@[simp, grind =]
theorem hopfAlgebra_antipode_eq :
    HopfAlgebra.antipode R (A := ShuffleTensorWords R M) = antipode R M := rfl

/-- Multiplicativity of `ShuffleTensorWords.antipode`: $S^c(x * y) = S^c(x) * S^c(y)$. -/
@[simp, grind =]
theorem antipode_mul (x y : ShuffleTensorWords R M) :
    antipode R M (x * y) = antipode R M x * antipode R M y :=
  HopfAlgebra.antipode_mul_distrib (R := R) x y

/-- Multiplicativity of `TensorWords.antipode` with respect to `TensorWords.shuffleMul`:
$S^c(x \sqcup y) = S^c(x) \sqcup S^c(y)$. -/
theorem _root_.TauCeti.TensorWords.antipode_shuffleMul (x y : TensorWords R M) :
    TensorWords.antipode R M (TensorWords.shuffleMul R M x y) =
      TensorWords.shuffleMul R M (TensorWords.antipode R M x) (TensorWords.antipode R M y) :=
  congrArg ofShuffle (antipode_mul (toShuffle R M x) (toShuffle R M y))

variable (R M) in
/-- Because `ShuffleTensorWords R M` is a commutative Hopf algebra whose signed word-reversal
antipode is involutive, the antipode bundles into an involutive $R$-algebra automorphism
`ShuffleTensorWords R M ≃ₐ[R] ShuffleTensorWords R M`. -/
@[expose]
noncomputable def antipodeAlgEquiv : ShuffleTensorWords R M ≃ₐ[R] ShuffleTensorWords R M :=
  AlgEquiv.ofAlgHom
    (HopfAlgebra.antipodeAlgHom R (ShuffleTensorWords R M))
    (HopfAlgebra.antipodeAlgHom R (ShuffleTensorWords R M))
    (AlgHom.ext antipode_antipode)
    (AlgHom.ext antipode_antipode)

/-- Definitional construction of `antipodeAlgEquiv R M` via `AlgEquiv.ofAlgHom`. -/
theorem antipodeAlgEquiv_def :
    antipodeAlgEquiv R M =
      AlgEquiv.ofAlgHom
        (HopfAlgebra.antipodeAlgHom R (ShuffleTensorWords R M))
        (HopfAlgebra.antipodeAlgHom R (ShuffleTensorWords R M))
        (AlgHom.ext antipode_antipode)
        (AlgHom.ext antipode_antipode) := rfl

/-- Pointwise evaluation of `antipodeAlgEquiv R M` coincides with `antipode R M`. -/
@[simp, grind =]
theorem antipodeAlgEquiv_apply (x : ShuffleTensorWords R M) :
    antipodeAlgEquiv R M x = antipode R M x := rfl

/-- `antipodeAlgEquiv R M` is self-inverse. -/
@[simp, grind =]
theorem antipodeAlgEquiv_symm :
    (antipodeAlgEquiv R M).symm = antipodeAlgEquiv R M := rfl

end HopfRing

end ShuffleTensorWords

end TauCeti
