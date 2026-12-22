module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsGrading

/-!
# Braided Tensor Square and Braided Coproduct on Nichols Algebras

Constructs the braided tensor square `BraidedSq q` and braided coproduct `freeCoproduct q` on
`FreeAlgebra R I`, proves intertwining with left and right skew derivations, multi-degree
homogeneity, and counit identities, and descends over a field `K` to `nicholsCoproduct q`
together with its functional Leibniz formula `nicholsCoproduct_mul_map_functional`.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace NicholsAlgebra

/-! ### 1. Braided tensor square and coproduct on `FreeAlgebra` -/

private lemma multiDegProj_mul_basis {R I : Type*} [CommSemiring R] (w₁ w₂ : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid R I w₁ * FreeAlgebra.basisFreeMonoid R I w₂ =
      FreeAlgebra.basisFreeMonoid R I (w₁ * w₂) := by
  simp [TauCeti.basisFreeMonoid_apply, List.map_append, List.prod_append]

section BraidedCoproduct

variable {I R : Type*} [CommRing R]

private theorem freeTensor_ext {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] M)
    (h : ∀ w₁ w₂ : FreeMonoid I,
      f (FreeAlgebra.basisFreeMonoid R I w₁ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₂) =
      g (FreeAlgebra.basisFreeMonoid R I w₁ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₂)) :
    f = g :=
  ((FreeAlgebra.basisFreeMonoid R I).tensorProduct (FreeAlgebra.basisFreeMonoid R I)).ext
    fun ⟨w₁, w₂⟩ ↦ by simpa only [Module.Basis.tensorProduct_apply] using h w₁ w₂

private theorem freeTensor_ext₂ {M : Type*} [AddCommMonoid M] [Module R M]
    (f g : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] M)
    (h : ∀ w₁ w₂ w₃ w₄ : FreeMonoid I,
      f (FreeAlgebra.basisFreeMonoid R I w₁ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₂)
        (FreeAlgebra.basisFreeMonoid R I w₃ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₄) =
      g (FreeAlgebra.basisFreeMonoid R I w₁ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₂)
        (FreeAlgebra.basisFreeMonoid R I w₃ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₄)) :
    f = g :=
  freeTensor_ext f g fun w₁ w₂ ↦ freeTensor_ext (f _) (g _) fun w₃ w₄ ↦ h w₁ w₂ w₃ w₄

private theorem exists_sub_single {d : I →₀ ℕ} {k : I} (hk : d k ≠ 0) :
    ∃ d' : I →₀ ℕ, d' + Finsupp.single k 1 = d := by
  classical
  refine ⟨d - Finsupp.single k 1, ?_⟩
  ext b
  by_cases hbk : b = k
  · subst hbk; simp; omega
  · simp [Ne.symm hbk]

/-- Braided multiplication on `FreeAlgebra R I ⊗[R] FreeAlgebra R I` for a diagonal braiding `q`,
defined on word basis tensors by
`(w₁ ⊗ w₂) * (w₃ ⊗ w₄) = χ_q(mdeg w₂, mdeg w₃) • ((w₁ * w₃) ⊗ (w₂ * w₄))`. -/
noncomputable def freeBraidedMul (q : Matrix I I R) :
    (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
  let B := (FreeAlgebra.basisFreeMonoid R I).tensorProduct (FreeAlgebra.basisFreeMonoid R I)
  B.constr R fun ⟨w₁, w₂⟩ ↦
    B.constr R fun ⟨w₃, w₄⟩ ↦
      bichar q (wordMultiDeg w₂) (wordMultiDeg w₃) •
        (FreeAlgebra.basisFreeMonoid R I (w₁ * w₃) ⊗ₜ[R]
          FreeAlgebra.basisFreeMonoid R I (w₂ * w₄))

theorem freeBraidedMul_basis (q : Matrix I I R) (w₁ w₂ w₃ w₄ : FreeMonoid I) :
    freeBraidedMul q
        (FreeAlgebra.basisFreeMonoid R I w₁ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₂)
        (FreeAlgebra.basisFreeMonoid R I w₃ ⊗ₜ[R] FreeAlgebra.basisFreeMonoid R I w₄) =
      bichar q (wordMultiDeg w₂) (wordMultiDeg w₃) •
        (FreeAlgebra.basisFreeMonoid R I (w₁ * w₃) ⊗ₜ[R]
          FreeAlgebra.basisFreeMonoid R I (w₂ * w₄)) := by
  let B := (FreeAlgebra.basisFreeMonoid R I).tensorProduct (FreeAlgebra.basisFreeMonoid R I)
  have h1 : freeBraidedMul q (B (w₁, w₂)) =
      B.constr R fun ⟨a₃, a₄⟩ ↦ bichar q (wordMultiDeg w₂) (wordMultiDeg a₃) •
        (FreeAlgebra.basisFreeMonoid R I (w₁ * a₃) ⊗ₜ[R]
          FreeAlgebra.basisFreeMonoid R I (w₂ * a₄)) :=
    Module.Basis.constr_basis B R _ (w₁, w₂)
  have h2 := LinearMap.congr_fun h1 (B (w₃, w₄))
  rw [Module.Basis.constr_basis] at h2
  simpa only [B, Module.Basis.tensorProduct_apply] using h2

theorem freeBraidedMul_tmul_of_multiDeg (q : Matrix I I R) {d₂ d₃ : I →₀ ℕ}
    {u₁ u₂ v₁ v₂ : FreeAlgebra R I} (hu₂ : u₂ ∈ multiDegSubmodule R I d₂)
    (hv₁ : v₁ ∈ multiDegSubmodule R I d₃) :
    freeBraidedMul q (u₁ ⊗ₜ[R] u₂) (v₁ ⊗ₜ[R] v₂) =
      bichar q d₂ d₃ • ((u₁ * v₁) ⊗ₜ[R] (u₂ * v₂)) := by
  classical
  rw [mem_multiDegSubmodule_iff] at hu₂ hv₁
  rw [← hu₂, ← hv₁]
  let lhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    (LinearMap.llcomp R _ _ _ (LinearMap.lcomp R _ (TensorProduct.map (multiDegProj R I d₃)
      LinearMap.id)) (freeBraidedMul q)).comp (TensorProduct.map LinearMap.id (multiDegProj R I d₂))
  let unbraided : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    TensorProduct.lift
      { toFun := fun a₁ ↦
          { toFun := fun a₂ ↦
              TensorProduct.map (LinearMap.mulLeft R a₁) (LinearMap.mulLeft R a₂)
            map_add' := fun _ _ ↦ by
              ext b₁ b₂; simp [add_mul, TensorProduct.tmul_add]
            map_smul' := fun r _ ↦ by
              ext b₁ b₂; simp [Algebra.smul_mul_assoc, TensorProduct.tmul_smul] }
        map_add' := fun _ _ ↦ by
          ext a₂ b₁ b₂; simp [add_mul, TensorProduct.add_tmul]
        map_smul' := fun r _ ↦ by
          ext a₂ b₁ b₂; simp [Algebra.smul_mul_assoc, TensorProduct.smul_tmul'] }
  let rhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    bichar q d₂ d₃ •
      ((LinearMap.llcomp R _ _ _ (LinearMap.lcomp R _ (TensorProduct.map (multiDegProj R I d₃)
        LinearMap.id)) unbraided).comp (TensorProduct.map LinearMap.id (multiDegProj R I d₂)))
  have heq : lhs = rhs := by
    refine freeTensor_ext₂ lhs rhs fun w₁ w₂ w₃ w₄ ↦ ?_
    simp only [lhs, rhs, unbraided, LinearMap.comp_apply, LinearMap.llcomp_apply,
      LinearMap.lcomp_apply, LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply]
    by_cases hw₂ : wordMultiDeg w₂ = d₂
    · by_cases hw₃ : wordMultiDeg w₃ = d₃
      · rw [multiDegProj_basisFreeMonoid_of_eq R I hw₂,
          multiDegProj_basisFreeMonoid_of_eq R I hw₃, freeBraidedMul_basis, hw₂, hw₃,
          multiDegProj_mul_basis, multiDegProj_mul_basis]
      · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₃]; simp
    · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₂]; simp
  have h := LinearMap.congr_fun (LinearMap.congr_fun heq (u₁ ⊗ₜ[R] u₂)) (v₁ ⊗ₜ[R] v₂)
  simpa [lhs, rhs, unbraided] using h

/-- Wrapper type carrying the braided tensor square `R`-algebra structure on
`FreeAlgebra R I ⊗[R] FreeAlgebra R I`. -/
structure BraidedSq (q : Matrix I I R) where
  /-- Underlying element of `FreeAlgebra R I ⊗[R] FreeAlgebra R I`. -/
  val : FreeAlgebra R I ⊗[R] FreeAlgebra R I

@[ext] theorem BraidedSq.ext {q : Matrix I I R} {x y : BraidedSq q} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; congr

noncomputable instance instAddCommGroupBraidedSq (q : Matrix I I R) :
    AddCommGroup (BraidedSq q) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := BraidedSq.ext (add_assoc _ _ _)
  zero_add a := BraidedSq.ext (zero_add _)
  add_zero a := BraidedSq.ext (add_zero _)
  neg_add_cancel a := BraidedSq.ext (neg_add_cancel _)
  add_comm a b := BraidedSq.ext (add_comm _ _)
  sub_eq_add_neg a b := BraidedSq.ext (sub_eq_add_neg _ _)
  nsmul_zero a := BraidedSq.ext (zero_nsmul _)
  nsmul_succ n a := BraidedSq.ext (succ_nsmul _ _)
  zsmul_zero' a := BraidedSq.ext (zero_zsmul _)
  zsmul_succ' n a := BraidedSq.ext (by
    change ((n : ℤ) + 1) • a.val = (n : ℤ) • a.val + a.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n a := BraidedSq.ext (by
    change Int.negSucc n • a.val = -(((n : ℤ) + 1) • a.val)
    rw [negSucc_zsmul, ← Nat.cast_succ, natCast_zsmul])

theorem freeBraidedMul_assoc (q : Matrix I I R)
    (x y z : FreeAlgebra R I ⊗[R] FreeAlgebra R I) :
    freeBraidedMul q (freeBraidedMul q x y) z = freeBraidedMul q x (freeBraidedMul q y z) := by
  let lhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
          (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    (LinearMap.llcomp R _ _ _ (freeBraidedMul q)).comp (freeBraidedMul q)
  let rhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
          (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    { toFun := fun a ↦ (LinearMap.llcomp R _ _ _ (freeBraidedMul q a)).comp (freeBraidedMul q)
      map_add' := fun _ _ ↦ by
        ext b c; simp [LinearMap.comp_apply, LinearMap.llcomp_apply]
      map_smul' := fun r _ ↦ by
        ext b c; simp [LinearMap.comp_apply, LinearMap.llcomp_apply] }
  have heq : lhs = rhs := by
    refine freeTensor_ext₂ lhs rhs fun w₁ w₂ w₃ w₄ ↦ freeTensor_ext _ _ fun w₅ w₆ ↦ ?_
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, freeBraidedMul_basis, map_smul, LinearMap.smul_apply, smul_smul,
      wordMultiDeg_mul, bichar_add_left, bichar_add_right, mul_assoc]
    congr 1; ring
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun heq x) y) z

theorem freeBraidedMul_one_left (q : Matrix I I R)
    (x : FreeAlgebra R I ⊗[R] FreeAlgebra R I) :
    freeBraidedMul q ((1 : FreeAlgebra R I) ⊗ₜ[R] 1) x = x := by
  refine LinearMap.congr_fun (freeTensor_ext (freeBraidedMul q (1 ⊗ₜ[R] 1)) LinearMap.id
    fun w₁ w₂ ↦ ?_) x
  have h1 : (1 : FreeAlgebra R I) = FreeAlgebra.basisFreeMonoid R I 1 := by
    simp [TauCeti.basisFreeMonoid_apply]
  rw [h1, freeBraidedMul_basis]
  simp

theorem freeBraidedMul_one_right (q : Matrix I I R)
    (x : FreeAlgebra R I ⊗[R] FreeAlgebra R I) :
    freeBraidedMul q x ((1 : FreeAlgebra R I) ⊗ₜ[R] 1) = x := by
  refine LinearMap.congr_fun (freeTensor_ext
    ((freeBraidedMul q).flip ((1 : FreeAlgebra R I) ⊗ₜ[R] 1)) LinearMap.id fun w₁ w₂ ↦ ?_) x
  have h1 : (1 : FreeAlgebra R I) = FreeAlgebra.basisFreeMonoid R I 1 := by
    simp [TauCeti.basisFreeMonoid_apply]
  simp only [LinearMap.flip_apply, LinearMap.id_apply]
  rw [h1, freeBraidedMul_basis]
  simp

noncomputable instance instRingBraidedSq (q : Matrix I I R) : Ring (BraidedSq q) where
  mul x y := ⟨freeBraidedMul q x.val y.val⟩
  one := ⟨1 ⊗ₜ[R] 1⟩
  mul_assoc a b c := BraidedSq.ext (freeBraidedMul_assoc q a.val b.val c.val)
  one_mul a := BraidedSq.ext (freeBraidedMul_one_left q a.val)
  mul_one a := BraidedSq.ext (freeBraidedMul_one_right q a.val)
  left_distrib a b c := BraidedSq.ext (map_add _ _ _)
  right_distrib a b c := BraidedSq.ext (by
    change freeBraidedMul q (a.val + b.val) c.val =
      freeBraidedMul q a.val c.val + freeBraidedMul q b.val c.val
    rw [map_add, LinearMap.add_apply])
  zero_mul a := BraidedSq.ext (by change freeBraidedMul q 0 a.val = 0; simp)
  mul_zero a := BraidedSq.ext (by change freeBraidedMul q a.val 0 = 0; simp)

noncomputable instance instAlgebraBraidedSq (q : Matrix I I R) : Algebra R (BraidedSq q) where
  smul r x := ⟨r • x.val⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨r • ((1 : FreeAlgebra R I) ⊗ₜ[R] 1)⟩
      map_one' := BraidedSq.ext (one_smul _ _)
      map_mul' := fun r s ↦ BraidedSq.ext (by
        change (r * s) • ((1 : FreeAlgebra R I) ⊗ₜ[R] 1) =
          freeBraidedMul q (r • (1 ⊗ₜ[R] 1)) (s • (1 ⊗ₜ[R] 1))
        simp [freeBraidedMul_one_left, smul_smul, mul_comm])
      map_zero' := BraidedSq.ext (zero_smul _ _)
      map_add' := fun r s ↦ BraidedSq.ext (add_smul _ _ _) }
  commutes' r x := BraidedSq.ext (by
    change freeBraidedMul q (r • (1 ⊗ₜ[R] 1)) x.val = freeBraidedMul q x.val (r • (1 ⊗ₜ[R] 1))
    simp [freeBraidedMul_one_left, freeBraidedMul_one_right])
  smul_def' r x := BraidedSq.ext (by
    change r • x.val = freeBraidedMul q (r • (1 ⊗ₜ[R] 1)) x.val
    simp [freeBraidedMul_one_left])

@[simp] theorem BraidedSq.val_zero (q : Matrix I I R) : (0 : BraidedSq q).val = 0 := rfl

@[simp] theorem BraidedSq.val_one (q : Matrix I I R) :
    (1 : BraidedSq q).val = (1 : FreeAlgebra R I) ⊗ₜ[R] 1 := rfl

@[simp] theorem BraidedSq.val_add {q : Matrix I I R} (x y : BraidedSq q) :
    (x + y).val = x.val + y.val := rfl

@[simp] theorem BraidedSq.val_mul {q : Matrix I I R} (x y : BraidedSq q) :
    (x * y).val = freeBraidedMul q x.val y.val := rfl

@[simp] theorem BraidedSq.val_smul {q : Matrix I I R} (r : R) (x : BraidedSq q) :
    (r • x).val = r • x.val := rfl

/-- Braided coproduct `Δ_F : FreeAlgebra R I →ₐ[R] BraidedSq q` sending
`x_a ↦ x_a ⊗ 1 + 1 ⊗ x_a`. -/
noncomputable def freeCoproduct (q : Matrix I I R) : FreeAlgebra R I →ₐ[R] BraidedSq q :=
  FreeAlgebra.lift R fun a ↦ ⟨FreeAlgebra.ι R a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R a⟩

@[simp] theorem freeCoproduct_ι (q : Matrix I I R) (a : I) :
    (freeCoproduct q (FreeAlgebra.ι R a)).val =
      FreeAlgebra.ι R a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R a := by
  simp [freeCoproduct]

theorem freeCoproduct_one (q : Matrix I I R) :
    (freeCoproduct q 1).val = (1 : FreeAlgebra R I) ⊗ₜ[R] 1 := by
  rw [map_one]; rfl

theorem freeCoproduct_mul_val (q : Matrix I I R) (u v : FreeAlgebra R I) :
    (freeCoproduct q (u * v)).val =
      freeBraidedMul q (freeCoproduct q u).val (freeCoproduct q v).val := by
  rw [map_mul]; rfl

theorem freeBraidedMul_skewDeriv_left (q : Matrix I I R) (k : I)
    (x y : FreeAlgebra R I ⊗[R] FreeAlgebra R I) :
    TensorProduct.map (skewDeriv q k) LinearMap.id (freeBraidedMul q x y) =
      freeBraidedMul q (TensorProduct.map (skewDeriv q k) LinearMap.id x) y +
      freeBraidedMul q (TensorProduct.map (colTwist q k).toLinearMap (colTwist q k).toLinearMap x)
        (TensorProduct.map (skewDeriv q k) LinearMap.id y) := by
  let sdL := TensorProduct.map (skewDeriv q k) (LinearMap.id (R := R) (M := FreeAlgebra R I))
  let ct2 := TensorProduct.map (colTwist q k).toLinearMap (colTwist q k).toLinearMap
  let lhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    (LinearMap.llcomp R _ _ _ sdL).comp (freeBraidedMul q)
  let rhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    (freeBraidedMul q).comp sdL +
      (LinearMap.lcomp R _ sdL).comp ((freeBraidedMul q).comp ct2)
  have heq : lhs = rhs := by
    refine freeTensor_ext₂ lhs rhs fun w₁ w₂ w₃ w₄ ↦ ?_
    simp only [lhs, rhs, sdL, ct2, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.llcomp_apply, LinearMap.lcomp_apply, freeBraidedMul_basis, map_smul,
      TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      ← multiDegProj_mul_basis, skewDeriv_mul, TensorProduct.add_tmul, colTwist_basisFreeMonoid]
    have hbw₂ : FreeAlgebra.basisFreeMonoid R I w₂ ∈ multiDegSubmodule R I (wordMultiDeg w₂) :=
      basisFreeMonoid_mem_multiDegSubmodule R I rfl
    have hbw₃ : FreeAlgebra.basisFreeMonoid R I w₃ ∈ multiDegSubmodule R I (wordMultiDeg w₃) :=
      basisFreeMonoid_mem_multiDegSubmodule R I rfl
    rw [freeBraidedMul_tmul_of_multiDeg q hbw₂ hbw₃]
    by_cases hwk : wordMultiDeg w₃ k = 0
    · have hzero : skewDeriv q k (FreeAlgebra.basisFreeMonoid R I w₃) = 0 := by
        rcases sum_multiDegProj_eq R I (skewDeriv q k (FreeAlgebra.basisFreeMonoid R I w₃))
          with ⟨s, hs⟩
        rw [← hs]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [multiDegProj_skewDeriv, multiDegProj_basisFreeMonoid_of_ne R I, map_zero]
        intro h
        have := congrArg (fun f : I →₀ ℕ ↦ f k) h
        simp [hwk] at this
      rw [hzero]; simp
    · obtain ⟨d₃, hd₃⟩ := exists_sub_single hwk
      have hsd₃ :
          skewDeriv q k (FreeAlgebra.basisFreeMonoid R I w₃) ∈ multiDegSubmodule R I d₃ := by
        rw [mem_multiDegSubmodule_iff, multiDegProj_skewDeriv, hd₃,
          multiDegProj_basisFreeMonoid_of_eq R I rfl]
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
        LinearMap.smul_apply]
      rw [freeBraidedMul_tmul_of_multiDeg q hbw₂ hsd₃, smul_add, Algebra.smul_mul_assoc,
        ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
      congr 1
      have hbi : bichar q (wordMultiDeg w₂) (wordMultiDeg w₃) =
          bichar q (wordMultiDeg w₂) d₃ * bichar q (wordMultiDeg w₂) (Finsupp.single k 1) := by
        rw [← hd₃, bichar_add_right]
      rw [hbi]; congr 1; ring
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

theorem freeBraidedMul_rightSkewDeriv_right (q : Matrix I I R) (k : I)
    (x y : FreeAlgebra R I ⊗[R] FreeAlgebra R I) :
    TensorProduct.map LinearMap.id (r3Rsd q k) (freeBraidedMul q x y) =
      freeBraidedMul q x (TensorProduct.map LinearMap.id (r3Rsd q k) y) +
      freeBraidedMul q (TensorProduct.map LinearMap.id (r3Rsd q k) x)
        (TensorProduct.map (rowTwist q k).toLinearMap (rowTwist q k).toLinearMap y) := by
  let sdR := TensorProduct.map (LinearMap.id (R := R) (M := FreeAlgebra R I)) (r3Rsd q k)
  let rt2 := TensorProduct.map (rowTwist q k).toLinearMap (rowTwist q k).toLinearMap
  let lhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    (LinearMap.llcomp R _ _ _ sdR).comp (freeBraidedMul q)
  let rhs : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
      (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) :=
    (LinearMap.lcomp R _ sdR).comp (freeBraidedMul q) +
      (LinearMap.lcomp R _ rt2).comp ((freeBraidedMul q).comp sdR)
  have heq : lhs = rhs := by
    refine freeTensor_ext₂ lhs rhs fun w₁ w₂ w₃ w₄ ↦ ?_
    simp only [lhs, rhs, sdR, rt2, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.llcomp_apply, LinearMap.lcomp_apply, freeBraidedMul_basis, map_smul,
      TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
      ← multiDegProj_mul_basis, r3_rsd_mul, TensorProduct.tmul_add,
      rowTwist_basisFreeMonoid]
    have hbw₂ : FreeAlgebra.basisFreeMonoid R I w₂ ∈ multiDegSubmodule R I (wordMultiDeg w₂) :=
      basisFreeMonoid_mem_multiDegSubmodule R I rfl
    have hbw₃ : FreeAlgebra.basisFreeMonoid R I w₃ ∈ multiDegSubmodule R I (wordMultiDeg w₃) :=
      basisFreeMonoid_mem_multiDegSubmodule R I rfl
    rw [freeBraidedMul_tmul_of_multiDeg q hbw₂ hbw₃]
    by_cases hwk : wordMultiDeg w₂ k = 0
    · have hzero : r3Rsd q k (FreeAlgebra.basisFreeMonoid R I w₂) = 0 := by
        rcases sum_multiDegProj_eq R I (r3Rsd q k (FreeAlgebra.basisFreeMonoid R I w₂))
          with ⟨s, hs⟩
        rw [← hs]
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [multiDegProj_rightSkewDeriv, multiDegProj_basisFreeMonoid_of_ne R I, map_zero]
        intro h
        have := congrArg (fun f : I →₀ ℕ ↦ f k) h
        simp [hwk] at this
      rw [hzero]; simp
    · obtain ⟨d₂, hd₂⟩ := exists_sub_single hwk
      have hrd₂ : r3Rsd q k (FreeAlgebra.basisFreeMonoid R I w₂) ∈
          multiDegSubmodule R I d₂ := by
        rw [mem_multiDegSubmodule_iff, multiDegProj_rightSkewDeriv, hd₂,
          multiDegProj_basisFreeMonoid_of_eq R I rfl]
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul]
      rw [freeBraidedMul_tmul_of_multiDeg q hrd₂ hbw₃, smul_add, Algebra.mul_smul_comm,
        TensorProduct.tmul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hbi : bichar q (wordMultiDeg w₂) (wordMultiDeg w₃) =
          bichar q d₂ (wordMultiDeg w₃) * bichar q (Finsupp.single k 1) (wordMultiDeg w₃) := by
        rw [← hd₂, bichar_add_left]
      rw [hbi]; congr 1; ring
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

private theorem freeCoproduct_colTwist (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    TensorProduct.map (colTwist q k).toLinearMap (colTwist q k).toLinearMap
        (freeCoproduct q u).val =
      (freeCoproduct q (colTwist q k u)).val := by
  let ct2 := TensorProduct.map (colTwist q k).toLinearMap (colTwist q k).toLinearMap
  have hhom : ∀ x y, ct2 (freeBraidedMul q x y) = freeBraidedMul q (ct2 x) (ct2 y) := by
    refine fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (freeTensor_ext₂
      ((LinearMap.llcomp R _ _ _ ct2).comp (freeBraidedMul q))
      ((LinearMap.lcomp R _ ct2).comp ((freeBraidedMul q).comp ct2)) fun w₁ w₂ w₃ w₄ ↦ ?_) x) y
    simp only [ct2, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, colTwist_basisFreeMonoid,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply,
      freeBraidedMul_basis, smul_smul, wordMultiDeg_mul, bichar_add_left]
    congr 1; ring
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, BraidedSq.val_smul, map_smul,
      map_smul, BraidedSq.val_smul, freeCoproduct_one, map_one, freeCoproduct_one,
      TensorProduct.map_tmul]
    simp
  | grade1 a => simp [colTwist_ι, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  | mul u v ihu ihv =>
    rw [freeCoproduct_mul_val, hhom, ihu, ihv, map_mul, freeCoproduct_mul_val]
  | add u v ihu ihv =>
    rw [map_add, BraidedSq.val_add, map_add, map_add, map_add, BraidedSq.val_add]
    exact congrArg₂ (· + ·) ihu ihv

private theorem freeCoproduct_rowTwist (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    TensorProduct.map (rowTwist q k).toLinearMap (rowTwist q k).toLinearMap
        (freeCoproduct q u).val =
      (freeCoproduct q (rowTwist q k u)).val := by
  let rt2 := TensorProduct.map (rowTwist q k).toLinearMap (rowTwist q k).toLinearMap
  have hhom : ∀ x y, rt2 (freeBraidedMul q x y) = freeBraidedMul q (rt2 x) (rt2 y) := by
    refine fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (freeTensor_ext₂
      ((LinearMap.llcomp R _ _ _ rt2).comp (freeBraidedMul q))
      ((LinearMap.lcomp R _ rt2).comp ((freeBraidedMul q).comp rt2)) fun w₁ w₂ w₃ w₄ ↦ ?_) x) y
    simp only [rt2, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, rowTwist_basisFreeMonoid,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply,
      freeBraidedMul_basis, smul_smul, wordMultiDeg_mul, bichar_add_right]
    congr 1; ring
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, BraidedSq.val_smul, map_smul,
      map_smul, BraidedSq.val_smul, freeCoproduct_one, map_one, freeCoproduct_one,
      TensorProduct.map_tmul]
    simp
  | grade1 a => simp [rowTwist_ι, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]
  | mul u v ihu ihv =>
    rw [freeCoproduct_mul_val, hhom, ihu, ihv, map_mul, freeCoproduct_mul_val]
  | add u v ihu ihv =>
    rw [map_add, BraidedSq.val_add, map_add, map_add, map_add, BraidedSq.val_add]
    exact congrArg₂ (· + ·) ihu ihv

/-- Intertwining `(∂_k ⊗ id) ∘ Δ_F = Δ_F ∘ ∂_k`. -/
theorem freeCoproduct_skewDeriv (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    TensorProduct.map (skewDeriv q k) LinearMap.id (freeCoproduct q u).val =
      (freeCoproduct q (skewDeriv q k u)).val := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, BraidedSq.val_smul, map_smul, map_smul,
      skewDeriv_one, smul_zero, map_zero, BraidedSq.val_zero, freeCoproduct_one,
      TensorProduct.map_tmul, skewDeriv_one, TensorProduct.zero_tmul, smul_zero]
  | grade1 a =>
    classical
    by_cases hak : a = k
    · subst hak; simp
    · simp [skewDeriv_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [freeCoproduct_mul_val, freeBraidedMul_skewDeriv_left, ihu, ihv, freeCoproduct_colTwist,
      skewDeriv_mul, map_add, BraidedSq.val_add, freeCoproduct_mul_val, freeCoproduct_mul_val]
  | add u v ihu ihv =>
    rw [map_add, BraidedSq.val_add, map_add, map_add, map_add, BraidedSq.val_add]
    exact congrArg₂ (· + ·) ihu ihv

/-- Intertwining `(id ⊗ ∂_k^R) ∘ Δ_F = Δ_F ∘ ∂_k^R`. -/
theorem freeCoproduct_rightSkewDeriv (q : Matrix I I R) (k : I) (u : FreeAlgebra R I) :
    TensorProduct.map LinearMap.id (r3Rsd q k) (freeCoproduct q u).val =
      (freeCoproduct q (r3Rsd q k u)).val := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, BraidedSq.val_smul, map_smul, map_smul,
      r3_rsd_one, smul_zero, map_zero, BraidedSq.val_zero, freeCoproduct_one,
      TensorProduct.map_tmul, r3_rsd_one, TensorProduct.tmul_zero, smul_zero]
  | grade1 a =>
    classical
    by_cases hak : a = k
    · subst hak; simp
    · simp [r3_rsd_ι_of_ne q hak]
  | mul u v ihu ihv =>
    rw [freeCoproduct_mul_val, freeBraidedMul_rightSkewDeriv_right, ihu, ihv,
      freeCoproduct_rowTwist, r3_rsd_mul, map_add, BraidedSq.val_add,
      freeCoproduct_mul_val, freeCoproduct_mul_val]
  | add u v ihu ihv =>
    rw [map_add, BraidedSq.val_add, map_add, map_add, map_add, BraidedSq.val_add]
    exact congrArg₂ (· + ·) ihu ihv

/-- Multi-degree homogeneity of `freeCoproduct`: for `u ∈ multiDegSubmodule d`,
`(proj d₁ ⊗ proj d₂) (Δ_F u) = 0` unless `d₁ + d₂ = d`. -/
theorem freeCoproduct_multiDeg_eq_zero (q : Matrix I I R) {d d₁ d₂ : I →₀ ℕ}
    (hne : d₁ + d₂ ≠ d) {u : FreeAlgebra R I} (hu : u ∈ multiDegSubmodule R I d) :
    TensorProduct.map (multiDegProj R I d₁) (multiDegProj R I d₂) (freeCoproduct q u).val = 0 := by
  classical
  have h1 : (1 : FreeAlgebra R I) = FreeAlgebra.basisFreeMonoid R I 1 := by
    simp [TauCeti.basisFreeMonoid_apply]
  have hι : ∀ a : I, FreeAlgebra.ι R a = FreeAlgebra.basisFreeMonoid R I (FreeMonoid.of a) := by
    intro a; simp [TauCeti.basisFreeMonoid_apply]
  have hshiftL : ∀ (a : I) (b₁ b₂ : I →₀ ℕ) (y : FreeAlgebra R I ⊗[R] FreeAlgebra R I),
      TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I b₂)
        (freeBraidedMul q (FreeAlgebra.ι R a ⊗ₜ[R] 1) y) =
      if h1' : ∃ a₁, Finsupp.single a 1 + a₁ = b₁ then
        freeBraidedMul q (FreeAlgebra.ι R a ⊗ₜ[R] 1)
          (TensorProduct.map (multiDegProj R I (Classical.choose h1')) (multiDegProj R I b₂) y)
      else 0 := by
    intro a b₁ b₂ y
    split_ifs with h1'
    · refine LinearMap.congr_fun (freeTensor_ext
        ((TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I b₂)).comp
          (freeBraidedMul q (FreeAlgebra.ι R a ⊗ₜ[R] 1)))
        ((freeBraidedMul q (FreeAlgebra.ι R a ⊗ₜ[R] 1)).comp
          (TensorProduct.map (multiDegProj R I (Classical.choose h1')) (multiDegProj R I b₂)))
        fun w₁ w₂ ↦ ?_) y
      simp only [LinearMap.comp_apply, hι a, h1, freeBraidedMul_basis, TensorProduct.map_tmul,
        wordMultiDeg_one, bichar_zero_left, one_smul, one_mul]
      by_cases hw₁ : wordMultiDeg w₁ = Classical.choose h1'
      · by_cases hw₂ : wordMultiDeg w₂ = b₂
        · rw [multiDegProj_basisFreeMonoid_of_eq R I hw₁,
            multiDegProj_basisFreeMonoid_of_eq R I hw₂,
            multiDegProj_basisFreeMonoid_of_eq R I
              (by rw [wordMultiDeg_mul, wordMultiDeg_of, hw₁, Classical.choose_spec h1']),
            freeBraidedMul_basis]
          simp
        · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₂]; simp
      · have hne1 : wordMultiDeg (FreeMonoid.of a * w₁) ≠ b₁ := by
          rw [wordMultiDeg_mul, wordMultiDeg_of, ← Classical.choose_spec h1']
          intro heq; exact hw₁ (add_left_cancel heq)
        rw [multiDegProj_basisFreeMonoid_of_ne R I hw₁,
          multiDegProj_basisFreeMonoid_of_ne R I hne1]
        simp
    · refine LinearMap.congr_fun (freeTensor_ext
        ((TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I b₂)).comp
          (freeBraidedMul q (FreeAlgebra.ι R a ⊗ₜ[R] 1))) 0 fun w₁ w₂ ↦ ?_) y
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hι a, h1, freeBraidedMul_basis,
        TensorProduct.map_tmul, wordMultiDeg_one, bichar_zero_left, one_smul, one_mul]
      have hne1 : wordMultiDeg (FreeMonoid.of a * w₁) ≠ b₁ := by
        rw [wordMultiDeg_mul, wordMultiDeg_of]
        intro heq; exact h1' ⟨wordMultiDeg w₁, heq⟩
      rw [multiDegProj_basisFreeMonoid_of_ne R I hne1]; simp
  have hshiftR : ∀ (a : I) (b₁ b₂ : I →₀ ℕ) (y : FreeAlgebra R I ⊗[R] FreeAlgebra R I),
      TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I b₂)
        (freeBraidedMul q (1 ⊗ₜ[R] FreeAlgebra.ι R a) y) =
      if h2' : ∃ a₂, Finsupp.single a 1 + a₂ = b₂ then
        freeBraidedMul q (1 ⊗ₜ[R] FreeAlgebra.ι R a)
          (TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I (Classical.choose h2')) y)
      else 0 := by
    intro a b₁ b₂ y
    split_ifs with h2'
    · refine LinearMap.congr_fun (freeTensor_ext
        ((TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I b₂)).comp
          (freeBraidedMul q (1 ⊗ₜ[R] FreeAlgebra.ι R a)))
        ((freeBraidedMul q (1 ⊗ₜ[R] FreeAlgebra.ι R a)).comp
          (TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I (Classical.choose h2'))))
        fun w₁ w₂ ↦ ?_) y
      simp only [LinearMap.comp_apply, hι a, h1, freeBraidedMul_basis, TensorProduct.map_tmul,
        map_smul, one_mul]
      by_cases hw₁ : wordMultiDeg w₁ = b₁
      · by_cases hw₂ : wordMultiDeg w₂ = Classical.choose h2'
        · rw [multiDegProj_basisFreeMonoid_of_eq R I hw₁,
            multiDegProj_basisFreeMonoid_of_eq R I hw₂,
            multiDegProj_basisFreeMonoid_of_eq R I
              (by rw [wordMultiDeg_mul, wordMultiDeg_of, hw₂, Classical.choose_spec h2']),
            freeBraidedMul_basis]
          simp
        · have hne2 : wordMultiDeg (FreeMonoid.of a * w₂) ≠ b₂ := by
            rw [wordMultiDeg_mul, wordMultiDeg_of, ← Classical.choose_spec h2']
            intro heq; exact hw₂ (add_left_cancel heq)
          rw [multiDegProj_basisFreeMonoid_of_ne R I hw₂,
            multiDegProj_basisFreeMonoid_of_ne R I hne2]
          simp
      · rw [multiDegProj_basisFreeMonoid_of_ne R I hw₁]; simp
    · refine LinearMap.congr_fun (freeTensor_ext
        ((TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I b₂)).comp
          (freeBraidedMul q (1 ⊗ₜ[R] FreeAlgebra.ι R a))) 0 fun w₁ w₂ ↦ ?_) y
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, hι a, h1, freeBraidedMul_basis,
        TensorProduct.map_tmul, map_smul, one_mul]
      have hne2 : wordMultiDeg (FreeMonoid.of a * w₂) ≠ b₂ := by
        rw [wordMultiDeg_mul, wordMultiDeg_of]
        intro heq; exact h2' ⟨wordMultiDeg w₂, heq⟩
      rw [multiDegProj_basisFreeMonoid_of_ne R I hne2]; simp
  have hword : ∀ l : List I, ∀ b₁ b₂ : I →₀ ℕ, b₁ + b₂ ≠ wordMultiDeg (FreeMonoid.ofList l) →
      TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I b₂)
        (freeCoproduct q (FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l))).val = 0 := by
    intro l
    induction l with
    | nil =>
      intro b₁ b₂ h
      have hnil : FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList ([] : List I)) = 1 := by
        simp [TauCeti.basisFreeMonoid_apply]
      rw [hnil, freeCoproduct_one, TensorProduct.map_tmul]
      by_cases hb₁ : b₁ = 0
      · subst hb₁
        have hb₂ : b₂ ≠ 0 := by simpa using h
        have h1R : multiDegProj R I b₂ 1 = 0 := by
          rw [h1, multiDegProj_basisFreeMonoid_of_ne R I (by simpa using Ne.symm hb₂)]
        rw [h1R, TensorProduct.tmul_zero]
      · have h1L : multiDegProj R I b₁ 1 = 0 := by
          rw [h1, multiDegProj_basisFreeMonoid_of_ne R I (by simpa using Ne.symm hb₁)]
        rw [h1L, TensorProduct.zero_tmul]
    | cons a l ih =>
      intro b₁ b₂ h
      have hmul : FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList (a :: l)) =
          FreeAlgebra.ι R a * FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l) := by
        simp [TauCeti.basisFreeMonoid_apply]
      have hdeg := wordMultiDeg_ofList_cons a l
      rw [hmul, freeCoproduct_mul_val, freeCoproduct_ι, map_add, LinearMap.add_apply, map_add,
        hshiftL, hshiftR]
      have hz1 : (if h1' : ∃ a₁, Finsupp.single a 1 + a₁ = b₁ then
          freeBraidedMul q (FreeAlgebra.ι R a ⊗ₜ[R] 1)
            (TensorProduct.map (multiDegProj R I (Classical.choose h1')) (multiDegProj R I b₂)
              (freeCoproduct q (FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l))).val)
          else 0) = 0 := by
        split_ifs with h1'
        · rw [ih (Classical.choose h1') b₂ (by
            intro heq; apply h
            rw [hdeg, ← Classical.choose_spec h1', add_assoc, heq])]
          simp
        · rfl
      have hz2 : (if h2' : ∃ a₂, Finsupp.single a 1 + a₂ = b₂ then
          freeBraidedMul q (1 ⊗ₜ[R] FreeAlgebra.ι R a)
            (TensorProduct.map (multiDegProj R I b₁) (multiDegProj R I (Classical.choose h2'))
              (freeCoproduct q (FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l))).val)
          else 0) = 0 := by
        split_ifs with h2'
        · rw [ih b₁ (Classical.choose h2') (by
            intro heq; apply h
            rw [hdeg, ← Classical.choose_spec h2', ← add_assoc, add_comm b₁ (Finsupp.single a 1),
              add_assoc, heq])]
          simp
        · rfl
      rw [hz1, hz2, add_zero]
  rw [mem_multiDegSubmodule_iff] at hu
  rw [← hu]
  let fcLin : FreeAlgebra R I →ₗ[R] FreeAlgebra R I ⊗[R] FreeAlgebra R I :=
    { toFun := fun v ↦ (freeCoproduct q v).val
      map_add' := fun _ _ ↦ by rw [map_add]; rfl
      map_smul' := fun _ _ ↦ by rw [map_smul]; rfl }
  refine LinearMap.congr_fun
    (f := (TensorProduct.map (multiDegProj R I d₁) (multiDegProj R I d₂)).comp
      (fcLin.comp (multiDegProj R I d))) (g := 0)
    ((FreeAlgebra.basisFreeMonoid R I).ext fun ⟨l⟩ ↦ ?_) u
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases hw : wordMultiDeg (FreeMonoid.ofList l) = d
  · rw [multiDegProj_basisFreeMonoid_of_eq R I hw]
    exact hword l d₁ d₂ (hw.symm ▸ hne)
  · rw [multiDegProj_basisFreeMonoid_of_ne R I hw, map_zero, map_zero]

private theorem counit_freeCoproduct (q : Matrix I I R) (u : FreeAlgebra R I) :
    (TensorProduct.lid R R)
        (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap
          FreeAlgebra.algebraMapInv.toLinearMap (freeCoproduct q u).val) =
      FreeAlgebra.algebraMapInv u := by
  let ε2 : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap
        FreeAlgebra.algebraMapInv.toLinearMap)
  have hmul : ∀ x y, ε2 (freeBraidedMul q x y) = ε2 x * ε2 y := by
    let prodR : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] R :=
      { toFun := fun x ↦ ε2 x • ε2
        map_add' := fun _ _ ↦ by ext y; simp [add_mul]
        map_smul' := fun r _ ↦ by ext y; simp [mul_assoc] }
    refine fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (freeTensor_ext₂
      ((LinearMap.llcomp R _ _ _ ε2).comp (freeBraidedMul q)) prodR fun w₁ w₂ w₃ w₄ ↦ ?_) x) y
    simp only [ε2, prodR, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.smul_apply, freeBraidedMul_basis, map_smul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, smul_eq_mul,
      ← multiDegProj_mul_basis, map_mul]
    by_cases hw₂ : w₂ = 1
    · subst hw₂; simp; ring
    · have h0 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I w₂) = 0 := by
        rcases hwl : w₂.toList with _ | ⟨a, l⟩
        · exfalso; apply hw₂; rw [← FreeMonoid.ofList_toList w₂, hwl]; rfl
        · rw [TauCeti.basisFreeMonoid_apply, hwl]; simp [FreeAlgebra.algebraMapInv]
      rw [h0]; simp
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, BraidedSq.val_smul, map_smul, map_smul, map_smul,
      freeCoproduct_one, TensorProduct.map_tmul]
    simp
  | grade1 a => simp [FreeAlgebra.algebraMapInv]
  | mul u v ihu ihv =>
    rw [freeCoproduct_mul_val, map_mul]
    exact (hmul _ _).trans (congrArg₂ (· * ·) ihu ihv)
  | add u v ihu ihv =>
    rw [map_add, BraidedSq.val_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) ihu ihv

private theorem counit_left_freeCoproduct (q : Matrix I I R) (u : FreeAlgebra R I) :
    (TensorProduct.lid R (FreeAlgebra R I))
        (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap LinearMap.id
          (freeCoproduct q u).val) = u := by
  let εL : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] FreeAlgebra R I :=
    (TensorProduct.lid R (FreeAlgebra R I)).toLinearMap.comp
      (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap LinearMap.id)
  have hmul : ∀ x y, εL (freeBraidedMul q x y) = εL x * εL y := by
    let prodF : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] FreeAlgebra R I :=
      { toFun := fun x ↦ (LinearMap.mulLeft R (εL x)).comp εL
        map_add' := fun _ _ ↦ by ext y; simp [add_mul]
        map_smul' := fun r _ ↦ by ext y; simp [Algebra.smul_mul_assoc] }
    refine fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (freeTensor_ext₂
      ((LinearMap.llcomp R _ _ _ εL).comp (freeBraidedMul q)) prodF fun w₁ w₂ w₃ w₄ ↦ ?_) x) y
    simp only [εL, prodF, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, freeBraidedMul_basis, map_smul,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, ← multiDegProj_mul_basis, map_mul]
    by_cases hw₃ : w₃ = 1
    · subst hw₃
      have hε1 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I 1) = 1 := by
        simp [TauCeti.basisFreeMonoid_apply]
      rw [hε1, wordMultiDeg_one, bichar_zero_right, one_smul, mul_one, one_smul,
        Algebra.smul_mul_assoc]
    · have h0 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I w₃) = 0 := by
        rcases hwl : w₃.toList with _ | ⟨a, l⟩
        · exfalso; apply hw₃; rw [← FreeMonoid.ofList_toList w₃, hwl]; rfl
        · rw [TauCeti.basisFreeMonoid_apply, hwl]; simp [FreeAlgebra.algebraMapInv]
      rw [h0]; simp
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, BraidedSq.val_smul, map_smul, map_smul,
      freeCoproduct_one, TensorProduct.map_tmul]
    simp
  | grade1 a => simp [FreeAlgebra.algebraMapInv]
  | mul u v ihu ihv =>
    rw [freeCoproduct_mul_val]
    exact (hmul _ _).trans (congrArg₂ (· * ·) ihu ihv)
  | add u v ihu ihv =>
    rw [map_add, BraidedSq.val_add, map_add, map_add]
    exact congrArg₂ (· + ·) ihu ihv

private theorem counit_right_freeCoproduct (q : Matrix I I R) (u : FreeAlgebra R I) :
    (TensorProduct.rid R (FreeAlgebra R I))
        (TensorProduct.map LinearMap.id FreeAlgebra.algebraMapInv.toLinearMap
          (freeCoproduct q u).val) = u := by
  let εR : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] FreeAlgebra R I :=
    (TensorProduct.rid R (FreeAlgebra R I)).toLinearMap.comp
      (TensorProduct.map LinearMap.id FreeAlgebra.algebraMapInv.toLinearMap)
  have hmul : ∀ x y, εR (freeBraidedMul q x y) = εR x * εR y := by
    let prodF : (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R]
        (FreeAlgebra R I ⊗[R] FreeAlgebra R I) →ₗ[R] FreeAlgebra R I :=
      { toFun := fun x ↦ (LinearMap.mulLeft R (εR x)).comp εR
        map_add' := fun _ _ ↦ by ext y; simp [add_mul]
        map_smul' := fun r _ ↦ by ext y; simp [Algebra.smul_mul_assoc] }
    refine fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (freeTensor_ext₂
      ((LinearMap.llcomp R _ _ _ εR).comp (freeBraidedMul q)) prodF fun w₁ w₂ w₃ w₄ ↦ ?_) x) y
    simp only [εR, prodF, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.mulLeft_apply, freeBraidedMul_basis, map_smul,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, ← multiDegProj_mul_basis, map_mul]
    by_cases hw₂ : w₂ = 1
    · subst hw₂
      have hε1 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I 1) = 1 := by
        simp [TauCeti.basisFreeMonoid_apply]
      rw [hε1, wordMultiDeg_one, bichar_zero_left, one_smul, one_mul, one_smul]
    · have h0 : FreeAlgebra.algebraMapInv (FreeAlgebra.basisFreeMonoid R I w₂) = 0 := by
        rcases hwl : w₂.toList with _ | ⟨a, l⟩
        · exfalso; apply hw₂; rw [← FreeMonoid.ofList_toList w₂, hwl]; rfl
        · rw [TauCeti.basisFreeMonoid_apply, hwl]; simp [FreeAlgebra.algebraMapInv]
      rw [h0]; simp
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, BraidedSq.val_smul, map_smul, map_smul,
      freeCoproduct_one, TensorProduct.map_tmul]
    simp
  | grade1 a => simp [FreeAlgebra.algebraMapInv]
  | mul u v ihu ihv =>
    rw [freeCoproduct_mul_val]
    exact (hmul _ _).trans (congrArg₂ (· * ·) ihu ihv)
  | add u v ihu ihv =>
    rw [map_add, BraidedSq.val_add, map_add, map_add]
    exact congrArg₂ (· + ·) ihu ihv

/-- Diagonal multi-degree twist endomorphism sending `ι a ↦ χ_q(d, e_a) • ι a`. -/
noncomputable def bicharTwistHom (q : Matrix I I R) (d : I →₀ ℕ) :
    FreeAlgebra R I →ₐ[R] FreeAlgebra R I :=
  FreeAlgebra.lift R fun c ↦ bichar q d (Finsupp.single c 1) • FreeAlgebra.ι R c

theorem bicharTwistHom_basis (q : Matrix I I R) (d : I →₀ ℕ) (w : FreeMonoid I) :
    bicharTwistHom q d (FreeAlgebra.basisFreeMonoid R I w) =
      bichar q d (wordMultiDeg w) • FreeAlgebra.basisFreeMonoid R I w := by
  rcases w with ⟨l⟩
  induction l with
  | nil => simp [TauCeti.basisFreeMonoid_apply]
  | cons a l ih =>
    have hmul : FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList (a :: l)) =
        FreeAlgebra.ι R a * FreeAlgebra.basisFreeMonoid R I (FreeMonoid.ofList l) := by
      simp [TauCeti.basisFreeMonoid_apply]
    rw [hmul, map_mul, show bicharTwistHom q d (FreeAlgebra.ι R a) =
        bichar q d (Finsupp.single a 1) • FreeAlgebra.ι R a by simp [bicharTwistHom], ih,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, wordMultiDeg_ofList_cons,
      bichar_add_right, mul_comm]

theorem bicharTwistHom_mem_nicholsRadical (q : Matrix I I R) (d : I →₀ ℕ) {x : FreeAlgebra R I}
    (hx : x ∈ nicholsRadical q) : bicharTwistHom q d x ∈ nicholsRadical q := by
  have hcol : ∀ (k : I) (z : FreeAlgebra R I),
      colTwist q k (bicharTwistHom q d z) = bicharTwistHom q d (colTwist q k z) := by
    intro k z
    induction z using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 c =>
      have hb : bicharTwistHom q d (FreeAlgebra.ι R c) =
          bichar q d (Finsupp.single c 1) • FreeAlgebra.ι R c := by simp [bicharTwistHom]
      rw [hb, map_smul, colTwist_ι, map_smul, hb, smul_comm]
    | mul z₁ z₂ iz₁ iz₂ => rw [map_mul, map_mul, map_mul, map_mul, iz₁, iz₂]
    | add z₁ z₂ iz₁ iz₂ => rw [map_add, map_add, map_add, map_add, iz₁, iz₂]
  have hsd : ∀ (k : I) (y : FreeAlgebra R I),
      skewDeriv q k (bicharTwistHom q d y) =
        bichar q d (Finsupp.single k 1) • bicharTwistHom q d (skewDeriv q k y) := by
    intro k y
    induction y using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 c =>
      classical
      by_cases hck : c = k
      · subst hck; simp [bicharTwistHom]
      · simp [bicharTwistHom, skewDeriv_ι_of_ne q hck]
    | mul y₁ y₂ iy₁ iy₂ =>
      rw [map_mul, skewDeriv_mul, iy₁, iy₂, skewDeriv_mul, map_add, map_mul, map_mul, hcol,
        smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    | add y₁ y₂ iy₁ iy₂ => rw [map_add, map_add, map_add, map_add, iy₁, iy₂, smul_add]
  have haug : ∀ y : FreeAlgebra R I,
      FreeAlgebra.algebraMapInv (bicharTwistHom q d y) = FreeAlgebra.algebraMapInv y := by
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 c => simp [bicharTwistHom, FreeAlgebra.algebraMapInv]
    | mul y₁ y₂ iy₁ iy₂ => rw [map_mul, map_mul, map_mul, iy₁, iy₂]
    | add y₁ y₂ iy₁ iy₂ => rw [map_add, map_add, map_add, iy₁, iy₂]
  have hiter : ∀ (l : List I) (y : FreeAlgebra R I),
      iteratedSkewDeriv q l (bicharTwistHom q d y) =
        bichar q d (wordMultiDeg (FreeMonoid.ofList l)) •
          bicharTwistHom q d (iteratedSkewDeriv q l y) := by
    intro l
    induction l with
    | nil => intro y; simp
    | cons k l ihl =>
      intro y
      rw [iteratedSkewDeriv_cons_apply, ihl, map_smul, hsd, smul_smul,
        iteratedSkewDeriv_cons_apply, wordMultiDeg_ofList_cons, bichar_add_right, mul_comm]
  intro w
  rw [hiter w x, map_smul, haug, hx w, smul_zero]

end BraidedCoproduct

/-! ### 2. Descent to `NicholsAlgebra q` over a field `K` -/

section NicholsCoproductField

variable {I K : Type*} [Field K]

/-- Separating functionals on `M` tensor to separating functionals on `M ⊗[K] M`. -/
private theorem tensor_eq_zero_of_separating {M : Type*} [Ring M] [Algebra K M]
    (S₁ S₂ : Set (M →ₗ[K] K))
    (hS₁ : ∀ x : M, (∀ f ∈ S₁, f x = 0) → x = 0)
    (hS₂ : ∀ y : M, (∀ g ∈ S₂, g y = 0) → y = 0)
    {z : M ⊗[K] M}
    (hz : ∀ f ∈ S₁, ∀ g ∈ S₂, (TensorProduct.lid K K) (TensorProduct.map f g z) = 0) :
    z = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K M
  let bb := b.tensorProduct b
  have hrepr : ∑ p ∈ (bb.repr z).support, (bb.repr z p) • bb p = z := by
    have h := bb.linearCombination_repr z
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  rw [← hrepr]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ ?_
  suffices h0 : bb.repr z (i, j) = 0 by rw [h0, zero_smul]
  let c := bb.repr z
  let s₁ : Finset (Module.Basis.ofVectorSpaceIndex K M) := c.support.image Prod.fst
  let s₂ : Finset (Module.Basis.ofVectorSpaceIndex K M) := c.support.image Prod.snd
  let y : Module.Basis.ofVectorSpaceIndex K M → M :=
    fun i' ↦ ∑ j' ∈ s₂, c (i', j') • b j'
  have hz_eq : z = ∑ i' ∈ s₁, b i' ⊗ₜ[K] y i' := by
    conv_lhs => rw [← hrepr]
    simp only [y, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    rw [← Finset.sum_product']
    have hbb : ∀ p : Module.Basis.ofVectorSpaceIndex K M × Module.Basis.ofVectorSpaceIndex K M,
        bb p = b p.1 ⊗ₜ[K] b p.2 := fun ⟨a₁, a₂⟩ ↦ Module.Basis.tensorProduct_apply b b a₁ a₂
    simp only [hbb]
    refine Finset.sum_subset (f := fun p ↦ c p • (b p.1 ⊗ₜ[K] b p.2))
      (s₁ := c.support) (s₂ := s₁ ×ˢ s₂)
      (fun p hp ↦ Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩) ?_
    intro p _ hp
    have hcp : c p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [c, hcp]
  have hy_zero : ∀ i' ∈ s₁, y i' = 0 := by
    intro i' hi'
    refine hS₂ (y i') fun g hg ↦ ?_
    have hxg : ∑ a ∈ s₁, g (y a) • b a = 0 := by
      refine hS₁ _ fun f hf ↦ ?_
      have hfg := hz f hf g hg
      rw [hz_eq, map_sum, map_sum] at hfg
      simpa [map_sum, map_smul, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul,
        mul_comm] using hfg
    exact Fintype.linearIndependent_iff.mp (b.linearIndependent.comp Subtype.val
      Subtype.val_injective) (fun a : s₁ ↦ g (y a.val))
      (by simpa only [Function.comp_apply] using
        (Finset.sum_coe_sort s₁ (fun a ↦ g (y a) • b a)).trans hxg) ⟨i', hi'⟩
  by_cases hi : i ∈ s₁
  · have hyi := hy_zero i hi
    have hcoeff := congrArg (fun m ↦ b.repr m j) hyi
    dsimp only [y] at hcoeff
    have hfs : ∀ (s : Finset (Module.Basis.ofVectorSpaceIndex K M))
        (f : Module.Basis.ofVectorSpaceIndex K M → (Module.Basis.ofVectorSpaceIndex K M →₀ K)),
        (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := fun s f ↦ by
      induction s using Finset.cons_induction <;> simp [*]
    rw [map_sum, hfs, map_zero, zero_apply] at hcoeff
    simp only [map_smul, b.repr_self, smul_apply, smul_eq_mul, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq] at hcoeff
    by_cases hj : j ∈ s₂
    · simp only [hj, ↓reduceIte] at hcoeff; exact hcoeff
    · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hj (Finset.mem_image_of_mem Prod.snd hmem)
  · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hi (Finset.mem_image_of_mem Prod.fst hmem)

private noncomputable def iteratedNicholsSkewDeriv (q : Matrix I I K) :
    List I → (NicholsAlgebra q →ₗ[K] NicholsAlgebra q)
  | [] => LinearMap.id
  | k :: ws => (nicholsSkewDeriv q k).comp (iteratedNicholsSkewDeriv q ws)

private noncomputable def iteratedNicholsRightSkewDeriv (q : Matrix I I K) :
    List I → (NicholsAlgebra q →ₗ[K] NicholsAlgebra q)
  | [] => LinearMap.id
  | k :: ws => (r3Nrsd q k).comp (iteratedNicholsRightSkewDeriv q ws)

private theorem iteratedNicholsSkewDeriv_mk (q : Matrix I I K) (w : List I)
    (u : FreeAlgebra K I) :
    iteratedNicholsSkewDeriv q w (mk q u) = mk q (iteratedSkewDeriv q w u) := by
  induction w with
  | nil => rfl
  | cons k ws ih =>
    simp [iteratedNicholsSkewDeriv, ih, nicholsSkewDeriv_mk]

private theorem iteratedNicholsRightSkewDeriv_mk (q : Matrix I I K) (w : List I)
    (u : FreeAlgebra K I) :
    iteratedNicholsRightSkewDeriv q w (mk q u) = mk q (r3IterRSD q w u) := by
  induction w with
  | nil => rfl
  | cons k ws ih =>
    simp [iteratedNicholsRightSkewDeriv, ih, r3_nrsd_mk]

/-- `freeCoproduct` maps `nicholsRadical q` into the kernel of `mk q ⊗ mk q`. -/
theorem freeCoproduct_mem_ker_mk_tensor (q : Matrix I I K) {u : FreeAlgebra K I}
    (hu : u ∈ nicholsRadical q) :
    TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap (freeCoproduct q u).val = 0 := by
  let leftFun : List I → (NicholsAlgebra q →ₗ[K] K) :=
    fun w ↦ (counit q).toLinearMap.comp (iteratedNicholsSkewDeriv q w)
  let rightFun : List I → (NicholsAlgebra q →ₗ[K] K) :=
    fun w ↦ (counit q).toLinearMap.comp (iteratedNicholsRightSkewDeriv q w)
  have hleft_mk : ∀ (w : List I) (v : FreeAlgebra K I),
      leftFun w (mk q v) = FreeAlgebra.algebraMapInv (iteratedSkewDeriv q w v) := fun w v ↦ by
    simp [leftFun, iteratedNicholsSkewDeriv_mk, counit_mk]
  have hright_mk : ∀ (w : List I) (v : FreeAlgebra K I),
      rightFun w (mk q v) = FreeAlgebra.algebraMapInv (r3IterRSD q w v) := fun w v ↦ by
    simp [rightFun, iteratedNicholsRightSkewDeriv_mk, counit_mk]
  refine tensor_eq_zero_of_separating (Set.range leftFun) (Set.range rightFun) ?_ ?_ ?_
  · intro x hx
    rcases mk_surjective q x with ⟨v, rfl⟩
    rw [mk_eq_zero_iff]
    intro w
    rw [← hleft_mk w v]
    exact hx (leftFun w) ⟨w, rfl⟩
  · intro y hy
    rcases mk_surjective q y with ⟨v, rfl⟩
    rw [mk_eq_zero_iff]
    intro w
    rw [algebraMapInv_iteratedSkewDeriv_eq_right, ← hright_mk w.reverse v]
    exact hy (rightFun w.reverse) ⟨w.reverse, rfl⟩
  · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hcompL : (leftFun w₁).comp (mk q).toLinearMap =
        FreeAlgebra.algebraMapInv.toLinearMap.comp (iteratedSkewDeriv q w₁) := by
      ext v; exact hleft_mk w₁ v
    have hcompR : (rightFun w₂).comp (mk q).toLinearMap =
        FreeAlgebra.algebraMapInv.toLinearMap.comp (r3IterRSD q w₂) := by
      ext v; exact hright_mk w₂ v
    rw [hcompL, hcompR, TensorProduct.map_comp]
    have hiterL : ∀ (w : List I) (x : FreeAlgebra K I),
        TensorProduct.map (iteratedSkewDeriv q w) LinearMap.id (freeCoproduct q x).val =
          (freeCoproduct q (iteratedSkewDeriv q w x)).val := by
      intro w
      induction w with
      | nil => intro x; simp
      | cons k w ih =>
        intro x
        change TensorProduct.map ((skewDeriv q k).comp (iteratedSkewDeriv q w))
          (LinearMap.id.comp LinearMap.id) (freeCoproduct q x).val = _
        rw [TensorProduct.map_comp, LinearMap.comp_apply, ih, freeCoproduct_skewDeriv]
        rfl
    have hiterR : ∀ (w : List I) (x : FreeAlgebra K I),
        TensorProduct.map LinearMap.id (r3IterRSD q w) (freeCoproduct q x).val =
          (freeCoproduct q (r3IterRSD q w x)).val := by
      intro w
      induction w with
      | nil => intro x; simp
      | cons k w ih =>
        intro x
        change TensorProduct.map (LinearMap.id.comp LinearMap.id)
          ((r3Rsd q k).comp (r3IterRSD q w)) (freeCoproduct q x).val = _
        rw [TensorProduct.map_comp, LinearMap.comp_apply, ih, freeCoproduct_rightSkewDeriv]
        rfl
    have hsplit : TensorProduct.map (iteratedSkewDeriv q w₁) (r3IterRSD q w₂) =
        (TensorProduct.map (iteratedSkewDeriv q w₁) LinearMap.id).comp
          (TensorProduct.map LinearMap.id (r3IterRSD q w₂)) := by
      rw [← TensorProduct.map_comp]; simp
    rw [LinearMap.comp_apply, hsplit, LinearMap.comp_apply, hiterR, hiterL, counit_freeCoproduct]
    have hmem : ∀ w : List I, r3IterRSD q w u ∈ nicholsRadical q := fun w ↦ by
      induction w with
      | nil => exact hu
      | cons k w ih => exact r3_rsd_mem_rad k ih
    exact hmem w₂ w₁

/-- Underlying `K`-linear map of `freeCoproduct q`. -/
noncomputable def freeCoproductLin (q : Matrix I I K) :
    FreeAlgebra K I →ₗ[K] FreeAlgebra K I ⊗[K] FreeAlgebra K I where
  toFun u := (freeCoproduct q u).val
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

/-- Descended braided coproduct
`Δ_B : NicholsAlgebra q →ₗ[K] NicholsAlgebra q ⊗[K] NicholsAlgebra q`. -/
noncomputable def nicholsCoproduct (q : Matrix I I K) :
    NicholsAlgebra q →ₗ[K] NicholsAlgebra q ⊗[K] NicholsAlgebra q where
  toFun := QuotientAddGroup.lift (nicholsIdeal q).toAddSubgroup
    ((TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap).comp
      (freeCoproductLin q)).toAddMonoidHom
    fun _ hu ↦ freeCoproduct_mem_ker_mk_tensor q hu
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨u, rfl⟩ := mk_surjective q x
    change TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap
        (freeCoproductLin q (r • u)) =
      r • TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap (freeCoproductLin q u)
    rw [map_smul, map_smul]

@[simp] theorem nicholsCoproduct_mk (q : Matrix I I K) (u : FreeAlgebra K I) :
    nicholsCoproduct q (mk q u) =
      TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap (freeCoproduct q u).val := rfl

@[simp] theorem nicholsCoproduct_one (q : Matrix I I K) :
    nicholsCoproduct q 1 = (1 : NicholsAlgebra q) ⊗ₜ[K] 1 := by
  rw [← map_one (mk q), nicholsCoproduct_mk, freeCoproduct_one, TensorProduct.map_tmul]
  simp

@[simp] theorem nicholsCoproduct_ι (q : Matrix I I K) (a : I) :
    nicholsCoproduct q (ι q a) = ι q a ⊗ₜ[K] 1 + 1 ⊗ₜ[K] ι q a := by
  rw [ι_def, nicholsCoproduct_mk, freeCoproduct_ι, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  simp

/-- Left counit axiom `(ε ⊗ id) ∘ Δ_B = id` on `NicholsAlgebra q`. -/
theorem counit_left_nicholsCoproduct (q : Matrix I I K) (x : NicholsAlgebra q) :
    (TensorProduct.lid K (NicholsAlgebra q))
        (TensorProduct.map (counit q).toLinearMap LinearMap.id (nicholsCoproduct q x)) = x := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsCoproduct_mk, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  have h1 : (counit q).toLinearMap.comp (mk q).toLinearMap =
      FreeAlgebra.algebraMapInv.toLinearMap := by
    ext v; exact counit_mk q v
  rw [h1, LinearMap.id_comp]
  have hcomm : ∀ z : FreeAlgebra K I ⊗[K] FreeAlgebra K I,
      (TensorProduct.lid K (NicholsAlgebra q))
          (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap (mk q).toLinearMap z) =
        mk q ((TensorProduct.lid K (FreeAlgebra K I))
          (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap LinearMap.id z)) := by
    intro z
    refine LinearMap.congr_fun (freeTensor_ext
      ((TensorProduct.lid K (NicholsAlgebra q)).toLinearMap.comp
        (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap (mk q).toLinearMap))
      ((mk q).toLinearMap.comp ((TensorProduct.lid K (FreeAlgebra K I)).toLinearMap.comp
        (TensorProduct.map FreeAlgebra.algebraMapInv.toLinearMap LinearMap.id)))
      fun w₁ w₂ ↦ ?_) z
    simp [map_smul]
  rw [hcomm, counit_left_freeCoproduct]

/-- Right counit axiom `(id ⊗ ε) ∘ Δ_B = id` on `NicholsAlgebra q`. -/
theorem counit_right_nicholsCoproduct (q : Matrix I I K) (x : NicholsAlgebra q) :
    (TensorProduct.rid K (NicholsAlgebra q))
        (TensorProduct.map LinearMap.id (counit q).toLinearMap (nicholsCoproduct q x)) = x := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsCoproduct_mk, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  have h2 : (counit q).toLinearMap.comp (mk q).toLinearMap =
      FreeAlgebra.algebraMapInv.toLinearMap := by
    ext v; exact counit_mk q v
  rw [h2, LinearMap.id_comp]
  have hcomm : ∀ z : FreeAlgebra K I ⊗[K] FreeAlgebra K I,
      (TensorProduct.rid K (NicholsAlgebra q))
          (TensorProduct.map (mk q).toLinearMap FreeAlgebra.algebraMapInv.toLinearMap z) =
        mk q ((TensorProduct.rid K (FreeAlgebra K I))
          (TensorProduct.map LinearMap.id FreeAlgebra.algebraMapInv.toLinearMap z)) := by
    intro z
    refine LinearMap.congr_fun (freeTensor_ext
      ((TensorProduct.rid K (NicholsAlgebra q)).toLinearMap.comp
        (TensorProduct.map (mk q).toLinearMap FreeAlgebra.algebraMapInv.toLinearMap))
      ((mk q).toLinearMap.comp ((TensorProduct.rid K (FreeAlgebra K I)).toLinearMap.comp
        (TensorProduct.map LinearMap.id FreeAlgebra.algebraMapInv.toLinearMap)))
      fun w₁ w₂ ↦ ?_) z
    simp [map_smul]
  rw [hcomm, counit_right_freeCoproduct]

/-- Intertwining `(∂_k ⊗ id) ∘ Δ_B = Δ_B ∘ ∂_k` on `NicholsAlgebra q`. -/
theorem nicholsCoproduct_skewDeriv (q : Matrix I I K) (k : I) (x : NicholsAlgebra q) :
    TensorProduct.map (nicholsSkewDeriv q k) LinearMap.id (nicholsCoproduct q x) =
      nicholsCoproduct q (nicholsSkewDeriv q k x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsCoproduct_mk, nicholsSkewDeriv_mk, nicholsCoproduct_mk, ← freeCoproduct_skewDeriv,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  congr 2

/-- Intertwining `(id ⊗ ∂_k^R) ∘ Δ_B = Δ_B ∘ ∂_k^R` on `NicholsAlgebra q`. -/
theorem nicholsCoproduct_rightSkewDeriv (q : Matrix I I K) (k : I) (x : NicholsAlgebra q) :
    TensorProduct.map LinearMap.id (r3Nrsd q k) (nicholsCoproduct q x) =
      nicholsCoproduct q (r3Nrsd q k x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsCoproduct_mk, r3_nrsd_mk, nicholsCoproduct_mk,
    ← freeCoproduct_rightSkewDeriv, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  congr 2

/-- Multi-degree homogeneity of `nicholsCoproduct`: for `x ∈ B_d`, `(proj d₁ ⊗ proj d₂)(Δ_B x) = 0`
whenever `d₁ + d₂ ≠ d`. -/
theorem nicholsCoproduct_multiDeg_eq_zero (q : Matrix I I K) {d d₁ d₂ : I →₀ ℕ}
    (hne : d₁ + d₂ ≠ d) {x : NicholsAlgebra q} (hx : x ∈ nicholsMultiDegSubmodule q d) :
    TensorProduct.map (nicholsMultiDegProj q d₁) (nicholsMultiDegProj q d₂)
      (nicholsCoproduct q x) = 0 := by
  rcases hx with ⟨x', rfl⟩
  rcases mk_surjective q x' with ⟨u, rfl⟩
  rw [nicholsMultiDegProj_mk, nicholsCoproduct_mk, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp]
  have h1 : (nicholsMultiDegProj q d₁).comp (mk q).toLinearMap =
      (mk q).toLinearMap.comp (multiDegProj K I d₁) := by
    ext v; rfl
  have h2 : (nicholsMultiDegProj q d₂).comp (mk q).toLinearMap =
      (mk q).toLinearMap.comp (multiDegProj K I d₂) := by
    ext v; rfl
  rw [h1, h2, TensorProduct.map_comp, LinearMap.comp_apply,
    freeCoproduct_multiDeg_eq_zero q hne (multiDegProj_mem_multiDegSubmodule K I d u), map_zero]

private theorem freeCoproduct_right_proj_zero (q : Matrix I I K) (x : FreeAlgebra K I) :
    TensorProduct.map LinearMap.id (multiDegProj K I 0) (freeCoproduct q x).val =
      x ⊗ₜ[K] 1 := by
  classical
  have h1 : (1 : FreeAlgebra K I) = FreeAlgebra.basisFreeMonoid K I 1 := by
    simp [TauCeti.basisFreeMonoid_apply]
  let pR0 := TensorProduct.map (LinearMap.id (R := K) (M := FreeAlgebra K I)) (multiDegProj K I 0)
  have hmul0 : ∀ t₁ t₂, pR0 (freeBraidedMul q t₁ t₂) = freeBraidedMul q (pR0 t₁) (pR0 t₂) := by
    refine fun t₁ t₂ ↦ LinearMap.congr_fun (LinearMap.congr_fun (freeTensor_ext₂
      ((LinearMap.llcomp K _ _ _ pR0).comp (freeBraidedMul q))
      ((LinearMap.lcomp K _ pR0).comp ((freeBraidedMul q).comp pR0)) fun w₁ w₂ w₃ w₄ ↦ ?_) t₁) t₂
    simp only [pR0, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
      freeBraidedMul_basis, TensorProduct.map_tmul, LinearMap.id_apply, map_smul]
    by_cases hw₂ : wordMultiDeg w₂ = 0
    · by_cases hw₄ : wordMultiDeg w₄ = 0
      · rw [multiDegProj_basisFreeMonoid_of_eq K I hw₂,
          multiDegProj_basisFreeMonoid_of_eq K I hw₄,
          multiDegProj_basisFreeMonoid_of_eq K I (by rw [wordMultiDeg_mul, hw₂, hw₄, add_zero]),
          freeBraidedMul_basis]
      · rw [multiDegProj_basisFreeMonoid_of_ne K I hw₄,
          multiDegProj_basisFreeMonoid_of_ne K I (by
            rw [wordMultiDeg_mul, hw₂, zero_add]; exact hw₄)]
        simp
    · rw [multiDegProj_basisFreeMonoid_of_ne K I hw₂,
        multiDegProj_basisFreeMonoid_of_ne K I (by
          intro h; rw [wordMultiDeg_mul] at h; exact hw₂ (add_eq_zero.mp h).1)]
      simp
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, BraidedSq.val_smul, map_smul, freeCoproduct_one,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.smul_tmul',
      h1, multiDegProj_basisFreeMonoid_of_eq K I wordMultiDeg_one]
  | grade1 a =>
    have ha : FreeAlgebra.ι K a = FreeAlgebra.basisFreeMonoid K I (FreeMonoid.of a) := by
      simp [TauCeti.basisFreeMonoid_apply]
    rw [freeCoproduct_ι, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.id_apply, h1,
      multiDegProj_basisFreeMonoid_of_eq K I wordMultiDeg_one, ha,
      multiDegProj_basisFreeMonoid_of_ne K I (by
        rw [wordMultiDeg_of]; exact Finsupp.single_ne_zero.mpr one_ne_zero)]
    simp [← h1, ← ha]
  | mul x y ihx ihy =>
    rw [freeCoproduct_mul_val]
    change pR0 (freeBraidedMul q (freeCoproduct q x).val (freeCoproduct q y).val) = _
    rw [hmul0, ihx, ihy]
    have h1mem : (1 : FreeAlgebra K I) ∈ multiDegSubmodule K I 0 := by
      simpa [TauCeti.basisFreeMonoid_apply] using
        basisFreeMonoid_mem_multiDegSubmodule K I (w := 1) wordMultiDeg_one
    rcases sum_multiDegProj_eq K I y with ⟨sy, hsy⟩
    conv_lhs => rw [← hsy]
    rw [TensorProduct.sum_tmul, map_sum]
    conv_rhs => rw [← hsy]
    rw [Finset.mul_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [freeBraidedMul_tmul_of_multiDeg q h1mem (multiDegProj_mem_multiDegSubmodule K I d y)]
    simp
  | add x y ihx ihy =>
    rw [map_add]
    change pR0 ((freeCoproduct q x).val + (freeCoproduct q y).val) = _
    rw [map_add, ihx, ihy, TensorProduct.add_tmul]

private theorem sum_right_multiDegProj_eq (z : FreeAlgebra K I ⊗[K] FreeAlgebra K I)
    (d₀ : I →₀ ℕ) :
    ∃ s : Finset (I →₀ ℕ), 0 ∈ s ∧ d₀ ∈ s ∧
      z = ∑ a ∈ s, TensorProduct.map LinearMap.id (multiDegProj K I a) z := by
  classical
  let B := (FreeAlgebra.basisFreeMonoid K I).tensorProduct (FreeAlgebra.basisFreeMonoid K I)
  let s : Finset (I →₀ ℕ) :=
    insert 0 (insert d₀ ((B.repr z).support.image fun p ↦ wordMultiDeg p.2))
  refine ⟨s, Finset.mem_insert_self 0 _, Finset.mem_insert_of_mem (Finset.mem_insert_self d₀ _), ?_⟩
  have hrepr : ∑ p ∈ (B.repr z).support, (B.repr z p) • B p = z := by
    have h := B.linearCombination_repr z
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h
  conv_lhs => rw [← hrepr]
  conv_rhs => rw [← hrepr]
  simp only [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_eq_single (wordMultiDeg p.2)]
  · rcases p with ⟨w₁, w₂⟩
    dsimp only [B]
    rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      multiDegProj_basisFreeMonoid_of_eq K I rfl]
  · intro a _ ha
    rcases p with ⟨w₁, w₂⟩
    dsimp only [B]
    rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      multiDegProj_basisFreeMonoid_of_ne K I (Ne.symm ha), TensorProduct.tmul_zero, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun p : FreeMonoid I × FreeMonoid I ↦ wordMultiDeg p.2) hp))) hnot

private noncomputable def nicholsMulLeft (q : Matrix I I K) (a : NicholsAlgebra q) :
    NicholsAlgebra q →ₗ[K] NicholsAlgebra q where
  toFun z := a * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp [Algebra.mul_smul_comm]

private noncomputable def nicholsMulRight (q : Matrix I I K) (a : NicholsAlgebra q) :
    NicholsAlgebra q →ₗ[K] NicholsAlgebra q where
  toFun z := z * a
  map_add' _ _ := add_mul _ _ _
  map_smul' r z := by simp [Algebra.smul_mul_assoc]

/-- Multiplicativity of `nicholsCoproduct` when composed with `id ⊗ φ` for a linear functional
`φ : NicholsAlgebra q →ₗ[K] K` supported solely on a single multi-degree `d₀ ≠ 0`, evaluated on
elements whose coproduct has no intermediate multi-degree terms splitting `d₀`. -/
theorem nicholsCoproduct_mul_map_functional (q : Matrix I I K)
    (φ : NicholsAlgebra q →ₗ[K] K) {d₀ : I →₀ ℕ} (hd₀ : d₀ ≠ 0)
    (hφ_deg : ∀ y : NicholsAlgebra q, φ y = φ (nicholsMultiDegProj q d₀ y))
    (u v : FreeAlgebra K I)
    (hsplit : ∀ a b : I →₀ ℕ, a ≠ 0 → b ≠ 0 → a + b = d₀ →
      ∀ (x y : NicholsAlgebra q ⊗[K] NicholsAlgebra q),
        x = nicholsCoproduct q (mk q u) → y = nicholsCoproduct q (mk q v) →
        TensorProduct.map LinearMap.id (nicholsMultiDegProj q a) x = 0 ∨
        TensorProduct.map LinearMap.id (nicholsMultiDegProj q b) y = 0) :
    (TensorProduct.rid K (NicholsAlgebra q))
        (TensorProduct.map LinearMap.id φ (nicholsCoproduct q (mk q u * mk q v))) =
      mk q u * (TensorProduct.rid K (NicholsAlgebra q))
          (TensorProduct.map LinearMap.id φ (nicholsCoproduct q (mk q v))) +
        (TensorProduct.rid K (NicholsAlgebra q))
          (TensorProduct.map LinearMap.id φ (nicholsCoproduct q (mk q u))) *
            (mk q (bicharTwistHom q d₀ v)) := by
  classical
  let πφ : NicholsAlgebra q ⊗[K] NicholsAlgebra q →ₗ[K] NicholsAlgebra q :=
    (TensorProduct.rid K (NicholsAlgebra q)).toLinearMap.comp (TensorProduct.map LinearMap.id φ)
  have hπφ_tmul : ∀ a b : NicholsAlgebra q, πφ (a ⊗ₜ[K] b) = φ b • a := fun _ _ ↦ by simp [πφ]
  let mk2 := TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap
  have hπφ_mul : ∀ w₁ w₂ w₃ w₄ : FreeMonoid I,
      πφ (mk2 (freeBraidedMul q
          (FreeAlgebra.basisFreeMonoid K I w₁ ⊗ₜ[K] FreeAlgebra.basisFreeMonoid K I w₂)
          (FreeAlgebra.basisFreeMonoid K I w₃ ⊗ₜ[K] FreeAlgebra.basisFreeMonoid K I w₄))) =
      bichar q (wordMultiDeg w₂) (wordMultiDeg w₃) •
        (φ (mk q (FreeAlgebra.basisFreeMonoid K I w₂) *
            mk q (FreeAlgebra.basisFreeMonoid K I w₄)) •
          (mk q (FreeAlgebra.basisFreeMonoid K I w₁) *
            mk q (FreeAlgebra.basisFreeMonoid K I w₃))) := by
    intro w₁ w₂ w₃ w₄
    rw [freeBraidedMul_basis, map_smul, map_smul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hπφ_tmul,
      ← multiDegProj_mul_basis, ← multiDegProj_mul_basis, map_mul (mk q), map_mul (mk q)]
  let cu := (freeCoproduct q u).val
  let cv := (freeCoproduct q v).val
  obtain ⟨su, h0u, hd0u, hcu_sum⟩ := sum_right_multiDegProj_eq cu d₀
  obtain ⟨sv, h0v, hd0v, hcv_sum⟩ := sum_right_multiDegProj_eq cv d₀
  let cuP : (I →₀ ℕ) → FreeAlgebra K I ⊗[K] FreeAlgebra K I :=
    fun a ↦ TensorProduct.map LinearMap.id (multiDegProj K I a) cu
  let cvP : (I →₀ ℕ) → FreeAlgebra K I ⊗[K] FreeAlgebra K I :=
    fun b ↦ TensorProduct.map LinearMap.id (multiDegProj K I b) cv
  have hterm_zero : ∀ a b : I →₀ ℕ, a + b ≠ d₀ →
      πφ (mk2 (freeBraidedMul q (cuP a) (cvP b))) = 0 := by
    intro a b hab
    let pA := TensorProduct.map (LinearMap.id (R := K) (M := FreeAlgebra K I)) (multiDegProj K I a)
    let pB := TensorProduct.map (LinearMap.id (R := K) (M := FreeAlgebra K I)) (multiDegProj K I b)
    have hzero : (LinearMap.llcomp K _ _ _ (πφ.comp mk2)).comp
        ((LinearMap.lcomp K _ pB).comp ((freeBraidedMul q).comp pA)) = 0 := by
      refine freeTensor_ext₂ _ 0 fun w₁ w₂ w₃ w₄ ↦ ?_
      simp only [pA, pB, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
        LinearMap.zero_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      by_cases hw₂ : wordMultiDeg w₂ = a
      · by_cases hw₄ : wordMultiDeg w₄ = b
        · rw [multiDegProj_basisFreeMonoid_of_eq K I hw₂,
            multiDegProj_basisFreeMonoid_of_eq K I hw₄, hπφ_mul, ← map_mul,
            multiDegProj_mul_basis, hφ_deg, nicholsMultiDegProj_mk,
            multiDegProj_basisFreeMonoid_of_ne K I (by rw [wordMultiDeg_mul, hw₂, hw₄]; exact hab),
            map_zero, map_zero, zero_smul, smul_zero]
        · rw [multiDegProj_basisFreeMonoid_of_ne K I hw₄]; simp
      · rw [multiDegProj_basisFreeMonoid_of_ne K I hw₂]; simp
    exact LinearMap.congr_fun (LinearMap.congr_fun hzero cu) cv
  have hterm_split : ∀ a b : I →₀ ℕ, a ≠ 0 → b ≠ 0 → a + b = d₀ →
      πφ (mk2 (freeBraidedMul q (cuP a) (cvP b))) = 0 := by
    intro a b ha hb hab
    have hmk_proj : ∀ (d : I →₀ ℕ) (x : FreeAlgebra K I),
        mk2 (TensorProduct.map LinearMap.id (multiDegProj K I d) (freeCoproduct q x).val) =
          TensorProduct.map LinearMap.id (nicholsMultiDegProj q d)
            (nicholsCoproduct q (mk q x)) := fun d x ↦ by
      rw [nicholsCoproduct_mk]
      change (TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (multiDegProj K I d)) _ =
        (TensorProduct.map LinearMap.id (nicholsMultiDegProj q d) ∘ₗ
          TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap) _
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      congr 2
    let bmul0 : (NicholsAlgebra q ⊗[K] NicholsAlgebra q) →ₗ[K]
        (NicholsAlgebra q ⊗[K] NicholsAlgebra q) →ₗ[K] NicholsAlgebra q :=
      TensorProduct.lift
        { toFun := fun x₁ ↦
            { toFun := fun x₂ ↦
                TensorProduct.lift
                  { toFun := fun y₁ ↦
                      { toFun := fun y₂ ↦ φ (x₂ * y₂) • (x₁ * y₁)
                        map_add' := fun _ _ ↦ by rw [mul_add, map_add, add_smul]
                        map_smul' := fun r _ ↦ by
                          rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul, mul_smul]; rfl }
                    map_add' := fun _ _ ↦ by ext y₂; simp [mul_add, smul_add]
                    map_smul' := fun r _ ↦ by
                      ext y₂; dsimp; rw [Algebra.mul_smul_comm, smul_comm] }
              map_add' := fun _ _ ↦ by ext y₁ y₂; simp [add_mul, map_add, add_smul]
              map_smul' := fun r _ ↦ by
                ext y₁ y₂; simp [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, mul_smul] }
          map_add' := fun _ _ ↦ by ext x₂ y₁ y₂; simp [add_mul, smul_add]
          map_smul' := fun r _ ↦ by
            refine LinearMap.ext fun x₂ ↦ TensorProduct.ext' (R := K) fun y₁ y₂ ↦ ?_
            simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
              AddHom.coe_mk]
            rw [Algebra.smul_mul_assoc, smul_comm]; rfl }
    let nTa : NicholsAlgebra q →ₗ[K] NicholsAlgebra q :=
      (lift q ((mk q).comp (bicharTwistHom q a)) fun x hx ↦
        mk_eq_zero_iff.mpr (bicharTwistHom_mem_nicholsRadical q a hx)).toLinearMap
    let pA := TensorProduct.map (LinearMap.id (R := K) (M := FreeAlgebra K I)) (multiDegProj K I a)
    have hfactor : ∀ x y,
        πφ (mk2 (freeBraidedMul q (pA x) y)) =
          bmul0 (mk2 (pA x)) (TensorProduct.map nTa LinearMap.id (mk2 y)) := by
      refine fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun (freeTensor_ext₂
        ((LinearMap.llcomp K _ _ _ (πφ.comp mk2)).comp ((freeBraidedMul q).comp pA))
        ((LinearMap.lcomp K _ ((TensorProduct.map nTa LinearMap.id).comp mk2)).comp
          (bmul0.comp (mk2.comp pA))) fun w₁ w₂ w₃ w₄ ↦ ?_) x) y
      simp only [pA, mk2, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
        TensorProduct.map_tmul, LinearMap.id_apply]
      by_cases hw₂ : wordMultiDeg w₂ = a
      · rw [multiDegProj_basisFreeMonoid_of_eq K I hw₂, hπφ_mul, hw₂]
        have hnTa : nTa (mk q (FreeAlgebra.basisFreeMonoid K I w₃)) =
            bichar q a (wordMultiDeg w₃) • mk q (FreeAlgebra.basisFreeMonoid K I w₃) := by
          change mk q (bicharTwistHom q a (FreeAlgebra.basisFreeMonoid K I w₃)) = _
          rw [bicharTwistHom_basis, map_smul]
        simp only [AlgHom.toLinearMap_apply, hnTa, ← TensorProduct.smul_tmul', map_smul, bmul0,
          TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
      · rw [multiDegProj_basisFreeMonoid_of_ne K I hw₂]; simp
    rw [hfactor cu (cvP b), hmk_proj a u, hmk_proj b v]
    rcases hsplit a b ha hb hab _ _ rfl rfl with hL | hR
    · rw [hL, map_zero, LinearMap.zero_apply]
    · rw [hR, map_zero, map_zero]
  have hterm_0_d0 : πφ (mk2 (freeBraidedMul q (cuP 0) (cvP d₀))) =
      mk q u * πφ (nicholsCoproduct q (mk q v)) := by
    have hcu0 : cuP 0 = u ⊗ₜ[K] 1 := freeCoproduct_right_proj_zero q u
    rw [hcu0]
    have hgoal : ∀ y, πφ (mk2 (freeBraidedMul q (u ⊗ₜ[K] 1) y)) = mk q u * πφ (mk2 y) := by
      refine fun y ↦ LinearMap.congr_fun (freeTensor_ext
        ((πφ.comp mk2).comp (freeBraidedMul q (u ⊗ₜ[K] 1)))
        ((nicholsMulLeft q (mk q u)).comp (πφ.comp mk2)) fun w₃ w₄ ↦ ?_) y
      have h1mem : (1 : FreeAlgebra K I) ∈ multiDegSubmodule K I 0 := by
        simpa [TauCeti.basisFreeMonoid_apply] using
          basisFreeMonoid_mem_multiDegSubmodule K I (w := 1) wordMultiDeg_one
      have hw₃mem : FreeAlgebra.basisFreeMonoid K I w₃ ∈
          multiDegSubmodule K I (wordMultiDeg w₃) :=
        basisFreeMonoid_mem_multiDegSubmodule K I rfl
      simp only [mk2, nicholsMulLeft, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [freeBraidedMul_tmul_of_multiDeg q h1mem hw₃mem, bichar_zero_left, one_smul, one_mul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, hπφ_tmul, hπφ_tmul,
        Algebra.mul_smul_comm]
    rw [hgoal (cvP d₀), nicholsCoproduct_mk]
    congr 1
    change (TensorProduct.rid K (NicholsAlgebra q))
      ((TensorProduct.map LinearMap.id φ ∘ₗ
        TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (multiDegProj K I d₀)) cv) =
      (TensorProduct.rid K (NicholsAlgebra q))
        ((TensorProduct.map LinearMap.id φ ∘ₗ
          TensorProduct.map (mk q).toLinearMap (mk q).toLinearMap) cv)
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
    congr 3
    ext w
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← nicholsMultiDegProj_mk, ← hφ_deg]
  have hterm_d0_0 : πφ (mk2 (freeBraidedMul q (cuP d₀) (cvP 0))) =
      πφ (nicholsCoproduct q (mk q u)) * mk q (bicharTwistHom q d₀ v) := by
    have hcv0 : cvP 0 = v ⊗ₜ[K] 1 := freeCoproduct_right_proj_zero q v
    rw [hcv0]
    let pD0 := TensorProduct.map (LinearMap.id (R := K) (M := FreeAlgebra K I))
      (multiDegProj K I d₀)
    have hgoal : ∀ x,
        πφ (mk2 (freeBraidedMul q (pD0 x) (v ⊗ₜ[K] 1))) =
          πφ (mk2 x) * mk q (bicharTwistHom q d₀ v) := by
      refine fun x ↦ LinearMap.congr_fun (freeTensor_ext
        ((πφ.comp mk2).comp (((freeBraidedMul q).flip (v ⊗ₜ[K] 1)).comp pD0))
        ((nicholsMulRight q (mk q (bicharTwistHom q d₀ v))).comp (πφ.comp mk2))
        fun w₁ w₂ ↦ ?_) x
      simp only [pD0, mk2, nicholsMulRight, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_tmul, LinearMap.id_apply]
      by_cases hw₂ : wordMultiDeg w₂ = d₀
      · rw [multiDegProj_basisFreeMonoid_of_eq K I hw₂]
        have hw₂mem : FreeAlgebra.basisFreeMonoid K I w₂ ∈ multiDegSubmodule K I d₀ :=
          basisFreeMonoid_mem_multiDegSubmodule K I hw₂
        refine LinearMap.congr_fun
          (f := (πφ.comp mk2).comp
            ((freeBraidedMul q (FreeAlgebra.basisFreeMonoid K I w₁ ⊗ₜ[K]
              FreeAlgebra.basisFreeMonoid K I w₂)).comp
              ((TensorProduct.mk K (FreeAlgebra K I) (FreeAlgebra K I)).flip 1)))
          (g := (nicholsMulLeft q (πφ (mk q (FreeAlgebra.basisFreeMonoid K I w₁) ⊗ₜ[K]
              mk q (FreeAlgebra.basisFreeMonoid K I w₂)))).comp
            ((mk q).toLinearMap.comp (bicharTwistHom q d₀).toLinearMap))
          ((FreeAlgebra.basisFreeMonoid K I).ext fun w₃ ↦ ?_) v
        have hw₃mem : FreeAlgebra.basisFreeMonoid K I w₃ ∈
            multiDegSubmodule K I (wordMultiDeg w₃) :=
          basisFreeMonoid_mem_multiDegSubmodule K I rfl
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
          nicholsMulLeft, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply]
        rw [freeBraidedMul_tmul_of_multiDeg q hw₂mem hw₃mem, mul_one, map_smul, map_smul,
          TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul,
          hπφ_tmul, hπφ_tmul, bicharTwistHom_basis, map_smul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, smul_comm]
      · rw [multiDegProj_basisFreeMonoid_of_ne K I hw₂]
        simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
        rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hπφ_tmul, hφ_deg,
          nicholsMultiDegProj_mk, multiDegProj_basisFreeMonoid_of_ne K I hw₂, map_zero, map_zero,
          zero_smul, zero_mul]
    rw [hgoal cu, nicholsCoproduct_mk]
  change πφ (nicholsCoproduct q (mk q u * mk q v)) =
    mk q u * πφ (nicholsCoproduct q (mk q v)) +
      πφ (nicholsCoproduct q (mk q u)) * mk q (bicharTwistHom q d₀ v)
  rw [← map_mul, nicholsCoproduct_mk, freeCoproduct_mul_val]
  change πφ (mk2 (freeBraidedMul q cu cv)) = _
  conv_lhs => rw [hcu_sum, hcv_sum]
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  have honly : ∀ a ∈ su,
      ∑ b ∈ sv, πφ (mk2 (freeBraidedMul q (cuP a) (cvP b))) =
      (if a = 0 then πφ (mk2 (freeBraidedMul q (cuP 0) (cvP d₀))) else 0) +
      (if a = d₀ then πφ (mk2 (freeBraidedMul q (cuP d₀) (cvP 0))) else 0) := by
    intro a _
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte, Ne.symm hd₀, add_zero]
      rw [Finset.sum_eq_single d₀]
      · intro b _ hb; exact hterm_zero 0 b (by simpa using hb)
      · intro hnot; exact absurd hd0v hnot
    · by_cases had : a = d₀
      · subst had
        simp only [ha0, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single 0]
        · intro b _ hb; exact hterm_zero a b (by intro h; exact hb (by simpa using h))
        · intro hnot; exact absurd h0v hnot
      · simp only [ha0, had, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hab : a + b = d₀
        · have hb0 : b ≠ 0 := fun hb ↦ had (by simpa [hb] using hab)
          exact hterm_split a b ha0 hb0 hab
        · exact hterm_zero a b hab
  rw [Finset.sum_congr rfl honly, Finset.sum_add_distrib, Finset.sum_ite_eq' su 0,
    Finset.sum_ite_eq' su d₀]
  simp only [h0u, hd0u, ↓reduceIte, hterm_0_d0, hterm_d0_0]

end NicholsCoproductField

end NicholsAlgebra
