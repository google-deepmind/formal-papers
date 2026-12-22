module

public import PaperLib.Algebra.Superalgebra.Exterior
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Operators
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Grassmann Envelopes, Jordan Superalgebras, and Kantor's Double Construction
Grassmann-envelope theory of Jordan superalgebras over any commutative ring `R` (including
characteristic `2`) and Kantor's vector-type Jordan superalgebra `KantorDouble R A D`.

## Main declarations
- `Superalgebra.GrassmannAlgebra`, `Superalgebra.grassmannAlgebraGrading`,
  `Superalgebra.GrassmannTensor`, `Superalgebra.grassmannEnvelope`,
  `Superalgebra.IsJordanSuperalgebra`,
  `Superalgebra.isJordanSuperalgebra_iff_isCommJordan_grassmannEnvelope`,
  `Superalgebra.IsJordanSuperalgebra.super_comm`, `Superalgebra.isJordanSuperalgebra_iff_of_equiv`.
- `Superalgebra.IsNonUnitalDerivation`, `Superalgebra.KantorDouble`,
  `Superalgebra.KantorDouble.isJordanSuperalgebra`,
  `Superalgebra.KantorDouble.not_mul_assoc_polynomial_derivative`.

## References

* Daniyar Kozybaev, Ualbai Umirbaev, Viktor Zhelyabin, *Some examples of nonassociative
  coalgebras and supercoalgebras*, arXiv:2111.13765 (2022) (source licensed under CC BY 4.0).
-/

public section
namespace Superalgebra
open scoped TensorProduct
universe u v w

/-! ### Countable-rank Grassmann superalgebra in arbitrary characteristic -/
/-- Every odd element of `ExteriorAlgebra R M` squares to `0` over any commutative ring `R`. -/
theorem exteriorAlgebra_odd_mul_self {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {x : ExteriorAlgebra R M} (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1) :
    x * x = 0 := by
  induction x, hx using CliffordAlgebra.odd_induction with
  | ι m => exact ExteriorAlgebra.ι_sq_zero m
  | add u v hu hv ihu ihv =>
    have huv : u * v + v * u = 0 := by rw [odd_mul_odd_comm hu hv, neg_add_cancel]
    have hexp : (u + v) * (u + v) = u * u + (u * v + v * u) + v * v := by
      rw [add_mul, mul_add, mul_add]; abel
    rw [hexp, ihu, huv, ihv, add_zero, add_zero]
  | ι_mul_ι_mul m₁ m₂ u _ ih =>
    let e : ExteriorAlgebra R M := ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂
    have he := odd_mul_odd_mem_zero (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm R M) m₁)
      (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm R M) m₂)
    change (e * u) * (e * u) = 0; rw [mul_assoc e u (e * u), ← mul_assoc u e u,
      (commute_of_mem_zero he u).symm.eq, mul_assoc e u u, ih, mul_zero, mul_zero]

/-- Countable-rank Grassmann algebra over `R`, realized as `ExteriorAlgebra R (ℕ →₀ R)`. -/
abbrev GrassmannAlgebra (R : Type u) [CommRing R] : Type u := ExteriorAlgebra R (ℕ →₀ R)

/-- Canonical `ZMod 2`-grading on `GrassmannAlgebra R` induced by `CliffordAlgebra.evenOdd`. -/
noncomputable def grassmannAlgebraGrading (R : Type u) [CommRing R] :
    ZMod 2 → Submodule R (GrassmannAlgebra R) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm R (ℕ →₀ R))

/-- Definitional unfolding of `grassmannAlgebraGrading R`. -/
theorem grassmannAlgebraGrading_def (R : Type u) [CommRing R] :
    grassmannAlgebraGrading R = CliffordAlgebra.evenOdd (0 : QuadraticForm R (ℕ →₀ R)) := by rfl

/-- Internal `ZMod 2`-graded `R`-algebra structure on `GrassmannAlgebra R`. -/
noncomputable instance instGradedAlgebraGrassmannGrading (R : Type u) [CommRing R] :
    GradedAlgebra (grassmannAlgebraGrading R) := by
  rw [grassmannAlgebraGrading_def]; infer_instance

/-- Koszul supercommutativity of `GrassmannAlgebra R` over any commutative ring `R`. -/
instance instIsSuperCommutativeGrassmannGrading (R : Type u) [CommRing R] :
    IsSuperCommutative (grassmannAlgebraGrading R) := by
  rw [grassmannAlgebraGrading_def]; infer_instance

/-- The multiplicative identity `1` of `GrassmannAlgebra R` lies in
`grassmannAlgebraGrading R 0`. -/
theorem grassmann_one_mem_zero (R : Type u) [CommRing R] :
    (1 : GrassmannAlgebra R) ∈ grassmannAlgebraGrading R 0 :=
  SetLike.one_mem_graded (grassmannAlgebraGrading R)

/-- Every linear generator `ExteriorAlgebra.ι R m` lies in `grassmannAlgebraGrading R 1`. -/
theorem grassmann_ι_mem_one {R : Type u} [CommRing R] (m : ℕ →₀ R) :
    ExteriorAlgebra.ι R m ∈ grassmannAlgebraGrading R 1 := by
  rw [grassmannAlgebraGrading_def]; exact CliffordAlgebra.ι_mem_evenOdd_one _ m

/-- Homogeneous multiplication rule for `grassmannAlgebraGrading R`. -/
theorem grassmann_mul_mem {R : Type u} [CommRing R] {i j : ZMod 2} {g h : GrassmannAlgebra R}
    (hg : g ∈ grassmannAlgebraGrading R i) (hh : h ∈ grassmannAlgebraGrading R j) :
    g * h ∈ grassmannAlgebraGrading R (i + j) := SetLike.mul_mem_graded hg hh

/-- Even elements of `GrassmannAlgebra R` commute with all elements of `GrassmannAlgebra R`. -/
theorem grassmann_even_comm {R : Type u} [CommRing R] {g₀ : GrassmannAlgebra R}
    (hg₀ : g₀ ∈ grassmannAlgebraGrading R 0) (h : GrassmannAlgebra R) : g₀ * h = h * g₀ :=
  (commute_of_mem_zero hg₀ h).eq

/-- Odd elements of `GrassmannAlgebra R` anticommute over every commutative ring `R`. -/
theorem grassmann_odd_mul_comm {R : Type u} [CommRing R] {g₁ h₁ : GrassmannAlgebra R}
    (hg₁ : g₁ ∈ grassmannAlgebraGrading R 1) (hh₁ : h₁ ∈ grassmannAlgebraGrading R 1) :
    g₁ * h₁ = -(h₁ * g₁) := odd_mul_odd_comm hg₁ hh₁

/-- Every odd element of `GrassmannAlgebra R` squares to `0` over any commutative ring `R`. -/
@[simp, grind =] theorem grassmann_odd_mul_self {R : Type u} [CommRing R] {g₁ : GrassmannAlgebra R}
    (hg₁ : g₁ ∈ grassmannAlgebraGrading R 1) : g₁ * g₁ = 0 := by
  rw [grassmannAlgebraGrading_def] at hg₁; exact exteriorAlgebra_odd_mul_self hg₁

/-! ### Grassmann tensor product, Grassmann envelope, and Jordan superalgebras -/
/-- Wrapper around `J ⊗[R] GrassmannAlgebra R` carrying factorwise multiplication. -/
@[ext] structure GrassmannTensor (R : Type u) (J : Type v) [CommRing R] [AddCommGroup J]
    [Module R J] where
  /-- Underlying tensor in `J ⊗[R] GrassmannAlgebra R`. -/
  toTensor : J ⊗[R] GrassmannAlgebra R
namespace GrassmannTensor
section Module
variable {R : Type u} {J : Type v} [CommRing R] [AddCommGroup J] [Module R J]
/-- Zero element of `GrassmannTensor R J`. -/
noncomputable instance instZero : Zero (GrassmannTensor R J) := ⟨⟨0⟩⟩

/-- Addition on `GrassmannTensor R J`. -/
noncomputable instance instAdd : Add (GrassmannTensor R J) := ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩

/-- Negation on `GrassmannTensor R J`. -/
noncomputable instance instNeg : Neg (GrassmannTensor R J) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩

/-- Subtraction on `GrassmannTensor R J`. -/
noncomputable instance instSub : Sub (GrassmannTensor R J) := ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩

/-- Scalar action on `GrassmannTensor R J`. -/
noncomputable instance instSMul {S : Type*} [SMul S (J ⊗[R] GrassmannAlgebra R)] :
    SMul S (GrassmannTensor R J) := ⟨fun s x ↦ ⟨s • x.toTensor⟩⟩

@[simp, grind =] theorem toTensor_zero : (0 : GrassmannTensor R J).toTensor = 0 := rfl

@[simp, grind =] theorem toTensor_add (x y : GrassmannTensor R J) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp, grind =] theorem toTensor_neg (x : GrassmannTensor R J) : (-x).toTensor = -x.toTensor := rfl

@[simp, grind =] theorem toTensor_sub (x y : GrassmannTensor R J) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

@[simp, grind =] theorem toTensor_smul {S : Type*} [SMul S (J ⊗[R] GrassmannAlgebra R)]
    (s : S) (x : GrassmannTensor R J) : (s • x).toTensor = s • x.toTensor := rfl

/-- Additive commutative group structure on `GrassmannTensor R J`. -/
noncomputable instance instAddCommGroup : AddCommGroup (GrassmannTensor R J) :=
  Function.Injective.addCommGroup toTensor (fun _ _ ↦ GrassmannTensor.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `GrassmannTensor R J`. -/
noncomputable instance instModule : Module R (GrassmannTensor R J) :=
  Function.Injective.module R ⟨⟨toTensor, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ GrassmannTensor.ext)
    fun _ _ ↦ rfl

variable (R J) in
/-- Canonical `R`-linear equivalence `(J ⊗[R] GrassmannAlgebra R) ≃ₗ[R] GrassmannTensor R J`. -/
noncomputable def ofTensor : (J ⊗[R] GrassmannAlgebra R) ≃ₗ[R] GrassmannTensor R J :=
  { toFun := (⟨·⟩), invFun := toTensor, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable (R J) in
/-- Definitional unfolding of `GrassmannTensor.ofTensor`. -/
theorem ofTensor_def : ofTensor R J =
    { toFun := (⟨·⟩), invFun := toTensor, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := by rfl

@[simp, grind =] theorem toTensor_ofTensor (t : J ⊗[R] GrassmannAlgebra R) :
    (ofTensor R J t).toTensor = t := by rfl

@[simp, grind =] theorem ofTensor_toTensor (x : GrassmannTensor R J) :
    ofTensor R J x.toTensor = x := by rfl

@[simp, grind =] theorem ofTensor_symm_apply (x : GrassmannTensor R J) :
    (ofTensor R J).symm x = x.toTensor := by rfl

variable (R J) in
/-- Bilinear pure-tensor constructor `J →ₗ[R] GrassmannAlgebra R →ₗ[R] GrassmannTensor R J`. -/
noncomputable def tmul : J →ₗ[R] GrassmannAlgebra R →ₗ[R] GrassmannTensor R J :=
  (TensorProduct.mk R J (GrassmannAlgebra R)).compr₂ (ofTensor R J).toLinearMap

variable (R J) in
/-- Definitional unfolding of `GrassmannTensor.tmul`. -/
theorem tmul_def : tmul R J =
    (TensorProduct.mk R J (GrassmannAlgebra R)).compr₂ (ofTensor R J).toLinearMap := by rfl

@[simp, grind =] theorem toTensor_tmul (x : J) (g : GrassmannAlgebra R) :
    (tmul R J x g).toTensor = x ⊗ₜ[R] g := by rfl

@[simp, grind =] theorem ofTensor_tmul (x : J) (g : GrassmannAlgebra R) :
    ofTensor R J (x ⊗ₜ[R] g) = tmul R J x g := by rfl

/-- Induction principle on `GrassmannTensor R J` along pure tensors `tmul R J x g` and sums. -/
@[elab_as_elim] theorem induction_on {motive : GrassmannTensor R J → Prop}
    (z : GrassmannTensor R J) (tmul : ∀ (x : J) (g : GrassmannAlgebra R), motive (tmul R J x g))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive z := by
  rw [← ofTensor_toTensor z]
  exact TensorProduct.inductionOn z.toTensor tmul fun u v ↦ add (ofTensor R J u) (ofTensor R J v)

private noncomputable def mapLinear {J₂ : Type w} [AddCommGroup J₂] [Module R J₂]
    (f : J →ₗ[R] J₂) : GrassmannTensor R J →ₗ[R] GrassmannTensor R J₂ :=
  (ofTensor R J₂).toLinearMap ∘ₗ f.rTensor (GrassmannAlgebra R) ∘ₗ (ofTensor R J).symm.toLinearMap

@[simp] private lemma mapLinear_tmul {J₂ : Type w} [AddCommGroup J₂] [Module R J₂]
    (f : J →ₗ[R] J₂) (x : J) (g : GrassmannAlgebra R) :
    mapLinear f (tmul R J x g) = tmul R J₂ (f x) g := by
  apply GrassmannTensor.ext; rw [mapLinear, tmul_def, tmul_def, ofTensor_def, ofTensor_def]; rfl
end Module
section Mul
variable {R : Type u} {J : Type v} [CommRing R] [NonUnitalNonAssocRing J] [Module R J]
  [IsScalarTower R J J] [SMulCommClass R J J]
/-- Bilinear factorwise multiplication on `GrassmannTensor R J`. -/
noncomputable def mulLinear :
    GrassmannTensor R J →ₗ[R] GrassmannTensor R J →ₗ[R] GrassmannTensor R J :=
  ((TensorProduct.curry (TensorProduct.map (LinearMap.mul' R J) (LinearMap.mul' R _) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R J (GrassmannAlgebra R) J _).toLinearMap)).compl₁₂
    (ofTensor R J).symm.toLinearMap (ofTensor R J).symm.toLinearMap).compr₂
    (ofTensor R J).toLinearMap

/-- Factorwise multiplication on `GrassmannTensor R J`. -/
noncomputable instance instMul : Mul (GrassmannTensor R J) := ⟨fun u v ↦ mulLinear u v⟩

/-- Non-unital, non-associative ring structure on `GrassmannTensor R J`. -/
noncomputable instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (GrassmannTensor R J) :=
  { instAddCommGroup with
    mul := (· * ·), left_distrib := fun u v w ↦ map_add (mulLinear u) v w
    right_distrib := fun _ _ _ ↦ by simp [HMul.hMul, Mul.mul]
    zero_mul := fun _ ↦ by simp [HMul.hMul, Mul.mul], mul_zero := fun u ↦ map_zero (mulLinear u) }

/-- Scalar-tower compatibility of `R` on `GrassmannTensor R J`. -/
instance instIsScalarTower : IsScalarTower R (GrassmannTensor R J) (GrassmannTensor R J) where
  smul_assoc _ _ _ := by simp [HMul.hMul, Mul.mul]

/-- Right scalar-multiplication commutativity of `R` on `GrassmannTensor R J`. -/
instance instSMulCommClass : SMulCommClass R (GrassmannTensor R J) (GrassmannTensor R J) where
  smul_comm r u v := (map_smul (mulLinear u) r v).symm

@[simp, grind =] theorem tmul_mul_tmul (x₁ x₂ : J) (g₁ g₂ : GrassmannAlgebra R) :
    tmul R J x₁ g₁ * tmul R J x₂ g₂ = tmul R J (x₁ * x₂) (g₁ * g₂) := by
  apply GrassmannTensor.ext; change (mulLinear (tmul R J x₁ g₁) (tmul R J x₂ g₂)).toTensor = _
  rw [mulLinear, tmul_def, ofTensor_def]; rfl

private lemma mapLinear_mul {J₂ : Type w} [NonUnitalNonAssocRing J₂] [Module R J₂]
    [IsScalarTower R J₂ J₂] [SMulCommClass R J₂ J₂] (f : J →ₗ[R] J₂)
    (hf : ∀ x y : J, f (x * y) = f x * f y) (u v : GrassmannTensor R J) :
    mapLinear f (u * v) = mapLinear f u * mapLinear f v := by
  induction u using GrassmannTensor.induction_on with
  | tmul x₁ g₁ =>
    induction v using GrassmannTensor.induction_on with
    | tmul x₂ g₂ => simp [hf]
    | add v₁ v₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
end Mul
end GrassmannTensor

section GrassmannEnvelope
variable {R : Type u} {J : Type v} [CommRing R]
/-- The Grassmann-envelope submodule `𝒥 0 ⊗ G₀ ⊔ 𝒥 1 ⊗ G₁` inside `GrassmannTensor R J`. -/
noncomputable def grassmannEnvelopeSubmodule [AddCommGroup J] [Module R J]
    (𝒥 : ZMod 2 → Submodule R J) : Submodule R (GrassmannTensor R J) :=
  Submodule.map₂ (GrassmannTensor.tmul R J) (𝒥 0) (grassmannAlgebraGrading R 0) ⊔
    Submodule.map₂ (GrassmannTensor.tmul R J) (𝒥 1) (grassmannAlgebraGrading R 1)

/-- Definitional unfolding of `grassmannEnvelopeSubmodule 𝒥`. -/
theorem grassmannEnvelopeSubmodule_def [AddCommGroup J] [Module R J] (𝒥 : ZMod 2 → Submodule R J) :
    grassmannEnvelopeSubmodule 𝒥 =
      Submodule.map₂ (GrassmannTensor.tmul R J) (𝒥 0) (grassmannAlgebraGrading R 0) ⊔
        Submodule.map₂ (GrassmannTensor.tmul R J) (𝒥 1) (grassmannAlgebraGrading R 1) := by rfl

/-- Pure homogeneous tensors `x ⊗ₜ g` of matching parity lie in `grassmannEnvelopeSubmodule 𝒥`. -/
theorem tmul_mem_grassmannEnvelopeSubmodule [AddCommGroup J] [Module R J]
    {𝒥 : ZMod 2 → Submodule R J} {i : ZMod 2} {x : J} {g : GrassmannAlgebra R}
    (hx : x ∈ 𝒥 i) (hg : g ∈ grassmannAlgebraGrading R i) :
    GrassmannTensor.tmul R J x g ∈ grassmannEnvelopeSubmodule 𝒥 := by
  rw [grassmannEnvelopeSubmodule_def]; rcases eq_zero_or_eq_one i with rfl | rfl
  · exact Submodule.mem_sup_left (Submodule.apply_mem_map₂ _ hx hg)
  · exact Submodule.mem_sup_right (Submodule.apply_mem_map₂ _ hx hg)
variable [NonUnitalNonAssocRing J] [Module R J] [IsScalarTower R J J] [SMulCommClass R J J]
/-- When `𝒥` respects multiplication, `grassmannEnvelopeSubmodule 𝒥` is closed under `*`. -/
theorem mul_mem_grassmannEnvelopeSubmodule {𝒥 : ZMod 2 → Submodule R J}
    (h𝒥 : ∀ i j : ZMod 2, ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j))
    {u v : GrassmannTensor R J} (hu : u ∈ grassmannEnvelopeSubmodule 𝒥)
    (hv : v ∈ grassmannEnvelopeSubmodule 𝒥) : u * v ∈ grassmannEnvelopeSubmodule 𝒥 := by
  have hpart (i : ZMod 2) :
      Submodule.map₂ (GrassmannTensor.tmul R J) (𝒥 i) (grassmannAlgebraGrading R i) ≤
        (grassmannEnvelopeSubmodule 𝒥).comap (LinearMap.mulRight R v) :=
    Submodule.map₂_le.mpr fun x hx g hg ↦ by
      have hv' : grassmannEnvelopeSubmodule 𝒥 ≤ (grassmannEnvelopeSubmodule 𝒥).comap
          (LinearMap.mulLeft R (GrassmannTensor.tmul R J x g)) := by
        conv_lhs => rw [grassmannEnvelopeSubmodule_def]
        refine sup_le ?_ ?_ <;> rw [Submodule.map₂_le] <;> intro y hy h hh <;>
          simpa using tmul_mem_grassmannEnvelopeSubmodule (h𝒥 i _ x hx y hy)
            (grassmann_mul_mem hg hh)
      exact hv' hv
  rw [grassmannEnvelopeSubmodule_def] at hu; exact (sup_le (hpart 0) (hpart 1)) hu

/-- The Grassmann envelope `J₀ ⊗ G₀ ⊕ J₁ ⊗ G₁` bundled as a `NonUnitalSubalgebra`. -/
noncomputable def grassmannEnvelope (𝒥 : ZMod 2 → Submodule R J)
    (h𝒥 : ∀ i j : ZMod 2, ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j)) :
    NonUnitalSubalgebra R (GrassmannTensor R J) :=
  { toSubmodule := grassmannEnvelopeSubmodule 𝒥
    mul_mem' := fun hu hv ↦ mul_mem_grassmannEnvelopeSubmodule h𝒥 hu hv }

@[simp, grind =] theorem mem_grassmannEnvelope_iff {𝒥 : ZMod 2 → Submodule R J}
    {h𝒥 : ∀ i j : ZMod 2, ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j)} {u : GrassmannTensor R J} :
    u ∈ grassmannEnvelope 𝒥 h𝒥 ↔ u ∈ grassmannEnvelopeSubmodule 𝒥 := by rfl

/-- Kantor's Grassmann-envelope predicate for a Jordan `R`-superalgebra. -/
def IsJordanSuperalgebra (𝒥 : ZMod 2 → Submodule R J) : Prop :=
  (∀ i j : ZMod 2, ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j)) ∧
    ∀ u ∈ grassmannEnvelopeSubmodule 𝒥, ∀ v ∈ grassmannEnvelopeSubmodule 𝒥,
      u * v = v * u ∧ (u * u * v) * u = u * u * (v * u)

/-- Definitional unfolding of `IsJordanSuperalgebra 𝒥`. -/
theorem isJordanSuperalgebra_def (𝒥 : ZMod 2 → Submodule R J) :
    IsJordanSuperalgebra 𝒥 = ((∀ i j : ZMod 2, ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j)) ∧
      ∀ u ∈ grassmannEnvelopeSubmodule 𝒥, ∀ v ∈ grassmannEnvelopeSubmodule 𝒥,
        u * v = v * u ∧ (u * u * v) * u = u * u * (v * u)) := by rfl

@[simp, grind =] theorem isJordanSuperalgebra_iff {𝒥 : ZMod 2 → Submodule R J} :
    IsJordanSuperalgebra 𝒥 ↔ (∀ i j : ZMod 2, ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j)) ∧
      ∀ u ∈ grassmannEnvelopeSubmodule 𝒥, ∀ v ∈ grassmannEnvelopeSubmodule 𝒥,
        u * v = v * u ∧ (u * u * v) * u = u * u * (v * u) := by rfl

/-- Homogeneous multiplication closure of a Jordan superalgebra. -/
theorem IsJordanSuperalgebra.mul_mem {𝒥 : ZMod 2 → Submodule R J} (h : IsJordanSuperalgebra 𝒥) :
    ∀ (i j : ZMod 2), ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j) := h.1

/-- Multiplication in a Jordan superalgebra is a degree-`0` homogeneous `R`-bilinear map. -/
theorem IsJordanSuperalgebra.isHomogeneousBilinearMap_mul {𝒥 : ZMod 2 → Submodule R J}
    (h : IsJordanSuperalgebra 𝒥) : IsHomogeneousBilinearMap 𝒥 0 (LinearMap.mul R J) := by
  rw [isHomogeneousBilinearMap_iff]; intro i j x y hx hy; simpa using h.mul_mem i j x hx y hy

/-- Commutativity of the Grassmann envelope of a Jordan superalgebra. -/
theorem IsJordanSuperalgebra.envelope_mul_comm {𝒥 : ZMod 2 → Submodule R J}
    (h : IsJordanSuperalgebra 𝒥) {u v : GrassmannTensor R J}
    (hu : u ∈ grassmannEnvelopeSubmodule 𝒥) (hv : v ∈ grassmannEnvelopeSubmodule 𝒥) :
    u * v = v * u := (h.2 u hu v hv).1

/-- The Jordan identity on the Grassmann envelope of a Jordan superalgebra. -/
theorem IsJordanSuperalgebra.envelope_jordan {𝒥 : ZMod 2 → Submodule R J}
    (h : IsJordanSuperalgebra 𝒥) {u v : GrassmannTensor R J}
    (hu : u ∈ grassmannEnvelopeSubmodule 𝒥) (hv : v ∈ grassmannEnvelopeSubmodule 𝒥) :
    (u * u * v) * u = u * u * (v * u) := (h.2 u hu v hv).2

/-- Canonical `CommMagma` structure on the Grassmann envelope of a Jordan superalgebra. -/
@[instance_reducible] noncomputable def IsJordanSuperalgebra.commMagmaGrassmannEnvelope
    {𝒥 : ZMod 2 → Submodule R J} (h : IsJordanSuperalgebra 𝒥) :
    CommMagma ↥(grassmannEnvelope 𝒥 h.mul_mem) :=
  { mul := (· * ·), mul_comm := fun a b ↦ Subtype.ext (h.envelope_mul_comm a.property b.property) }

/-- Mathlib `IsCommJordan` structure on the Grassmann envelope of a Jordan superalgebra. -/
theorem IsJordanSuperalgebra.isCommJordanGrassmannEnvelope {𝒥 : ZMod 2 → Submodule R J}
    (h : IsJordanSuperalgebra 𝒥) :
    @IsCommJordan ↥(grassmannEnvelope 𝒥 h.mul_mem) h.commMagmaGrassmannEnvelope := by
  let _ : CommMagma ↥(grassmannEnvelope 𝒥 h.mul_mem) := h.commMagmaGrassmannEnvelope
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have ha2 := mul_mem_grassmannEnvelopeSubmodule h.mul_mem a.property a.property
  change (a.val * b.val) * (a.val * a.val) = a.val * (b.val * (a.val * a.val))
  rw [h.envelope_mul_comm (mul_mem_grassmannEnvelopeSubmodule h.mul_mem a.property b.property) ha2,
    h.envelope_mul_comm a.property b.property,
    h.envelope_mul_comm a.property (mul_mem_grassmannEnvelopeSubmodule h.mul_mem b.property ha2),
    h.envelope_mul_comm b.property ha2]
  exact (h.envelope_jordan a.property b.property).symm

/-- Equivalence between `IsJordanSuperalgebra 𝒥` and `IsCommJordan` on `grassmannEnvelope 𝒥 h𝒥`. -/
theorem isJordanSuperalgebra_iff_isCommJordan_grassmannEnvelope {𝒥 : ZMod 2 → Submodule R J}
    (h𝒥 : ∀ i j : ZMod 2, ∀ x ∈ 𝒥 i, ∀ y ∈ 𝒥 j, x * y ∈ 𝒥 (i + j)) :
    IsJordanSuperalgebra 𝒥 ↔
      ∃ hcomm : ∀ a b : ↥(grassmannEnvelope 𝒥 h𝒥), a * b = b * a,
        @IsCommJordan ↥(grassmannEnvelope 𝒥 h𝒥) { mul := (· * ·), mul_comm := hcomm } := by
  refine ⟨fun h ↦ ⟨h.commMagmaGrassmannEnvelope.mul_comm, h.isCommJordanGrassmannEnvelope⟩, ?_⟩
  rintro ⟨hcomm, hjord⟩
  have hcm {p q : GrassmannTensor R J} (hp : p ∈ grassmannEnvelopeSubmodule 𝒥)
      (hq : q ∈ grassmannEnvelopeSubmodule 𝒥) : p * q = q * p :=
    congrArg Subtype.val (hcomm ⟨_, hp⟩ ⟨_, hq⟩)
  refine ⟨h𝒥, fun u hu v hv ↦ ⟨hcm hu hv, ?_⟩⟩
  have hu2 := mul_mem_grassmannEnvelopeSubmodule h𝒥 hu hu
  have hJ : (u * v) * (u * u) = u * (v * (u * u)) :=
    congrArg Subtype.val (@IsCommJordan.lmul_comm_rmul_rmul _
      { mul := (· * ·), mul_comm := hcomm } hjord ⟨u, hu⟩ ⟨v, hv⟩)
  rw [hcm hu2 hv, hcm (mul_mem_grassmannEnvelopeSubmodule h𝒥 hv hu2) hu, ← hJ,
    hcm (mul_mem_grassmannEnvelopeSubmodule h𝒥 hu hv) hu2, hcm hu hv]

private noncomputable def evalG (φ : GrassmannAlgebra R →ₗ[R] R) : GrassmannTensor R J →ₗ[R] J :=
  (TensorProduct.rid R J).toLinearMap ∘ₗ
    TensorProduct.map .id φ ∘ₗ (GrassmannTensor.ofTensor R J).symm.toLinearMap

private lemma evalG_tmul (φ : GrassmannAlgebra R →ₗ[R] R) (x : J) (g : GrassmannAlgebra R) :
    evalG φ (GrassmannTensor.tmul R J x g) = φ g • x := by
  rw [evalG, GrassmannTensor.tmul_def, GrassmannTensor.ofTensor_def]; rfl

/-- Every Jordan superalgebra is Koszul supercommutative (`x * y = koszulSign i j • (y * x)`). -/
theorem IsJordanSuperalgebra.super_comm {𝒥 : ZMod 2 → Submodule R J} (h : IsJordanSuperalgebra 𝒥)
    {i j : ZMod 2} {x y : J} (hx : x ∈ 𝒥 i) (hy : y ∈ 𝒥 j) :
    x * y = koszulSign i j • (y * x) := by
  let ε : GrassmannAlgebra R →ₗ[R] R := (exteriorAugmentation R (ℕ →₀ R)).toLinearMap
  let gen (k : ℕ) : GrassmannAlgebra R := ExteriorAlgebra.ι R (Finsupp.single k 1)
  let c (k : ℕ) := CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ℕ →₀ R)))
    (FunLike.evalLinearMap R (ℕ →₀ R) k)
  have h1 := grassmann_one_mem_zero R
  have hg (k : ℕ) : gen k ∈ grassmannAlgebraGrading R 1 := grassmann_ι_mem_one _
  have hε1 : ε 1 = 1 := map_one (exteriorAugmentation R (ℕ →₀ R))
  have hc0 : c 0 (gen 0) = 1 := by
    simp [c, gen, CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (ℕ →₀ R))]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simpa [evalG_tmul, hε1] using congrArg (evalG ε) (h.envelope_mul_comm
      (tmul_mem_grassmannEnvelopeSubmodule hx h1) (tmul_mem_grassmannEnvelopeSubmodule hy h1))
  · simpa [evalG_tmul, hc0, hε1] using congrArg (evalG (ε.comp (c 0))) (h.envelope_mul_comm
      (tmul_mem_grassmannEnvelopeSubmodule hx h1) (tmul_mem_grassmannEnvelopeSubmodule hy (hg 0)))
  · simpa [evalG_tmul, hc0, hε1] using congrArg (evalG (ε.comp (c 0))) (h.envelope_mul_comm
      (tmul_mem_grassmannEnvelopeSubmodule hx (hg 0)) (tmul_mem_grassmannEnvelopeSubmodule hy h1))
  · have hc := h.envelope_mul_comm (tmul_mem_grassmannEnvelopeSubmodule hx (hg 0))
      (tmul_mem_grassmannEnvelopeSubmodule hy (hg 1))
    simp only [GrassmannTensor.tmul_mul_tmul, grassmann_odd_mul_comm (hg 1) (hg 0)] at hc
    have hc01 : c 1 (c 0 (gen 0 * gen 1)) = 1 := by
      rw [CliffordAlgebra.contractLeft_ι_mul]
      simp [c, gen, CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R (ℕ →₀ R))]
    simpa [evalG_tmul, hc01, hε1] using congrArg (evalG (ε.comp ((c 1).comp (c 0)))) hc

/-- Multiplication in a Jordan superalgebra is Koszul supersymmetric (`IsSuperSymmBilin`). -/
theorem IsJordanSuperalgebra.isSuperSymmBilin_mul {𝒥 : ZMod 2 → Submodule R J}
    (h : IsJordanSuperalgebra 𝒥) : IsSuperSymmBilin 𝒥 (LinearMap.mul R J) := by
  rw [isSuperSymmBilin_iff]; intro i j x y hx hy; exact h.super_comm hx hy
end GrassmannEnvelope
section EquivalenceTransfer
private lemma isJordan_of_linEquiv {R : Type u} {J₁ : Type v} {J₂ : Type w} [CommRing R]
    [NonUnitalNonAssocRing J₁] [Module R J₁] [IsScalarTower R J₁ J₁] [SMulCommClass R J₁ J₁]
    [NonUnitalNonAssocRing J₂] [Module R J₂] [IsScalarTower R J₂ J₂] [SMulCommClass R J₂ J₂]
    {𝒥₁ : ZMod 2 → Submodule R J₁} {𝒥₂ : ZMod 2 → Submodule R J₂} (e : J₁ ≃ₗ[R] J₂)
    (hmul : ∀ x y : J₁, e (x * y) = e x * e y) (he : ∀ (i : ZMod 2) (x : J₁), e x ∈ 𝒥₂ i ↔ x ∈ 𝒥₁ i)
    (hJ : IsJordanSuperalgebra 𝒥₁) : IsJordanSuperalgebra 𝒥₂ := by
  have hmap_env : (grassmannEnvelopeSubmodule 𝒥₁).map (GrassmannTensor.mapLinear e.toLinearMap) =
      grassmannEnvelopeSubmodule 𝒥₂ := by
    have hpart (i : ZMod 2) : (Submodule.map₂ (GrassmannTensor.tmul R J₁) (𝒥₁ i)
        (grassmannAlgebraGrading R i)).map (GrassmannTensor.mapLinear e.toLinearMap) =
        Submodule.map₂ (GrassmannTensor.tmul R J₂) (𝒥₂ i) (grassmannAlgebraGrading R i) := by
      have hmap : (𝒥₁ i).map e.toLinearMap = 𝒥₂ i := by
        ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [he]
      rw [Submodule.map_map₂, ← hmap, Submodule.map₂_map_left]; congr 1
    rw [grassmannEnvelopeSubmodule_def, Submodule.map_sup, hpart 0, hpart 1,
      ← grassmannEnvelopeSubmodule_def]
  refine ⟨fun i j x hx y hy ↦ ?_, fun u hu v hv ↦ ?_⟩
  · obtain ⟨x', rfl⟩ := e.surjective x; obtain ⟨y', rfl⟩ := e.surjective y
    rw [← hmul, he]; exact hJ.mul_mem i j x' ((he i x').mp hx) y' ((he j y').mp hy)
  · rw [← hmap_env] at hu hv; rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
    have hc := congrArg (GrassmannTensor.mapLinear e.toLinearMap) (hJ.envelope_mul_comm hu' hv')
    have hj := congrArg (GrassmannTensor.mapLinear e.toLinearMap) (hJ.envelope_jordan hu' hv')
    simp only [GrassmannTensor.mapLinear_mul e.toLinearMap hmul] at hc hj; exact ⟨hc, hj⟩

/-- Transfer of `IsJordanSuperalgebra` across a graded multiplicative linear equivalence. -/
theorem isJordanSuperalgebra_iff_of_linearEquiv {R : Type u} {J₁ : Type v} {J₂ : Type w}
    [CommRing R] [NonUnitalNonAssocRing J₁] [Module R J₁] [IsScalarTower R J₁ J₁]
    [SMulCommClass R J₁ J₁] [NonUnitalNonAssocRing J₂] [Module R J₂] [IsScalarTower R J₂ J₂]
    [SMulCommClass R J₂ J₂] {𝒥₁ : ZMod 2 → Submodule R J₁} {𝒥₂ : ZMod 2 → Submodule R J₂}
    (e : J₁ ≃ₗ[R] J₂) (hmul : ∀ x y : J₁, e (x * y) = e x * e y)
    (he : ∀ (i : ZMod 2) (x : J₁), e x ∈ 𝒥₂ i ↔ x ∈ 𝒥₁ i) :
    IsJordanSuperalgebra 𝒥₁ ↔ IsJordanSuperalgebra 𝒥₂ :=
  ⟨isJordan_of_linEquiv e hmul he,
    isJordan_of_linEquiv e.symm (fun x y ↦ e.injective (by simp [hmul]))
      (fun i y ↦ by rw [← he i (e.symm y), e.apply_symm_apply])⟩

/-- Transfer of `IsJordanSuperalgebra` across any `ZMod 2`-graded non-unital algebra equivalence. -/
theorem isJordanSuperalgebra_iff_of_equiv {R : Type u} {J₁ : Type v} {J₂ : Type w} [CommRing R]
    [NonUnitalNonAssocRing J₁] [Module R J₁] [IsScalarTower R J₁ J₁] [SMulCommClass R J₁ J₁]
    [NonUnitalNonAssocRing J₂] [Module R J₂] [IsScalarTower R J₂ J₂] [SMulCommClass R J₂ J₂]
    {𝒥₁ : ZMod 2 → Submodule R J₁} {𝒥₂ : ZMod 2 → Submodule R J₂}
    {F : Type*} [EquivLike F J₁ J₂] [AlgEquivClass F R J₁ J₂] (e : F)
    (he : ∀ (i : ZMod 2) (x : J₁), e x ∈ 𝒥₂ i ↔ x ∈ 𝒥₁ i) :
    IsJordanSuperalgebra 𝒥₁ ↔ IsJordanSuperalgebra 𝒥₂ :=
  isJordanSuperalgebra_iff_of_linearEquiv
    { toEquiv := EquivLike.toEquiv e, map_add' := map_add e, map_smul' := map_smul e }
    (map_mul e) he
end EquivalenceTransfer

/-! ### Non-unital derivations and Kantor's vector-type Jordan superalgebra `KantorDouble` -/
/-- An `R`-linear map `D : A →ₗ[R] A` satisfying `D (a * b) = D a * b + a * D b`. -/
def IsNonUnitalDerivation {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    (D : A →ₗ[R] A) : Prop := ∀ a b : A, D (a * b) = D a * b + a * D b

/-- Definitional unfolding of `IsNonUnitalDerivation D`. -/
theorem isNonUnitalDerivation_def {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] (D : A →ₗ[R] A) :
    IsNonUnitalDerivation D = ∀ a b : A, D (a * b) = D a * b + a * D b := by rfl

@[simp, grind =] theorem isNonUnitalDerivation_iff {R A : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] {D : A →ₗ[R] A} :
    IsNonUnitalDerivation D ↔ ∀ a b : A, D (a * b) = D a * b + a * D b := by rfl

/-- The zero `R`-linear map is a non-unital derivation. -/
theorem isNonUnitalDerivation_zero (R A : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : IsNonUnitalDerivation (0 : A →ₗ[R] A) := fun _ _ ↦ by simp

/-- Every `Derivation R B B` on a commutative `R`-algebra satisfies `IsNonUnitalDerivation`. -/
theorem isNonUnitalDerivation_of_derivation {R B : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] (D : Derivation R B B) : IsNonUnitalDerivation D.toLinearMap := fun a b ↦ by
  simpa only [Derivation.coeFn_coe, smul_eq_mul, mul_comm b (D a), add_comm (a * D b)]
    using D.leibniz a b

/-- Kantor's double `A ⊕ Ā` of an `R`-module `A` equipped with `D : A →ₗ[R] A`. -/
@[ext] structure KantorDouble (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    (D : A →ₗ[R] A) where
  /-- Even component in `A`. -/
  even : A
  /-- Odd component in `A` (denoted `ā`). -/
  odd : A
namespace KantorDouble
section Module
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {D : A →ₗ[R] A}
/-- Zero element of `KantorDouble R A D`. -/
instance instZero : Zero (KantorDouble R A D) := ⟨⟨0, 0⟩⟩

/-- Addition on `KantorDouble R A D`. -/
instance instAdd : Add (KantorDouble R A D) := ⟨fun x y ↦ ⟨x.even + y.even, x.odd + y.odd⟩⟩

/-- Negation on `KantorDouble R A D`. -/
instance instNeg : Neg (KantorDouble R A D) := ⟨fun x ↦ ⟨-x.even, -x.odd⟩⟩

/-- Subtraction on `KantorDouble R A D`. -/
instance instSub : Sub (KantorDouble R A D) := ⟨fun x y ↦ ⟨x.even - y.even, x.odd - y.odd⟩⟩

/-- Scalar multiplication on `KantorDouble R A D`. -/
instance instSMul {S : Type*} [SMul S A] : SMul S (KantorDouble R A D) :=
  ⟨fun s x ↦ ⟨s • x.even, s • x.odd⟩⟩

@[simp, grind =] theorem zero_even : (0 : KantorDouble R A D).even = 0 := rfl

@[simp, grind =] theorem zero_odd : (0 : KantorDouble R A D).odd = 0 := rfl

@[simp, grind =] theorem add_even (x y : KantorDouble R A D) : (x + y).even = x.even + y.even := rfl

@[simp, grind =] theorem add_odd (x y : KantorDouble R A D) : (x + y).odd = x.odd + y.odd := rfl

@[simp, grind =] theorem neg_even (x : KantorDouble R A D) : (-x).even = -x.even := rfl

@[simp, grind =] theorem neg_odd (x : KantorDouble R A D) : (-x).odd = -x.odd := rfl

@[simp, grind =] theorem sub_even (x y : KantorDouble R A D) : (x - y).even = x.even - y.even := rfl

@[simp, grind =] theorem sub_odd (x y : KantorDouble R A D) : (x - y).odd = x.odd - y.odd := rfl

@[simp, grind =] theorem smul_even {S : Type*} [SMul S A] (s : S) (x : KantorDouble R A D) :
    (s • x).even = s • x.even := rfl

@[simp, grind =] theorem smul_odd {S : Type*} [SMul S A] (s : S) (x : KantorDouble R A D) :
    (s • x).odd = s • x.odd := rfl

/-- Additive commutative group structure on `KantorDouble R A D`. -/
instance instAddCommGroup : AddCommGroup (KantorDouble R A D) :=
  Function.Injective.addCommGroup (fun x : KantorDouble R A D ↦ (x.even, x.odd))
    (fun _ _ h ↦ KantorDouble.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `KantorDouble R A D`. -/
instance instModule : Module R (KantorDouble R A D) :=
  Function.Injective.module R ⟨⟨fun x ↦ (x.even, x.odd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ KantorDouble.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)

variable (D) in
/-- Even `R`-linear inclusion `a ↦ ⟨a, 0⟩` into `KantorDouble R A D`. -/
def inl : A →ₗ[R] KantorDouble R A D :=
  { toFun := fun a ↦ ⟨a, 0⟩, map_add' := fun _ _ ↦ KantorDouble.ext rfl (add_zero 0).symm,
    map_smul' := fun r _ ↦ KantorDouble.ext rfl (smul_zero r).symm }

@[simp, grind =] theorem inl_even (a : A) : (inl D a).even = a := by rfl

@[simp, grind =] theorem inl_odd (a : A) : (inl D a).odd = 0 := by rfl

variable (D) in
/-- Odd `R`-linear inclusion `a ↦ ā = ⟨0, a⟩` into `KantorDouble R A D`. -/
def bar : A →ₗ[R] KantorDouble R A D :=
  { toFun := fun a ↦ ⟨0, a⟩, map_add' := fun _ _ ↦ KantorDouble.ext (add_zero 0).symm rfl,
    map_smul' := fun r _ ↦ KantorDouble.ext (smul_zero r).symm rfl }

@[simp, grind =] theorem bar_even (a : A) : (bar D a).even = 0 := by rfl

@[simp, grind =] theorem bar_odd (a : A) : (bar D a).odd = a := by rfl

@[simp, grind =] theorem inl_even_add_bar_odd (x : KantorDouble R A D) :
    inl D x.even + bar D x.odd = x := by ext <;> simp

variable (D) in
/-- Canonical `R`-linear equivalence `KantorDouble R A D ≃ₗ[R] A × A`. -/
def linearEquivProd : KantorDouble R A D ≃ₗ[R] A × A :=
  { toFun := fun x ↦ (x.even, x.odd), invFun := fun p ↦ ⟨p.1, p.2⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem linearEquivProd_apply (x : KantorDouble R A D) :
    linearEquivProd D x = (x.even, x.odd) := by rfl

@[simp, grind =] theorem linearEquivProd_symm_apply (p : A × A) :
    (linearEquivProd D).symm p = ⟨p.1, p.2⟩ := by rfl

variable (R A D) in
/-- Canonical `ZMod 2`-grading on `KantorDouble R A D` (`A × {0}` and `{0} × A`). -/
def grading : ZMod 2 → Submodule R (KantorDouble R A D) :=
  comapGrading (prodGrading R A A) (linearEquivProd D)

variable (R A D) in
/-- Definitional unfolding of `KantorDouble.grading`. -/
theorem grading_def : grading R A D = comapGrading (prodGrading R A A) (linearEquivProd D) := by
  rfl

variable (R A D) in
/-- Internal `ZMod 2` direct-sum decomposition of `KantorDouble R A D`. -/
instance instDecompositionGrading : DirectSum.Decomposition (grading R A D) := by
  rw [grading_def]; infer_instance

@[simp, grind =] theorem mem_grading_zero_iff {x : KantorDouble R A D} :
    x ∈ grading R A D 0 ↔ x.odd = 0 := by simp [grading_def]

@[simp, grind =] theorem mem_grading_one_iff {x : KantorDouble R A D} :
    x ∈ grading R A D 1 ↔ x.even = 0 := by simp [grading_def]

/-- `inl D a` has even parity `0` in `KantorDouble R A D`. -/
theorem inl_mem_grading_zero (a : A) : inl D a ∈ grading R A D 0 := by simp

/-- `bar D a` has odd parity `1` in `KantorDouble R A D`. -/
theorem bar_mem_grading_one (a : A) : bar D a ∈ grading R A D 1 := by simp
end Module
section MulBasic
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A] {D : A →ₗ[R] A}
/-- Kantor's vector-type superalgebra multiplication on `KantorDouble R A D`. -/
instance instMul : Mul (KantorDouble R A D) where
  mul x y := ⟨x.even * y.even + (x.odd * D y.odd - D x.odd * y.odd),
    x.even * y.odd + x.odd * y.even⟩

@[simp, grind =] theorem mul_even (x y : KantorDouble R A D) :
    (x * y).even = x.even * y.even + (x.odd * D y.odd - D x.odd * y.odd) := rfl

@[simp, grind =] theorem mul_odd (x y : KantorDouble R A D) :
    (x * y).odd = x.even * y.odd + x.odd * y.even := rfl

/-- Non-unital, non-associative ring structure on `KantorDouble R A D`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (KantorDouble R A D) :=
  { instAddCommGroup with
    mul := (· * ·), left_distrib := fun _ _ _ ↦ by ext <;> simp [mul_add, sub_eq_add_neg] <;> abel
    right_distrib := fun _ _ _ ↦ by ext <;> simp [add_mul, sub_eq_add_neg] <;> abel
    zero_mul := fun _ ↦ by ext <;> simp, mul_zero := fun _ ↦ by ext <;> simp }

@[simp, grind =] theorem inl_mul_inl (a b : A) : inl D a * inl D b = inl D (a * b) := by
  ext <;> simp

@[simp, grind =] theorem inl_mul_bar (a b : A) : inl D a * bar D b = bar D (a * b) := by
  ext <;> simp

@[simp, grind =] theorem bar_mul_inl (a b : A) : bar D a * inl D b = bar D (a * b) := by
  ext <;> simp [mul_comm]

@[simp, grind =] theorem bar_mul_bar (a b : A) :
    bar D a * bar D b = inl D (a * D b - D a * b) := by ext <;> simp

/-- Kantor multiplication respects `grading R A D`. -/
theorem mul_mem_grading {i j : ZMod 2} {x y : KantorDouble R A D}
    (hx : x ∈ grading R A D i) (hy : y ∈ grading R A D j) :
    x * y ∈ grading R A D (i + j) := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    solve | simp_all | (change x * y ∈ grading R A D 0; simp_all)

/-- Scalar-tower compatibility of `R` on `KantorDouble R A D`. -/
instance instIsScalarTower [IsScalarTower R A A] :
    IsScalarTower R (KantorDouble R A D) (KantorDouble R A D) where
  smul_assoc _ _ _ := by ext <;> simp [smul_add, smul_sub, smul_mul_assoc]

/-- Right scalar-multiplication commutativity of `R` on `KantorDouble R A D`. -/
instance instSMulCommClass [SMulCommClass R A A] :
    SMulCommClass R (KantorDouble R A D) (KantorDouble R A D) where
  smul_comm _ _ _ := by ext <;> simp [smul_add, smul_sub, mul_smul_comm]
end MulBasic
section KantorTheorem
private noncomputable def envPart (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    (i : ZMod 2) : Submodule R (GrassmannTensor R A) :=
  Submodule.map₂ (GrassmannTensor.tmul R A) ⊤ (grassmannAlgebraGrading R i)

private lemma mapLinear_mem_envPart {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (f : A →ₗ[R] A) {i : ZMod 2} {u : GrassmannTensor R A} (hu : u ∈ envPart R A i) :
    GrassmannTensor.mapLinear f u ∈ envPart R A i := by
  have hle : envPart R A i ≤ (envPart R A i).comap (GrassmannTensor.mapLinear f) :=
    Submodule.map₂_le.mpr fun a _ _ hg ↦ by
      simpa [envPart] using
        (Submodule.apply_mem_map₂ (GrassmannTensor.tmul R A) (Submodule.mem_top : f a ∈ ⊤) hg)
  exact hle hu
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] {D : A →ₗ[R] A}
private lemma gt_assoc (u v w : GrassmannTensor R A) : u * v * w = u * (v * w) := by
  induction u using GrassmannTensor.induction_on with
  | tmul a₁ g₁ =>
    induction v using GrassmannTensor.induction_on with
    | tmul a₂ g₂ =>
      induction w using GrassmannTensor.induction_on with
      | tmul a₃ g₃ => simp [mul_assoc]
      | add w₁ w₂ ih₁ ih₂ => rw [mul_add, mul_add, mul_add, ih₁, ih₂]
    | add v₁ v₂ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂, ← mul_add, ← add_mul]
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, add_mul, add_mul, ih₁, ih₂]

private lemma ep_even_comm {u : GrassmannTensor R A} (hu : u ∈ envPart R A 0)
    (v : GrassmannTensor R A) : u * v = v * u := by
  have hle : envPart R A 0 ≤ LinearMap.ker (LinearMap.mulRight R v - LinearMap.mulLeft R v) :=
    Submodule.map₂_le.mpr fun a _ g₀ hg₀ ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      induction v using GrassmannTensor.induction_on with
      | tmul b h => simp [mul_comm a b, grassmann_even_comm hg₀ h]
      | add z₁ z₂ ih₁ ih₂ =>
        dsimp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at *
        rw [mul_add, add_mul, ih₁, ih₂]
  exact sub_eq_zero.mp (hle hu)

private lemma ep_odd_comm {u v : GrassmannTensor R A}
    (hu : u ∈ envPart R A 1) (hv : v ∈ envPart R A 1) : u * v = -(v * u) := by
  have hle : envPart R A 1 ≤ LinearMap.ker (LinearMap.mulRight R v + LinearMap.mulLeft R v) :=
    Submodule.map₂_le.mpr fun a _ g₁ hg₁ ↦ by
      have hv' : envPart R A 1 ≤ LinearMap.ker
          (LinearMap.mulLeft R (GrassmannTensor.tmul R A a g₁) +
            LinearMap.mulRight R (GrassmannTensor.tmul R A a g₁)) :=
        Submodule.map₂_le.mpr fun b _ _ hh₁ ↦ by
          simp [mul_comm a b, grassmann_odd_mul_comm hg₁ hh₁]
      simpa [add_comm] using hv' hv
  exact add_eq_zero_iff_eq_neg.mp (hle hu)

private lemma ep_odd_sq {u : GrassmannTensor R A} (hu : u ∈ envPart R A 1) : u * u = 0 := by
  rw [envPart, Submodule.map₂_eq_span_image2] at hu
  refine Submodule.span_induction ?_ (by simp) ?_
    (fun r x _ ihx ↦ by rw [smul_mul_assoc, mul_smul_comm, ihx, smul_zero, smul_zero]) hu
  · rintro _ ⟨a, -, g₁, hg₁, rfl⟩; simp [grassmann_odd_mul_self hg₁]
  · intro x y hx hy ihx ihy
    have hx' : x ∈ envPart R A 1 := by rwa [envPart, Submodule.map₂_eq_span_image2]
    have hy' : y ∈ envPart R A 1 := by rwa [envPart, Submodule.map₂_eq_span_image2]
    have hxy : x * y + y * x = 0 := by rw [ep_odd_comm hx' hy', neg_add_cancel]
    have hexp : (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by
      rw [add_mul, mul_add, mul_add]; abel
    rw [hexp, ihx, hxy, ihy, add_zero, add_zero]

private lemma ep_mul_mem {i j : ZMod 2} {u v : GrassmannTensor R A}
    (hu : u ∈ envPart R A i) (hv : v ∈ envPart R A j) : u * v ∈ envPart R A (i + j) := by
  have hle : envPart R A i ≤ (envPart R A (i + j)).comap (LinearMap.mulRight R v) :=
    Submodule.map₂_le.mpr fun a _ g hg ↦ by
      have hv' : envPart R A j ≤
          (envPart R A (i + j)).comap (LinearMap.mulLeft R (GrassmannTensor.tmul R A a g)) :=
        Submodule.map₂_le.mpr fun b _ _ hh ↦ by
          simpa [envPart] using (Submodule.apply_mem_map₂ (GrassmannTensor.tmul R A)
            (Submodule.mem_top : a * b ∈ (⊤ : Submodule R A)) (grassmann_mul_mem hg hh))
      exact hv' hv
  exact hle hu

private lemma ep_odd_mul_odd {p q : GrassmannTensor R A}
    (hp : p ∈ envPart R A 1) (hq : q ∈ envPart R A 1) : p * q ∈ envPart R A 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl; exact h11 ▸ ep_mul_mem hp hq

private lemma ep_odd_mul_self {p q : GrassmannTensor R A}
    (hp : p ∈ envPart R A 1) (hq : q ∈ envPart R A 1) : (p * q) * p = 0 := by
  rw [ep_even_comm (ep_odd_mul_odd hp hq) p, ← gt_assoc, ep_odd_sq hp, zero_mul]

private lemma mapLinear_der (hD : IsNonUnitalDerivation D) (u v : GrassmannTensor R A) :
    GrassmannTensor.mapLinear D (u * v) =
      GrassmannTensor.mapLinear D u * v + u * GrassmannTensor.mapLinear D v := by
  induction u using GrassmannTensor.induction_on with
  | tmul a g =>
    induction v using GrassmannTensor.induction_on with
    | tmul b h => simp [hD a b]
    | add v₁ v₂ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, mul_add, ih₁, ih₂]; abel
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, add_mul, ih₁, ih₂]; abel

private noncomputable def dbr (D₀ : GrassmannTensor R A →ₗ[R] GrassmannTensor R A)
    (p q : GrassmannTensor R A) : GrassmannTensor R A := p * D₀ q - D₀ p * q

private lemma dbr_left {D₀ : GrassmannTensor R A →ₗ[R] GrassmannTensor R A}
    (hder : ∀ u v, D₀ (u * v) = D₀ u * v + u * D₀ v) (c p q : GrassmannTensor R A) :
    dbr D₀ (c * p) q = c * dbr D₀ p q - D₀ c * (p * q) := by
  dsimp only [dbr]; rw [hder c p, add_mul, mul_sub, gt_assoc c p, gt_assoc, gt_assoc]; abel

private lemma dbr_right {D₀ : GrassmannTensor R A →ₗ[R] GrassmannTensor R A}
    (hder : ∀ u v, D₀ (u * v) = D₀ u * v + u * D₀ v) {c : GrassmannTensor R A}
    (hc : c ∈ envPart R A 0) (hDc : D₀ c ∈ envPart R A 0) (p q : GrassmannTensor R A) :
    dbr D₀ p (c * q) = c * dbr D₀ p q + D₀ c * (p * q) := by
  dsimp only [dbr]; rw [hder c q, mul_add, mul_sub, ← gt_assoc p (D₀ c), ← ep_even_comm hDc p,
    gt_assoc, ← gt_assoc p c, ← ep_even_comm hc p, gt_assoc, ← gt_assoc (D₀ p) c,
    ← ep_even_comm hc (D₀ p), gt_assoc]; abel

/-- **Kantor's Theorem**: For any commutative ring `R`, non-unital commutative `R`-algebra `A`,
and non-unital `R`-linear derivation `D : A →ₗ[R] A`, Kantor's double `KantorDouble R A D` is a
Jordan `R`-superalgebra. -/
theorem isJordanSuperalgebra (hD : IsNonUnitalDerivation D) :
    IsJordanSuperalgebra (grading R A D) := by
  let π₀ := GrassmannTensor.mapLinear ((LinearMap.fst R A A).comp (linearEquivProd D).toLinearMap)
  let π₁ := GrassmannTensor.mapLinear ((LinearMap.snd R A A).comp (linearEquivProd D).toLinearMap)
  let D₀ := GrassmannTensor.mapLinear D
  have hsplit_inj {u v : GrassmannTensor R (KantorDouble R A D)}
      (h0 : π₀ u = π₀ v) (h1 : π₁ u = π₁ v) : u = v := by
    have hrec (w : GrassmannTensor R (KantorDouble R A D)) :
        GrassmannTensor.mapLinear (inl D) (π₀ w) +
          GrassmannTensor.mapLinear (bar D) (π₁ w) = w := by
      induction w using GrassmannTensor.induction_on with
      | tmul z g =>
        simp only [π₀, π₁, GrassmannTensor.mapLinear_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_toLinearMap, linearEquivProd_apply, LinearMap.fst_apply,
              LinearMap.snd_apply]
        rw [← LinearMap.add_apply, ← map_add, inl_even_add_bar_odd]
      | add w₁ w₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, add_add_add_comm, ih₁, ih₂]
    rw [← hrec u, ← hrec v, h0, h1]
  have hπ_mul (u v : GrassmannTensor R (KantorDouble R A D)) :
      π₀ (u * v) = π₀ u * π₀ v + dbr D₀ (π₁ u) (π₁ v) ∧
        π₁ (u * v) = π₀ u * π₁ v + π₁ u * π₀ v := by
    induction u using GrassmannTensor.induction_on with
    | tmul x g =>
      induction v using GrassmannTensor.induction_on with
      | tmul y h => simp [π₀, π₁, D₀, dbr]
      | add v₁ v₂ ih₁ ih₂ =>
        exact ⟨by simp only [mul_add, map_add, ih₁.1, ih₂.1, dbr, sub_eq_add_neg]; abel,
               by simp only [mul_add, map_add, ih₁.2, ih₂.2]; abel⟩
    | add u₁ u₂ ih₁ ih₂ =>
      exact ⟨by simp only [add_mul, map_add, ih₁.1, ih₂.1, dbr, sub_eq_add_neg]; abel,
             by simp only [add_mul, map_add, ih₁.2, ih₂.2]; abel⟩
  have hπ_mem {u : GrassmannTensor R (KantorDouble R A D)}
      (hu : u ∈ grassmannEnvelopeSubmodule (grading R A D)) :
      π₀ u ∈ envPart R A 0 ∧ π₁ u ∈ envPart R A 1 := by
    have hle : grassmannEnvelopeSubmodule (grading R A D) ≤
        (envPart R A 0).comap π₀ ⊓ (envPart R A 1).comap π₁ := by
      rw [grassmannEnvelopeSubmodule_def]
      refine sup_le ?_ ?_ <;> rw [Submodule.map₂_le] <;> intro z hz g hg
      · exact ⟨by simpa [π₀, envPart] using (Submodule.apply_mem_map₂ (GrassmannTensor.tmul R A)
                 (Submodule.mem_top : z.even ∈ ⊤) hg), by simp [π₁, mem_grading_zero_iff.mp hz]⟩
      · exact ⟨by simp [π₀, mem_grading_one_iff.mp hz], by simpa [π₁, envPart] using
                 (Submodule.apply_mem_map₂ (GrassmannTensor.tmul R A)
                   (Submodule.mem_top : z.odd ∈ ⊤) hg)⟩
    exact hle hu
  have hD₀_mem : ∀ {i} {w}, w ∈ envPart R A i → D₀ w ∈ envPart R A i := mapLinear_mem_envPart D
  have hD₀_der : ∀ w z, D₀ (w * z) = D₀ w * z + w * D₀ z := mapLinear_der hD
  clear_value π₀ π₁ D₀
  refine ⟨fun _ _ _ hx _ hy ↦ mul_mem_grading hx hy, fun u hu v hv ↦ ?_⟩
  rcases hπ_mem hu with ⟨hx₀, hx₁⟩; rcases hπ_mem hv with ⟨hy₀, hy₁⟩
  set x₀ := π₀ u; set x₁ := π₁ u; set y₀ := π₀ v; set y₁ := π₁ v
  have hDx₁ : D₀ x₁ ∈ envPart R A 1 := hD₀_mem hx₁; have hDy₁ : D₀ y₁ ∈ envPart R A 1 := hD₀_mem hy₁
  set w := dbr D₀ x₁ x₁
  have hw_mem : w ∈ envPart R A 0 := sub_mem (ep_odd_mul_odd hx₁ hDx₁) (ep_odd_mul_odd hDx₁ hx₁)
  set a₀ := x₀ * x₀ + w; set s := x₀ + x₀; have hs_mem : s ∈ envPart R A 0 := add_mem hx₀ hx₀
  set a₁ := s * x₁; have huu0 : π₀ (u * u) = a₀ := (hπ_mul u u).1
  have huu1 : π₁ (u * u) = a₁ := by rw [(hπ_mul u u).2, ← ep_even_comm hx₀ x₁, ← add_mul]
  refine ⟨hsplit_inj ?_ ?_, hsplit_inj ?_ ?_⟩
  · rw [(hπ_mul u v).1, (hπ_mul v u).1, ep_even_comm hx₀ y₀]
    dsimp only [dbr]; rw [ep_odd_comm hx₁ hDy₁, ep_odd_comm hDx₁ hy₁]; abel
  · rw [(hπ_mul u v).2, (hπ_mul v u).2, ep_even_comm hx₀ y₁, ep_even_comm hy₀ x₁, add_comm]
  · have ha₁_x₁ : a₁ * x₁ = 0 := by dsimp only [a₁]; rw [gt_assoc, ep_odd_sq hx₁, mul_zero]
    have hw_x₁ : w * x₁ = 0 := by
      dsimp only [w, dbr]; rw [sub_mul, ep_odd_mul_self hx₁ hDx₁, gt_assoc, ep_odd_sq hx₁,
        mul_zero, sub_self]
    have hw_Dx₁ : w * D₀ x₁ = 0 := by
      dsimp only [w, dbr]; rw [sub_mul, gt_assoc, ep_odd_sq hDx₁, mul_zero,
        ep_odd_mul_self hDx₁ hx₁, sub_self]
    have hDw_x₁ : D₀ w * x₁ = 0 := by
      have h0 := congrArg D₀ hw_x₁; rwa [map_zero, hD₀_der, hw_Dx₁, add_zero] at h0
    have hDa₀_yx : -(D₀ a₀ * (y₁ * x₁)) = D₀ x₀ * (a₁ * y₁) := by
      have hDa₀ : D₀ a₀ = s * D₀ x₀ + D₀ w := by
        dsimp only [a₀, s]; rw [map_add, hD₀_der x₀ x₀, ← ep_even_comm hx₀ (D₀ x₀), ← add_mul]
      have hDw_yx : D₀ w * (y₁ * x₁) = 0 := by
        rw [← gt_assoc (D₀ w) y₁ x₁, ep_even_comm (hD₀_mem hw_mem) y₁, gt_assoc, hDw_x₁, mul_zero]
      rw [hDa₀, add_mul, hDw_yx, add_zero, ep_odd_comm hy₁ hx₁, mul_neg, neg_neg,
        gt_assoc s (D₀ x₀), ep_even_comm hs_mem (D₀ x₀ * (x₁ * y₁)), gt_assoc (D₀ x₀) (x₁ * y₁) s,
        ← ep_even_comm hs_mem (x₁ * y₁), ← gt_assoc s x₁ y₁]
    have hbr_l (p₁ p₂ q) : dbr D₀ (p₁ + p₂) q = dbr D₀ p₁ q + dbr D₀ p₂ q := by
      dsimp only [dbr]; rw [map_add, add_mul, add_mul]; abel
    have hbr_r (p q₁ q₂) : dbr D₀ p (q₁ + q₂) = dbr D₀ p q₁ + dbr D₀ p q₂ := by
      dsimp only [dbr]; rw [map_add, mul_add, mul_add]; abel
    rw [(hπ_mul (u * u * v) u).1, (hπ_mul (u * u) v).1, (hπ_mul (u * u) v).2,
      (hπ_mul (u * u) (v * u)).1, (hπ_mul v u).1, (hπ_mul v u).2, huu0, huu1]
    change (a₀ * y₀ + dbr D₀ a₁ y₁) * x₀ + dbr D₀ (a₀ * y₁ + a₁ * y₀) x₁ =
      a₀ * (y₀ * x₀ + dbr D₀ y₁ x₁) + dbr D₀ a₁ (y₀ * x₁ + y₁ * x₀)
    rw [add_mul (a₀ * y₀), gt_assoc a₀ y₀ x₀, mul_add a₀ (y₀ * x₀),
      ← ep_even_comm hx₀ (dbr D₀ a₁ y₁), ← ep_even_comm hy₀ a₁, hbr_l (a₀ * y₁) (y₀ * a₁) x₁,
      ← ep_even_comm hx₀ y₁, hbr_r a₁ (y₀ * x₁) (x₀ * y₁), dbr_left hD₀_der y₀,
      dbr_right hD₀_der hy₀ (hD₀_mem hy₀), ha₁_x₁, mul_zero, sub_zero, add_zero,
      dbr_left hD₀_der a₀, dbr_right hD₀_der hx₀ (hD₀_mem hx₀), sub_eq_add_neg, hDa₀_yx]; abel
  · have hkey : dbr D₀ a₁ y₁ * x₁ = dbr D₀ y₁ x₁ * a₁ := by
      have h1 : (a₁ * D₀ y₁) * x₁ = 0 := by
        dsimp only [a₁]; rw [gt_assoc s x₁, gt_assoc s _ x₁, ep_odd_mul_self hx₁ hDy₁, mul_zero]
      have h2 : (D₀ a₁ * y₁) * x₁ = s * ((D₀ x₁ * y₁) * x₁) := by
        rw [hD₀_der s x₁, add_mul, add_mul, gt_assoc (D₀ s) x₁, gt_assoc (D₀ s) _ x₁,
          ep_odd_mul_self hx₁ hy₁, mul_zero, zero_add, gt_assoc s (D₀ x₁), gt_assoc s _ x₁]
      have h3 : dbr D₀ y₁ x₁ * a₁ = -(s * ((D₀ x₁ * y₁) * x₁)) := by
        dsimp only [dbr, a₁]; rw [← gt_assoc _ s x₁, ← ep_even_comm hs_mem _, gt_assoc s _ x₁,
          sub_mul, gt_assoc (D₀ y₁) x₁ x₁, ep_odd_sq hx₁, mul_zero, sub_zero,
          ep_odd_comm hy₁ hDx₁, neg_mul, mul_neg]
      rw [h3]; dsimp only [dbr]; rw [sub_mul, h1, h2, zero_sub]
    rw [(hπ_mul (u * u * v) u).2, (hπ_mul (u * u) v).1, (hπ_mul (u * u) v).2,
      (hπ_mul (u * u) (v * u)).2, (hπ_mul v u).1, (hπ_mul v u).2, huu0, huu1]
    change (a₀ * y₀ + dbr D₀ a₁ y₁) * x₁ + (a₀ * y₁ + a₁ * y₀) * x₀ =
      a₀ * (y₀ * x₁ + y₁ * x₀) + a₁ * (y₀ * x₀ + dbr D₀ y₁ x₁)
    have hd : a₁ * dbr D₀ y₁ x₁ = dbr D₀ y₁ x₁ * a₁ :=
      (ep_even_comm (sub_mem (ep_odd_mul_odd hy₁ hDx₁) (ep_odd_mul_odd hDy₁ hx₁)) a₁).symm
    have hyx : a₁ * (y₀ * x₀) = (y₀ * x₀) * a₁ :=
      (ep_even_comm (add_zero (0 : ZMod 2) ▸ ep_mul_mem hy₀ hx₀) a₁).symm
    rw [add_mul (a₀ * y₀), add_mul (a₀ * y₁), mul_add a₀, mul_add a₁, gt_assoc a₀ y₀ x₁,
      ← ep_even_comm hx₀ y₁, ← ep_even_comm hx₀ (a₀ * y₁), ← gt_assoc x₀ a₀ y₁,
      ep_even_comm hx₀ a₀, gt_assoc a₀ x₀ y₁, ← ep_even_comm hx₀ (a₁ * y₀),
      ← ep_even_comm hy₀ a₁, ← gt_assoc x₀ y₀ a₁, ep_even_comm hx₀ y₀, hyx, hd, hkey]; abel
end KantorTheorem

/-! ### Polynomial-derivation non-vacuity and non-associativity benchmarks -/
section PolynomialBenchmark
/-- `R[X] ⊕ R[X]̄` with `Polynomial.derivative` is a Jordan `R`-superalgebra. -/
theorem isJordanSuperalgebra_polynomial_derivative (R : Type*) [CommRing R] :
    IsJordanSuperalgebra (grading R (Polynomial R) Polynomial.derivative) :=
  isJordanSuperalgebra (isNonUnitalDerivation_of_derivation (Polynomial.derivative' (R := R)))

/-- In `KantorDouble R R[X] Polynomial.derivative`, the odd product `1̄ * X̄` equals `inl 1`. -/
@[grind =] theorem bar_one_mul_bar_X_polynomial_derivative (R : Type*) [CommRing R] :
    bar (Polynomial.derivative (R := R)) 1 * bar Polynomial.derivative Polynomial.X =
      inl Polynomial.derivative 1 := by simp

/-- Over any nontrivial commutative ring `R`, `KantorDouble R R[X] Polynomial.derivative` is not
associative (`(1̄ * 1̄) * X̄ = 0 ≠ 1̄ * (1̄ * X̄)`). -/
theorem not_mul_assoc_polynomial_derivative (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ x y z : KantorDouble R (Polynomial R) Polynomial.derivative,
      (x * y) * z ≠ x * (y * z) := by
  let D : Polynomial R →ₗ[R] Polynomial R := Polynomial.derivative
  refine ⟨bar D 1, bar D 1, bar D Polynomial.X, fun h ↦ ?_⟩
  have hodd := congrArg KantorDouble.odd h; simp [D] at hodd
end PolynomialBenchmark
end KantorDouble
end Superalgebra
