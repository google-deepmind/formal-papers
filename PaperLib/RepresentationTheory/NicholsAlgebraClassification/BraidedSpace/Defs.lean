module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.DiagonalBraiding
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Braided Vector Spaces, Braided Maps, and Coordinate-Free Left Braided Differentials

Coordinate-free braided vector spaces `(V, c)` over a commutative semiring `K`, braided linear
maps, diagonal braiding constructors on bases and submodules, and the coordinate-free left
braided differential `leftDiff`, braided shift representation `braidShift`, and braided skew
derivations `braidedSkewDeriv` / `iteratedBraidedSkewDeriv` on `TensorAlgebra K V`.

## Main declarations

* `NicholsAlgebra.ybLeft`, `NicholsAlgebra.ybRight`, `NicholsAlgebra.BraidedVectorSpace`,
  `NicholsAlgebra.IsBraidedLinearMap`, `NicholsAlgebra.IsDiagonalBraiding`,
  `NicholsAlgebra.diagBraidMap`, `NicholsAlgebra.BraidedVectorSpace.ofDiagonalMatrix`,
  `NicholsAlgebra.BraidedVectorSpace.ofDiagonalSubmodule`,
  `NicholsAlgebra.BraidedVectorSpace.ofSubmodule`.
* `NicholsAlgebra.mulLeftAlg`, `NicholsAlgebra.mulLeftV`, `NicholsAlgebra.evalDual`,
  `NicholsAlgebra.braidStepAlg`, `NicholsAlgebra.diffStepAlg`, `NicholsAlgebra.braidStep`,
  `NicholsAlgebra.braidShift`, `NicholsAlgebra.diffAction`, `NicholsAlgebra.leftDiff`,
  `NicholsAlgebra.braidedSkewDeriv`, `NicholsAlgebra.iteratedBraidedSkewDeriv`.
* `NicholsAlgebra.sampleFinTwoBraiding`, `NicholsAlgebra.exists_isBraidedLinearMap_fin_two`,
  `NicholsAlgebra.exists_not_isBraidedLinearMap_fin_two`,
  `NicholsAlgebra.exists_isDiagonalBraiding_fin_two`,
  `NicholsAlgebra.exists_not_isDiagonalBraiding_fin_two`: positive and negative non-vacuity
  witnesses on `Fin 2 → ℚ`.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

/-! ### 1. Braided vector spaces and braided linear maps -/

section YB
variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
/-- Left Yang–Baxter operator `c ⊗ id` on `V ⊗[K] (V ⊗[K] V)` via `TensorProduct.assoc`. -/
def ybLeft (c : (V ⊗[K] V) →ₗ[K] (V ⊗[K] V)) : (V ⊗[K] (V ⊗[K] V)) →ₗ[K] (V ⊗[K] (V ⊗[K] V)) :=
  (TensorProduct.assoc K V V V).toLinearMap ∘ₗ (c.rTensor V) ∘ₗ
    (TensorProduct.assoc K V V V).symm.toLinearMap

theorem ybLeft_def (c : (V ⊗[K] V) →ₗ[K] (V ⊗[K] V)) :
    ybLeft c = (TensorProduct.assoc K V V V).toLinearMap ∘ₗ (c.rTensor V) ∘ₗ
      (TensorProduct.assoc K V V V).symm.toLinearMap := rfl

@[simp, grind =] theorem ybLeft_tmul (c : (V ⊗[K] V) →ₗ[K] (V ⊗[K] V)) (x y z : V) :
    ybLeft c (x ⊗ₜ[K] (y ⊗ₜ[K] z)) = (TensorProduct.assoc K V V V) (c (x ⊗ₜ[K] y) ⊗ₜ[K] z) := rfl

/-- Right Yang–Baxter operator `id ⊗ c` on `V ⊗[K] (V ⊗[K] V)`. -/
def ybRight (c : (V ⊗[K] V) →ₗ[K] (V ⊗[K] V)) : (V ⊗[K] (V ⊗[K] V)) →ₗ[K] (V ⊗[K] (V ⊗[K] V)) :=
  c.lTensor V

theorem ybRight_def (c : (V ⊗[K] V) →ₗ[K] (V ⊗[K] V)) : ybRight c = c.lTensor V := rfl

@[simp, grind =] theorem ybRight_tmul (c : (V ⊗[K] V) →ₗ[K] (V ⊗[K] V)) (x y z : V) :
    ybRight c (x ⊗ₜ[K] (y ⊗ₜ[K] z)) = x ⊗ₜ[K] c (y ⊗ₜ[K] z) := rfl
end YB

/-- A braided vector space `(V, c)` over `K`: a `K`-linear automorphism `braid` of `V ⊗[K] V`
satisfying the Yang–Baxter braid equation. -/
class BraidedVectorSpace (K V : Type*) [CommSemiring K] [AddCommMonoid V] [Module K V] where
  /-- The braiding automorphism `c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V`. -/
  braid : (V ⊗[K] V) ≃ₗ[K] (V ⊗[K] V)
  /-- The Yang–Baxter braid equation on `V ⊗[K] (V ⊗[K] V)`. -/
  braid_eq : ybLeft braid.toLinearMap ∘ₗ ybRight braid.toLinearMap ∘ₗ ybLeft braid.toLinearMap =
    ybRight braid.toLinearMap ∘ₗ ybLeft braid.toLinearMap ∘ₗ ybRight braid.toLinearMap

section BraidedSpaces
variable {I K V W U : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
variable [AddCommMonoid W] [Module K W] [AddCommMonoid U] [Module K U]

section Maps
variable [BraidedVectorSpace K V] [BraidedVectorSpace K W] [BraidedVectorSpace K U]

variable (K) in
/-- A `K`-linear map `f : V →ₗ[K] W` is braided when `c_W ∘ (f ⊗ f) = (f ⊗ f) ∘ c_V`. -/
def IsBraidedLinearMap (f : V →ₗ[K] W) : Prop :=
  (BraidedVectorSpace.braid (K := K) (V := W)).toLinearMap ∘ₗ TensorProduct.map f f =
    TensorProduct.map f f ∘ₗ (BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap

theorem isBraidedLinearMap_def (f : V →ₗ[K] W) :
    IsBraidedLinearMap K f =
      ((BraidedVectorSpace.braid (K := K) (V := W)).toLinearMap ∘ₗ TensorProduct.map f f =
        TensorProduct.map f f ∘ₗ (BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap) := rfl

@[simp, grind =] theorem isBraidedLinearMap_iff {f : V →ₗ[K] W} :
    IsBraidedLinearMap K f ↔
      (BraidedVectorSpace.braid (K := K) (V := W)).toLinearMap ∘ₗ TensorProduct.map f f =
        TensorProduct.map f f ∘ₗ (BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap := Iff.rfl

theorem isBraidedLinearMap_iff_tmul {f : V →ₗ[K] W} :
    IsBraidedLinearMap K f ↔ ∀ x y : V,
      BraidedVectorSpace.braid (f x ⊗ₜ[K] f y) =
        TensorProduct.map f f (BraidedVectorSpace.braid (x ⊗ₜ[K] y)) :=
  ⟨fun h x y ↦ LinearMap.congr_fun h (x ⊗ₜ[K] y), fun h ↦ TensorProduct.ext' h⟩

/-- The identity linear map is braided. -/
theorem IsBraidedLinearMap.id : IsBraidedLinearMap K (LinearMap.id (R := K) (M := V)) :=
  isBraidedLinearMap_iff_tmul.mpr fun _ _ ↦ by simp

/-- Composition of braided linear maps is braided. -/
theorem IsBraidedLinearMap.comp {g : W →ₗ[K] U} {f : V →ₗ[K] W}
    (hg : IsBraidedLinearMap K g) (hf : IsBraidedLinearMap K f) :
    IsBraidedLinearMap K (g.comp f) :=
  isBraidedLinearMap_iff_tmul.mpr fun x y ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, isBraidedLinearMap_iff_tmul.mp hg,
      isBraidedLinearMap_iff_tmul.mp hf, ← LinearMap.comp_apply, ← TensorProduct.map_comp]

/-- The inverse of a braided linear equivalence is braided. -/
theorem IsBraidedLinearMap.symm {e : V ≃ₗ[K] W} (he : IsBraidedLinearMap K e.toLinearMap) :
    IsBraidedLinearMap K e.symm.toLinearMap := by
  rw [isBraidedLinearMap_iff] at he ⊢
  have h1 := congrArg (fun φ ↦ TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap ∘ₗ φ ∘ₗ
    TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) he
  simp only [LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearEquiv.comp_coe,
    LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.comp_id] at h1
  rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
    LinearMap.id_comp] at h1
  exact h1.symm

/-- A braided vector space `V` has diagonal braiding `q` in basis `b`. -/
def IsDiagonalBraiding (b : Module.Basis I K V) (q : Matrix I I K) : Prop :=
  ∀ i j : I, BraidedVectorSpace.braid (b i ⊗ₜ[K] b j) = q i j • (b j ⊗ₜ[K] b i)

theorem isDiagonalBraiding_def (b : Module.Basis I K V) (q : Matrix I I K) :
    IsDiagonalBraiding b q =
      (∀ i j : I, BraidedVectorSpace.braid (b i ⊗ₜ[K] b j) = q i j • (b j ⊗ₜ[K] b i)) := rfl

@[simp, grind =] theorem isDiagonalBraiding_iff {b : Module.Basis I K V} {q : Matrix I I K} :
    IsDiagonalBraiding b q ↔
      ∀ i j : I, BraidedVectorSpace.braid (b i ⊗ₜ[K] b j) = q i j • (b j ⊗ₜ[K] b i) := Iff.rfl
end Maps

/-- Diagonal braiding endomorphism `b i ⊗ₜ b j ↦ q i j • (b j ⊗ₜ b i)` on `V ⊗[K] V`. -/
noncomputable def diagBraidMap (b : Module.Basis I K V) (q : Matrix I I K) :
    (V ⊗[K] V) →ₗ[K] (V ⊗[K] V) :=
  (b.tensorProduct b).constr K fun p ↦ q p.1 p.2 • (b p.2 ⊗ₜ[K] b p.1)

@[simp, grind =] theorem diagBraidMap_tmul (b : Module.Basis I K V) (q : Matrix I I K)
    (i j : I) : diagBraidMap b q (b i ⊗ₜ[K] b j) = q i j • (b j ⊗ₜ[K] b i) := by
  simpa [diagBraidMap, Module.Basis.tensorProduct_apply] using
    (b.tensorProduct b).constr_basis K (fun p ↦ q p.1 p.2 • (b p.2 ⊗ₜ[K] b p.1)) (i, j)

/-- Construct a `BraidedVectorSpace K V` from a basis `b` and unit matrix `q : Matrix I I Kˣ`. -/
@[instance_reducible] noncomputable def BraidedVectorSpace.ofDiagonalMatrix
    (b : Module.Basis I K V) (q : Matrix I I Kˣ) : BraidedVectorSpace K V where
  braid := LinearEquiv.ofLinearMap (diagBraidMap b (valMatrix q))
    (diagBraidMap b (Matrix.of fun i j ↦ ((q j i)⁻¹ : Kˣ).val))
    ((b.tensorProduct b).ext fun ⟨_, _⟩ ↦ by simp [Module.Basis.tensorProduct_apply, smul_smul])
    ((b.tensorProduct b).ext fun ⟨_, _⟩ ↦ by simp [Module.Basis.tensorProduct_apply, smul_smul])
  braid_eq := (b.tensorProduct (b.tensorProduct b)).ext fun ⟨i, j, k⟩ ↦ by
    simp only [LinearEquiv.toLinearMap_ofLinearMap, Module.Basis.tensorProduct_apply,
      LinearMap.coe_comp, Function.comp_apply, ybLeft_tmul, diagBraidMap_tmul, valMatrix_apply,
      ybRight_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul,
      TensorProduct.assoc_tmul, smul_smul]
    exact congrArg (fun r : K ↦ r • (b k ⊗ₜ[K] (b j ⊗ₜ[K] b i))) (by ac_rfl)

theorem BraidedVectorSpace.ofDiagonalMatrix_braid_tmul (b : Module.Basis I K V)
    (q : Matrix I I Kˣ) (i j : I) :
    (BraidedVectorSpace.ofDiagonalMatrix b q).braid (b i ⊗ₜ[K] b j) =
      (q i j : K) • (b j ⊗ₜ[K] b i) := diagBraidMap_tmul b (valMatrix q) i j

/-- `BraidedVectorSpace.ofDiagonalMatrix b q` has diagonal braiding `valMatrix q` in basis `b`. -/
theorem isDiagonalBraiding_ofDiagonalMatrix (b : Module.Basis I K V) (q : Matrix I I Kˣ) :
    let _ := BraidedVectorSpace.ofDiagonalMatrix b q
    IsDiagonalBraiding b (valMatrix q) :=
  fun i j ↦ BraidedVectorSpace.ofDiagonalMatrix_braid_tmul b q i j
end BraidedSpaces

section BraidedSubmodules
variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Braided submodule structure on `S : Submodule K V` with basis `b` and nonzero diagonal
braiding matrix `q : Matrix I I K`. -/
@[instance_reducible] noncomputable def BraidedVectorSpace.ofDiagonalSubmodule (S : Submodule K V)
    (b : Module.Basis I K S) (q : Matrix I I K) (hq : ∀ i j : I, q i j ≠ 0) :
    BraidedVectorSpace K S :=
  BraidedVectorSpace.ofDiagonalMatrix b (Matrix.of fun i j ↦ Units.mk0 (q i j) (hq i j))

/-- `BraidedVectorSpace.ofDiagonalSubmodule` has diagonal braiding `q` in basis `b`. -/
theorem isDiagonalBraiding_ofDiagonalSubmodule (S : Submodule K V) (b : Module.Basis I K S)
    (q : Matrix I I K) (hq : ∀ i j : I, q i j ≠ 0) :
    let _ := BraidedVectorSpace.ofDiagonalSubmodule (V := V) S b q hq
    IsDiagonalBraiding b q := fun i j ↦
  BraidedVectorSpace.ofDiagonalMatrix_braid_tmul b
    (Matrix.of fun r s ↦ Units.mk0 (q r s) (hq r s)) i j

variable [BraidedVectorSpace K V]

/-- Any submodule `S : Submodule K V` with a compatible braiding automorphism `braidS` inherits
a `BraidedVectorSpace K S` structure over a field `K`. -/
@[instance_reducible] noncomputable def BraidedVectorSpace.ofSubmodule (S : Submodule K V)
    (braidS : (S ⊗[K] S) ≃ₗ[K] (S ⊗[K] S))
    (hcompat : (BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap ∘ₗ
        TensorProduct.map S.subtype S.subtype =
      TensorProduct.map S.subtype S.subtype ∘ₗ braidS.toLinearMap) : BraidedVectorSpace K S where
  braid := braidS
  braid_eq := by
    obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    let ι₃ := TensorProduct.map S.subtype (TensorProduct.map S.subtype S.subtype)
    let ρ₃ := TensorProduct.map r (TensorProduct.map r r)
    let cV := (BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap
    let cS := braidS.toLinearMap
    have hρ₃ : ρ₃ ∘ₗ ι₃ = LinearMap.id := by simp [ρ₃, ι₃, ← TensorProduct.map_comp, hr]
    have hL : ybLeft cV ∘ₗ ι₃ = ι₃ ∘ₗ ybLeft cS := TensorProduct.ext' fun x yz ↦ by
      induction yz using TensorProduct.inductionOn with
      | tmul y z =>
        have hc := LinearMap.congr_fun hcompat (x ⊗ₜ[K] y)
        simp only [LinearMap.comp_apply, ι₃, TensorProduct.map_tmul, Submodule.coe_subtype,
          ybLeft_tmul, cV, cS] at hc ⊢; rw [hc]
        induction braidS (x ⊗ₜ[K] y) using TensorProduct.inductionOn with
        | tmul _ _ => simp | add _ _ hu hv => simp [TensorProduct.add_tmul, map_add, hu, hv]
      | add _ _ hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
    have hR : ybRight cV ∘ₗ ι₃ = ι₃ ∘ₗ ybRight cS := TensorProduct.ext' fun x yz ↦ by
      induction yz using TensorProduct.inductionOn with
      | tmul y z =>
        have hc := LinearMap.congr_fun hcompat (y ⊗ₜ[K] z)
        simp only [LinearMap.comp_apply, ι₃, TensorProduct.map_tmul, Submodule.coe_subtype,
          ybRight_tmul, cV, cS] at hc ⊢; rw [hc]
      | add _ _ hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
    have h1 : ι₃ ∘ₗ (ybLeft cS ∘ₗ ybRight cS ∘ₗ ybLeft cS) =
        (ybLeft cV ∘ₗ ybRight cV ∘ₗ ybLeft cV) ∘ₗ ι₃ := by
      simp only [← LinearMap.comp_assoc, ← hL]; simp only [LinearMap.comp_assoc, ← hR]
      simp only [← LinearMap.comp_assoc, ← hL]
    have h2 : (ybRight cV ∘ₗ ybLeft cV ∘ₗ ybRight cV) ∘ₗ ι₃ =
        ι₃ ∘ₗ (ybRight cS ∘ₗ ybLeft cS ∘ₗ ybRight cS) := by
      simp only [LinearMap.comp_assoc, hR]; simp only [← LinearMap.comp_assoc, hL]
      simp only [LinearMap.comp_assoc, hR]
    have hfin := congrArg (ρ₃ ∘ₗ ·)
      (h1.trans ((congrArg (· ∘ₗ ι₃) BraidedVectorSpace.braid_eq).trans h2))
    simp only [← LinearMap.comp_assoc, hρ₃, LinearMap.id_comp] at hfin; exact hfin

/-- The subtype inclusion of `BraidedVectorSpace.ofSubmodule` is a braided linear map. -/
theorem isBraidedLinearMap_subtype_ofSubmodule (S : Submodule K V)
    (braidS : (S ⊗[K] S) ≃ₗ[K] (S ⊗[K] S))
    (hcompat : (BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap ∘ₗ
        TensorProduct.map S.subtype S.subtype =
      TensorProduct.map S.subtype S.subtype ∘ₗ braidS.toLinearMap) :
    let _ := BraidedVectorSpace.ofSubmodule S braidS hcompat
    IsBraidedLinearMap K S.subtype := hcompat

/-- When the ambient braiding acts diagonally on `b i ⊗ₜ b j`, `S.subtype` is braided. -/
theorem isBraidedLinearMap_subtype_ofDiagonalSubmodule (S : Submodule K V)
    (b : Module.Basis I K S) (q : Matrix I I K) (hq : ∀ i j : I, q i j ≠ 0)
    (hbraid : ∀ i j : I, BraidedVectorSpace.braid ((b i : V) ⊗ₜ[K] (b j : V)) =
      q i j • ((b j : V) ⊗ₜ[K] (b i : V))) :
    let _ := BraidedVectorSpace.ofDiagonalSubmodule (V := V) S b q hq
    IsBraidedLinearMap K S.subtype := by
  let _ := BraidedVectorSpace.ofDiagonalSubmodule (V := V) S b q hq
  refine (b.tensorProduct b).ext fun ⟨i, j⟩ ↦ ?_
  have hd := isDiagonalBraiding_ofDiagonalSubmodule (V := V) S b q hq i j
  simp [Module.Basis.tensorProduct_apply, hbraid i j, hd]
end BraidedSubmodules

/-! ### 2. Left braided differential and braided skew derivations -/

section LeftDiff
variable {K V A : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] [Semiring A] [Algebra K A]

/-- Left multiplication map `v ⊗ₜ a ↦ j v * a` associated to `j : V →ₗ[K] A`. -/
def mulLeftAlg (j : V →ₗ[K] A) : V ⊗[K] A →ₗ[K] A :=
  TensorProduct.lift (LinearMap.mk₂ K (fun v a ↦ j v * a)
    (fun _ _ _ ↦ by rw [map_add, add_mul]) (fun _ _ _ ↦ by rw [map_smul, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by rw [mul_add]) (fun _ _ _ ↦ by rw [Algebra.mul_smul_comm]))

@[simp, grind =] theorem mulLeftAlg_tmul (j : V →ₗ[K] A) (v : V) (a : A) :
    mulLeftAlg j (v ⊗ₜ[K] a) = j v * a := rfl

variable (K V) in
/-- Left multiplication map `v ⊗ₜ u ↦ TensorAlgebra.ι K v * u` on `TensorAlgebra K V`. -/
def mulLeftV : V ⊗[K] TensorAlgebra K V →ₗ[K] TensorAlgebra K V := mulLeftAlg (TensorAlgebra.ι K)

theorem mulLeftV_def : mulLeftV K V = mulLeftAlg (TensorAlgebra.ι K) := rfl

@[simp, grind =] theorem mulLeftV_tmul (v : V) (u : TensorAlgebra K V) :
    mulLeftV K V (v ⊗ₜ[K] u) = TensorAlgebra.ι K v * u := rfl

/-- Pairing `V ⊗[K] M →ₗ[K] M` against a dual functional `φ : Module.Dual K V`. -/
def evalDual {M : Type*} [AddCommMonoid M] [Module K M] (φ : Module.Dual K V) :
    V ⊗[K] M →ₗ[K] M := (TensorProduct.lid K M).toLinearMap ∘ₗ (φ.rTensor M)

@[simp, grind =] theorem evalDual_tmul {M : Type*} [AddCommMonoid M] [Module K M]
    (φ : Module.Dual K V) (v : V) (m : M) : evalDual φ (v ⊗ₜ[K] m) = φ v • m := rfl

/-- `evalDual φ` intertwines right multiplication by `y` on `TensorAlgebra K V`. -/
theorem evalDual_mulRight (φ : Module.Dual K V) (y : TensorAlgebra K V)
    (ξ : V ⊗[K] TensorAlgebra K V) :
    evalDual φ (((LinearMap.mulRight K y).lTensor V) ξ) = evalDual φ ξ * y := by
  induction ξ using TensorProduct.inductionOn with
  | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, add_mul, h₁, h₂]

variable [BraidedVectorSpace K V]

/-- One-step braided shift operator on `V ⊗[K] A` associated to `j : V →ₗ[K] A`. -/
def braidStepAlg (j : V →ₗ[K] A) : V →ₗ[K] Module.End K (V ⊗[K] A) :=
  TensorProduct.curry (((mulLeftAlg j).lTensor V) ∘ₗ (TensorProduct.assoc K V V A).toLinearMap ∘ₗ
    ((BraidedVectorSpace.braid (K := K) (V := V)).toLinearMap.rTensor A) ∘ₗ
    (TensorProduct.assoc K V V A).symm.toLinearMap)

@[simp, grind =] theorem braidStepAlg_tmul (j : V →ₗ[K] A) (v w : V) (a : A) :
    braidStepAlg j v (w ⊗ₜ[K] a) = ((mulLeftAlg j).lTensor V)
      ((TensorProduct.assoc K V V A) (BraidedVectorSpace.braid (v ⊗ₜ[K] w) ⊗ₜ[K] a)) := rfl

/-- One-step left-differential endomorphism on `A × (V ⊗[K] A)` associated to `j : V →ₗ[K] A`. -/
def diffStepAlg (j : V →ₗ[K] A) : V →ₗ[K] Module.End K (A × (V ⊗[K] A)) where
  toFun v :=
    { toFun := fun p ↦ (j v * p.1, v ⊗ₜ[K] p.1 + braidStepAlg j v p.2)
      map_add' := fun _ _ ↦ by ext <;> simp [mul_add, TensorProduct.tmul_add, add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp [Algebra.mul_smul_comm, smul_add] }
  map_add' _ _ := by ext _ <;> simp [add_mul, TensorProduct.add_tmul]
  map_smul' _ _ := by ext _ <;> simp [Algebra.smul_mul_assoc, TensorProduct.smul_tmul']

@[simp, grind =] theorem diffStepAlg_apply (j : V →ₗ[K] A) (v : V) (p : A × (V ⊗[K] A)) :
    diffStepAlg j v p = (j v * p.1, v ⊗ₜ[K] p.1 + braidStepAlg j v p.2) := rfl

variable (K V) in
/-- One-step braided shift operator on `V ⊗[K] TensorAlgebra K V`. -/
def braidStep : V →ₗ[K] Module.End K (V ⊗[K] TensorAlgebra K V) := braidStepAlg (TensorAlgebra.ι K)

theorem braidStep_def : braidStep K V = braidStepAlg (TensorAlgebra.ι K) := rfl

@[simp, grind =] theorem braidStep_tmul (v w : V) (u : TensorAlgebra K V) :
    braidStep K V v (w ⊗ₜ[K] u) = ((mulLeftV K V).lTensor V)
      ((TensorProduct.assoc K V V (TensorAlgebra K V))
        (BraidedVectorSpace.braid (v ⊗ₜ[K] w) ⊗ₜ[K] u)) := rfl

variable (K V) in
/-- Algebra representation `TensorAlgebra K V →ₐ[K] End_K(V ⊗[K] TensorAlgebra K V)`. -/
def braidShift : TensorAlgebra K V →ₐ[K] Module.End K (V ⊗[K] TensorAlgebra K V) :=
  TensorAlgebra.lift K (braidStep K V)

theorem braidShift_def : braidShift K V = TensorAlgebra.lift K (braidStep K V) := rfl

@[grind =] theorem braidShift_one (ξ : V ⊗[K] TensorAlgebra K V) :
    braidShift K V 1 ξ = ξ := by rw [map_one]; rfl

@[grind =] theorem braidShift_algebraMap (r : K) (ξ : V ⊗[K] TensorAlgebra K V) :
    braidShift K V (algebraMap K (TensorAlgebra K V) r) ξ = r • ξ := by rw [AlgHom.commutes]; rfl

@[simp, grind =] theorem braidShift_ι (v : V) (ξ : V ⊗[K] TensorAlgebra K V) :
    braidShift K V (TensorAlgebra.ι K v) ξ = braidStep K V v ξ := by
  rw [braidShift_def, TensorAlgebra.lift_ι_apply]

@[grind =] theorem braidShift_mul (x y : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V) :
    braidShift K V (x * y) ξ = braidShift K V x (braidShift K V y ξ) := by rw [map_mul]; rfl

variable (K V) in
/-- Left-differential representation `TensorAlgebra K V →ₐ[K] End_K(T(V) × (V ⊗ T(V)))`. -/
def diffAction :
    TensorAlgebra K V →ₐ[K] Module.End K (TensorAlgebra K V × (V ⊗[K] TensorAlgebra K V)) :=
  TensorAlgebra.lift K (diffStepAlg (TensorAlgebra.ι K))

theorem diffAction_def : diffAction K V = TensorAlgebra.lift K (diffStepAlg (TensorAlgebra.ι K)) :=
  rfl

variable (K V) in
/-- Coordinate-free left braided differential `leftDiff K V : T(V) →ₗ[K] V ⊗[K] T(V)`. -/
def leftDiff : TensorAlgebra K V →ₗ[K] V ⊗[K] TensorAlgebra K V where
  toFun u := (diffAction K V u (1, 0)).2
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem leftDiff_def (u : TensorAlgebra K V) : leftDiff K V u = (diffAction K V u (1, 0)).2 := rfl

/-- `braidShift K V u` commutes with right multiplication on the `TensorAlgebra K V` factor. -/
theorem braidShift_mulRight (u a : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V) :
    braidShift K V u (((LinearMap.mulRight K a).lTensor V) ξ) =
      ((LinearMap.mulRight K a).lTensor V) (braidShift K V u ξ) := by
  induction u using TensorAlgebra.induction generalizing ξ with
  | algebraMap _ => simp
  | ι v =>
    rw [braidShift_ι, braidShift_ι]
    induction ξ using TensorProduct.inductionOn with
    | tmul w _ =>
      simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply, braidStep_tmul]
      induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
      | tmul _ _ => simp [mul_assoc]
      | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul _ _ ihx ihy => rw [braidShift_mul, braidShift_mul, ihy, ihx]
  | add _ _ ihx ihy => simp [map_add, ihx, ihy]

private theorem diffAction_apply (u a : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V) :
    diffAction K V u (a, ξ) =
      (u * a, ((LinearMap.mulRight K a).lTensor V) (leftDiff K V u) + braidShift K V u ξ) := by
  induction u using TensorAlgebra.induction generalizing a ξ with
  | algebraMap r =>
    have h0 : leftDiff K V (algebraMap K (TensorAlgebra K V) r) = 0 := by
      simp [leftDiff_def, AlgHom.commutes]
    ext <;> simp [h0, AlgHom.commutes, Algebra.smul_def]
  | ι v =>
    have hv : leftDiff K V (TensorAlgebra.ι K v) = v ⊗ₜ[K] 1 := by
      rw [leftDiff_def, diffAction_def, TensorAlgebra.lift_ι_apply]; simp
    rw [diffAction_def, TensorAlgebra.lift_ι_apply, diffStepAlg_apply, hv, braidShift_ι,
      braidStep_def]; simp
  | mul x y ihx ihy =>
    have hmul : leftDiff K V (x * y) = ((LinearMap.mulRight K y).lTensor V) (leftDiff K V x) +
        braidShift K V x (leftDiff K V y) := by
      rw [leftDiff_def, map_mul]; change (diffAction K V x (diffAction K V y (1, 0))).2 = _
      rw [ihy, ihx]; simp
    rw [map_mul]; change diffAction K V x (diffAction K V y (a, ξ)) = _
    rw [ihy, ihx, hmul]; ext
    · simp [mul_assoc]
    · simp only [map_add, braidShift_mulRight, braidShift_mul, add_assoc]; congr 1
      induction leftDiff K V x using TensorProduct.inductionOn with
      | tmul _ _ => simp [mul_assoc] | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add _ _ ihx ihy =>
    simp only [map_add, LinearMap.add_apply, ihx, ihy, Prod.mk_add_mk, add_mul, add_add_add_comm]

@[simp, grind =] theorem leftDiff_algebraMap (r : K) :
    leftDiff K V (algebraMap K (TensorAlgebra K V) r) = 0 := by simp [leftDiff_def, AlgHom.commutes]

@[simp, grind =] theorem leftDiff_one : leftDiff K V 1 = 0 := by
  simpa using leftDiff_algebraMap (K := K) (V := V) 1

@[simp, grind =] theorem leftDiff_ι (v : V) : leftDiff K V (TensorAlgebra.ι K v) = v ⊗ₜ[K] 1 := by
  rw [leftDiff_def, diffAction_def, TensorAlgebra.lift_ι_apply]; simp

/-- Braided Leibniz rule for `leftDiff K V`. -/
theorem leftDiff_mul (x y : TensorAlgebra K V) :
    leftDiff K V (x * y) = ((LinearMap.mulRight K y).lTensor V) (leftDiff K V x) +
      braidShift K V x (leftDiff K V y) := by
  rw [leftDiff_def, map_mul]; change (diffAction K V x (diffAction K V y (1, 0))).2 = _
  rw [diffAction_apply, diffAction_apply]; simp

/-- Coordinate-free left braided skew derivation `∂_φ` on `TensorAlgebra K V`. -/
def braidedSkewDeriv (φ : Module.Dual K V) : TensorAlgebra K V →ₗ[K] TensorAlgebra K V :=
  (TensorProduct.lid K (TensorAlgebra K V)).toLinearMap ∘ₗ
    (φ.rTensor (TensorAlgebra K V)) ∘ₗ leftDiff K V

theorem braidedSkewDeriv_def (φ : Module.Dual K V) :
    braidedSkewDeriv φ = (TensorProduct.lid K (TensorAlgebra K V)).toLinearMap ∘ₗ
      (φ.rTensor (TensorAlgebra K V)) ∘ₗ leftDiff K V := rfl

theorem braidedSkewDeriv_apply (φ : Module.Dual K V) (u : TensorAlgebra K V) :
    braidedSkewDeriv φ u = evalDual φ (leftDiff K V u) := rfl

@[simp, grind =] theorem braidedSkewDeriv_algebraMap (φ : Module.Dual K V) (r : K) :
    braidedSkewDeriv φ (algebraMap K (TensorAlgebra K V) r) = 0 := by simp [braidedSkewDeriv_apply]

@[simp, grind =] theorem braidedSkewDeriv_one (φ : Module.Dual K V) :
    braidedSkewDeriv φ 1 = 0 := by simp [braidedSkewDeriv_apply]

@[simp, grind =] theorem braidedSkewDeriv_ι (φ : Module.Dual K V) (v : V) :
    braidedSkewDeriv φ (TensorAlgebra.ι K v) = algebraMap K (TensorAlgebra K V) (φ v) := by
  simp [braidedSkewDeriv_apply, Algebra.algebraMap_eq_smul_one]

/-- Braided Leibniz product rule for `braidedSkewDeriv φ`. -/
theorem braidedSkewDeriv_mul (φ : Module.Dual K V) (x y : TensorAlgebra K V) :
    braidedSkewDeriv φ (x * y) =
      braidedSkewDeriv φ x * y + evalDual φ (braidShift K V x (leftDiff K V y)) := by
  rw [braidedSkewDeriv_apply, leftDiff_mul, map_add, evalDual_mulRight]; rfl

/-- Iterated braided skew derivation along `w : List (Module.Dual K V)`. -/
def iteratedBraidedSkewDeriv :
    List (Module.Dual K V) → (TensorAlgebra K V →ₗ[K] TensorAlgebra K V)
  | [] => LinearMap.id
  | φ :: w => (braidedSkewDeriv φ).comp (iteratedBraidedSkewDeriv w)

@[simp, grind =] theorem iteratedBraidedSkewDeriv_nil :
    iteratedBraidedSkewDeriv (K := K) (V := V) [] = LinearMap.id := rfl

@[simp, grind =] theorem iteratedBraidedSkewDeriv_cons (φ : Module.Dual K V)
    (w : List (Module.Dual K V)) :
    iteratedBraidedSkewDeriv (φ :: w) =
      (braidedSkewDeriv φ).comp (iteratedBraidedSkewDeriv w) := rfl

@[simp, grind =] theorem iteratedBraidedSkewDeriv_append (v w : List (Module.Dual K V)) :
    iteratedBraidedSkewDeriv (v ++ w) =
      (iteratedBraidedSkewDeriv v).comp (iteratedBraidedSkewDeriv w) := by
  induction v with | nil => simp | cons _ _ ih => simp [ih, LinearMap.comp_assoc]
end LeftDiff

/-! ### 3. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete `2 × 2` diagonal braiding matrix over `ℚˣ` with `q 0 0 = 1` and `q 1 1 = -1`. -/
def sampleFinTwoBraiding : Matrix (Fin 2) (Fin 2) ℚˣ :=
  Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℚˣ) else (-1 : ℚˣ)

theorem sampleFinTwoBraiding_def :
    sampleFinTwoBraiding =
      Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℚˣ) else (-1 : ℚˣ) := rfl

@[simp, grind =] theorem sampleFinTwoBraiding_apply (i j : Fin 2) :
    sampleFinTwoBraiding i j = if i = 0 then (1 : ℚˣ) else (-1 : ℚˣ) := rfl

/-- Positive non-vacuity witness for `IsBraidedLinearMap` on the nontrivial carrier `Fin 2 → ℚ`
equipped with `sampleFinTwoBraiding`. -/
theorem exists_isBraidedLinearMap_fin_two :
    let _ := BraidedVectorSpace.ofDiagonalMatrix (Pi.basisFun ℚ (Fin 2)) sampleFinTwoBraiding
    ∃ f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ), IsBraidedLinearMap ℚ f :=
  let _ := BraidedVectorSpace.ofDiagonalMatrix (Pi.basisFun ℚ (Fin 2)) sampleFinTwoBraiding
  ⟨LinearMap.id, IsBraidedLinearMap.id⟩

/-- Negative non-tautology witness for `IsBraidedLinearMap` on the nontrivial carrier `Fin 2 → ℚ`
equipped with `sampleFinTwoBraiding`: the coordinate swap fails to preserve the braiding. -/
theorem exists_not_isBraidedLinearMap_fin_two :
    let _ := BraidedVectorSpace.ofDiagonalMatrix (Pi.basisFun ℚ (Fin 2)) sampleFinTwoBraiding
    ∃ f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ), ¬ IsBraidedLinearMap ℚ f := by
  set b := Pi.basisFun ℚ (Fin 2)
  let _ := BraidedVectorSpace.ofDiagonalMatrix b sampleFinTwoBraiding
  let swap : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v i ↦ v (1 - i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨swap, fun hbr ↦ ?_⟩
  have hswap0 : swap (b 0) = b 1 := by
    ext i; fin_cases i <;> simp [swap, b, Pi.basisFun_apply]
  have h00 := isBraidedLinearMap_iff_tmul.mp hbr (b 0) (b 0)
  rw [hswap0, BraidedVectorSpace.ofDiagonalMatrix_braid_tmul,
    BraidedVectorSpace.ofDiagonalMatrix_braid_tmul, map_smul, TensorProduct.map_tmul, hswap0] at h00
  have hcoef := congrArg (fun t ↦ (b.tensorProduct b).repr t (1, 1)) h00
  simp only [map_smul, smul_apply, smul_eq_mul, ← Module.Basis.tensorProduct_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, sampleFinTwoBraiding_apply] at hcoef
  norm_num at hcoef

/-- Positive non-vacuity witness for `IsDiagonalBraiding` on the nontrivial carrier `Fin 2 → ℚ`
equipped with `sampleFinTwoBraiding`. -/
theorem exists_isDiagonalBraiding_fin_two :
    let _ := BraidedVectorSpace.ofDiagonalMatrix (Pi.basisFun ℚ (Fin 2)) sampleFinTwoBraiding
    ∃ q : Matrix (Fin 2) (Fin 2) ℚ, IsDiagonalBraiding (Pi.basisFun ℚ (Fin 2)) q :=
  ⟨valMatrix sampleFinTwoBraiding,
    isDiagonalBraiding_ofDiagonalMatrix (Pi.basisFun ℚ (Fin 2)) sampleFinTwoBraiding⟩

/-- Negative non-tautology witness for `IsDiagonalBraiding` on the nontrivial carrier `Fin 2 → ℚ`
equipped with `sampleFinTwoBraiding`: the all-ones matrix fails `IsDiagonalBraiding`. -/
theorem exists_not_isDiagonalBraiding_fin_two :
    let _ := BraidedVectorSpace.ofDiagonalMatrix (Pi.basisFun ℚ (Fin 2)) sampleFinTwoBraiding
    ∃ q : Matrix (Fin 2) (Fin 2) ℚ, ¬ IsDiagonalBraiding (Pi.basisFun ℚ (Fin 2)) q := by
  set b := Pi.basisFun ℚ (Fin 2)
  let _ := BraidedVectorSpace.ofDiagonalMatrix b sampleFinTwoBraiding
  refine ⟨Matrix.of fun _ _ : Fin 2 ↦ (1 : ℚ), fun hdiag ↦ ?_⟩
  have h11 := hdiag 1 1
  rw [BraidedVectorSpace.ofDiagonalMatrix_braid_tmul] at h11
  have hcoef := congrArg (fun t ↦ (b.tensorProduct b).repr t (1, 1)) h11
  simp only [map_smul, smul_apply, smul_eq_mul, ← Module.Basis.tensorProduct_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, sampleFinTwoBraiding_apply,
    Matrix.of_apply] at hcoef
  norm_num at hcoef

end Witnesses

end NicholsAlgebra
