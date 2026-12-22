module

public import PaperLib.AlgebraicGeometry.Foliation.KaehlerExterior
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.RingTheory.Kaehler.MapSemilinear

import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Algebraic Exterior de Rham Complex, Functoriality, and Cartier Obstruction

For any commutative ring `R` and commutative `R`-algebra `S`—with no smoothness, freeness, or
characteristic assumptions—this module constructs the algebraic exterior de Rham complex on
`ExteriorAlgebra S Ω[S⁄R]`, its graded cohomology `R`-modules, its functoriality along `R`-algebra
homomorphisms, and the polynomial dichotomy between characteristic `0` and characteristic `2`:

1. **Parity involution and degree-two centrality**: in `ExteriorAlgebra S M`, `involute` satisfies
   `involute x * ι S m = ι S m * x`, acts by `(-1 : S) ^ p` on `⋀[S]^p M`, and fixes `⋀[S]^2 M`,
   whose elements lie in the center of `ExteriorAlgebra S M`.
2. **Algebraic de Rham differential and cohomology**: via an internal parity-twisted square-zero
   algebra on pairs in `ExteriorAlgebra S Ω[S⁄R]`, we lift `ExteriorAlgebra.ι` and `extDeriv` to
   `deRhamDiff R S`, prove its graded Leibniz rule, degree `+1` shift, parity anticommutation,
   square-zero law, and uniqueness, and define `deRhamGradedDiff`, `deRhamCocycle`,
   `deRhamCoboundary`, and `DeRhamCohomology`.
3. **Functoriality**: every `f : A →ₐ[R] B` induces `mapExterior f` preserving gradings and
   commuting with `deRhamDiff`, together with `mapDeRhamCohomology f p` on cohomology.
4. **Polynomial Poincaré exactness vs. Cartier obstruction**: over `[Algebra ℚ R]`, `D R R[X]` is
   surjective and `DeRhamCohomology R R[X] 1` vanishes (while degree `0` is nontrivial for
   `[Nontrivial R]`); over `ZMod 2`, `cartierObstructionForm` (`X dX`) witnesses nontriviality of
   `DeRhamCohomology (ZMod 2) (ZMod 2)[X] 1`.

## Main declarations

* `ExteriorAlgebra.involute_eq_self_of_mem_exteriorPower_two`,
  `ExteriorAlgebra.mul_comm_of_mem_exteriorPower_two`: parity invariance and centrality of
  degree-two exterior forms in arbitrary characteristic.
* `KaehlerDifferential.deRhamDiff`: algebraic de Rham differential
  `ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R]`.
* `KaehlerDifferential.deRhamDiff_mul`, `KaehlerDifferential.deRhamDiff_mul_of_mem_exteriorPower`,
  `KaehlerDifferential.deRhamDiff_mem_exteriorPower`, `KaehlerDifferential.deRhamDiff_involute`,
  `KaehlerDifferential.deRhamDiff_deRhamDiff`, `KaehlerDifferential.deRhamDiff_unique`: graded
  Leibniz rule, degree `+1` shift, parity anticommutation, square-zero law, and uniqueness.
* `KaehlerDifferential.deRhamGradedDiff`, `KaehlerDifferential.deRhamCocycle`,
  `KaehlerDifferential.deRhamCoboundary`, `KaehlerDifferential.DeRhamCohomology`,
  `KaehlerDifferential.deRhamCohomologyMk`: graded differential, cocycle and coboundary
  `R`-submodules, and algebraic de Rham cohomology `R`-modules.
* `KaehlerDifferential.mapExterior`, `KaehlerDifferential.mapExterior_deRhamDiff`,
  `KaehlerDifferential.mapDeRhamCohomology`: functorial differential graded `R`-algebra map and
  induced `R`-linear map on de Rham cohomology.
* `KaehlerDifferential.surjective_D_polynomial_of_ratAlgebra`,
  `KaehlerDifferential.deRhamCoboundary_one_polynomial_eq_top`,
  `KaehlerDifferential.subsingleton_deRhamCohomology_one_polynomial`,
  `KaehlerDifferential.nontrivial_deRhamCohomology_zero_polynomial`: characteristic-zero polynomial
  Poincaré exactness in degree `1` and nontriviality in degree `0`.
* `KaehlerDifferential.cartierObstructionForm`,
  `KaehlerDifferential.cartierObstructionForm_mem_deRhamCocycle`,
  `KaehlerDifferential.cartierObstructionForm_notMem_deRhamCoboundary`,
  `KaehlerDifferential.nontrivial_deRhamCohomology_one_zmod_two_polynomial`: characteristic-two
  Cartier obstruction `X dX` in `(ZMod 2)[X]`.
-/

public section

open scoped Polynomial

namespace ExteriorAlgebra
/-! ### 1. Parity involution and centrality of degree-two exterior forms -/

section ParityAndCentrality

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

/-- Every element of the second exterior power `⋀[S]^2 M` is fixed by `CliffordAlgebra.involute`. -/
theorem involute_eq_self_of_mem_exteriorPower_two {z : ExteriorAlgebra S M}
    (hz : z ∈ ⋀[S]^2 M) :
    CliffordAlgebra.involute z = z := by
  rw [TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hz, neg_one_sq, one_smul]

/-- In arbitrary characteristic, every degree-two exterior form `z ∈ ⋀[S]^2 M` is central in
`ExteriorAlgebra S M`: `z * x = x * z` for all `x : ExteriorAlgebra S M`. -/
theorem mul_comm_of_mem_exteriorPower_two {z : ExteriorAlgebra S M} (hz : z ∈ ⋀[S]^2 M)
    (x : ExteriorAlgebra S M) :
    z * x = x * z := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => exact (Algebra.commutes s z).symm
  | ι m => rw [ι_mul_eq_involute_mul m z, involute_eq_self_of_mem_exteriorPower_two hz]
  | mul a b iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
  | add a b iha ihb => rw [mul_add, iha, ihb, add_mul]

end ParityAndCentrality

end ExteriorAlgebra

namespace KaehlerDifferential

/-! ### 2. The algebraic exterior de Rham complex and cohomology -/

section DeRhamComplex

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

variable (R S) in
/-- Internal carrier for the parity-twisted square-zero extension of `ExteriorAlgebra S Ω[S⁄R]` by
itself used to lift `KaehlerDifferential.deRhamDiff`. -/
@[ext]
private structure DeRhamPair where
  fst : ExteriorAlgebra S Ω[S⁄R]
  snd : ExteriorAlgebra S Ω[S⁄R]

namespace DeRhamPair

private noncomputable instance instAddCommGroup : AddCommGroup (DeRhamPair R S) where
  zero := ⟨0, 0⟩
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul n a := ⟨n • a.fst, n • a.snd⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_comm a b := by ext <;> exact add_comm _ _

private noncomputable instance instOne : One (DeRhamPair R S) := ⟨⟨1, 0⟩⟩

private noncomputable instance instMul : Mul (DeRhamPair R S) :=
  ⟨fun a b ↦ ⟨a.fst * b.fst, a.snd * b.fst + CliffordAlgebra.involute a.fst * b.snd⟩⟩

@[simp] private lemma zero_fst : (0 : DeRhamPair R S).fst = 0 := rfl

@[simp] private lemma zero_snd : (0 : DeRhamPair R S).snd = 0 := rfl

@[simp] private lemma one_fst : (1 : DeRhamPair R S).fst = 1 := rfl

@[simp] private lemma one_snd : (1 : DeRhamPair R S).snd = 0 := rfl

@[simp] private lemma add_fst (a b : DeRhamPair R S) : (a + b).fst = a.fst + b.fst := rfl

@[simp] private lemma add_snd (a b : DeRhamPair R S) : (a + b).snd = a.snd + b.snd := rfl

@[simp] private lemma mul_fst (a b : DeRhamPair R S) : (a * b).fst = a.fst * b.fst := rfl

@[simp] private lemma mul_snd (a b : DeRhamPair R S) :
    (a * b).snd = a.snd * b.fst + CliffordAlgebra.involute a.fst * b.snd := rfl

private noncomputable instance instRing : Ring (DeRhamPair R S) where
  left_distrib a b c := DeRhamPair.ext (mul_add _ _ _) (by
    simp only [mul_snd, add_fst, add_snd, mul_add]; abel)
  right_distrib a b c := DeRhamPair.ext (add_mul _ _ _) (by
    simp only [mul_snd, add_fst, add_snd, add_mul, map_add]; abel)
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := DeRhamPair.ext (mul_assoc _ _ _) (by
    simp only [mul_snd, mul_fst, add_mul, map_mul, mul_add, mul_assoc]; abel)
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

private noncomputable def algebraMapS : S →+* DeRhamPair R S where
  toFun s := ⟨algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s, ExteriorAlgebra.ι S (D R S s)⟩
  map_one' := by ext <;> simp
  map_mul' s₁ s₂ := by
    ext
    · exact map_mul _ s₁ s₂
    · simp only [mul_snd, Derivation.leibniz, map_add, map_smul, AlgHom.commutes,
        ← Algebra.smul_def, ← Algebra.commutes]
      exact add_comm _ _
  map_zero' := by ext <;> simp
  map_add' s₁ s₂ := by ext <;> simp [map_add]

@[simp] private lemma algebraMapS_fst (s : S) :
    (algebraMapS (R := R) (S := S) s).fst = algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s := rfl

@[simp] private lemma algebraMapS_snd (s : S) :
    (algebraMapS (R := R) (S := S) s).snd = ExteriorAlgebra.ι S (D R S s) := rfl

private noncomputable instance instAlgebraS : Algebra S (DeRhamPair R S) :=
  RingHom.toAlgebra' algebraMapS fun s z ↦ by
    ext
    · simp [Algebra.commutes]
    · simp only [mul_snd, algebraMapS_fst, algebraMapS_snd, AlgHom.commutes,
        ← ExteriorAlgebra.ι_mul_eq_involute_mul]
      rw [← Algebra.commutes s z.snd, add_comm]

@[simp] private lemma smul_fst (s : S) (z : DeRhamPair R S) : (s • z).fst = s • z.fst := by
  change (algebraMapS s * z).fst = s • z.fst; simp [Algebra.smul_def]

@[simp] private lemma smul_snd (s : S) (z : DeRhamPair R S) :
    (s • z).snd = ExteriorAlgebra.ι S (D R S s) * z.fst + s • z.snd := by
  change (algebraMapS s * z).snd = _; simp [Algebra.smul_def]

private noncomputable def fstAlgHom : DeRhamPair R S →ₐ[S] ExteriorAlgebra S Ω[S⁄R] where
  toFun := fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private noncomputable def psi : Ω[S⁄R] →ₗ[S] DeRhamPair R S where
  toFun ω := ⟨ExteriorAlgebra.ι S ω, extDeriv R S ω⟩
  map_add' ω₁ ω₂ := by ext <;> simp
  map_smul' s ω := by ext <;> simp [extDeriv_smul]

private lemma psi_sq_zero (ω : Ω[S⁄R]) :
    psi (R := R) (S := S) ω * psi (R := R) (S := S) ω = 0 := by
  ext
  · exact ExteriorAlgebra.ι_sq_zero ω
  · change extDeriv R S ω * ExteriorAlgebra.ι S ω +
        CliffordAlgebra.involute (ExteriorAlgebra.ι S ω) * extDeriv R S ω = 0
    rw [CliffordAlgebra.involute_ι, neg_mul,
      ExteriorAlgebra.mul_comm_of_mem_exteriorPower_two (extDeriv_mem_exteriorPower_two ω),
      add_neg_cancel]

private noncomputable def liftPsi : ExteriorAlgebra S Ω[S⁄R] →ₐ[S] DeRhamPair R S :=
  ExteriorAlgebra.lift S ⟨psi, psi_sq_zero⟩

@[simp] private lemma liftPsi_fst (x : ExteriorAlgebra S Ω[S⁄R]) :
    (liftPsi (R := R) (S := S) x).fst = x := by
  have h : fstAlgHom.comp (liftPsi (R := R) (S := S)) = AlgHom.id S _ := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun ω ↦ ?_)
    change (liftPsi (R := R) (S := S) (ExteriorAlgebra.ι S ω)).fst = ExteriorAlgebra.ι S ω
    rw [liftPsi, ExteriorAlgebra.lift_ι_apply]
    rfl
  exact DFunLike.congr_fun h x

end DeRhamPair

variable (R S) in
/-- The algebraic exterior de Rham differential
`d_dR : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R]` of a commutative `R`-algebra `S`
in arbitrary characteristic, sending `algebraMap S _ s` to `ι (D R S s)` and `ι ω` to
`extDeriv R S ω`. -/
noncomputable def deRhamDiff : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R] where
  toFun x := (DeRhamPair.liftPsi (R := R) (S := S) x).snd
  map_add' x y := by simp
  map_smul' r x := by
    change (DeRhamPair.liftPsi (R := R) (S := S) (algebraMap R S r • x)).snd =
      r • (DeRhamPair.liftPsi (R := R) (S := S) x).snd
    rw [map_smul, DeRhamPair.smul_snd, Derivation.map_algebraMap, map_zero, zero_mul, zero_add,
      IsScalarTower.algebraMap_smul]

/-- `deRhamDiff R S` sends a scalar `algebraMap S _ s` in degree `0` to the `1`-form
`ExteriorAlgebra.ι S (D R S s)`. -/
@[simp, grind =]
theorem deRhamDiff_algebraMap (s : S) :
    deRhamDiff R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = ExteriorAlgebra.ι S (D R S s) := by
  change (DeRhamPair.liftPsi (R := R) (S := S) (algebraMap S _ s)).snd = _
  rw [AlgHom.commutes]; rfl

/-- `deRhamDiff R S` vanishes on `1` in `ExteriorAlgebra S Ω[S⁄R]`. -/
@[simp, grind =]
theorem deRhamDiff_one : deRhamDiff R S 1 = 0 := by
  rw [← (algebraMap S (ExteriorAlgebra S Ω[S⁄R])).map_one, deRhamDiff_algebraMap,
    Derivation.map_one_eq_zero, map_zero]

/-- On degree-one generators `ExteriorAlgebra.ι S ω`, `deRhamDiff R S` agrees with
`extDeriv R S`. -/
@[simp, grind =]
theorem deRhamDiff_ι (ω : Ω[S⁄R]) :
    deRhamDiff R S (ExteriorAlgebra.ι S ω) = extDeriv R S ω := by
  change (DeRhamPair.liftPsi (R := R) (S := S) (ExteriorAlgebra.ι S ω)).snd = _
  rw [DeRhamPair.liftPsi, ExteriorAlgebra.lift_ι_apply]; rfl

/-- Exact `1`-forms `ι(D R S s)` lie in the kernel of `deRhamDiff R S`. -/
@[grind =]
theorem deRhamDiff_ι_D (s : S) :
    deRhamDiff R S (ExteriorAlgebra.ι S (D R S s)) = 0 := by
  rw [deRhamDiff_ι, extDeriv_D]

/-- Graded Leibniz rule for `deRhamDiff` on `ExteriorAlgebra S Ω[S⁄R]` in terms of the parity
involution `CliffordAlgebra.involute`:
`deRhamDiff R S (x * y) = deRhamDiff R S x * y + involute x * deRhamDiff R S y`. -/
theorem deRhamDiff_mul (x y : ExteriorAlgebra S Ω[S⁄R]) :
    deRhamDiff R S (x * y) =
      deRhamDiff R S x * y + CliffordAlgebra.involute x * deRhamDiff R S y := by
  change (DeRhamPair.liftPsi (R := R) (S := S) (x * y)).snd = _
  rw [map_mul, DeRhamPair.mul_snd, DeRhamPair.liftPsi_fst, DeRhamPair.liftPsi_fst]; rfl

/-- Scalar Leibniz rule for `deRhamDiff R S` with respect to `S`-scalar multiplication. -/
@[simp, grind =]
theorem deRhamDiff_smul (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    deRhamDiff R S (s • x) =
      ExteriorAlgebra.ι S (D R S s) * x + s • deRhamDiff R S x := by
  rw [Algebra.smul_def, deRhamDiff_mul, deRhamDiff_algebraMap, AlgHom.commutes,
    ← Algebra.smul_def]

/-- Homogeneous graded Leibniz rule: for `x ∈ ⋀[S]^p Ω[S⁄R]` and arbitrary `y`,
`deRhamDiff R S (x * y) = deRhamDiff R S x * y + (-1 : S) ^ p • (x * deRhamDiff R S y)`. -/
theorem deRhamDiff_mul_of_mem_exteriorPower {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ ⋀[S]^p Ω[S⁄R]) (y : ExteriorAlgebra S Ω[S⁄R]) :
    deRhamDiff R S (x * y) =
      deRhamDiff R S x * y + (-1 : S) ^ p • (x * deRhamDiff R S y) := by
  rw [deRhamDiff_mul, TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower hx,
    smul_mul_assoc]

/-- `deRhamDiff R S` raises homogeneous exterior degree by `1`, mapping `⋀[S]^p Ω[S⁄R]` into
`⋀[S]^(p + 1) Ω[S⁄R]`. -/
theorem deRhamDiff_mem_exteriorPower {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ ⋀[S]^p Ω[S⁄R]) :
    deRhamDiff R S x ∈ ⋀[S]^(p + 1) Ω[S⁄R] := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap s =>
    rw [deRhamDiff_algebraMap]
    exact TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
  | add u v _ _ _ ihu ihv =>
    rw [map_add]
    exact add_mem ihu ihv
  | mem_mul y hy k u hu ih =>
    obtain ⟨ω, rfl⟩ := hy
    rw [deRhamDiff_mul, deRhamDiff_ι, CliffordAlgebra.involute_ι, neg_mul]
    have h1 : extDeriv R S ω * u ∈ ⋀[S]^(k + 2) Ω[S⁄R] := by
      have hmul := SetLike.mul_mem_graded (extDeriv_mem_exteriorPower_two ω) hu
      rwa [Nat.add_comm 2 k] at hmul
    have h2 : ExteriorAlgebra.ι S ω * deRhamDiff R S u ∈ ⋀[S]^(k + 2) Ω[S⁄R] :=
      TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower ω ih
    exact add_mem h1 (neg_mem h2)

/-- `deRhamDiff R S` anticommutes with the parity involution `CliffordAlgebra.involute`:
`deRhamDiff R S (involute x) = - involute (deRhamDiff R S x)`. -/
theorem deRhamDiff_involute (x : ExteriorAlgebra S Ω[S⁄R]) :
    deRhamDiff R S (CliffordAlgebra.involute x) =
      -CliffordAlgebra.involute (deRhamDiff R S x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s =>
    rw [AlgHom.commutes, deRhamDiff_algebraMap, CliffordAlgebra.involute_ι, neg_neg]
  | ι ω =>
    rw [CliffordAlgebra.involute_ι, map_neg, deRhamDiff_ι,
      ExteriorAlgebra.involute_eq_self_of_mem_exteriorPower_two
        (extDeriv_mem_exteriorPower_two ω)]
  | mul a b iha ihb =>
    rw [map_mul, deRhamDiff_mul, iha, ihb, CliffordAlgebra.involute_involute, deRhamDiff_mul,
      map_add, map_mul, map_mul, CliffordAlgebra.involute_involute, neg_mul, mul_neg, neg_add_rev,
      add_comm]
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb, map_add, map_add]
    abel

/-- Square-zero identity `d_dR (d_dR x) = 0` for all `x : ExteriorAlgebra S Ω[S⁄R]` in arbitrary
characteristic. -/
@[simp, grind =]
theorem deRhamDiff_deRhamDiff (x : ExteriorAlgebra S Ω[S⁄R]) :
    deRhamDiff R S (deRhamDiff R S x) = 0 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => rw [deRhamDiff_algebraMap, deRhamDiff_ι_D]
  | ι ω =>
    rw [deRhamDiff_ι]
    obtain ⟨f, rfl⟩ := linearCombination_surjective R S ω
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂, add_zero]
    | single b a =>
      rw [Finsupp.linearCombination_single, extDeriv_smul_D, deRhamDiff_mul, deRhamDiff_ι_D,
        deRhamDiff_ι_D, zero_mul, mul_zero, add_zero]
  | mul a b iha ihb =>
    rw [deRhamDiff_mul, map_add, deRhamDiff_mul, deRhamDiff_mul, iha, ihb,
      deRhamDiff_involute, CliffordAlgebra.involute_involute, zero_mul, mul_zero, zero_add,
      add_zero, neg_mul, add_neg_cancel]
  | add a b iha ihb =>
    rw [map_add, map_add, iha, ihb, add_zero]

/-- Composition of `deRhamDiff R S` with itself is the zero `R`-linear map. -/
@[simp]
theorem deRhamDiff_comp_self : deRhamDiff R S ∘ₗ deRhamDiff R S = 0 :=
  LinearMap.ext (deRhamDiff_deRhamDiff (R := R) (S := S))

/-- Axiomatic uniqueness of the algebraic de Rham differential: any `R`-linear endomorphism `L` of
`ExteriorAlgebra S Ω[S⁄R]` satisfying `L (algebraMap S _ s) = ι (D R S s)`,
`L (ι (D R S s)) = 0`, and the graded Leibniz rule
`L (x * y) = L x * y + involute x * L y` equals `deRhamDiff R S`. -/
theorem deRhamDiff_unique
    (L : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra S Ω[S⁄R])
    (halg : ∀ s : S,
      L (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = ExteriorAlgebra.ι S (D R S s))
    (hD : ∀ s : S, L (ExteriorAlgebra.ι S (D R S s)) = 0)
    (hmul : ∀ x y : ExteriorAlgebra S Ω[S⁄R],
      L (x * y) = L x * y + CliffordAlgebra.involute x * L y) :
    L = deRhamDiff R S := by
  have hL_ι : ∀ ω : Ω[S⁄R], L (ExteriorAlgebra.ι S ω) = extDeriv R S ω := by
    have hcomp : L ∘ₗ (ExteriorAlgebra.ι S).restrictScalars R = extDeriv R S := by
      refine extDeriv_unique _ fun a b ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul,
        Algebra.smul_def, hmul, halg a, hD b, mul_zero, add_zero]
    exact fun ω ↦ DFunLike.congr_fun hcomp ω
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => rw [halg s, deRhamDiff_algebraMap]
  | ι ω => rw [hL_ι ω, deRhamDiff_ι]
  | mul a b iha ihb => rw [hmul, deRhamDiff_mul, iha, ihb]
  | add a b iha ihb => rw [map_add, map_add, iha, ihb]

/-! ### 3. Graded differential and algebraic de Rham cohomology modules -/

variable (R S) in
/-- The degree-`p` graded algebraic de Rham differential
`d^p_dR : ⋀[S]^p Ω[S⁄R] →ₗ[R] ⋀[S]^(p + 1) Ω[S⁄R]`. -/
@[expose] noncomputable def deRhamGradedDiff (p : ℕ) :
    ↥(⋀[S]^p Ω[S⁄R]) →ₗ[R] ↥(⋀[S]^(p + 1) Ω[S⁄R]) where
  toFun x := ⟨deRhamDiff R S x.val, deRhamDiff_mem_exteriorPower x.property⟩
  map_add' x y := Subtype.ext (map_add (deRhamDiff R S) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (deRhamDiff R S) r x.val)

variable (R S) in
/-- Definitional evaluation of `deRhamGradedDiff R S p` on a homogeneous `p`-form. -/
theorem deRhamGradedDiff_def (p : ℕ) (x : ↥(⋀[S]^p Ω[S⁄R])) :
    deRhamGradedDiff R S p x = ⟨deRhamDiff R S x.val, deRhamDiff_mem_exteriorPower x.property⟩ :=
      rfl

/-- Underlying exterior algebra element of `deRhamGradedDiff R S p x` is `deRhamDiff R S x`. -/
@[simp, grind =]
theorem coe_deRhamGradedDiff_apply (p : ℕ) (x : ↥(⋀[S]^p Ω[S⁄R])) :
    (deRhamGradedDiff R S p x : ExteriorAlgebra S Ω[S⁄R]) = deRhamDiff R S x.val := rfl

open scoped DirectSum in
variable (R S) in
/-- Grading-decomposition formula for `deRhamDiff R S` in terms of `deRhamGradedDiff R S p`. -/
theorem deRhamDiff_def (x : ExteriorAlgebra S Ω[S⁄R]) :
    deRhamDiff R S x =
      DirectSum.toModule R ℕ (ExteriorAlgebra S Ω[S⁄R])
        (fun p : ℕ ↦ (⋀[S]^(p + 1) Ω[S⁄R]).subtype.restrictScalars R ∘ₗ deRhamGradedDiff R S p)
        ((DirectSum.decomposeLinearEquiv (fun p : ℕ ↦ ⋀[S]^p Ω[S⁄R])).restrictScalars R x) := by
  induction x using DirectSum.Decomposition.inductionOn (fun p : ℕ ↦ ⋀[S]^p Ω[S⁄R]) with
  | zero => simp
  | add u v ihu ihv => rw [map_add, ihu, ihv, ← map_add, ← map_add]
  | @homogeneous q hm =>
    let ysub : ↥(⋀[S]^q Ω[S⁄R]) := ⟨hm.val, hm.property⟩
    change deRhamDiff R S ysub.val =
      DirectSum.toModule R ℕ (ExteriorAlgebra S Ω[S⁄R])
        (fun p : ℕ ↦ (⋀[S]^(p + 1) Ω[S⁄R]).subtype.restrictScalars R ∘ₗ deRhamGradedDiff R S p)
        (DirectSum.decompose (fun p : ℕ ↦ ⋀[S]^p Ω[S⁄R]) (ysub : ExteriorAlgebra S Ω[S⁄R]))
    rw [DirectSum.decompose_coe, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    rfl

/-- Applying `deRhamGradedDiff R S (p + 1)` after `deRhamGradedDiff R S p` vanishes identically. -/
@[simp, grind =]
theorem deRhamGradedDiff_succ_apply (p : ℕ) (x : ↥(⋀[S]^p Ω[S⁄R])) :
    deRhamGradedDiff R S (p + 1) (deRhamGradedDiff R S p x) = 0 :=
  Subtype.ext (deRhamDiff_deRhamDiff x.val)

/-- Cochain condition `d^{p + 1}_dR ∘ d^p_dR = 0` for the graded de Rham differential. -/
@[simp]
theorem deRhamGradedDiff_comp_succ (p : ℕ) :
    deRhamGradedDiff R S (p + 1) ∘ₗ deRhamGradedDiff R S p = 0 :=
  LinearMap.ext (deRhamGradedDiff_succ_apply p)

variable (R S) in
/-- The `p`-cocycle `R`-submodule `Z^p_dR(S / R) := ker (deRhamGradedDiff R S p)` inside
`⋀[S]^p Ω[S⁄R]`. -/
@[expose] noncomputable def deRhamCocycle (p : ℕ) : Submodule R ↥(⋀[S]^p Ω[S⁄R]) :=
  LinearMap.ker (deRhamGradedDiff R S p)

variable (R S) in
/-- Definitional unfolding of `deRhamCocycle R S p` as `LinearMap.ker (deRhamGradedDiff R S p)`. -/
theorem deRhamCocycle_def (p : ℕ) :
    deRhamCocycle R S p = LinearMap.ker (deRhamGradedDiff R S p) := rfl

/-- A homogeneous `p`-form `x` lies in `deRhamCocycle R S p` iff `deRhamDiff R S x = 0`. -/
@[simp, grind =]
theorem mem_deRhamCocycle_iff {p : ℕ} {x : ↥(⋀[S]^p Ω[S⁄R])} :
    x ∈ deRhamCocycle R S p ↔ deRhamDiff R S x.val = 0 := by
  rw [deRhamCocycle, LinearMap.mem_ker, Subtype.ext_iff, coe_deRhamGradedDiff_apply,
    ZeroMemClass.coe_zero]

variable (R S) in
/-- The `p`-coboundary `R`-submodule `B^p_dR(S / R)` inside `⋀[S]^p Ω[S⁄R]`, equal to `⊥` for
`p = 0` and `range (deRhamGradedDiff R S q)` for `p = q + 1`. -/
@[expose] noncomputable def deRhamCoboundary : ∀ p : ℕ, Submodule R ↥(⋀[S]^p Ω[S⁄R])
  | 0 => ⊥
  | p + 1 => LinearMap.range (deRhamGradedDiff R S p)

variable (R S) in
/-- Definitional case formula for `deRhamCoboundary R S p`. -/
theorem deRhamCoboundary_def (p : ℕ) :
    deRhamCoboundary R S p =
      match p with
      | 0 => ⊥
      | q + 1 => LinearMap.range (deRhamGradedDiff R S q) := by
  cases p <;> rfl

/-- The `0`-th de Rham coboundary submodule is `⊥`. -/
@[simp, grind =]
theorem deRhamCoboundary_zero : deRhamCoboundary R S 0 = ⊥ := rfl

/-- The `(p + 1)`-st de Rham coboundary submodule is `LinearMap.range (deRhamGradedDiff R S p)`. -/
@[simp, grind =]
theorem deRhamCoboundary_succ (p : ℕ) :
    deRhamCoboundary R S (p + 1) = LinearMap.range (deRhamGradedDiff R S p) := rfl

/-- Membership in `deRhamCoboundary R S (p + 1)` as the range of `deRhamGradedDiff R S p`. -/
@[grind =]
theorem mem_deRhamCoboundary_succ_iff {p : ℕ} {x : ↥(⋀[S]^(p + 1) Ω[S⁄R])} :
    x ∈ deRhamCoboundary R S (p + 1) ↔ ∃ y : ↥(⋀[S]^p Ω[S⁄R]), deRhamGradedDiff R S p y = x :=
  Iff.rfl

variable (R S) in
/-- Every `p`-coboundary is a `p`-cocycle: `B^p_dR(S / R) ≤ Z^p_dR(S / R)`. -/
theorem deRhamCoboundary_le_deRhamCocycle (p : ℕ) :
    deRhamCoboundary R S p ≤ deRhamCocycle R S p := by
  cases p with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (deRhamGradedDiff_succ_apply q y)

/-- Explicit additive group structure on `R`-submodules of `⋀[S]^p Ω[S⁄R]` so nested quotients
synthesize `HasQuotient` directly. -/
noncomputable instance instAddCommGroupSubmoduleExteriorPower {p : ℕ}
    (U : Submodule R ↥(⋀[S]^p Ω[S⁄R])) : AddCommGroup ↥U :=
  Submodule.addCommGroup U

variable (R S) in
/-- The `p`-th algebraic de Rham cohomology `R`-module
`H^p_dR(S / R) := Z^p_dR(S / R) / B^p_dR(S / R)` of a commutative `R`-algebra `S`. -/
abbrev DeRhamCohomology (p : ℕ) : Type _ :=
  ↥(deRhamCocycle R S p) ⧸ (deRhamCoboundary R S p).comap (deRhamCocycle R S p).subtype

variable (R S) in
/-- The `R`-linear cohomology class projection `Z^p_dR(S / R) →ₗ[R] H^p_dR(S / R)`. -/
@[expose] noncomputable def deRhamCohomologyMk (p : ℕ) :
    ↥(deRhamCocycle R S p) →ₗ[R] DeRhamCohomology R S p :=
  ((deRhamCoboundary R S p).comap (deRhamCocycle R S p).subtype).mkQ

variable (R S) in
/-- Definitional unfolding of `deRhamCohomologyMk R S p` as the quotient map `Submodule.mkQ`. -/
theorem deRhamCohomologyMk_def (p : ℕ) :
    deRhamCohomologyMk R S p =
      ((deRhamCoboundary R S p).comap (deRhamCocycle R S p).subtype).mkQ := rfl

/-- The cohomology class projection `deRhamCohomologyMk R S p` is surjective. -/
theorem deRhamCohomologyMk_surjective (p : ℕ) :
    Function.Surjective (deRhamCohomologyMk R S p) :=
  Submodule.mkQ_surjective _

/-- A `p`-cocycle represents `0` in `DeRhamCohomology R S p` iff it lies in
`deRhamCoboundary R S p`. -/
@[simp, grind =]
theorem deRhamCohomologyMk_eq_zero_iff {p : ℕ} (z : ↥(deRhamCocycle R S p)) :
    deRhamCohomologyMk R S p z = 0 ↔ z.val ∈ deRhamCoboundary R S p := by
  rw [deRhamCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype]

end DeRhamComplex

/-! ### 4. Functoriality on exterior forms and algebraic de Rham cohomology -/

section Functoriality

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- The functorial `R`-algebra homomorphism
`Ω^•(f) : ExteriorAlgebra A Ω[A⁄R] →ₐ[R] ExteriorAlgebra B Ω[B⁄R]` induced by an `R`-algebra
homomorphism `f : A →ₐ[R] B`, sending `algebraMap A _ a` to `algebraMap B _ (f a)` and `ι ω` to
`ι (mapSemilinear f ω)`. -/
@[expose] noncomputable def mapExterior (f : A →ₐ[R] B) :
    ExteriorAlgebra A Ω[A⁄R] →ₐ[R] ExteriorAlgebra B Ω[B⁄R] :=
  let _ : Algebra A (ExteriorAlgebra B Ω[B⁄R]) :=
    RingHom.toAlgebra' ((algebraMap B (ExteriorAlgebra B Ω[B⁄R])).comp f.toRingHom) fun a x ↦ by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact Algebra.commutes (f a) x
  have _ : IsScalarTower R A (ExteriorAlgebra B Ω[B⁄R]) := by
    refine IsScalarTower.of_algebraMap_eq fun r ↦ ?_
    change algebraMap R (ExteriorAlgebra B Ω[B⁄R]) r =
      (algebraMap B (ExteriorAlgebra B Ω[B⁄R])) (f (algebraMap R A r))
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R B (ExteriorAlgebra B Ω[B⁄R])]
  (ExteriorAlgebra.lift A
    ⟨{ toFun := fun ω ↦ ExteriorAlgebra.ι B (mapSemilinear f ω)
       map_add' := fun ω₁ ω₂ ↦ by rw [map_add, map_add]
       map_smul' := fun a ω ↦ by
         change ExteriorAlgebra.ι B (mapSemilinear f (a • ω)) =
           algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (f a) * ExteriorAlgebra.ι B (mapSemilinear f ω)
         rw [mapSemilinear_smul, map_smul, Algebra.smul_def] },
     fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩).restrictScalars R

/-- Definitional unfolding of `KaehlerDifferential.mapExterior`. -/
theorem mapExterior_def (f : A →ₐ[R] B) :
    mapExterior f =
      (let _ : Algebra A (ExteriorAlgebra B Ω[B⁄R]) :=
        RingHom.toAlgebra' ((algebraMap B (ExteriorAlgebra B Ω[B⁄R])).comp f.toRingHom) fun a x ↦ by
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact Algebra.commutes (f a) x
       have _ : IsScalarTower R A (ExteriorAlgebra B Ω[B⁄R]) := by
         refine IsScalarTower.of_algebraMap_eq fun r ↦ ?_
         change algebraMap R (ExteriorAlgebra B Ω[B⁄R]) r =
           (algebraMap B (ExteriorAlgebra B Ω[B⁄R])) (f (algebraMap R A r))
         rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R B (ExteriorAlgebra B Ω[B⁄R])]
       (ExteriorAlgebra.lift A
         ⟨{ toFun := fun ω ↦ ExteriorAlgebra.ι B (mapSemilinear f ω)
            map_add' := fun ω₁ ω₂ ↦ by rw [map_add, map_add]
            map_smul' := fun a ω ↦ by
              change ExteriorAlgebra.ι B (mapSemilinear f (a • ω)) =
                algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (f a) *
                  ExteriorAlgebra.ι B (mapSemilinear f ω)
              rw [mapSemilinear_smul, map_smul, Algebra.smul_def] },
          fun _ ↦ ExteriorAlgebra.ι_sq_zero _⟩).restrictScalars R) := rfl

/-- `mapExterior f` sends `algebraMap A _ a` to `algebraMap B _ (f a)`. -/
@[simp, grind =]
theorem mapExterior_algebraMap (f : A →ₐ[R] B) (a : A) :
    mapExterior f (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
      algebraMap B (ExteriorAlgebra B Ω[B⁄R]) (f a) := by
  let _ : Algebra A (ExteriorAlgebra B Ω[B⁄R]) :=
    RingHom.toAlgebra' ((algebraMap B (ExteriorAlgebra B Ω[B⁄R])).comp f.toRingHom) fun b x ↦ by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact Algebra.commutes (f b) x
  exact AlgHom.commutes (ExteriorAlgebra.lift A _) a

/-- `mapExterior f` is `f`-semilinear with respect to `A`-scalar multiplication. -/
@[simp, grind =]
theorem mapExterior_smul (f : A →ₐ[R] B) (a : A) (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapExterior f (a • x) = f a • mapExterior f x := by
  rw [Algebra.smul_def, map_mul, mapExterior_algebraMap, ← Algebra.smul_def]

/-- `mapExterior f` sends degree-one generators `ExteriorAlgebra.ι A ω` to
`ExteriorAlgebra.ι B (mapSemilinear f ω)`. -/
@[simp, grind =]
theorem mapExterior_ι (f : A →ₐ[R] B) (ω : Ω[A⁄R]) :
    mapExterior f (ExteriorAlgebra.ι A ω) = ExteriorAlgebra.ι B (mapSemilinear f ω) := by
  let _ : Algebra A (ExteriorAlgebra B Ω[B⁄R]) :=
    RingHom.toAlgebra' ((algebraMap B (ExteriorAlgebra B Ω[B⁄R])).comp f.toRingHom) fun a x ↦ by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact Algebra.commutes (f a) x
  exact ExteriorAlgebra.lift_ι_apply _ _ _ ω

/-- Two `R`-algebra homomorphisms out of `ExteriorAlgebra A Ω[A⁄R]` agree if they agree on scalars
from `A` and on degree-one generators `ExteriorAlgebra.ι A ω`. -/
private theorem exteriorAlgHom_ext
    {g₁ g₂ : ExteriorAlgebra A Ω[A⁄R] →ₐ[R] ExteriorAlgebra B Ω[B⁄R]}
    (halg : ∀ a : A,
      g₁ (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a) =
        g₂ (algebraMap A (ExteriorAlgebra A Ω[A⁄R]) a))
    (hι : ∀ ω : Ω[A⁄R], g₁ (ExteriorAlgebra.ι A ω) = g₂ (ExteriorAlgebra.ι A ω)) :
    g₁ = g₂ := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => exact halg a
  | ι ω => exact hι ω
  | mul u v ihu ihv => rw [map_mul, map_mul, ihu, ihv]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv]

/-- Identity functoriality for `mapExterior`: `mapExterior (AlgHom.id R A) = AlgHom.id R _`. -/
@[simp]
theorem mapExterior_id :
    mapExterior (AlgHom.id R A) = AlgHom.id R (ExteriorAlgebra A Ω[A⁄R]) := by
  refine exteriorAlgHom_ext (fun a ↦ ?_) (fun ω ↦ ?_)
  · rw [mapExterior_algebraMap, AlgHom.id_apply, AlgHom.id_apply]
  · rw [mapExterior_ι, mapSemilinear_id_apply, AlgHom.id_apply]

/-- Pointwise identity law for `mapExterior (AlgHom.id R A)`. -/
@[grind =]
theorem mapExterior_id_apply (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapExterior (AlgHom.id R A) x = x :=
  DFunLike.congr_fun mapExterior_id x

/-- Composition functoriality for `mapExterior`:
`mapExterior (g.comp f) = (mapExterior g).comp (mapExterior f)`. -/
theorem mapExterior_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    mapExterior (g.comp f) = (mapExterior g).comp (mapExterior f) := by
  refine exteriorAlgHom_ext (fun a ↦ ?_) (fun ω ↦ ?_)
  · rw [mapExterior_algebraMap, AlgHom.comp_apply, AlgHom.comp_apply, mapExterior_algebraMap,
      mapExterior_algebraMap]
  · rw [mapExterior_ι, AlgHom.comp_apply, mapExterior_ι, mapExterior_ι, mapSemilinear_comp_apply]

/-- Pointwise composition law for `mapExterior`. -/
@[simp, grind =]
theorem mapExterior_comp_apply (g : B →ₐ[R] C) (f : A →ₐ[R] B) (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapExterior (g.comp f) x = mapExterior g (mapExterior f x) :=
  DFunLike.congr_fun (mapExterior_comp g f) x

/-- `mapExterior f` commutes with the parity involution `CliffordAlgebra.involute`. -/
theorem mapExterior_involute (f : A →ₐ[R] B) (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapExterior f (CliffordAlgebra.involute x) = CliffordAlgebra.involute (mapExterior f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a => rw [AlgHom.commutes, mapExterior_algebraMap, AlgHom.commutes]
  | ι ω => rw [CliffordAlgebra.involute_ι, map_neg, mapExterior_ι, CliffordAlgebra.involute_ι]
  | mul u v ihu ihv => rw [map_mul, map_mul, ihu, ihv, ← map_mul, ← map_mul]
  | add u v ihu ihv => rw [map_add, map_add, ihu, ihv, ← map_add, ← map_add]

/-- `mapExterior f` preserves homogeneous exterior degree, mapping `⋀[A]^p Ω[A⁄R]` into
`⋀[B]^p Ω[B⁄R]`. -/
theorem mapExterior_mem_exteriorPower (f : A →ₐ[R] B) {p : ℕ} {x : ExteriorAlgebra A Ω[A⁄R]}
    (hx : x ∈ ⋀[A]^p Ω[A⁄R]) :
    mapExterior f x ∈ ⋀[B]^p Ω[B⁄R] := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [mapExterior_algebraMap, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem (f a)
  | add u v _ _ _ ihu ihv =>
    rw [map_add]
    exact add_mem ihu ihv
  | mem_mul y hy _ _ _ ih =>
    obtain ⟨ω, rfl⟩ := hy
    rw [map_mul, mapExterior_ι]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower (mapSemilinear f ω) ih

/-- `mapExterior f` commutes with the algebraic de Rham differential `deRhamDiff`, making
`mapExterior f` a morphism of differential graded `R`-algebras. -/
@[simp, grind =]
theorem mapExterior_deRhamDiff (f : A →ₐ[R] B) (x : ExteriorAlgebra A Ω[A⁄R]) :
    mapExterior f (deRhamDiff R A x) = deRhamDiff R B (mapExterior f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [deRhamDiff_algebraMap, mapExterior_ι, mapSemilinear_D, mapExterior_algebraMap,
      deRhamDiff_algebraMap]
  | ι ω =>
    rw [deRhamDiff_ι, mapExterior_ι, deRhamDiff_ι]
    obtain ⟨g, rfl⟩ := linearCombination_surjective R A ω
    induction g using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂, map_add, map_add]
    | single b a =>
      rw [Finsupp.linearCombination_single, extDeriv_smul_D, map_mul, mapExterior_ι,
        mapExterior_ι, mapSemilinear_D, mapSemilinear_D, mapSemilinear_smul, mapSemilinear_D,
        extDeriv_smul_D]
  | mul u v ihu ihv =>
    rw [deRhamDiff_mul, map_add, map_mul, map_mul, ihu, ihv, mapExterior_involute, map_mul,
      deRhamDiff_mul]
  | add u v ihu ihv =>
    rw [map_add, map_add, ihu, ihv, map_add, map_add]

/-- The `R`-linear graded map `⋀[A]^p Ω[A⁄R] →ₗ[R] ⋀[B]^p Ω[B⁄R]` induced by `mapExterior f`. -/
@[expose] noncomputable def mapExteriorGraded (f : A →ₐ[R] B) (p : ℕ) :
    ↥(⋀[A]^p Ω[A⁄R]) →ₗ[R] ↥(⋀[B]^p Ω[B⁄R]) where
  toFun x := ⟨mapExterior f x.val, mapExterior_mem_exteriorPower f x.property⟩
  map_add' x y := Subtype.ext (map_add (mapExterior f) x.val y.val)
  map_smul' r x := Subtype.ext ((mapExterior f).toLinearMap.map_smul r x.val)

/-- Definitional evaluation of `mapExteriorGraded f p`. -/
theorem mapExteriorGraded_def (f : A →ₐ[R] B) (p : ℕ) (x : ↥(⋀[A]^p Ω[A⁄R])) :
    mapExteriorGraded f p x = ⟨mapExterior f x.val, mapExterior_mem_exteriorPower f x.property⟩ :=
      rfl

/-- Underlying exterior algebra element of `mapExteriorGraded f p x` is `mapExterior f x`. -/
@[simp, grind =]
theorem coe_mapExteriorGraded_apply (f : A →ₐ[R] B) (p : ℕ) (x : ↥(⋀[A]^p Ω[A⁄R])) :
    (mapExteriorGraded f p x : ExteriorAlgebra B Ω[B⁄R]) = mapExterior f x.val := rfl

/-- `mapExteriorGraded f` commutes with the graded de Rham differential `deRhamGradedDiff`. -/
@[simp, grind =]
theorem mapExteriorGraded_deRhamGradedDiff (f : A →ₐ[R] B) (p : ℕ) (x : ↥(⋀[A]^p Ω[A⁄R])) :
    mapExteriorGraded f (p + 1) (deRhamGradedDiff R A p x) =
      deRhamGradedDiff R B p (mapExteriorGraded f p x) :=
  Subtype.ext (mapExterior_deRhamDiff f x.val)

/-- `mapExteriorGraded f p` carries `p`-cocycles of `A` into `p`-cocycles of `B`. -/
theorem mapExteriorGraded_mem_deRhamCocycle (f : A →ₐ[R] B) {p : ℕ}
    {x : ↥(⋀[A]^p Ω[A⁄R])} (hx : x ∈ deRhamCocycle R A p) :
    mapExteriorGraded f p x ∈ deRhamCocycle R B p := by
  rw [mem_deRhamCocycle_iff] at hx ⊢
  rw [coe_mapExteriorGraded_apply, ← mapExterior_deRhamDiff, hx, map_zero]

/-- `mapExteriorGraded f p` carries `p`-coboundaries of `A` into `p`-coboundaries of `B`. -/
theorem mapExteriorGraded_mem_deRhamCoboundary (f : A →ₐ[R] B) {p : ℕ}
    {x : ↥(⋀[A]^p Ω[A⁄R])} (hx : x ∈ deRhamCoboundary R A p) :
    mapExteriorGraded f p x ∈ deRhamCoboundary R B p := by
  cases p with
  | zero =>
    rw [deRhamCoboundary_zero, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ q =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨mapExteriorGraded f q y, (mapExteriorGraded_deRhamGradedDiff f q y).symm⟩

/-- Restriction of `mapExteriorGraded f p` to `p`-cocycle `R`-submodules. -/
@[expose] noncomputable def mapDeRhamCocycle (f : A →ₐ[R] B) (p : ℕ) :
    ↥(deRhamCocycle R A p) →ₗ[R] ↥(deRhamCocycle R B p) where
  toFun z := ⟨mapExteriorGraded f p z.val, mapExteriorGraded_mem_deRhamCocycle f z.property⟩
  map_add' z₁ z₂ := Subtype.ext (map_add (mapExteriorGraded f p) z₁.val z₂.val)
  map_smul' r z := Subtype.ext (map_smul (mapExteriorGraded f p) r z.val)

/-- Definitional evaluation of `mapDeRhamCocycle f p`. -/
theorem mapDeRhamCocycle_def (f : A →ₐ[R] B) (p : ℕ) (z : ↥(deRhamCocycle R A p)) :
    mapDeRhamCocycle f p z =
      ⟨mapExteriorGraded f p z.val, mapExteriorGraded_mem_deRhamCocycle f z.property⟩ := rfl

/-- Underlying homogeneous form of `mapDeRhamCocycle f p z` is `mapExteriorGraded f p z`. -/
@[simp, grind =]
theorem coe_mapDeRhamCocycle_apply (f : A →ₐ[R] B) (p : ℕ) (z : ↥(deRhamCocycle R A p)) :
    (mapDeRhamCocycle f p z : ↥(⋀[B]^p Ω[B⁄R])) = mapExteriorGraded f p z.val := rfl

/-- The functorial `R`-linear homomorphism
`H^p_dR(f) : DeRhamCohomology R A p →ₗ[R] DeRhamCohomology R B p` induced on algebraic de Rham
cohomology by `f : A →ₐ[R] B`. -/
@[expose] noncomputable def mapDeRhamCohomology (f : A →ₐ[R] B) (p : ℕ) :
    DeRhamCohomology R A p →ₗ[R] DeRhamCohomology R B p :=
  Submodule.mapQ
    ((deRhamCoboundary R A p).comap (deRhamCocycle R A p).subtype)
    ((deRhamCoboundary R B p).comap (deRhamCocycle R B p).subtype)
    (mapDeRhamCocycle f p)
    fun _ hz ↦ mapExteriorGraded_mem_deRhamCoboundary f hz

/-- Definitional unfolding of `mapDeRhamCohomology f p` via `Submodule.mapQ`. -/
theorem mapDeRhamCohomology_def (f : A →ₐ[R] B) (p : ℕ) :
    mapDeRhamCohomology f p =
      Submodule.mapQ
        ((deRhamCoboundary R A p).comap (deRhamCocycle R A p).subtype)
        ((deRhamCoboundary R B p).comap (deRhamCocycle R B p).subtype)
        (mapDeRhamCocycle f p)
        (fun _ hz ↦ mapExteriorGraded_mem_deRhamCoboundary f hz) :=
  rfl

/-- `mapDeRhamCohomology f p` acts on cohomology classes via `mapDeRhamCocycle f p`. -/
@[simp, grind =]
theorem mapDeRhamCohomology_mk (f : A →ₐ[R] B) (p : ℕ) (z : ↥(deRhamCocycle R A p)) :
    mapDeRhamCohomology f p (deRhamCohomologyMk R A p z) =
      deRhamCohomologyMk R B p (mapDeRhamCocycle f p z) := by
  rw [deRhamCohomologyMk, deRhamCohomologyMk, Submodule.mkQ_apply, Submodule.mkQ_apply]
  exact Submodule.mapQ_apply _ _ _ z

/-- Identity functoriality on de Rham cohomology:
`mapDeRhamCohomology (AlgHom.id R A) p = LinearMap.id`. -/
@[simp]
theorem mapDeRhamCohomology_id (p : ℕ) :
    mapDeRhamCohomology (AlgHom.id R A) p = LinearMap.id := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨z, rfl⟩ := deRhamCohomologyMk_surjective p c
  rw [mapDeRhamCohomology_mk, LinearMap.id_apply]
  exact congrArg (deRhamCohomologyMk R A p) (Subtype.ext (Subtype.ext (by simp)))

/-- Composition functoriality on de Rham cohomology:
`mapDeRhamCohomology (g.comp f) p = mapDeRhamCohomology g p ∘ₗ mapDeRhamCohomology f p`. -/
theorem mapDeRhamCohomology_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) (p : ℕ) :
    mapDeRhamCohomology (g.comp f) p =
      mapDeRhamCohomology g p ∘ₗ mapDeRhamCohomology f p := by
  refine LinearMap.ext fun c ↦ ?_
  obtain ⟨z, rfl⟩ := deRhamCohomologyMk_surjective p c
  rw [mapDeRhamCohomology_mk, LinearMap.comp_apply, mapDeRhamCohomology_mk,
    mapDeRhamCohomology_mk]
  exact congrArg (deRhamCohomologyMk R C p) (Subtype.ext (Subtype.ext (by simp)))

end Functoriality

/-! ### 5. Characteristic-zero polynomial Poincaré exactness vs. Cartier obstruction -/

section PolynomialDichotomy

/-- Termwise formal antiderivative `R[X] →ₗ[R] R[X]` over a commutative `ℚ`-algebra `R`, sending
`monomial k c` to `monomial (k + 1) (((k + 1)⁻¹ : ℚ) • c)`. -/
private noncomputable def polyIntegral {R : Type*} [CommRing R] [Algebra ℚ R] :
    R[X] →ₗ[R] R[X] :=
  Polynomial.lsum fun k ↦
    (Polynomial.monomial (k + 1)).comp (LinearMap.mulLeft R (algebraMap ℚ R ((k + 1 : ℚ)⁻¹)))

private lemma derivative_polyIntegral {R : Type*} [CommRing R] [Algebra ℚ R] (P : R[X]) :
    Polynomial.derivative (polyIntegral P) = P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
  | monomial n a =>
    have happ : polyIntegral (Polynomial.monomial n a) =
        Polynomial.monomial (n + 1) (algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * a) := by
      simp [polyIntegral]
    rw [happ, Polynomial.derivative_monomial_succ]
    congr 1
    have hne : (n + 1 : ℚ) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hcast : (n : R) + 1 = algebraMap ℚ R (n + 1 : ℚ) := by
      rw [map_add, map_natCast, map_one]
    calc
      algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * a * ((n : R) + 1)
        = (algebraMap ℚ R ((n + 1 : ℚ)⁻¹) * algebraMap ℚ R (n + 1 : ℚ)) * a := by
          rw [hcast]
          ring
      _ = algebraMap ℚ R (((n + 1 : ℚ)⁻¹) * (n + 1 : ℚ)) * a := by rw [← map_mul]
      _ = a := by rw [inv_mul_cancel₀ hne, map_one, one_mul]

/-- Over any commutative `ℚ`-algebra `R`, the universal derivation `D R R[X] : R[X] → Ω[R[X]⁄R]`
is surjective. -/
theorem surjective_D_polynomial_of_ratAlgebra (R : Type*) [CommRing R] [Algebra ℚ R] :
    Function.Surjective (D R R[X]) := by
  intro ω
  refine ⟨polyIntegral (polynomialEquiv R ω), ?_⟩
  apply (polynomialEquiv R).injective
  rw [polynomialEquiv_D, derivative_polyIntegral]

/-- Over any commutative `ℚ`-algebra `R`, every degree-one differential form in
`⋀[R[X]]^1 Ω[R[X]⁄R]` is a coboundary: `B^1_dR(R[X] / R) = ⊤`. -/
theorem deRhamCoboundary_one_polynomial_eq_top (R : Type*) [CommRing R] [Algebra ℚ R] :
    deRhamCoboundary R R[X] 1 = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  rw [ExteriorAlgebra.exteriorPower, pow_one] at hx
  obtain ⟨ω, rfl⟩ := hx
  obtain ⟨Q, rfl⟩ := surjective_D_polynomial_of_ratAlgebra R ω
  refine ⟨⟨algebraMap R[X] (ExteriorAlgebra R[X] Ω[R[X]⁄R]) Q, ?_⟩, ?_⟩
  · rw [ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem Q
  · ext
    exact deRhamDiff_algebraMap Q

/-- Over any commutative `ℚ`-algebra `R`, the first algebraic de Rham cohomology module
`DeRhamCohomology R R[X] 1` vanishes (`Subsingleton`). -/
theorem subsingleton_deRhamCohomology_one_polynomial (R : Type*) [CommRing R] [Algebra ℚ R] :
    Subsingleton (DeRhamCohomology R R[X] 1) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨za, rfl⟩ := deRhamCohomologyMk_surjective (R := R) (S := R[X]) 1 a
  obtain ⟨zb, rfl⟩ := deRhamCohomologyMk_surjective (R := R) (S := R[X]) 1 b
  have ha0 : deRhamCohomologyMk R R[X] 1 za = 0 := by
    rw [deRhamCohomologyMk_eq_zero_iff, deRhamCoboundary_one_polynomial_eq_top]
    exact Submodule.mem_top
  have hb0 : deRhamCohomologyMk R R[X] 1 zb = 0 := by
    rw [deRhamCohomologyMk_eq_zero_iff, deRhamCoboundary_one_polynomial_eq_top]
    exact Submodule.mem_top
  rw [ha0, hb0]

/-- Over any nontrivial commutative ring `R`, the zeroth algebraic de Rham cohomology module
`DeRhamCohomology R R[X] 0` is nontrivial. -/
theorem nontrivial_deRhamCohomology_zero_polynomial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (DeRhamCohomology R R[X] 0) := by
  have honeMem : (1 : ExteriorAlgebra R[X] Ω[R[X]⁄R]) ∈ ⋀[R[X]]^0 Ω[R[X]⁄R] :=
    SetLike.one_mem_graded _
  let oneZero : ↥(⋀[R[X]]^0 Ω[R[X]⁄R]) := ⟨1, honeMem⟩
  have honeCocycle : oneZero ∈ deRhamCocycle R R[X] 0 := by
    rw [mem_deRhamCocycle_iff]
    exact deRhamDiff_one
  refine ⟨⟨deRhamCohomologyMk R R[X] 0 ⟨oneZero, honeCocycle⟩, 0, ?_⟩⟩
  rw [ne_eq, deRhamCohomologyMk_eq_zero_iff, deRhamCoboundary_zero, Submodule.mem_bot,
    Subtype.ext_iff]
  exact one_ne_zero

/-- The characteristic-two Cartier obstruction `1`-form
`η = ι(X • D (ZMod 2) (ZMod 2)[X] X) ∈ ⋀[(ZMod 2)[X]]^1 Ω[(ZMod 2)[X]⁄ZMod 2]`. -/
@[expose] noncomputable def cartierObstructionForm :
    ↥(⋀[(ZMod 2)[X]]^1 Ω[(ZMod 2)[X]⁄ZMod 2]) :=
  ⟨ExteriorAlgebra.ι (ZMod 2)[X]
      ((Polynomial.X : (ZMod 2)[X]) • D (ZMod 2) (ZMod 2)[X] Polynomial.X),
    by simpa only [ExteriorAlgebra.exteriorPower, pow_one] using LinearMap.mem_range_self _ _⟩

/-- Definitional unfolding of `KaehlerDifferential.cartierObstructionForm`. -/
theorem cartierObstructionForm_def :
    cartierObstructionForm =
      ⟨ExteriorAlgebra.ι (ZMod 2)[X]
          ((Polynomial.X : (ZMod 2)[X]) • D (ZMod 2) (ZMod 2)[X] Polynomial.X),
        by
          simpa only [ExteriorAlgebra.exteriorPower, pow_one] using
            LinearMap.mem_range_self _ _⟩ := rfl

/-- Underlying exterior algebra element of `cartierObstructionForm` is `ι (X • D X)`. -/
@[simp, grind =]
theorem coe_cartierObstructionForm :
    (cartierObstructionForm : ExteriorAlgebra (ZMod 2)[X] Ω[(ZMod 2)[X]⁄ZMod 2]) =
      ExteriorAlgebra.ι (ZMod 2)[X]
        ((Polynomial.X : (ZMod 2)[X]) • D (ZMod 2) (ZMod 2)[X] Polynomial.X) := rfl

/-- `cartierObstructionForm` is a `1`-cocycle (`d_dR (X dX) = dX ∧ dX = 0`). -/
theorem cartierObstructionForm_mem_deRhamCocycle :
    cartierObstructionForm ∈ deRhamCocycle (ZMod 2) (ZMod 2)[X] 1 := by
  rw [mem_deRhamCocycle_iff, coe_cartierObstructionForm, deRhamDiff_ι, extDeriv_smul_D,
    ExteriorAlgebra.ι_sq_zero]

/-- `cartierObstructionForm` is not a `1`-coboundary in `(ZMod 2)[X]`, because `∂_X f` has
vanishing `X^1`-coefficient for every `f : (ZMod 2)[X]`. -/
theorem cartierObstructionForm_notMem_deRhamCoboundary :
    cartierObstructionForm ∉ deRhamCoboundary (ZMod 2) (ZMod 2)[X] 1 := by
  rintro ⟨⟨y, hy⟩, hdy⟩
  have hy0 :
      y ∈ (1 : Submodule (ZMod 2)[X] (ExteriorAlgebra (ZMod 2)[X] Ω[(ZMod 2)[X]⁄ZMod 2])) := by
    simpa only [ExteriorAlgebra.exteriorPower, pow_zero] using hy
  obtain ⟨f, rfl⟩ := Submodule.mem_one.mp hy0
  have h1 := congrArg Subtype.val hdy
  rw [coe_deRhamGradedDiff_apply, coe_cartierObstructionForm, deRhamDiff_algebraMap,
    ExteriorAlgebra.ι_inj] at h1
  have h2 := congrArg (polynomialEquiv (ZMod 2)) h1
  rw [polynomialEquiv_D, LinearEquiv.map_smul, polynomialEquiv_D, Polynomial.derivative_X,
    smul_eq_mul, mul_one] at h2
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) h2
  rw [Polynomial.coeff_derivative, Polynomial.coeff_X_one] at hc
  have htwo : ((1 : ℕ) + 1 : ZMod 2) = 0 := by decide
  rw [htwo, mul_zero] at hc
  exact zero_ne_one hc

/-- In characteristic `2`, the first algebraic de Rham cohomology module
`DeRhamCohomology (ZMod 2) (ZMod 2)[X] 1` is nontrivial, witnessed by the class of
`cartierObstructionForm`. -/
theorem nontrivial_deRhamCohomology_one_zmod_two_polynomial :
    Nontrivial (DeRhamCohomology (ZMod 2) (ZMod 2)[X] 1) := by
  refine ⟨⟨deRhamCohomologyMk (ZMod 2) (ZMod 2)[X] 1
      ⟨cartierObstructionForm, cartierObstructionForm_mem_deRhamCocycle⟩, 0, ?_⟩⟩
  rw [ne_eq, deRhamCohomologyMk_eq_zero_iff]
  exact cartierObstructionForm_notMem_deRhamCoboundary

end PolynomialDichotomy

end KaehlerDifferential
