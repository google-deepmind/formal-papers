module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.BaseChange
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra

import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# Graded Multiplication, Direct-Sum Algebra Isomorphism, Scalar Extension, and Product Decomposition

For any module `M` over a commutative semiring `R`, `TauCeti.SymmetricPower.equivHomogeneous`
identifies `Sym[R]^n M` with `TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n` without any
freeness or flatness assumption. Transporting the graded algebra structure, scalar-extension
isomorphisms, and product decompositions of `SymmetricAlgebra R M` across these identifications
endows `(Sym[R]^n M)_{n : ℕ}` with degree casts, low-degree identifications, concatenation-induced
graded multiplication, external `DirectSum` commutative `R`-algebra (and `CommRing`) instances
canonically isomorphic to `SymmetricAlgebra R M`, base-change isomorphisms
`Sym[S]^n (S ⊗[R] M) ≃ₗ[S] S ⊗[R] Sym[R]^n M`, and binomial decompositions of `Sym[R]^n (M × N)`.

## Main declarations

* `SymmetricPower.cast`, `SymmetricPower.zeroEquiv`, `SymmetricPower.oneEquiv`: degree casts and
  low-degree linear equivalences `Sym[R]^0 M ≃ₗ[R] R`, `Sym[R]^1 M ≃ₗ[R] M`.
* `SymmetricPower.mul`, `SymmetricPower.mulTensor`: graded multiplication and its surjective lift.
* `SymmetricPower.instGOne`, `SymmetricPower.instGMul`, `SymmetricPower.instGSemiring`,
  `SymmetricPower.instGCommSemiring`, `SymmetricPower.instGAlgebra`, `SymmetricPower.instGRing`,
  `SymmetricPower.instGCommRing`, `SymmetricPower.directSumAlgEquiv`: graded algebra structure and
  canonical `R`-algebra isomorphism `(⨁ n, Sym[R]^n M) ≃ₐ[R] SymmetricAlgebra R M`.
* `SymmetricPower.equivBaseChange`: canonical `S`-linear base-change isomorphism
  `Sym[S]^n (S ⊗[R] M) ≃ₗ[S] S ⊗[R] Sym[R]^n M`.
* `SymmetricPower.prodMulTensor`, `SymmetricPower.prodDirectSumEquiv`, `SymmetricPower.prodEquiv`:
  binomial direct-sum and product decompositions of `Sym[R]^n (M × N)`.
-/

public section

open scoped TensorProduct DirectSum

namespace SymmetricPower

open TauCeti.SymmetricAlgebra

universe v w x y

/-! ### Compatibility with `SymmetricAlgebra` and degree casts -/

section CastAndLowDegree

variable {R : Type} {M : Type v} {N : Type w}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

@[simp]
private theorem toSymmetricAlgebra_equivHomogeneous_symm (n : ℕ) (p : homogeneousSubmodule R M n) :
    toSymmetricAlgebra R M n ((equivHomogeneous (R := R) (M := M) n).symm p) = p := by
  rw [← coe_equivHomogeneous_apply, LinearEquiv.apply_symm_apply]

/-- Prepending a factor via `consMul` corresponds under `toSymmetricAlgebra` to left multiplication
by `SymmetricAlgebra.ι R M m`. -/
@[simp, grind =]
theorem toSymmetricAlgebra_consMul (k : ℕ) (m : M) (x : Sym[R]^k M) :
    toSymmetricAlgebra R M (k + 1) (consMul R M k m x) =
      SymmetricAlgebra.ι R M m * toSymmetricAlgebra R M k x := by
  suffices toSymmetricAlgebra R M (k + 1) ∘ₗ consMul R M k m =
      LinearMap.mulLeft R (SymmetricAlgebra.ι R M m) ∘ₗ toSymmetricAlgebra R M k from
    LinearMap.congr_fun this x
  ext u; simp [Fin.prod_univ_succ]

variable (R M) in
/-- Canonical `R`-linear degree cast equivalence `Sym[R]^m M ≃ₗ[R] Sym[R]^n M` along `h : m = n`,
reindexing pure symmetric tensors along `Fin.cast h.symm` and preserving `toSymmetricAlgebra`. -/
noncomputable def cast {m n : ℕ} (h : m = n) : Sym[R]^m M ≃ₗ[R] Sym[R]^n M :=
  (equivHomogeneous (R := R) (M := M) m).trans <|
    (LinearEquiv.ofEq _ _ (congrArg (homogeneousSubmodule R M) h)).trans
      (equivHomogeneous (R := R) (M := M) n).symm

variable (R M) in
/-- Defining formula for `SymmetricPower.cast` via `equivHomogeneous`. -/
theorem cast_def {m n : ℕ} (h : m = n) : cast R M h = (equivHomogeneous (R := R) (M := M) m).trans
    ((LinearEquiv.ofEq _ _ (congrArg (homogeneousSubmodule R M) h)).trans
      (equivHomogeneous (R := R) (M := M) n).symm) := by rfl

/-- Applying `cast` along `h : m = n` leaves the image in `SymmetricAlgebra R M` unchanged. -/
@[simp, grind =]
theorem toSymmetricAlgebra_cast {m n : ℕ} (h : m = n) (x : Sym[R]^m M) :
    toSymmetricAlgebra R M n (cast R M h x) = toSymmetricAlgebra R M m x := by
  subst h; simp [cast]

/-- On a pure symmetric tensor, `cast` reindexes the factors along `Fin.cast h.symm`. -/
@[simp, grind =]
theorem cast_tprod {m n : ℕ} (h : m = n) (u : Fin m → M) :
    cast R M h (⨂ₛ[R] i, u i) = ⨂ₛ[R] i, u (Fin.cast h.symm i) := by
  subst h; exact toSymmetricAlgebra_injective m (by simp)

/-- Casting along a reflexive degree equality `h : n = n` is the identity equivalence. -/
@[simp]
theorem cast_refl {n : ℕ} (h : n = n) : cast R M h = LinearEquiv.refl R (Sym[R]^n M) :=
  LinearEquiv.ext fun x ↦ toSymmetricAlgebra_injective n (by simp)

/-- Inverting a degree cast reverses the degree equality. -/
@[simp]
theorem cast_symm {m n : ℕ} (h : m = n) : (cast R M h).symm = cast R M h.symm := by
  subst h; ext x; simp

/-- Composing two degree casts composes the degree equalities. -/
@[simp]
theorem cast_trans {m n p : ℕ} (h : m = n) (h' : n = p) :
    (cast R M h).trans (cast R M h') = cast R M (h.trans h') := by
  subst h h'; ext x; simp

/-- Applying two successive degree casts composes the degree equalities. -/
@[simp]
theorem cast_cast {m n p : ℕ} (h : m = n) (h' : n = p) (x : Sym[R]^m M) :
    cast R M h' (cast R M h x) = cast R M (h.trans h') x := by
  subst h h'; simp

/-- Degree casts commute with functorial maps `SymmetricPower.map f`. -/
theorem cast_map (f : M →ₗ[R] N) {m n : ℕ} (h : m = n) (x : Sym[R]^m M) :
    cast R N h (map f x) = map f (cast R M h x) :=
  toSymmetricAlgebra_injective n (by simp only [toSymmetricAlgebra_cast, toSymmetricAlgebra_map])

/-! ### Degree-zero and degree-one equivalences -/

variable (R M) in
/-- Canonical `R`-linear isomorphism `Sym[R]^0 M ≃ₗ[R] R` identifying the zeroth symmetric power of
`M` with the base semiring `R`. -/
noncomputable def zeroEquiv : Sym[R]^0 M ≃ₗ[R] R :=
  (equivHomogeneous (R := R) (M := M) 0).trans (homogeneousSubmoduleZeroEquiv R M)

variable (R M) in
/-- Defining formula for `SymmetricPower.zeroEquiv` via `homogeneousSubmoduleZeroEquiv`. -/
theorem zeroEquiv_def : zeroEquiv R M =
    (equivHomogeneous (R := R) (M := M) 0).trans (homogeneousSubmoduleZeroEquiv R M) := by rfl

/-- Embedding `(zeroEquiv R M).symm r` into `SymmetricAlgebra R M` yields `algebraMap R _ r`. -/
theorem toSymmetricAlgebra_zeroEquiv_symm (r : R) :
    toSymmetricAlgebra R M 0 ((zeroEquiv R M).symm r) = algebraMap R (SymmetricAlgebra R M) r := by
  simp only [zeroEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    toSymmetricAlgebra_equivHomogeneous_symm, coe_homogeneousSubmoduleZeroEquiv_symm_apply]

/-- The inverse of `zeroEquiv` scales the empty pure symmetric tensor by `r`. -/
@[simp, grind =]
theorem zeroEquiv_symm_apply (r : R) :
    (zeroEquiv R M).symm r = r • (⨂ₛ[R] i : Fin 0, isEmptyElim i) :=
  toSymmetricAlgebra_injective 0 <| by
    rw [toSymmetricAlgebra_zeroEquiv_symm, map_smul, toSymmetricAlgebra_tprod,
      Finset.univ_eq_empty, Finset.prod_empty, Algebra.algebraMap_eq_smul_one]

/-- Every pure symmetric tensor in degree `0` maps under `zeroEquiv` to `1 : R`. -/
@[simp, grind =]
theorem zeroEquiv_tprod (u : Fin 0 → M) : zeroEquiv R M (⨂ₛ[R] i, u i) = 1 := by
  apply (zeroEquiv R M).symm.injective
  rw [LinearEquiv.symm_apply_apply, zeroEquiv_symm_apply, one_smul]
  exact congrArg (⨂ₛ[R] i, · i) (Subsingleton.elim u isEmptyElim)

/-- The degree-zero equivalence `zeroEquiv` is invariant under every `f : M →ₗ[R] N`. -/
@[simp]
theorem zeroEquiv_map (f : M →ₗ[R] N) (x : SymmetricPower R (Fin 0) M) :
    zeroEquiv R N (map f x) = zeroEquiv R M x := by
  obtain ⟨r, rfl⟩ := (zeroEquiv R M).symm.surjective x
  simp [zeroEquiv_symm_apply]

variable (R M) in
/-- Canonical `R`-linear isomorphism `Sym[R]^1 M ≃ₗ[R] M` identifying the first symmetric power of
`M` with `M`. -/
noncomputable def oneEquiv : Sym[R]^1 M ≃ₗ[R] M :=
  (equivHomogeneous (R := R) (M := M) 1).trans (homogeneousSubmoduleOneEquiv R M)

variable (R M) in
/-- Defining formula for `SymmetricPower.oneEquiv` via `homogeneousSubmoduleOneEquiv`. -/
theorem oneEquiv_def : oneEquiv R M =
    (equivHomogeneous (R := R) (M := M) 1).trans (homogeneousSubmoduleOneEquiv R M) := by rfl

/-- Embedding `(oneEquiv R M).symm m` into `SymmetricAlgebra R M` gives the generator `ι R M m`. -/
theorem toSymmetricAlgebra_oneEquiv_symm (m : M) :
    toSymmetricAlgebra R M 1 ((oneEquiv R M).symm m) = SymmetricAlgebra.ι R M m := by
  simp only [oneEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    toSymmetricAlgebra_equivHomogeneous_symm, coe_homogeneousSubmoduleOneEquiv_symm_apply]

/-- The inverse of `oneEquiv` sends `m : M` to the singleton pure tensor `⨂ₛ (_ : Fin 1), m`. -/
@[simp, grind =]
theorem oneEquiv_symm_apply (m : M) : (oneEquiv R M).symm m = ⨂ₛ[R] (_ : Fin 1), m :=
  toSymmetricAlgebra_injective 1 (by simp [toSymmetricAlgebra_oneEquiv_symm])

/-- On a degree-one pure symmetric tensor, `oneEquiv` evaluates at `0 : Fin 1`. -/
@[simp, grind =]
theorem oneEquiv_tprod (u : Fin 1 → M) : oneEquiv R M (⨂ₛ[R] i, u i) = u 0 := by
  apply (oneEquiv R M).symm.injective
  rw [LinearEquiv.symm_apply_apply, oneEquiv_symm_apply]
  exact congrArg (⨂ₛ[R] i, · i) (funext fun i ↦ congrArg u (Fin.eq_zero i))

/-- The degree-one identification `oneEquiv` intertwines `SymmetricPower.map f` with `f`. -/
@[simp]
theorem oneEquiv_map (f : M →ₗ[R] N) (x : SymmetricPower R (Fin 1) M) :
    oneEquiv R N (map f x) = f (oneEquiv R M x) := by
  obtain ⟨m, rfl⟩ := (oneEquiv R M).symm.surjective x
  simp [oneEquiv_symm_apply]

end CastAndLowDegree

/-! ### Graded multiplication and tensor lift -/

section Mul

variable {R : Type} {M : Type v} {N : Type w}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private theorem mul_mem_homogeneousSubmodule (m n : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    toSymmetricAlgebra R M m x * toSymmetricAlgebra R M n y ∈ homogeneousSubmodule R M (m + n) :=
  SetLike.mul_mem_graded (toSymmetricAlgebra_mem_homogeneousSubmodule R M m x)
    (toSymmetricAlgebra_mem_homogeneousSubmodule R M n y)

variable (R M) in
/-- Bilinear graded multiplication `Sym[R]^m M →ₗ[R] Sym[R]^n M →ₗ[R] Sym[R]^(m + n) M`
transporting multiplication in `SymmetricAlgebra R M` across `equivHomogeneous` and acting on pure
symmetric tensors by tuple concatenation `Fin.append`. -/
noncomputable def mul (m n : ℕ) : Sym[R]^m M →ₗ[R] Sym[R]^n M →ₗ[R] Sym[R]^(m + n) M where
  toFun x :=
    { toFun := fun y ↦ (equivHomogeneous (R := R) (M := M) (m + n)).symm
        ⟨toSymmetricAlgebra R M m x * toSymmetricAlgebra R M n y,
          mul_mem_homogeneousSubmodule m n x y⟩
      map_add' := fun y₁ y₂ ↦ toSymmetricAlgebra_injective (m + n) (by simp [mul_add])
      map_smul' := fun r y ↦ toSymmetricAlgebra_injective (m + n) (by simp) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ toSymmetricAlgebra_injective (m + n) (by simp [add_mul])
  map_smul' r x := LinearMap.ext fun y ↦ toSymmetricAlgebra_injective (m + n) (by simp)

variable (R M) in
/-- Defining formula for `SymmetricPower.mul` via `equivHomogeneous`. -/
theorem mul_def (m n : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    mul R M m n x y = (equivHomogeneous (R := R) (M := M) (m + n)).symm
      ⟨toSymmetricAlgebra R M m x * toSymmetricAlgebra R M n y,
        SetLike.mul_mem_graded (toSymmetricAlgebra_mem_homogeneousSubmodule R M m x)
          (toSymmetricAlgebra_mem_homogeneousSubmodule R M n y)⟩ := by rfl

/-- Graded multiplication intertwines with multiplication in `SymmetricAlgebra R M`. -/
@[simp, grind =]
theorem toSymmetricAlgebra_mul (m n : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    toSymmetricAlgebra R M (m + n) (mul R M m n x y) =
      toSymmetricAlgebra R M m x * toSymmetricAlgebra R M n y :=
  toSymmetricAlgebra_equivHomogeneous_symm (m + n) _

/-- Multiplying two pure symmetric tensors concatenates their factor tuples via `Fin.append`. -/
@[simp, grind =]
theorem mul_tprod_tprod (m n : ℕ) (u : Fin m → M) (v : Fin n → M) :
    mul R M m n (⨂ₛ[R] i, u i) (⨂ₛ[R] j, v j) = ⨂ₛ[R] k, Fin.append u v k :=
  toSymmetricAlgebra_injective (m + n) (by simp [Fin.prod_univ_add])

variable (R M) in
/-- Linear tensor-product lift `Sym[R]^m M ⊗[R] Sym[R]^n M →ₗ[R] Sym[R]^(m + n) M` of `mul`. -/
noncomputable def mulTensor (m n : ℕ) : Sym[R]^m M ⊗[R] Sym[R]^n M →ₗ[R] Sym[R]^(m + n) M :=
  TensorProduct.lift (mul R M m n)

variable (R M) in
/-- Defining formula for `SymmetricPower.mulTensor` via `TensorProduct.lift`. -/
theorem mulTensor_def (m n : ℕ) : mulTensor R M m n = TensorProduct.lift (mul R M m n) := by rfl

/-- Evaluating `mulTensor` on a pure tensor applies `SymmetricPower.mul`. -/
@[simp, grind =]
theorem mulTensor_tmul (m n : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    mulTensor R M m n (x ⊗ₜ[R] y) = mul R M m n x y :=
  TensorProduct.lift.tmul x y

/-- The linearized graded multiplication `mulTensor R M m n` is surjective for all `m, n : ℕ`. -/
theorem mulTensor_surjective (m n : ℕ) : Function.Surjective (mulTensor R M m n) := by
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← span_tprod_eq_top R (Fin (m + n)) M,
    Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  refine ⟨(⨂ₛ[R] i, w (Fin.castAdd n i)) ⊗ₜ[R] (⨂ₛ[R] j, w (Fin.natAdd m j)), ?_⟩
  simpa only [mulTensor_tmul, mul_tprod_tprod] using
    congrArg (fun f : Fin (m + n) → M ↦ ⨂ₛ[R] k, f k) (Fin.append_castAdd_natAdd (f := w))

/-- Left scalar-unit law: multiplying `(zeroEquiv R M).symm r` on the left scales by `r`. -/
theorem mul_zeroEquiv_symm_left (n : ℕ) (r : R) (x : Sym[R]^n M) :
    cast R M (zero_add n) (mul R M 0 n ((zeroEquiv R M).symm r) x) = r • x :=
  toSymmetricAlgebra_injective n (by simp [Algebra.smul_def])

/-- Right scalar-unit law: multiplying `(zeroEquiv R M).symm r` on the right scales by `r`. -/
theorem mul_zeroEquiv_symm_right (m : ℕ) (x : Sym[R]^m M) (r : R) :
    cast R M (add_zero m) (mul R M m 0 x ((zeroEquiv R M).symm r)) = r • x :=
  toSymmetricAlgebra_injective m <| by
    rw [toSymmetricAlgebra_cast, toSymmetricAlgebra_mul, toSymmetricAlgebra_zeroEquiv_symm,
      map_smul, ← Algebra.commutes, Algebra.smul_def]

/-- Left unitality of `mul` with respect to the empty pure tensor up to `cast (zero_add n)`. -/
@[simp]
theorem one_mul (n : ℕ) (x : Sym[R]^n M) :
    cast R M (zero_add n) (mul R M 0 n (⨂ₛ[R] i : Fin 0, isEmptyElim i) x) = x := by
  simpa only [zeroEquiv_symm_apply, one_smul] using mul_zeroEquiv_symm_left n (1 : R) x

/-- Right unitality of `mul R M m 0` with respect to the empty pure tensor. -/
@[simp]
theorem mul_tprod_zero (m : ℕ) (x : Sym[R]^m M) :
    mul R M m 0 x (⨂ₛ[R] i : Fin 0, isEmptyElim i) = x :=
  toSymmetricAlgebra_injective (m + 0) (by rw [toSymmetricAlgebra_mul]; simp)

/-- Right unitality of `mul` with respect to the empty pure tensor up to `cast (add_zero m)`. -/
theorem mul_one (m : ℕ) (x : Sym[R]^m M) :
    cast R M (add_zero m) (mul R M m 0 x (⨂ₛ[R] i : Fin 0, isEmptyElim i)) = x := by
  simp

/-- Associativity of graded symmetric multiplication up to `cast (add_assoc m n p)`. -/
theorem mul_assoc (m n p : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) (z : Sym[R]^p M) :
    cast R M (add_assoc m n p) (mul R M (m + n) p (mul R M m n x y) z) =
      mul R M m (n + p) x (mul R M n p y z) :=
  toSymmetricAlgebra_injective (m + (n + p)) (by simp [_root_.mul_assoc])

/-- Commutativity of graded symmetric multiplication up to `cast (add_comm m n)`. -/
theorem mul_comm (m n : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    cast R M (add_comm m n) (mul R M m n x y) = mul R M n m y x :=
  toSymmetricAlgebra_injective (n + m) (by simp [_root_.mul_comm])

/-- Left multiplication by `(oneEquiv R M).symm m` agrees with `consMul R M k m` up to `cast`. -/
theorem mul_oneEquiv_symm_left (k : ℕ) (m : M) (x : Sym[R]^k M) :
    cast R M (add_comm 1 k) (mul R M 1 k ((oneEquiv R M).symm m) x) = consMul R M k m x :=
  toSymmetricAlgebra_injective (k + 1) (by simp)

/-- Naturality of graded multiplication `mul` under any `R`-linear map `f : M →ₗ[R] N`. -/
theorem map_mul (f : M →ₗ[R] N) (m n : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    map f (mul R M m n x y) = mul R N m n (map f x) (map f y) :=
  toSymmetricAlgebra_injective (m + n) (by simp)

/-- Naturality of `mulTensor` under any `R`-linear map `f : M →ₗ[R] N`. -/
theorem map_mulTensor (f : M →ₗ[R] N) (m n : ℕ) (z : Sym[R]^m M ⊗[R] Sym[R]^n M) :
    map f (mulTensor R M m n z) = mulTensor R N m n (TensorProduct.map (map f) (map f) z) := by
  suffices map f ∘ₗ mulTensor R M m n = mulTensor R N m n ∘ₗ TensorProduct.map (map f) (map f) from
    LinearMap.congr_fun this z
  refine TensorProduct.ext' fun x y ↦ ?_
  simp only [LinearMap.comp_apply, mulTensor_tmul, TensorProduct.map_tmul, map_mul]

end Mul

/-! ### External graded commutative algebra structure and `directSumAlgEquiv` -/

section GradedAlgebra

variable {R : Type} {M : Type v} {N : Type w}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private theorem gradedMonoid_eq_of_toSymmetricAlgebra_eq {i j : ℕ}
    {a : Sym[R]^i M} {b : Sym[R]^j M} (h1 : i = j)
    (h2 : toSymmetricAlgebra R M i a = toSymmetricAlgebra R M j b) :
    GradedMonoid.mk (A := fun k ↦ Sym[R]^k M) i a =
      GradedMonoid.mk (A := fun k ↦ Sym[R]^k M) j b := by
  subst h1
  exact congrArg (GradedMonoid.mk (A := fun k ↦ Sym[R]^k M) i) (toSymmetricAlgebra_injective i h2)

/-- The degree-zero unit of `fun n ↦ Sym[R]^n M` is the empty pure symmetric tensor. -/
noncomputable instance instGOne : GradedMonoid.GOne (fun n ↦ Sym[R]^n M) where
  one := ⨂ₛ[R] i : Fin 0, isEmptyElim i

/-- Homogeneous multiplication on `fun n ↦ Sym[R]^n M` is given by `SymmetricPower.mul`. -/
noncomputable instance instGMul : GradedMonoid.GMul (fun n ↦ Sym[R]^n M) where
  mul {m n} x y := mul R M m n x y

/-- The graded unit in degree `0` maps to `1` in `SymmetricAlgebra R M`. -/
@[simp]
theorem toSymmetricAlgebra_gOne :
    toSymmetricAlgebra R M 0 (GradedMonoid.GOne.one (A := fun n ↦ Sym[R]^n M)) = 1 := by
  change toSymmetricAlgebra R M 0 (⨂ₛ[R] i : Fin 0, isEmptyElim i) = 1; simp

/-- Graded multiplication `GMul.mul` maps to multiplication in `SymmetricAlgebra R M`. -/
@[simp]
theorem toSymmetricAlgebra_gMul (m n : ℕ) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    toSymmetricAlgebra R M (m + n)
      (@GradedMonoid.GMul.mul ℕ (fun k ↦ Sym[R]^k M) _ _ m n x y) =
      toSymmetricAlgebra R M m x * toSymmetricAlgebra R M n y :=
  toSymmetricAlgebra_mul m n x y

/-- The symmetric powers `fun n ↦ Sym[R]^n M` form a graded semiring over any `CommSemiring R`. -/
noncomputable instance instGSemiring : DirectSum.GSemiring (fun n ↦ Sym[R]^n M) where
  mul_zero a := map_zero _
  zero_mul b := LinearMap.map_zero₂ _ b
  mul_add a b c := map_add _ b c
  add_mul a b c := LinearMap.map_add₂ _ a b c
  one_mul := by
    rintro ⟨n, a⟩
    refine gradedMonoid_eq_of_toSymmetricAlgebra_eq (zero_add n) ?_
    change toSymmetricAlgebra R M (0 + n)
      (mul R M 0 n (GradedMonoid.GOne.one (A := fun k ↦ Sym[R]^k M)) a) = _
    rw [toSymmetricAlgebra_mul, toSymmetricAlgebra_gOne, _root_.one_mul]
  mul_one := by
    rintro ⟨n, a⟩
    refine gradedMonoid_eq_of_toSymmetricAlgebra_eq (add_zero n) ?_
    change toSymmetricAlgebra R M (n + 0)
      (mul R M n 0 a (GradedMonoid.GOne.one (A := fun k ↦ Sym[R]^k M))) = _
    rw [toSymmetricAlgebra_mul, toSymmetricAlgebra_gOne, _root_.mul_one]
  mul_assoc := by
    rintro ⟨m, a⟩ ⟨n, b⟩ ⟨p, c⟩
    refine gradedMonoid_eq_of_toSymmetricAlgebra_eq (add_assoc m n p) ?_
    change toSymmetricAlgebra R M (m + n + p) (mul R M (m + n) p (mul R M m n a b) c) =
      toSymmetricAlgebra R M (m + (n + p)) (mul R M m (n + p) a (mul R M n p b c))
    simp only [toSymmetricAlgebra_mul, _root_.mul_assoc]
  natCast n := (zeroEquiv R M).symm (n : R)
  natCast_zero := by simp
  natCast_succ n := toSymmetricAlgebra_injective 0 <| by
    rw [map_add, toSymmetricAlgebra_zeroEquiv_symm, toSymmetricAlgebra_zeroEquiv_symm,
      toSymmetricAlgebra_gOne, Nat.cast_succ, map_add, map_one]

/-- The symmetric powers `fun n ↦ Sym[R]^n M` form a graded commutative semiring. -/
noncomputable instance instGCommSemiring : DirectSum.GCommSemiring (fun n ↦ Sym[R]^n M) where
  mul_comm := by
    rintro ⟨m, a⟩ ⟨n, b⟩
    refine gradedMonoid_eq_of_toSymmetricAlgebra_eq (add_comm m n) ?_
    change toSymmetricAlgebra R M (m + n) (mul R M m n a b) =
      toSymmetricAlgebra R M (n + m) (mul R M n m b a)
    simp only [toSymmetricAlgebra_mul, _root_.mul_comm]

/-- The symmetric powers `fun n ↦ Sym[R]^n M` form a graded `R`-algebra, endowing
`⨁ n, Sym[R]^n M` with a commutative `R`-algebra structure. -/
noncomputable instance instGAlgebra : DirectSum.GAlgebra R (fun n ↦ Sym[R]^n M) where
  toFun := (zeroEquiv R M).symm.toLinearMap.toAddMonoidHom
  map_one := by change (zeroEquiv R M).symm 1 = _; rw [zeroEquiv_symm_apply, one_smul]; rfl
  map_mul r s := by
    refine gradedMonoid_eq_of_toSymmetricAlgebra_eq (zero_add 0).symm ?_
    change toSymmetricAlgebra R M 0 ((zeroEquiv R M).symm (r * s)) =
      toSymmetricAlgebra R M (0 + 0) (mul R M 0 0 ((zeroEquiv R M).symm r) ((zeroEquiv R M).symm s))
    rw [toSymmetricAlgebra_mul, toSymmetricAlgebra_zeroEquiv_symm,
      toSymmetricAlgebra_zeroEquiv_symm, toSymmetricAlgebra_zeroEquiv_symm, _root_.map_mul]
  commutes := by
    rintro r ⟨n, x⟩
    refine gradedMonoid_eq_of_toSymmetricAlgebra_eq ((zero_add n).trans (add_zero n).symm) ?_
    change toSymmetricAlgebra R M (0 + n) (mul R M 0 n ((zeroEquiv R M).symm r) x) =
      toSymmetricAlgebra R M (n + 0) (mul R M n 0 x ((zeroEquiv R M).symm r))
    rw [toSymmetricAlgebra_mul, toSymmetricAlgebra_mul, toSymmetricAlgebra_zeroEquiv_symm,
      Algebra.commutes]
  smul_def := by
    rintro r ⟨n, x⟩
    refine gradedMonoid_eq_of_toSymmetricAlgebra_eq (zero_add n).symm ?_
    change toSymmetricAlgebra R M n (r • x) =
      toSymmetricAlgebra R M (0 + n) (mul R M 0 n ((zeroEquiv R M).symm r) x)
    rw [toSymmetricAlgebra_mul, toSymmetricAlgebra_zeroEquiv_symm, map_smul, Algebra.smul_def]

private noncomputable def toSymmetricAlgebraAlgHom :
    (⨁ n, Sym[R]^n M) →ₐ[R] SymmetricAlgebra R M :=
  DirectSum.toAlgebra R (fun n ↦ Sym[R]^n M) (toSymmetricAlgebra R M)
    toSymmetricAlgebra_gOne (fun a b ↦ toSymmetricAlgebra_gMul _ _ a b)

@[simp]
private theorem toSymmetricAlgebraAlgHom_of (n : ℕ) (x : Sym[R]^n M) :
    toSymmetricAlgebraAlgHom (DirectSum.of (fun k ↦ Sym[R]^k M) n x) =
      toSymmetricAlgebra R M n x :=
  DirectSum.toSemiring_of (fun k ↦ (toSymmetricAlgebra R M k).toAddMonoidHom)
    toSymmetricAlgebra_gOne (fun a b ↦ toSymmetricAlgebra_gMul _ _ a b) n x

variable (R M) in
/-- Canonical `R`-algebra isomorphism `(⨁ n, Sym[R]^n M) ≃ₐ[R] SymmetricAlgebra R M` assembling
`TauCeti.SymmetricPower.toSymmetricAlgebra` across all degrees `n : ℕ`, with inverse sending each
generator `SymmetricAlgebra.ι R M m` to `(oneEquiv R M).symm m` in degree `1`. -/
noncomputable def directSumAlgEquiv : (⨁ n, Sym[R]^n M) ≃ₐ[R] SymmetricAlgebra R M :=
  AlgEquiv.ofAlgHom toSymmetricAlgebraAlgHom
    (SymmetricAlgebra.lift
      (DirectSum.lof R ℕ (fun n ↦ Sym[R]^n M) 1 ∘ₗ (oneEquiv R M).symm.toLinearMap))
    (by apply SymmetricAlgebra.algHom_ext; ext m; simp [DirectSum.lof_eq_of])
    (by
      refine DirectSum.algHom_ext' R (fun n ↦ Sym[R]^n M) fun n ↦ SymmetricPower.ext fun u ↦ ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        DirectSum.lof_eq_of, toSymmetricAlgebraAlgHom_of, toSymmetricAlgebra_tprod, map_prod,
        SymmetricAlgebra.lift_ι_apply, LinearEquiv.coe_toLinearMap, AlgHom.id_apply]
      induction n with
      | zero =>
        rw [Finset.univ_eq_empty, Finset.prod_empty, DirectSum.one_def]
        exact congrArg (DirectSum.of _ 0)
          (congrArg (⨂ₛ[R] i, · i) (Subsingleton.elim isEmptyElim u))
      | succ n ih =>
        rw [Fin.prod_univ_castSucc, ih, oneEquiv_symm_apply, DirectSum.of_mul_of]
        refine DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_eq_of_toSymmetricAlgebra_eq rfl ?_)
        rw [toSymmetricAlgebra_gMul, toSymmetricAlgebra_tprod, toSymmetricAlgebra_tprod,
          toSymmetricAlgebra_tprod, Finset.prod_const, Finset.card_fin, pow_one,
          ← Fin.prod_univ_castSucc (fun i ↦ SymmetricAlgebra.ι R M (u i))])

variable (R M) in
/-- Defining formula for `SymmetricPower.directSumAlgEquiv` via `DirectSum.toAlgebra`. -/
theorem directSumAlgEquiv_def : (directSumAlgEquiv R M).toAlgHom =
    DirectSum.toAlgebra R (fun n ↦ Sym[R]^n M) (toSymmetricAlgebra R M)
      toSymmetricAlgebra_gOne (fun a b ↦ toSymmetricAlgebra_gMul _ _ a b) := by rfl

/-- On the degree-`n` summand, `directSumAlgEquiv` agrees with `toSymmetricAlgebra R M n`. -/
@[simp, grind =]
theorem directSumAlgEquiv_of (n : ℕ) (x : Sym[R]^n M) :
    directSumAlgEquiv R M (DirectSum.of (fun k ↦ Sym[R]^k M) n x) =
      toSymmetricAlgebra R M n x :=
  toSymmetricAlgebraAlgHom_of n x

/-- On `DirectSum.lof`, `directSumAlgEquiv` agrees with `toSymmetricAlgebra R M n`. -/
@[simp, grind =]
theorem directSumAlgEquiv_lof (n : ℕ) (x : Sym[R]^n M) :
    directSumAlgEquiv R M (DirectSum.lof R ℕ (fun k ↦ Sym[R]^k M) n x) =
      toSymmetricAlgebra R M n x :=
  toSymmetricAlgebraAlgHom_of n x

/-- The inverse of `directSumAlgEquiv` sends `SymmetricAlgebra.ι R M m` to `(oneEquiv R M).symm m`
in degree `1`. -/
@[simp, grind =]
theorem directSumAlgEquiv_symm_ι (m : M) :
    (directSumAlgEquiv R M).symm (SymmetricAlgebra.ι R M m) =
      DirectSum.of (fun k ↦ Sym[R]^k M) 1 ((oneEquiv R M).symm m) :=
  (directSumAlgEquiv R M).injective (by simp)

/-- The inverse of `directSumAlgEquiv` recovers any degree-`n` symmetric tensor from its image. -/
@[simp]
theorem directSumAlgEquiv_symm_toSymmetricAlgebra (n : ℕ) (x : Sym[R]^n M) :
    (directSumAlgEquiv R M).symm (toSymmetricAlgebra R M n x) =
      DirectSum.of (fun k ↦ Sym[R]^k M) n x :=
  (directSumAlgEquiv R M).injective (by simp)

/-- Naturality of `directSumAlgEquiv` with respect to any `R`-linear map `f : M →ₗ[R] N`. -/
theorem directSumAlgEquiv_map (f : M →ₗ[R] N) (z : ⨁ n, Sym[R]^n M) :
    directSumAlgEquiv R N (DirectSum.lmap (fun n ↦ map (ι := Fin n) f) z) =
      SymmetricAlgebra.map R f (directSumAlgEquiv R M z) := by
  suffices (directSumAlgEquiv R N).toLinearMap ∘ₗ DirectSum.lmap (fun n ↦ map (ι := Fin n) f) =
      (SymmetricAlgebra.map R f).toLinearMap ∘ₗ (directSumAlgEquiv R M).toLinearMap from
    LinearMap.congr_fun this z
  refine DirectSum.linearMap_ext R fun n ↦ ?_
  ext u; simp [map_prod]

/-- Naturality of `(directSumAlgEquiv R M).symm` under any `R`-linear map `f : M →ₗ[R] N`. -/
theorem directSumAlgEquiv_symm_map (f : M →ₗ[R] N) (p : SymmetricAlgebra R M) :
    (directSumAlgEquiv R N).symm (SymmetricAlgebra.map R f p) =
      DirectSum.lmap (fun n ↦ map (ι := Fin n) f) ((directSumAlgEquiv R M).symm p) :=
  (directSumAlgEquiv R N).injective <| by
    rw [AlgEquiv.apply_symm_apply, directSumAlgEquiv_map, AlgEquiv.apply_symm_apply]

end GradedAlgebra

section GradedRing

variable {R : Type} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, `fun n ↦ Sym[R]^n M` forms a graded ring. -/
noncomputable instance instGRing : DirectSum.GRing (fun n ↦ Sym[R]^n M) where
  intCast z := (zeroEquiv R M).symm (z : R)
  intCast_ofNat n := by
    change (zeroEquiv R M).symm ((n : ℤ) : R) = (zeroEquiv R M).symm (n : R)
    rw [Int.cast_natCast]
  intCast_negSucc_ofNat n := by
    change (zeroEquiv R M).symm (Int.negSucc n : R) = -(zeroEquiv R M).symm ((n + 1 : ℕ) : R)
    rw [Int.cast_negSucc, map_neg]

/-- Over a commutative ring `R`, `fun n ↦ Sym[R]^n M` forms a graded commutative ring, endowing
`⨁ n, Sym[R]^n M` with a canonical `CommRing` structure. -/
noncomputable instance instGCommRing : DirectSum.GCommRing (fun n ↦ Sym[R]^n M) where
  mul_comm := DirectSum.GCommSemiring.mul_comm

end GradedRing

/-! ### Scalar extension of symmetric tensor powers -/

section BaseChange

variable (R S : Type) (M : Type v) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M]

/-- Canonical `S`-linear base-change isomorphism `Sym[S]^n (S ⊗[R] M) ≃ₗ[S] S ⊗[R] Sym[R]^n M`
for any commutative `R`-algebra `S` and `R`-module `M`, with no flatness or freeness hypotheses. -/
noncomputable def equivBaseChange (n : ℕ) :
    Sym[S]^n (S ⊗[R] M) ≃ₗ[S] S ⊗[R] Sym[R]^n M :=
  (equivHomogeneous (R := S) (M := S ⊗[R] M) n).trans <|
    (homogeneousSubmoduleEquivBaseChange (R := R) (S := S) (M := M) n).trans
      ((equivHomogeneous (R := R) (M := M) n).symm.baseChange R S _ _)

/-- Defining formula for `equivBaseChange` via `homogeneousSubmoduleEquivBaseChange`. -/
theorem equivBaseChange_def (n : ℕ) : equivBaseChange R S M n =
    (equivHomogeneous (R := S) (M := S ⊗[R] M) n).trans
      ((homogeneousSubmoduleEquivBaseChange (R := R) (S := S) (M := M) n).trans
        ((equivHomogeneous (R := R) (M := M) n).symm.baseChange R S _ _)) := by rfl

private theorem toSymmetricAlgebra_eq_subtype_comp_equivHomogeneous (n : ℕ) :
    toSymmetricAlgebra R M n =
      (homogeneousSubmodule R M n).subtype.comp
        (equivHomogeneous (R := R) (M := M) n).toLinearMap :=
  LinearMap.ext fun x ↦ (coe_equivHomogeneous_apply n x).symm

private theorem baseChange_toSymmetricAlgebra_injective (n : ℕ) :
    Function.Injective ((toSymmetricAlgebra R M n).baseChange S) := by
  rw [toSymmetricAlgebra_eq_subtype_comp_equivHomogeneous R M n,
    LinearMap.baseChange_comp, LinearMap.coe_comp]
  exact (homogeneousSubmodule_baseChange_subtype_injective (R := R) (S := S) (M := M) n).comp
    ((equivHomogeneous (R := R) (M := M) n).baseChange R S _ _).injective

private theorem baseChange_toSymmetricAlgebra_equivBaseChange (n : ℕ)
    (x : SymmetricPower S (Fin n) (S ⊗[R] M)) :
    (toSymmetricAlgebra R M n).baseChange S (equivBaseChange R S M n x) =
      (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S)).symm
        (toSymmetricAlgebra S (S ⊗[R] M) n x) := by
  rw [toSymmetricAlgebra_eq_subtype_comp_equivHomogeneous R M n,
    LinearMap.baseChange_comp, LinearMap.comp_apply]
  have h1 : ((equivHomogeneous (R := R) (M := M) n).toLinearMap.baseChange S)
      (equivBaseChange R S M n x) =
      homogeneousSubmoduleEquivBaseChange n (equivHomogeneous n x) := by
    change ((equivHomogeneous (R := R) (M := M) n).baseChange R S _ _)
      (((equivHomogeneous (R := R) (M := M) n).symm.baseChange R S _ _) _) = _
    rw [LinearEquiv.baseChange_symm, LinearEquiv.apply_symm_apply]; rfl
  rw [h1, subtype_baseChange_homogeneousSubmoduleEquivBaseChange, coe_equivHomogeneous_apply]

variable {R S M}

/-- On a pure symmetric tensor of pure scalar extensions `s_i ⊗ m_i`, `equivBaseChange` extracts
`∏ i, s_i` into the scalar tensor factor. -/
@[simp]
theorem equivBaseChange_tprod_tmul (n : ℕ) (s : Fin n → S) (m : Fin n → M) :
    equivBaseChange R S M n (⨂ₛ[S] i, (s i ⊗ₜ[R] m i)) = (∏ i, s i) ⊗ₜ[R] (⨂ₛ[R] i, m i) := by
  apply baseChange_toSymmetricAlgebra_injective R S M n
  rw [baseChange_toSymmetricAlgebra_equivBaseChange, toSymmetricAlgebra_tprod,
    map_prod, LinearMap.baseChange_tmul, toSymmetricAlgebra_tprod]
  simp only [SymmetricAlgebra.scalarTensorBialgEquiv_symm_ι_tmul, Algebra.TensorProduct.prod_tmul]

/-- On `s ⊗ (⨂ₛ i, m_i)`, `(equivBaseChange R S M n).symm` scales `⨂ₛ i, (1 ⊗ m_i)` by `s`. -/
@[simp, grind =]
theorem equivBaseChange_symm_tmul_tprod (n : ℕ) (s : S) (m : Fin n → M) :
    (equivBaseChange R S M n).symm (s ⊗ₜ[R] (⨂ₛ[R] i, m i)) = s • (⨂ₛ[S] i, (1 ⊗ₜ[R] m i)) := by
  apply (equivBaseChange R S M n).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, equivBaseChange_tprod_tmul]
  simp [TensorProduct.smul_tmul']

/-- Naturality of `equivBaseChange` with respect to any `R`-linear map `f : M →ₗ[R] N`. -/
@[simp]
theorem equivBaseChange_map {N : Type w} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) (x : SymmetricPower S (Fin n) (S ⊗[R] M)) :
    equivBaseChange R S N n (map (f.baseChange S) x) =
      (map f).baseChange S (equivBaseChange R S M n x) := by
  apply baseChange_toSymmetricAlgebra_injective R S N n
  have hmap : (toSymmetricAlgebra R N n).comp (map f) =
      (SymmetricAlgebra.map R f).toLinearMap.comp (toSymmetricAlgebra R M n) :=
    LinearMap.ext (toSymmetricAlgebra_map n f)
  rw [baseChange_toSymmetricAlgebra_equivBaseChange, toSymmetricAlgebra_map, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, hmap, LinearMap.baseChange_comp, LinearMap.comp_apply,
    baseChange_toSymmetricAlgebra_equivBaseChange]
  apply (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := N)).toAlgEquiv.injective
  rw [BialgEquiv.coe_toAlgEquiv, BialgEquiv.apply_symm_apply]
  have hnat := AlgHom.congr_fun (LinearMap.scalarTensorBialgEquiv_comp_map (S := S) f)
    ((SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S)).symm
      (toSymmetricAlgebra S (S ⊗[R] M) n x))
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    BialgEquiv.coe_toAlgEquiv, BialgEquiv.apply_symm_apply] at hnat
  rw [← hnat]
  have hbc : ((SymmetricAlgebra.map R f).toLinearMap).baseChange S =
      (Algebra.TensorProduct.map (AlgHom.id S S) (SymmetricAlgebra.map R f)).toLinearMap := by
    ext m; simp
  exact congrArg (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := N))
    (LinearMap.congr_fun hbc.symm _)

/-- Compatibility of `(equivBaseChange R S M _).symm` with `mul` on pure scalar extensions. -/
theorem equivBaseChange_symm_mul (m n : ℕ) (s₁ s₂ : S) (x : Sym[R]^m M) (y : Sym[R]^n M) :
    mul S (S ⊗[R] M) m n ((equivBaseChange R S M m).symm (s₁ ⊗ₜ[R] x))
        ((equivBaseChange R S M n).symm (s₂ ⊗ₜ[R] y)) =
      (equivBaseChange R S M (m + n)).symm ((s₁ * s₂) ⊗ₜ[R] mul R M m n x y) := by
  apply (equivBaseChange R S M (m + n)).injective
  apply baseChange_toSymmetricAlgebra_injective R S M (m + n)
  rw [LinearEquiv.apply_symm_apply, baseChange_toSymmetricAlgebra_equivBaseChange,
    toSymmetricAlgebra_mul, _root_.map_mul, LinearMap.baseChange_tmul, toSymmetricAlgebra_mul,
    ← baseChange_toSymmetricAlgebra_equivBaseChange, LinearEquiv.apply_symm_apply,
    ← baseChange_toSymmetricAlgebra_equivBaseChange, LinearEquiv.apply_symm_apply,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Compatibility of `equivBaseChange` with graded multiplication `mul` and `mulTensor`. -/
theorem equivBaseChange_mul (m n : ℕ)
    (x : SymmetricPower S (Fin m) (S ⊗[R] M)) (y : SymmetricPower S (Fin n) (S ⊗[R] M)) :
    equivBaseChange R S M (m + n) (mul S (S ⊗[R] M) m n x y) =
      (mulTensor R M m n).baseChange S
        ((TensorProduct.AlgebraTensorModule.congr
            (TensorProduct.AlgebraTensorModule.rid S S S)
            (LinearEquiv.refl R (Sym[R]^m M ⊗[R] Sym[R]^n M)))
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R S S
            S (Sym[R]^m M) S (Sym[R]^n M)
            (equivBaseChange R S M m x ⊗ₜ[S] equivBaseChange R S M n y))) := by
  apply baseChange_toSymmetricAlgebra_injective R S M (m + n)
  rw [baseChange_toSymmetricAlgebra_equivBaseChange, toSymmetricAlgebra_mul, _root_.map_mul,
    ← baseChange_toSymmetricAlgebra_equivBaseChange,
    ← baseChange_toSymmetricAlgebra_equivBaseChange]
  set u := equivBaseChange R S M m x
  set v := equivBaseChange R S M n y
  clear_value u v; clear x y
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ hu₁ hu₂ =>
    rw [TensorProduct.add_tmul, map_add, add_mul, map_add, map_add, map_add, map_add, hu₁, hu₂]
  | tmul s₁ a =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ hv₁ hv₂ =>
      rw [TensorProduct.tmul_add, map_add, mul_add, map_add, map_add, map_add, map_add, hv₁, hv₂]
    | tmul s₂ b =>
      simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        TensorProduct.AlgebraTensorModule.congr_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
        LinearEquiv.refl_apply, mulTensor_tmul, toSymmetricAlgebra_mul, smul_eq_mul,
        _root_.mul_comm s₂ s₁]

end BaseChange

/-! ### Binomial direct-sum and product decomposition of `Sym[R]^n (M × N)` -/

section Prod

variable {R : Type} {M : Type v} {N : Type w}
  [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

variable (R M N) in
/-- Bigraded multiplication map `Sym[R]^p M ⊗[R] Sym[R]^q N →ₗ[R] Sym[R]^n (M × N)` (`p + q = n`),
multiplying the `inl` and `inr` images inside `Sym[R]^n (M × N)`. -/
noncomputable def prodMulTensor (p q n : ℕ) (h : p + q = n) :
    Sym[R]^p M ⊗[R] Sym[R]^q N →ₗ[R] Sym[R]^n (M × N) :=
  (cast R (M × N) h).toLinearMap ∘ₗ TensorProduct.lift
    ((mul R (M × N) p q).compl₁₂ (map (LinearMap.inl R M N)) (map (LinearMap.inr R M N)))

variable (R M N) in
/-- Defining formula for `SymmetricPower.prodMulTensor` via `cast` and `mul`. -/
theorem prodMulTensor_def (p q n : ℕ) (h : p + q = n) :
    prodMulTensor R M N p q n h = (cast R (M × N) h).toLinearMap ∘ₗ TensorProduct.lift
      ((mul R (M × N) p q).compl₁₂ (map (LinearMap.inl R M N)) (map (LinearMap.inr R M N))) := by
  rfl

/-- Evaluating `prodMulTensor` on a pure tensor multiplies the `inl` and `inr` images and casts. -/
@[simp, grind =]
theorem prodMulTensor_tmul (p q n : ℕ) (h : p + q = n) (x : Sym[R]^p M) (y : Sym[R]^q N) :
    prodMulTensor R M N p q n h (x ⊗ₜ[R] y) = cast R (M × N) h
      (mul R (M × N) p q (map (LinearMap.inl R M N) x) (map (LinearMap.inr R M N) y)) := by rfl

/-- Under `toSymmetricAlgebra`, `prodMulTensor` multiplies the `inl` and `inr` images. -/
theorem toSymmetricAlgebra_prodMulTensor_tmul (p q n : ℕ) (h : p + q = n)
    (x : Sym[R]^p M) (y : Sym[R]^q N) :
    toSymmetricAlgebra R (M × N) n (prodMulTensor R M N p q n h (x ⊗ₜ[R] y)) =
      SymmetricAlgebra.map R (LinearMap.inl R M N) (toSymmetricAlgebra R M p x) *
        SymmetricAlgebra.map R (LinearMap.inr R M N) (toSymmetricAlgebra R N q y) := by
  simp

private noncomputable def symProj (X : Type*) [AddCommMonoid X] [Module R X] (k : ℕ) :
    SymmetricAlgebra R X →ₗ[R] Sym[R]^k X :=
  (equivHomogeneous (R := R) (M := X) k).symm.toLinearMap ∘ₗ
    DirectSum.component R ℕ (fun i ↦ homogeneousSubmodule R X i) k ∘ₗ
    (DirectSum.decomposeLinearEquiv (homogeneousSubmodule R X)).toLinearMap

private theorem symProj_of_mem {X : Type*} [AddCommMonoid X] [Module R X] (k : ℕ)
    {a : SymmetricAlgebra R X} (ha : a ∈ homogeneousSubmodule R X k) :
    toSymmetricAlgebra R X k (symProj X k a) = a := by
  change toSymmetricAlgebra R X k ((equivHomogeneous (R := R) (M := X) k).symm
    (DirectSum.decompose (homogeneousSubmodule R X) a k)) = a
  rw [toSymmetricAlgebra_equivHomogeneous_symm,
    DirectSum.decompose_of_mem_same (homogeneousSubmodule R X) ha]

private theorem symProj_toSymmetricAlgebra {X : Type*} [AddCommMonoid X] [Module R X]
    (k : ℕ) (x : Sym[R]^k X) :
    symProj X k (toSymmetricAlgebra R X k x) = x :=
  toSymmetricAlgebra_injective k
    (symProj_of_mem k (toSymmetricAlgebra_mem_homogeneousSubmodule R X k x))

private theorem symProj_of_mem_ne {X : Type*} [AddCommMonoid X] [Module R X] {j k : ℕ}
    {a : SymmetricAlgebra R X} (ha : a ∈ homogeneousSubmodule R X j) (hjk : j ≠ k) :
    symProj X k a = 0 := by
  change (equivHomogeneous (R := R) (M := X) k).symm
    (DirectSum.decompose (homogeneousSubmodule R X) a k) = 0
  rw [(Subtype.ext (DirectSum.decompose_of_mem_ne (homogeneousSubmodule R X) ha hjk) :
    DirectSum.decompose (homogeneousSubmodule R X) a k = 0), map_zero]

private theorem sum_toSymmetricAlgebra_prodMulTensor_symProj (n : ℕ)
    (y : SymmetricAlgebra R M ⊗[R] SymmetricAlgebra R N) :
    ∑ i : Fin (n + 1),
      toSymmetricAlgebra R (M × N) n (prodMulTensor R M N i (n - i) n (by omega)
        (TensorProduct.map (symProj M i) (symProj N (n - i)) y)) =
      toSymmetricAlgebra R (M × N) n
        (symProj (M × N) n ((SymmetricAlgebra.prodEquiv R M N).symm y)) := by
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ hy₁ hy₂ => simp only [map_add, Finset.sum_add_distrib, hy₁, hy₂]
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn (homogeneousSubmodule R M) with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [TensorProduct.add_tmul, map_add, Finset.sum_add_distrib, ha₁, ha₂]
    | @homogeneous p a =>
      induction b using DirectSum.Decomposition.inductionOn (homogeneousSubmodule R N) with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [TensorProduct.tmul_add, map_add, Finset.sum_add_distrib, hb₁, hb₂]
      | @homogeneous q b =>
        have hab : (SymmetricAlgebra.prodEquiv R M N).symm
            ((a : SymmetricAlgebra R M) ⊗ₜ[R] (b : SymmetricAlgebra R N)) ∈
            homogeneousSubmodule R (M × N) (p + q) := by
          rw [SymmetricAlgebra.prodEquiv_symm_tmul]
          exact SetLike.mul_mem_graded
            (by simpa using (SymmetricAlgebra.gradedMap R (LinearMap.inl R M N)).map_mem a.property)
            (by simpa using (SymmetricAlgebra.gradedMap R (LinearMap.inr R M N)).map_mem b.property)
        simp only [TensorProduct.map_tmul, toSymmetricAlgebra_prodMulTensor_tmul]
        by_cases hpq : p + q = n
        · subst hpq
          rw [symProj_of_mem (p + q) hab, SymmetricAlgebra.prodEquiv_symm_tmul,
            Finset.sum_eq_single ⟨p, by omega⟩]
          · dsimp only
            rw [Nat.add_sub_cancel_left, symProj_of_mem p a.property, symProj_of_mem q b.property]
          · intro i _ hi
            rw [symProj_of_mem_ne a.property (fun h ↦ hi (Fin.ext h.symm)), map_zero, map_zero,
              zero_mul]
          · simp
        · rw [symProj_of_mem_ne hab hpq, map_zero]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hp : p = i
          · rw [symProj_of_mem_ne b.property (by omega), map_zero, map_zero, mul_zero]
          · rw [symProj_of_mem_ne a.property hp, map_zero, map_zero, zero_mul]

variable (R M N) in
/-- Canonical binomial `R`-linear direct-sum decomposition
`Sym[R]^n (M × N) ≃ₗ[R] ⨁ i : Fin (n + 1), (Sym[R]^i M ⊗[R] Sym[R]^(n - i) N)`
whose inverse sums `prodMulTensor R M N i (n - i) n` over `i : Fin (n + 1)`. -/
noncomputable def prodDirectSumEquiv (n : ℕ) :
    Sym[R]^n (M × N) ≃ₗ[R] ⨁ i : Fin (n + 1), (Sym[R]^i M ⊗[R] Sym[R]^(n - i) N) :=
  LinearEquiv.ofLinearMap
    (∑ i : Fin (n + 1),
      DirectSum.lof R (Fin (n + 1)) (fun j ↦ Sym[R]^j M ⊗[R] Sym[R]^(n - j) N) i ∘ₗ
        TensorProduct.map (symProj M i) (symProj N (n - i)) ∘ₗ
        (SymmetricAlgebra.prodEquiv R M N).toLinearMap ∘ₗ toSymmetricAlgebra R (M × N) n)
    (DirectSum.toModule R (Fin (n + 1)) _ fun i ↦ prodMulTensor R M N i (n - i) n (by omega))
    (by
      refine DirectSum.linearMap_ext R fun i ↦ TensorProduct.ext' fun x y ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.sum_apply,
        AlgEquiv.toLinearMap_apply, toSymmetricAlgebra_prodMulTensor_tmul, LinearMap.id_apply]
      rw [← SymmetricAlgebra.prodEquiv_symm_tmul, AlgEquiv.apply_symm_apply,
        Finset.sum_eq_single i]
      · simp only [TensorProduct.map_tmul, symProj_toSymmetricAlgebra]
      · intro j _ hji
        simp only [TensorProduct.map_tmul,
          symProj_of_mem_ne (toSymmetricAlgebra_mem_homogeneousSubmodule R M i x)
              (Fin.val_ne_of_ne hji.symm),
          TensorProduct.zero_tmul, map_zero]
      · simp)
    (by
      refine LinearMap.ext fun w ↦ toSymmetricAlgebra_injective n ?_
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, DirectSum.toModule_lof,
        AlgEquiv.toLinearMap_apply, LinearMap.id_apply]
      rw [sum_toSymmetricAlgebra_prodMulTensor_symProj]
      simp only [AlgEquiv.symm_apply_apply, symProj_toSymmetricAlgebra])

variable (R M N) in
/-- Defining formula for `(prodDirectSumEquiv R M N n).symm` via `DirectSum.toModule`. -/
theorem prodDirectSumEquiv_def (n : ℕ) : (prodDirectSumEquiv R M N n).symm.toLinearMap =
    DirectSum.toModule R (Fin (n + 1)) _
      (fun i ↦ prodMulTensor R M N i (n - i) n (by omega)) := by rfl

/-- On each bidegree `(i, n - i)` summand, `(prodDirectSumEquiv R M N n).symm` applies
`prodMulTensor`. -/
@[simp, grind =]
theorem prodDirectSumEquiv_symm_of (n : ℕ) (i : Fin (n + 1))
    (z : Sym[R]^i M ⊗[R] SymmetricPower R (Fin (n - i)) N) :
    (prodDirectSumEquiv R M N n).symm
        (DirectSum.of (fun j : Fin (n + 1) ↦ Sym[R]^j M ⊗[R] Sym[R]^(n - j) N) i z) =
      prodMulTensor R M N i (n - i) n (by omega) z := by
  change DirectSum.toModule R (Fin (n + 1)) _
    (fun j ↦ prodMulTensor R M N j (n - j) n (by omega))
    (DirectSum.of (fun j : Fin (n + 1) ↦ Sym[R]^j M ⊗[R] Sym[R]^(n - j) N) i z) = _
  rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]

/-- `prodDirectSumEquiv` sends the image of `prodMulTensor` at `(i, n - i)` to `DirectSum.of`. -/
@[simp, grind =]
theorem prodDirectSumEquiv_prodMulTensor (n : ℕ) (i : Fin (n + 1))
    (z : Sym[R]^i M ⊗[R] SymmetricPower R (Fin (n - i)) N) :
    prodDirectSumEquiv R M N n (prodMulTensor R M N i (n - i) n (by omega) z) =
      DirectSum.of (fun j : Fin (n + 1) ↦ Sym[R]^j M ⊗[R] Sym[R]^(n - j) N) i z := by
  rw [← prodDirectSumEquiv_symm_of, LinearEquiv.apply_symm_apply]

variable (R M N) in
/-- Canonical binomial `R`-linear product decomposition
`Sym[R]^n (M × N) ≃ₗ[R] ∀ i : Fin (n + 1), (Sym[R]^i M ⊗[R] Sym[R]^(n - i) N)`. -/
noncomputable def prodEquiv (n : ℕ) :
    Sym[R]^n (M × N) ≃ₗ[R] ∀ i : Fin (n + 1), (Sym[R]^i M ⊗[R] Sym[R]^(n - i) N) :=
  (prodDirectSumEquiv R M N n).trans
    (DirectSum.linearEquivFunOnFintype R (Fin (n + 1)) (fun i ↦ Sym[R]^i M ⊗[R] Sym[R]^(n - i) N))

variable (R M N) in
/-- Defining formula for `prodEquiv` via `prodDirectSumEquiv` and `linearEquivFunOnFintype`. -/
theorem prodEquiv_def (n : ℕ) : prodEquiv R M N n =
    (prodDirectSumEquiv R M N n).trans (DirectSum.linearEquivFunOnFintype R (Fin (n + 1))
      (fun i ↦ Sym[R]^i M ⊗[R] Sym[R]^(n - i) N)) := by rfl

/-- `prodEquiv` sends the image of `prodMulTensor` at bidegree `(i, n - i)` to `Pi.single i z`. -/
@[simp, grind =]
theorem prodEquiv_prodMulTensor (n : ℕ) (i : Fin (n + 1))
    (z : Sym[R]^i M ⊗[R] SymmetricPower R (Fin (n - i)) N) :
    prodEquiv R M N n (prodMulTensor R M N i (n - i) n (by omega) z) = Pi.single i z := by
  simp only [prodEquiv, LinearEquiv.trans_apply, prodDirectSumEquiv_prodMulTensor,
    ← DirectSum.lof_eq_of R, DirectSum.linearEquivFunOnFintype_lof]

/-- Naturality of `prodMulTensor` under a product of `R`-linear maps `f.prodMap g`. -/
theorem map_prodMap_prodMulTensor {M' : Type x} {N' : Type y}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (p q n : ℕ) (h : p + q = n)
    (z : Sym[R]^p M ⊗[R] Sym[R]^q N) :
    map (f.prodMap g) (prodMulTensor R M N p q n h z) =
      prodMulTensor R M' N' p q n h (TensorProduct.map (map f) (map g) z) := by
  suffices map (f.prodMap g) ∘ₗ prodMulTensor R M N p q n h =
      prodMulTensor R M' N' p q n h ∘ₗ TensorProduct.map (map f) (map g) from
    LinearMap.congr_fun this z
  refine TensorProduct.ext' fun a b ↦ toSymmetricAlgebra_injective n ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, toSymmetricAlgebra_map,
    toSymmetricAlgebra_prodMulTensor_tmul, _root_.map_mul]
  have hinl : (f.prodMap g).comp (LinearMap.inl R M N) = (LinearMap.inl R M' N').comp f := by
    ext m <;> simp
  have hinr : (f.prodMap g).comp (LinearMap.inr R M N) = (LinearMap.inr R M' N').comp g := by
    ext y <;> simp
  rw [← AlgHom.comp_apply, SymmetricAlgebra.map_comp_map, hinl, ← SymmetricAlgebra.map_comp_map,
    AlgHom.comp_apply, ← AlgHom.comp_apply (SymmetricAlgebra.map R (f.prodMap g)),
    SymmetricAlgebra.map_comp_map, hinr, ← SymmetricAlgebra.map_comp_map, AlgHom.comp_apply]

/-- Naturality of `prodDirectSumEquiv` under a product of `R`-linear maps `f.prodMap g`. -/
theorem prodDirectSumEquiv_map_prodMap {M' : Type x} {N' : Type y}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (n : ℕ) (w : SymmetricPower R (Fin n) (M × N)) :
    prodDirectSumEquiv R M' N' n (map (f.prodMap g) w) =
      DirectSum.lmap (fun i : Fin (n + 1) ↦
        TensorProduct.map (map (ι := Fin i) f) (map (ι := Fin (n - i)) g))
        (prodDirectSumEquiv R M N n w) := by
  obtain ⟨s, rfl⟩ := (prodDirectSumEquiv R M N n).symm.surjective w
  suffices (prodDirectSumEquiv R M' N' n).toLinearMap ∘ₗ
      map (f.prodMap g) ∘ₗ (prodDirectSumEquiv R M N n).symm.toLinearMap =
      DirectSum.lmap (fun i : Fin (n + 1) ↦
        TensorProduct.map (map (ι := Fin i) f) (map (ι := Fin (n - i)) g)) by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using LinearMap.congr_fun this s
  refine DirectSum.linearMap_ext R fun i ↦ TensorProduct.ext' fun a b ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lof_eq_of,
    prodDirectSumEquiv_symm_of, map_prodMap_prodMulTensor, TensorProduct.map_tmul,
    prodDirectSumEquiv_prodMulTensor, DirectSum.lmap_of]

/-- Naturality of `prodEquiv` under a product of `R`-linear maps `f.prodMap g`. -/
theorem prodEquiv_map_prodMap {M' : Type x} {N' : Type y}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (n : ℕ) (w : SymmetricPower R (Fin n) (M × N))
    (i : Fin (n + 1)) :
    prodEquiv R M' N' n (map (f.prodMap g) w) i =
      TensorProduct.map (map (ι := Fin i) f) (map (ι := Fin (n - i)) g)
        (prodEquiv R M N n w i) := by
  simp only [prodEquiv, LinearEquiv.trans_apply, prodDirectSumEquiv_map_prodMap]; rfl

end Prod

end SymmetricPower
