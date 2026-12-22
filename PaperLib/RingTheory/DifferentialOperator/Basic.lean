module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.RingTheory.Derivation.PrincipalSymbol

/-!
# Basic Structure of Grothendieck Differential Operators

Let `A` be a commutative `R`-algebra and let `M`, `N` be `A`-modules with compatible `R`-actions
(`N` an additive abelian group). Building on `TauCeti.smulCommutator`,
`TauCeti.differentialOperators`, and `TauCeti.commutatorSymbol`, this module develops the basic
structural properties of linear differential operators of finite order:

* the `R`-linear equivalence `DifferentialOperator.zeroEquiv` identifying operators of order at
  most `0` with `A`-linear maps `M →ₗ[A] N`, stability under pre- and post-composition with
  `A`-linear maps, and transport `LinearEquiv.conjDifferentialOperators` across `A`-linear
  equivalences;
* the pointwise second-difference criterion `DifferentialOperator.mem_one_iff_second_difference`
  for first-order operators between arbitrary `A`-modules, together with first-order module and
  tensor connections (`DifferentialOperator.mem_one_of_connection_leibniz`,
  `DifferentialOperator.commutatorSymbol_one_of_connection_leibniz`,
  `DifferentialOperator.mem_one_of_tensor_connection`);
* exactness `DifferentialOperator.exact_inclusion_commutatorSymbol` of the filtration inclusion
  followed by the commutator symbol;
* the derivation law `DifferentialOperator.smulCommutator_lie` for associative Lie brackets of
  endomorphisms, order reduction `DifferentialOperator.lie_mem` for differential endomorphisms of
  `A`, and the first-order Lie subalgebra `DifferentialOperator.lieSubalgebraOne`;
* concrete filtration and Lie bracket witnesses on `ℤ[X]` over `ℤ`.

## Main declarations

* `DifferentialOperator.zeroEquiv`: canonical `R`-linear equivalence
  `differentialOperators R A M N 0 ≃ₗ[R] (M →ₗ[A] N)`.
* `DifferentialOperator.apply_eq_smul_one_of_mem_zero`: an order-zero operator `A →ₗ[R] N` acts by
  `x ↦ x • Q 1`.
* `DifferentialOperator.smulCommutator_comp_lsmul`, `DifferentialOperator.comp_lsmul_mem`,
  `DifferentialOperator.comp_restrictScalars_mem`, `DifferentialOperator.restrictScalars_comp_mem`:
  commutation with scalar multiplication and order stability under `A`-linear composition.
* `DifferentialOperator.smulCommutator_conj_linearEquiv`,
  `DifferentialOperator.conj_linearEquiv_mem_iff`, `LinearEquiv.conjDifferentialOperators`:
  transport of differential operators across `A`-module linear equivalences.
* `DifferentialOperator.smulCommutator_smulCommutator_apply`, `DifferentialOperator.mem_one_iff`,
  `DifferentialOperator.mem_one_iff_second_difference`: second-difference expansion and
  characterization of first-order operators.
* `DifferentialOperator.smulCommutator_eq_of_connection_leibniz`,
  `DifferentialOperator.mem_one_of_connection_leibniz`,
  `DifferentialOperator.commutatorSymbol_one_of_connection_leibniz`,
  `DifferentialOperator.mem_one_of_tensor_connection`: first-order module and tensor connections.
* `DifferentialOperator.exact_inclusion_commutatorSymbol`: exactness of the submodule inclusion
  into order `m + 1` followed by `commutatorSymbol R A M N (m + 1)`.
* `DifferentialOperator.smulCommutator_lie`,
  `DifferentialOperator.lie_eq_smulCommutator_of_mem_zero_right`,
  `DifferentialOperator.lie_eq_neg_smulCommutator_of_mem_zero_left`,
  `DifferentialOperator.lie_eq_zero_of_mem_zero`, `DifferentialOperator.lie_mem_succ_left`,
  `DifferentialOperator.lie_mem_succ_right`, `DifferentialOperator.lie_mem`,
  `DifferentialOperator.lieSubalgebraOne`: associative Lie brackets and first-order Lie subalgebra.
* `DifferentialOperator.id_mem_zero_intPolynomial`,
  `DifferentialOperator.derivative_mem_one_intPolynomial`,
  `DifferentialOperator.smulCommutator_derivative_X_one_intPolynomial`,
  `DifferentialOperator.derivative_notMem_zero_intPolynomial`,
  `DifferentialOperator.lie_derivative_sq_lsmul_X_eq_two_derivative_intPolynomial`,
  `DifferentialOperator.lie_derivative_sq_lsmul_X_mem_one_intPolynomial`,
  `DifferentialOperator.lie_derivative_sq_lsmul_X_notMem_zero_intPolynomial`: strict filtration
  and Lie commutator witnesses on `ℤ[X]`.
-/

public section

open TauCeti

namespace DifferentialOperator

/-! ### Order-zero isomorphism, scalar stability, and module conjugation -/

section ZeroAndConj

variable {R A M M' M'' N N' N'' : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid M'] [Module A M'] [Module R M'] [IsScalarTower R A M']
  [AddCommMonoid M''] [Module A M''] [Module R M''] [IsScalarTower R A M'']
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']
  [AddCommGroup N''] [Module A N''] [Module R N''] [IsScalarTower R A N'']

variable (R A M N) in
/-- Restriction of scalars from `A` to `R` induces a canonical `R`-linear equivalence between
differential operators `M → N` of order at most `0` and `A`-linear maps `M →ₗ[A] N`. -/
def zeroEquiv : differentialOperators R A M N 0 ≃ₗ[R] (M →ₗ[A] N) where
  toFun D :=
    { toFun := (D : M →ₗ[R] N)
      map_add' := map_add (D : M →ₗ[R] N)
      map_smul' := mem_differentialOperators_zero_iff.1 D.property }
  invFun f := ⟨f.restrictScalars R, f.restrictScalars_mem_differentialOperators_zero⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit formula for `zeroEquiv` on an order-zero differential operator. -/
theorem zeroEquiv_def (D : differentialOperators R A M N 0) :
    zeroEquiv R A M N D =
      { toFun := (D : M →ₗ[R] N)
        map_add' := map_add (D : M →ₗ[R] N)
        map_smul' := mem_differentialOperators_zero_iff.1 D.property } :=
  (rfl)

/-- Evaluating `zeroEquiv R A M N D` agrees with applying `D`. -/
@[simp, grind =]
theorem zeroEquiv_apply (D : differentialOperators R A M N 0) (x : M) :
    zeroEquiv R A M N D x = (D : M →ₗ[R] N) x :=
  (rfl)

/-- The inverse of `zeroEquiv` restricts scalars from `A` to `R`. -/
@[simp, grind =]
theorem coe_zeroEquiv_symm_apply (f : M →ₗ[A] N) :
    ((zeroEquiv R A M N).symm f : M →ₗ[R] N) = f.restrictScalars R :=
  (rfl)

/-- Scalar commutators commute with pre-composition by `A`-scalar multiplication on `M`. -/
theorem smulCommutator_comp_lsmul (a b : A) (D : M →ₗ[R] N) :
    smulCommutator R b (D ∘ₗ Algebra.lsmul R R M a) =
      smulCommutator R b D ∘ₗ Algebra.lsmul R R M a := by
  ext x
  simp [smul_comm a b]

private theorem smulCommutator_comp_restrictScalars (a : A) (D : M →ₗ[R] N) (f : M' →ₗ[A] M) :
    smulCommutator R a (D ∘ₗ f.restrictScalars R) =
      smulCommutator R a D ∘ₗ f.restrictScalars R := by
  ext x
  simp

private theorem smulCommutator_restrictScalars_comp (a : A) (g : N →ₗ[A] N') (D : M →ₗ[R] N) :
    smulCommutator R a (g.restrictScalars R ∘ₗ D) =
      g.restrictScalars R ∘ₗ smulCommutator R a D := by
  ext x
  simp

/-- Pre-composing a differential operator of order at most `m` with `A`-scalar multiplication on
`M` preserves differential order at most `m`. -/
theorem comp_lsmul_mem {D : M →ₗ[R] N} {m : ℕ} (hD : D ∈ differentialOperators R A M N m)
    (a : A) :
    D ∘ₗ Algebra.lsmul R R M a ∈ differentialOperators R A M N m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperators_zero_iff_smulCommutator] at hD ⊢
    intro b
    rw [smulCommutator_comp_lsmul, hD b, LinearMap.zero_comp]
  | succ m ih =>
    rw [mem_differentialOperators_succ_iff] at hD ⊢
    intro b
    rw [smulCommutator_comp_lsmul]
    exact ih (hD b)

/-- Pre-composing a differential operator of order at most `m` with an `A`-linear map
`f : M' →ₗ[A] M` preserves differential order at most `m`. -/
theorem comp_restrictScalars_mem {D : M →ₗ[R] N} {m : ℕ}
    (hD : D ∈ differentialOperators R A M N m) (f : M' →ₗ[A] M) :
    D ∘ₗ f.restrictScalars R ∈ differentialOperators R A M' N m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperators_zero_iff_smulCommutator] at hD ⊢
    intro a
    rw [smulCommutator_comp_restrictScalars, hD a, LinearMap.zero_comp]
  | succ m ih =>
    rw [mem_differentialOperators_succ_iff] at hD ⊢
    intro a
    rw [smulCommutator_comp_restrictScalars]
    exact ih (hD a)

/-- Post-composing a differential operator of order at most `m` with an `A`-linear map
`g : N →ₗ[A] N'` preserves differential order at most `m`. -/
theorem restrictScalars_comp_mem (g : N →ₗ[A] N') {D : M →ₗ[R] N} {m : ℕ}
    (hD : D ∈ differentialOperators R A M N m) :
    g.restrictScalars R ∘ₗ D ∈ differentialOperators R A M N' m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperators_zero_iff_smulCommutator] at hD ⊢
    intro a
    rw [smulCommutator_restrictScalars_comp, hD a, LinearMap.comp_zero]
  | succ m ih =>
    rw [mem_differentialOperators_succ_iff] at hD ⊢
    intro a
    rw [smulCommutator_restrictScalars_comp]
    exact ih (hD a)

/-- Scalar commutators commute with conjugation by `A`-linear equivalences `eM : M' ≃ₗ[A] M` and
`eN : N ≃ₗ[A] N'`. -/
theorem smulCommutator_conj_linearEquiv (eM : M' ≃ₗ[A] M) (eN : N ≃ₗ[A] N') (a : A)
    (D : M →ₗ[R] N) :
    smulCommutator R a
        (eN.toLinearMap.restrictScalars R ∘ₗ D ∘ₗ eM.toLinearMap.restrictScalars R) =
      eN.toLinearMap.restrictScalars R ∘ₗ smulCommutator R a D ∘ₗ
        eM.toLinearMap.restrictScalars R := by
  rw [smulCommutator_restrictScalars_comp, smulCommutator_comp_restrictScalars]

/-- Conjugating an `R`-linear map `D : M →ₗ[R] N` by `A`-linear equivalences `eM : M' ≃ₗ[A] M`
and `eN : N ≃ₗ[A] N'` preserves and reflects membership in `differentialOperators` of order at
most `m`. -/
theorem conj_linearEquiv_mem_iff (eM : M' ≃ₗ[A] M) (eN : N ≃ₗ[A] N') {D : M →ₗ[R] N} {m : ℕ} :
    eN.toLinearMap.restrictScalars R ∘ₗ D ∘ₗ eM.toLinearMap.restrictScalars R ∈
        differentialOperators R A M' N' m ↔
      D ∈ differentialOperators R A M N m := by
  refine ⟨fun h ↦ ?_, fun hD ↦
    comp_restrictScalars_mem (restrictScalars_comp_mem eN.toLinearMap hD) eM.toLinearMap⟩
  have h' := comp_restrictScalars_mem (restrictScalars_comp_mem eN.symm.toLinearMap h)
    eM.symm.toLinearMap
  have heq :
      (eN.symm.toLinearMap.restrictScalars R ∘ₗ eN.toLinearMap.restrictScalars R ∘ₗ D ∘ₗ
          eM.toLinearMap.restrictScalars R) ∘ₗ eM.symm.toLinearMap.restrictScalars R = D := by
    ext x
    simp
  rwa [heq] at h'

/-- Conjugation `D ↦ eN ∘ D ∘ eM` of differential operators of order at most `m` along `A`-linear
equivalences `eM : M' ≃ₗ[A] M` and `eN : N ≃ₗ[A] N'`. -/
def _root_.LinearEquiv.conjDifferentialOperators (eM : M' ≃ₗ[A] M) (eN : N ≃ₗ[A] N') (m : ℕ) :
    differentialOperators R A M N m ≃ₗ[R] differentialOperators R A M' N' m where
  toFun D := ⟨eN.toLinearMap.restrictScalars R ∘ₗ (D : M →ₗ[R] N) ∘ₗ
    eM.toLinearMap.restrictScalars R, (conj_linearEquiv_mem_iff eM eN).2 D.property⟩
  invFun D := ⟨eN.symm.toLinearMap.restrictScalars R ∘ₗ (D : M' →ₗ[R] N') ∘ₗ
    eM.symm.toLinearMap.restrictScalars R, (conj_linearEquiv_mem_iff eM.symm eN.symm).2 D.property⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [← algebraMap_smul A]
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

/-- Explicit formula for `LinearEquiv.conjDifferentialOperators`. -/
theorem _root_.LinearEquiv.conjDifferentialOperators_def (eM : M' ≃ₗ[A] M) (eN : N ≃ₗ[A] N')
    (m : ℕ) (D : differentialOperators R A M N m) :
    eM.conjDifferentialOperators eN m D =
      ⟨eN.toLinearMap.restrictScalars R ∘ₗ (D : M →ₗ[R] N) ∘ₗ eM.toLinearMap.restrictScalars R,
        (conj_linearEquiv_mem_iff eM eN).2 D.property⟩ :=
  (rfl)

/-- Coercing `eM.conjDifferentialOperators eN m D` gives the conjugated `R`-linear map. -/
@[simp, grind =]
theorem _root_.LinearEquiv.coe_conjDifferentialOperators (eM : M' ≃ₗ[A] M) (eN : N ≃ₗ[A] N')
    {m : ℕ} (D : differentialOperators R A M N m) :
    (eM.conjDifferentialOperators eN m D : M' →ₗ[R] N') =
      eN.toLinearMap.restrictScalars R ∘ₗ (D : M →ₗ[R] N) ∘ₗ eM.toLinearMap.restrictScalars R :=
  (rfl)

/-- Conjugating differential operators by identity `A`-linear equivalences is the identity. -/
@[simp]
theorem _root_.LinearEquiv.conjDifferentialOperators_refl (m : ℕ) :
    (LinearEquiv.refl A M).conjDifferentialOperators (LinearEquiv.refl A N) m =
      LinearEquiv.refl R (differentialOperators R A M N m) := by
  ext D x
  simp

/-- The inverse of `eM.conjDifferentialOperators eN m` conjugates by `eM.symm` and `eN.symm`. -/
@[simp]
theorem _root_.LinearEquiv.conjDifferentialOperators_symm (eM : M' ≃ₗ[A] M) (eN : N ≃ₗ[A] N')
    (m : ℕ) :
    (eM.conjDifferentialOperators (R := R) eN m).symm =
      eM.symm.conjDifferentialOperators eN.symm m :=
  (rfl)

/-- Conjugation of differential operators respects composition of `A`-linear equivalences. -/
theorem _root_.LinearEquiv.conjDifferentialOperators_trans (eM : M' ≃ₗ[A] M) (eN : N ≃ₗ[A] N')
    (eM' : M'' ≃ₗ[A] M') (eN' : N' ≃ₗ[A] N'') (m : ℕ) :
    (eM.conjDifferentialOperators (R := R) eN m).trans (eM'.conjDifferentialOperators eN' m) =
      (eM'.trans eM).conjDifferentialOperators (eN.trans eN') m := by
  ext D x
  simp

end ZeroAndConj

section ApplyZeroOnAlgebra

variable {R A N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Every differential operator `Q : A →ₗ[R] N` of order at most `0` acts as `x ↦ x • Q 1`. -/
theorem apply_eq_smul_one_of_mem_zero {Q : A →ₗ[R] N}
    (hQ : Q ∈ differentialOperators R A A N 0) (x : A) :
    Q x = x • Q 1 := by
  simpa using mem_differentialOperators_zero_iff.1 hQ x 1

end ApplyZeroOnAlgebra

/-! ### Second-difference criterion, connections, and exactness of the symbol sequence -/

section SecondDifferenceAndExact

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Evaluating an iterated scalar commutator `ad_b (ad_a D)` at `x : M` expands as the second
difference `D ((a * b) • x) - a • D (b • x) - b • D (a • x) + (a * b) • D x`. -/
theorem smulCommutator_smulCommutator_apply (a b : A) (D : M →ₗ[R] N) (x : M) :
    smulCommutator R b (smulCommutator R a D) x =
      D ((a * b) • x) - a • D (b • x) - b • D (a • x) + (a * b) • D x := by
  simp only [smulCommutator_apply_apply, smul_sub, smul_smul, mul_comm b a]
  abel

/-- An `R`-linear map `D : M →ₗ[R] N` has differential order at most `1` if and only if all
double scalar commutators `smulCommutator R b (smulCommutator R a D)` vanish. -/
theorem mem_one_iff {D : M →ₗ[R] N} :
    D ∈ differentialOperators R A M N 1 ↔
      ∀ a b : A, smulCommutator R b (smulCommutator R a D) = 0 := by
  simp_rw [mem_differentialOperators_succ_iff, mem_differentialOperators_zero_iff_smulCommutator]

/-- **Second-difference criterion**: an `R`-linear map `D : M →ₗ[R] N` has differential order at
most `1` if and only if `D ((a * b) • x) = a • D (b • x) + b • D (a • x) - (a * b) • D x` for all
`a, b : A` and `x : M`. -/
theorem mem_one_iff_second_difference {D : M →ₗ[R] N} :
    D ∈ differentialOperators R A M N 1 ↔
      ∀ (a b : A) (x : M),
        D ((a * b) • x) = a • D (b • x) + b • D (a • x) - (a * b) • D x := by
  rw [mem_one_iff]
  refine forall₂_congr fun a b ↦ ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [smulCommutator_smulCommutator_apply, LinearMap.zero_apply]
  constructor <;> intro h
  · calc D ((a * b) • x)
        = (D ((a * b) • x) - a • D (b • x) - b • D (a • x) + (a * b) • D x) +
            (a • D (b • x) + b • D (a • x) - (a * b) • D x) := by abel
      _ = a • D (b • x) + b • D (a • x) - (a * b) • D x := by rw [h, zero_add]
  · rw [h]
    abel

/-- If an `R`-linear map `conn : M →ₗ[R] N` satisfies the connection Leibniz rule
`conn (a • x) = a • conn x + σ a x` with `A`-linear symbol values `σ a : M →ₗ[A] N`, then its
scalar commutator with `a` is `(σ a).restrictScalars R`. -/
theorem smulCommutator_eq_of_connection_leibniz {conn : M →ₗ[R] N} {σ : A → M →ₗ[A] N}
    (hleibniz : ∀ (a : A) (x : M), conn (a • x) = a • conn x + σ a x) (a : A) :
    smulCommutator R a conn = (σ a).restrictScalars R := by
  ext x
  simp [hleibniz a x]

/-- Any `R`-linear map `conn : M →ₗ[R] N` satisfying `conn (a • x) = a • conn x + σ a x` with
`σ : A → M →ₗ[A] N` has differential order at most `1`. -/
theorem mem_one_of_connection_leibniz {conn : M →ₗ[R] N} {σ : A → M →ₗ[A] N}
    (hleibniz : ∀ (a : A) (x : M), conn (a • x) = a • conn x + σ a x) :
    conn ∈ differentialOperators R A M N 1 := by
  rw [mem_differentialOperators_succ_iff]
  intro a
  rw [smulCommutator_eq_of_connection_leibniz hleibniz a]
  exact (σ a).restrictScalars_mem_differentialOperators_zero

/-- The first commutator symbol of an operator `conn : M →ₗ[R] N` satisfying
`conn (a • x) = a • conn x + σ a x` evaluated on `![a]` equals `σ a`. -/
theorem commutatorSymbol_one_of_connection_leibniz {conn : M →ₗ[R] N} {σ : A → M →ₗ[A] N}
    (hleibniz : ∀ (a : A) (x : M), conn (a • x) = a • conn x + σ a x) (a : A) :
    commutatorSymbol R A M N 1 ⟨conn, mem_one_of_connection_leibniz hleibniz⟩ ![a] = σ a := by
  ext x
  simp [smulCommutator_eq_of_connection_leibniz hleibniz a]

/-- The sequence consisting of the filtration submodule inclusion from order `m` into order
`m + 1` followed by the `(m + 1)`-th commutator symbol is exact. -/
theorem exact_inclusion_commutatorSymbol (m : ℕ) :
    Function.Exact
      (Submodule.inclusion (differentialOperators_le_succ (R := R) (A := A) (M := M) (N := N) m))
      (commutatorSymbol R A M N (m + 1)) := by
  intro D
  rw [commutatorSymbol_eq_zero_iff]
  refine ⟨fun hD ↦ ⟨⟨D.val, hD⟩, rfl⟩, ?_⟩
  rintro ⟨E, rfl⟩
  exact E.property

end SecondDifferenceAndExact

section TensorConnection

open TensorProduct

variable {R A M Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω]

/-- Any `R`-linear tensor connection `conn : M →ₗ[R] (Ω ⊗[A] M)` satisfying the Koszul Leibniz
rule `conn (a • x) = a • conn x + d a ⊗ₜ[A] x` has differential order at most `1`. -/
theorem mem_one_of_tensor_connection {conn : M →ₗ[R] Ω ⊗[A] M} {d : A → Ω}
    (hleibniz : ∀ (a : A) (x : M), conn (a • x) = a • conn x + d a ⊗ₜ[A] x) :
    conn ∈ differentialOperators R A M (Ω ⊗[A] M) 1 :=
  mem_one_of_connection_leibniz (σ := fun a ↦ TensorProduct.mk A Ω M (d a)) hleibniz

end TensorConnection

/-! ### Associative Lie brackets of differential endomorphisms -/

section LieDerivation

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Scalar commutators act as derivations with respect to the associative commutator Lie bracket on
`Module.End R M`. -/
theorem smulCommutator_lie (a : A) (P Q : Module.End R M) :
    smulCommutator R a ⁅P, Q⁆ = ⁅smulCommutator R a P, Q⁆ + ⁅P, smulCommutator R a Q⁆ := by
  simp only [Ring.lie_def, Module.End.mul_eq_comp, map_sub, smulCommutator_comp]
  abel

end LieDerivation

section LieOnAlgebra

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

private theorem neg_mem_differentialOperators {D : Module.End R A} {m : ℕ}
    (hD : D ∈ differentialOperators R A A A m) :
    -D ∈ differentialOperators R A A A m := by
  induction m generalizing D with
  | zero =>
    rw [mem_differentialOperators_zero_iff_smulCommutator] at hD ⊢
    intro a
    rw [map_neg, hD a, neg_zero]
  | succ m ih =>
    rw [mem_differentialOperators_succ_iff] at hD ⊢
    intro a
    rw [map_neg]
    exact ih (hD a)

/-- On `A`, the Lie bracket `[P, Q]` with an order-zero differential endomorphism `Q` equals the
scalar commutator `smulCommutator R (Q 1) P`. -/
theorem lie_eq_smulCommutator_of_mem_zero_right {Q : Module.End R A}
    (hQ : Q ∈ differentialOperators R A A A 0) (P : Module.End R A) :
    ⁅P, Q⁆ = smulCommutator R (Q 1) P := by
  ext x
  simp only [Ring.lie_def, Module.End.mul_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    smulCommutator_apply_apply, smul_eq_mul]
  rw [apply_eq_smul_one_of_mem_zero hQ x, apply_eq_smul_one_of_mem_zero hQ (P x)]
  simp only [smul_eq_mul, mul_comm _ (Q 1)]

/-- On `A`, the Lie bracket `[P, Q]` with an order-zero differential endomorphism `P` equals
`-smulCommutator R (P 1) Q`. -/
theorem lie_eq_neg_smulCommutator_of_mem_zero_left {P : Module.End R A}
    (hP : P ∈ differentialOperators R A A A 0) (Q : Module.End R A) :
    ⁅P, Q⁆ = -smulCommutator R (P 1) Q := by
  have hskew : ⁅P, Q⁆ = -⁅Q, P⁆ := by simp only [Ring.lie_def]; abel
  rw [hskew, lie_eq_smulCommutator_of_mem_zero_right hP Q]

/-- Two differential endomorphisms of `A` of order at most `0` commute under the associative Lie
bracket. -/
theorem lie_eq_zero_of_mem_zero {P Q : Module.End R A}
    (hP : P ∈ differentialOperators R A A A 0) (hQ : Q ∈ differentialOperators R A A A 0) :
    ⁅P, Q⁆ = 0 := by
  rw [lie_eq_smulCommutator_of_mem_zero_right hQ P]
  exact smulCommutator_eq_zero_of_mem_differentialOperators_zero hP (Q 1)

/-- If `P` has differential order at most `k + 1` and `Q` has differential order at most `l` on
`A`, then `[P, Q]` has differential order at most `k + l`. -/
theorem lie_mem_succ_left {P Q : Module.End R A} {k l : ℕ}
    (hP : P ∈ differentialOperators R A A A (k + 1)) (hQ : Q ∈ differentialOperators R A A A l) :
    ⁅P, Q⁆ ∈ differentialOperators R A A A (k + l) := by
  induction hn : k + l generalizing k l P Q with
  | zero =>
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    rw [lie_eq_smulCommutator_of_mem_zero_right hQ P]
    exact smulCommutator_mem_differentialOperators hP (Q 1)
  | succ n ih =>
    rcases l with _ | l
    · obtain rfl : k = n + 1 := by omega
      rw [lie_eq_smulCommutator_of_mem_zero_right hQ P]
      exact smulCommutator_mem_differentialOperators hP (Q 1)
    · rw [mem_differentialOperators_succ_iff]
      intro a
      rw [smulCommutator_lie]
      refine add_mem ?_ (ih hP (smulCommutator_mem_differentialOperators hQ a) (by omega))
      rcases k with _ | k
      · obtain rfl : l = n := by omega
        rw [lie_eq_neg_smulCommutator_of_mem_zero_left
          (smulCommutator_mem_differentialOperators hP a) Q]
        exact neg_mem_differentialOperators (smulCommutator_mem_differentialOperators hQ _)
      · exact ih (smulCommutator_mem_differentialOperators hP a) hQ (by omega)

/-- If `P` has differential order at most `k` and `Q` has differential order at most `l + 1` on
`A`, then `[P, Q]` has differential order at most `k + l`. -/
theorem lie_mem_succ_right {P Q : Module.End R A} {k l : ℕ}
    (hP : P ∈ differentialOperators R A A A k) (hQ : Q ∈ differentialOperators R A A A (l + 1)) :
    ⁅P, Q⁆ ∈ differentialOperators R A A A (k + l) := by
  have hskew : ⁅P, Q⁆ = -⁅Q, P⁆ := by simp only [Ring.lie_def]; abel
  rw [hskew, add_comm k l]
  exact neg_mem_differentialOperators (lie_mem_succ_left hQ hP)

/-- **Order reduction of the Lie bracket**: for differential endomorphisms `P` and `Q` of `A` of
orders at most `k` and `l` with `1 ≤ k + l`, their commutator `[P, Q]` has differential order at
most `k + l - 1`. -/
theorem lie_mem {P Q : Module.End R A} {k l : ℕ}
    (hP : P ∈ differentialOperators R A A A k) (hQ : Q ∈ differentialOperators R A A A l)
    (hkl : 1 ≤ k + l) :
    ⁅P, Q⁆ ∈ differentialOperators R A A A (k + l - 1) := by
  rcases k with _ | k
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    simpa using lie_mem_succ_right hP hQ
  · simpa [Nat.add_right_comm k 1 l] using lie_mem_succ_left hP hQ

end LieOnAlgebra

section LieSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- First-order differential endomorphisms of a commutative `R`-algebra `A` over a commutative
ring `R` form an `R`-Lie subalgebra of `Module.End R A`. -/
def lieSubalgebraOne (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    LieSubalgebra R (Module.End R A) :=
  { differentialOperators R A A A 1 with
    lie_mem' := fun hP hQ ↦ lie_mem_succ_left (k := 0) (l := 1) hP hQ }

/-- Explicit definition of `lieSubalgebraOne` on `differentialOperators R A A A 1`. -/
theorem lieSubalgebraOne_def (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    lieSubalgebraOne R A =
      { differentialOperators R A A A 1 with
        lie_mem' := fun hP hQ ↦ lie_mem_succ_left (k := 0) (l := 1) hP hQ } :=
  (rfl)

/-- Membership in `lieSubalgebraOne R A` coincides with `differentialOperators R A A A 1`. -/
@[simp, grind =]
theorem mem_lieSubalgebraOne_iff {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {D : Module.End R A} :
    D ∈ lieSubalgebraOne R A ↔ D ∈ differentialOperators R A A A 1 :=
  Iff.rfl

/-- The underlying `R`-submodule of `lieSubalgebraOne R A` is `differentialOperators R A A A 1`. -/
@[simp]
theorem toSubmodule_lieSubalgebraOne (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (lieSubalgebraOne R A : Submodule R (Module.End R A)) =
      differentialOperators R A A A 1 :=
  (rfl)

end LieSubalgebra

/-! ### Non-vacuity and strict filtration witnesses on `ℤ[X]` -/

section IntPolynomialWitnesses

open Polynomial

/-- The identity endomorphism on `ℤ[X]` has differential order at most `0` over `ℤ`. -/
theorem id_mem_zero_intPolynomial :
    (LinearMap.id : Module.End ℤ ℤ[X]) ∈ differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 0 :=
  (LinearMap.id : ℤ[X] →ₗ[ℤ[X]] ℤ[X]).restrictScalars_mem_differentialOperators_zero

/-- The formal derivative on `ℤ[X]` has differential order at most `1` over `ℤ`. -/
theorem derivative_mem_one_intPolynomial :
    (derivative : Module.End ℤ ℤ[X]) ∈ differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 1 := by
  have h : ((derivative' : Derivation ℤ ℤ[X] ℤ[X]) : ℤ[X] →ₗ[ℤ] ℤ[X]) = derivative :=
    LinearMap.ext derivative'_apply
  exact h ▸ (derivative' (R := ℤ)).mem_differentialOperators_one

/-- On `ℤ[X]`, the scalar commutator `ad_X(∂)` evaluated at `1` equals `1`. -/
theorem smulCommutator_derivative_X_one_intPolynomial :
    smulCommutator ℤ (X : ℤ[X]) (derivative : Module.End ℤ ℤ[X]) 1 = 1 := by
  simp

/-- The formal derivative on `ℤ[X]` does not have differential order at most `0` over `ℤ`. -/
theorem derivative_notMem_zero_intPolynomial :
    (derivative : Module.End ℤ ℤ[X]) ∉ differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 0 := by
  intro h0
  have h := congr($(smulCommutator_eq_zero_of_mem_differentialOperators_zero h0 (X : ℤ[X])) 1)
  rw [smulCommutator_derivative_X_one_intPolynomial, LinearMap.zero_apply] at h
  exact one_ne_zero h

/-- On `ℤ[X]`, the Lie commutator `[∂², m_X]` of the second derivative with multiplication by `X`
equals `2 • ∂`. -/
theorem lie_derivative_sq_lsmul_X_eq_two_derivative_intPolynomial :
    ⁅(derivative : Module.End ℤ ℤ[X]) ^ 2, Algebra.lsmul ℤ ℤ ℤ[X] (X : ℤ[X])⁆ =
      2 • (derivative : Module.End ℤ ℤ[X]) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Ring.lie_def, sq, Module.End.mul_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    Algebra.lsmul_coe, smul_eq_mul, derivative_mul, derivative_X, one_mul, map_add,
    two_smul, LinearMap.add_apply]
  abel

/-- On `ℤ[X]`, the Lie commutator `[∂², m_X]` has differential order at most `1` over `ℤ`. -/
theorem lie_derivative_sq_lsmul_X_mem_one_intPolynomial :
    ⁅(derivative : Module.End ℤ ℤ[X]) ^ 2, Algebra.lsmul ℤ ℤ ℤ[X] (X : ℤ[X])⁆ ∈
      differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 1 := by
  have hsq : (derivative : Module.End ℤ ℤ[X]) ^ 2 ∈ differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 2 := by
    simpa [sq, Module.End.mul_eq_comp] using
      derivative_comp_derivative_mem_differentialOperators_two (R := ℤ)
  have hlsmul : Algebra.lsmul ℤ ℤ ℤ[X] (X : ℤ[X]) ∈ differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 0 :=
    (LinearMap.lsmul ℤ[X] ℤ[X] (X : ℤ[X])).restrictScalars_mem_differentialOperators_zero
  exact lie_mem_succ_left (k := 1) (l := 0) hsq hlsmul

/-- On `ℤ[X]`, the Lie commutator `[∂², m_X]` does not have differential order at most `0`
over `ℤ`. -/
theorem lie_derivative_sq_lsmul_X_notMem_zero_intPolynomial :
    ⁅(derivative : Module.End ℤ ℤ[X]) ^ 2, Algebra.lsmul ℤ ℤ ℤ[X] (X : ℤ[X])⁆ ∉
      differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 0 := by
  rw [lie_derivative_sq_lsmul_X_eq_two_derivative_intPolynomial]
  intro h0
  have h := congr($(smulCommutator_eq_zero_of_mem_differentialOperators_zero h0 (X : ℤ[X])) 1)
  rw [map_nsmul, LinearMap.smul_apply, smulCommutator_derivative_X_one_intPolynomial,
    LinearMap.zero_apply] at h
  have hcoeff := congr_arg (fun p : ℤ[X] ↦ p.coeff 0) h
  simp at hcoeff

end IntPolynomialWitnesses

end DifferentialOperator
