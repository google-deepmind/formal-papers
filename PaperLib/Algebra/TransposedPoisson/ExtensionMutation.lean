module

public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import PaperLib.Algebra.NonUnitalPoisson.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Transposed Poisson Extensions by Zero, Mutations, and Conjugation Transport

Develops standard Lie-Poisson multiplications (`LieAlgebra.IsPoissonMul`), conjugation transport
along Lie algebra equivalences (`LieAlgebra.conjMul`), associative mutations
(`LieAlgebra.mutationMul`), and central extensions by zero from complements of `[L, L]`
(`LieAlgebra.extensionByZero`, `LieAlgebra.restrictToCenter`), with a concrete witness on
`TauCeti.heisenberg ℚ`.

## References

* Ivan Kaygorodov, Mykola Khrypchenko, *Transposed Poisson structures on generalized Witt
  algebras and Block Lie algebras*, arXiv:2302.00403 (2023) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra

/-! ### 1. Poisson multiplications on a fixed Lie algebra -/

section PoissonMul

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-bilinear multiplication `mul` on `L` is a *Poisson multiplication* if it is commutative,
associative, and satisfies `⁅z, mul x y⁆ = mul ⁅z, x⁆ y + mul x ⁅z, y⁆`. -/
@[expose] def IsPoissonMul (mul : L →ₗ[R] L →ₗ[R] L) : Prop :=
  (∀ x y : L, mul x y = mul y x) ∧ (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x y z : L, ⁅z, mul x y⁆ = mul ⁅z, x⁆ y + mul x ⁅z, y⁆)

/-- Definitional unfolding of `LieAlgebra.IsPoissonMul`. -/
theorem isPoissonMul_def (mul : L →ₗ[R] L →ₗ[R] L) : IsPoissonMul mul =
    ((∀ x y : L, mul x y = mul y x) ∧ (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x y z : L, ⁅z, mul x y⁆ = mul ⁅z, x⁆ y + mul x ⁅z, y⁆)) := rfl

/-- Characterization of `LieAlgebra.IsPoissonMul`. -/
theorem isPoissonMul_iff {mul : L →ₗ[R] L →ₗ[R] L} : IsPoissonMul mul ↔
    (∀ x y : L, mul x y = mul y x) ∧ (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x y z : L, ⁅z, mul x y⁆ = mul ⁅z, x⁆ y + mul x ⁅z, y⁆) := Iff.rfl

/-- Commutativity of a Poisson multiplication. -/
theorem IsPoissonMul.mul_comm {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsPoissonMul mul) (x y : L) :
    mul x y = mul y x := hmul.1 x y

/-- Associativity of a Poisson multiplication. -/
theorem IsPoissonMul.mul_assoc {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsPoissonMul mul) (x y z : L) :
    mul (mul x y) z = mul x (mul y z) := hmul.2.1 x y z

/-- Poisson Leibniz rule for `LieAlgebra.IsPoissonMul`. -/
theorem IsPoissonMul.poissonLeibniz {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsPoissonMul mul)
    (x y z : L) : ⁅z, mul x y⁆ = mul ⁅z, x⁆ y + mul x ⁅z, y⁆ := hmul.2.2 x y z

/-- The zero `R`-bilinear multiplication is a Poisson multiplication. -/
theorem isPoissonMul_zero : IsPoissonMul (0 : L →ₗ[R] L →ₗ[R] L) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Closure of `LieAlgebra.IsPoissonMul` under `R`-scalar multiplication. -/
theorem IsPoissonMul.smul {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsPoissonMul mul) (r : R) :
    IsPoissonMul (r • mul) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.smul_apply, hmul.mul_comm x y]
  · simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_smul,
      hmul.mul_assoc x y z]
  · simp only [LinearMap.smul_apply, lie_smul, ← smul_add, hmul.poissonLeibniz x y z]

/-- Closure of `LieAlgebra.IsPoissonMul` under negation. -/
theorem IsPoissonMul.neg {mul : L →ₗ[R] L →ₗ[R] L} (hmul : IsPoissonMul mul) :
    IsPoissonMul (-mul) := by simpa using hmul.smul (-1 : R)

/-- Bridge between `LieAlgebra.IsPoissonMul` and `LinearMap.IsNonUnitalPoissonBracket`. -/
theorem isPoissonMul_iff_isNonUnitalPoissonBracket {mul : L →ₗ[R] L →ₗ[R] L}
    (hcomm : ∀ x y : L, mul x y = mul y x)
    (hassoc : ∀ x y z : L, mul (mul x y) z = mul x (mul y z)) :
    IsPoissonMul mul ↔ let _ := nonUnitalCommRingOfMul mul hcomm hassoc
      LinearMap.IsNonUnitalPoissonBracket (lieBracketLinearMap R L) := by
  let _ := nonUnitalCommRingOfMul mul hcomm hassoc
  have hlie := isLieBracket_lieBracketLinearMap R L
  rw [isPoissonMul_iff, LinearMap.isNonUnitalPoissonBracket_iff]
  refine ⟨fun ⟨_, _, hpl⟩ ↦ ⟨hlie.1, hlie.2, fun z x y ↦ ?_⟩,
    fun ⟨_, _, hpl⟩ ↦ ⟨hcomm, hassoc, fun x y z ↦ ?_⟩⟩
  · ext; simpa [mul_val_of_nonUnitalCommRingOfMul] using hpl x.val y.val z.val
  · have h := congrArg TransposedCarrier.val (hpl ⟨z⟩ ⟨x⟩ ⟨y⟩)
    simpa [mul_val_of_nonUnitalCommRingOfMul] using h

end PoissonMul

/-! ### 2. Transport along Lie algebra isomorphisms -/

section Conjugation

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- Transport an `R`-bilinear multiplication `mul` along `e : L₁ ≃ₗ⁅R⁆ L₂`. -/
@[expose] def conjMul (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) : L₂ →ₗ[R] L₂ →ₗ[R] L₂ :=
  LinearMap.mk₂ R (fun x y ↦ e (mul (e.symm x) (e.symm y))) (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul]) (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul])

/-- Definitional unfolding of `LieAlgebra.conjMul`. -/
theorem conjMul_def (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) : conjMul e mul =
    LinearMap.mk₂ R (fun x y ↦ e (mul (e.symm x) (e.symm y))) (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul]) (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul]) := rfl

/-- Evaluation of `LieAlgebra.conjMul`. -/
@[simp, grind =] theorem conjMul_apply (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) (x y : L₂) :
    conjMul e mul x y = e (mul (e.symm x) (e.symm y)) := rfl

/-- Left inverse cancellation for `LieAlgebra.conjMul`. -/
@[simp, grind =] theorem conjMul_symm_conjMul (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) :
    conjMul e.symm (conjMul e mul) = mul := by ext x y; simp

/-- Right inverse cancellation for `LieAlgebra.conjMul`. -/
@[simp, grind =] theorem conjMul_conjMul_symm (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₂ →ₗ[R] L₂ →ₗ[R] L₂) :
    conjMul e (conjMul e.symm mul) = mul := by ext x y; simp

/-- Conjugating the zero multiplication yields `0`. -/
@[simp] theorem conjMul_zero (e : L₁ ≃ₗ⁅R⁆ L₂) :
    conjMul e (0 : L₁ →ₗ[R] L₁ →ₗ[R] L₁) = 0 := by ext x y; simp

/-- Conjugation by a Lie algebra equivalence preserves and reflects `IsTransposedPoissonMul`. -/
theorem isTransposedPoissonMul_conjMul_iff (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) :
    IsTransposedPoissonMul (conjMul e mul) ↔ IsTransposedPoissonMul mul := by
  let f : TransposedPoissonEquiv mul (conjMul e mul) :=
    { toLieEquiv := e, map_mul' := fun x y ↦ by simp }
  exact f.isTransposedPoissonMul_iff.symm

/-- Conjugation by a Lie algebra equivalence preserves and reflects `IsPoissonMul`. -/
theorem isPoissonMul_conjMul_iff (e : L₁ ≃ₗ⁅R⁆ L₂) (mul : L₁ →ₗ[R] L₁ →ₗ[R] L₁) :
    IsPoissonMul (conjMul e mul) ↔ IsPoissonMul mul := by
  constructor
  · intro h
    refine ⟨fun x y ↦ e.injective ?_, fun x y z ↦ e.injective ?_, fun x y z ↦ e.injective ?_⟩
    · simpa using h.mul_comm (e x) (e y)
    · simpa using h.mul_assoc (e x) (e y) (e z)
    · have hp := h.poissonLeibniz (e x) (e y) (e z)
      simp only [conjMul_apply, e.symm_apply_apply] at hp
      rw [← e.map_lie, e.symm.map_lie, e.symm_apply_apply, e.symm_apply_apply,
        e.symm.map_lie, e.symm_apply_apply, e.symm_apply_apply, ← map_add] at hp; exact hp
  · intro h; refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · simp [h.mul_comm]
    · simp [h.mul_assoc]
    · simp only [conjMul_apply]
      calc ⁅z, e (mul (e.symm x) (e.symm y))⁆
          = ⁅e (e.symm z), e (mul (e.symm x) (e.symm y))⁆ := by rw [e.apply_symm_apply]
        _ = e ⁅e.symm z, mul (e.symm x) (e.symm y)⁆ := (e.map_lie _ _).symm
        _ = e (mul ⁅e.symm z, e.symm x⁆ (e.symm y) + mul (e.symm x) ⁅e.symm z, e.symm y⁆) := by
              rw [h.poissonLeibniz]
        _ = e (mul (e.symm ⁅z, x⁆) (e.symm y)) + e (mul (e.symm x) (e.symm ⁅z, y⁆)) := by
              rw [map_add, e.symm.map_lie, e.symm.map_lie]

/-- Package `conjMul e mul₁ = mul₂` as a `TransposedPoissonEquiv mul₁ mul₂`. -/
def transposedPoissonEquivOfConjMul (e : L₁ ≃ₗ⁅R⁆ L₂)
    {mul₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁} {mul₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂}
    (h : conjMul e mul₁ = mul₂) : TransposedPoissonEquiv mul₁ mul₂ where
  toLieEquiv := e
  map_mul' x y := by rw [← h]; simp

/-- Existence of a `TransposedPoissonEquiv` is equivalent to conjugacy via a Lie equivalence. -/
theorem nonempty_transposedPoissonEquiv_iff_exists_conjMul
    (mul₁ : L₁ →ₗ[R] L₁ →ₗ[R] L₁) (mul₂ : L₂ →ₗ[R] L₂ →ₗ[R] L₂) :
    Nonempty (TransposedPoissonEquiv mul₁ mul₂) ↔ ∃ e : L₁ ≃ₗ⁅R⁆ L₂, conjMul e mul₁ = mul₂ := by
  constructor
  · rintro ⟨f⟩; refine ⟨f.toLieEquiv, ?_⟩; ext x y
    change f (mul₁ (f.symm x) (f.symm y)) = mul₂ x y
    rw [f.map_mul, f.apply_symm_apply, f.apply_symm_apply]
  · rintro ⟨e, he⟩; exact ⟨transposedPoissonEquivOfConjMul e he⟩

end Conjugation

/-! ### 3. Associative mutations -/

section Mutation

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The *mutation* of `mul₀` by `w : M`, defined by `(x, y) ↦ mul₀ x (mul₀ w y)`. -/
@[expose] def mutationMul (mul₀ : M →ₗ[R] M →ₗ[R] M) (w : M) : M →ₗ[R] M →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦ mul₀ x (mul₀ w y)) (fun _ _ _ ↦ by simp [map_add])
    (fun _ _ _ ↦ by simp [map_smul]) (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul])

/-- Definitional unfolding of `LieAlgebra.mutationMul`. -/
theorem mutationMul_def (mul₀ : M →ₗ[R] M →ₗ[R] M) (w : M) : mutationMul mul₀ w =
    LinearMap.mk₂ R (fun x y ↦ mul₀ x (mul₀ w y)) (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul]) (fun _ _ _ ↦ by simp [map_add])
      (fun _ _ _ ↦ by simp [map_smul]) := rfl

/-- Evaluation of `LieAlgebra.mutationMul`. -/
@[simp, grind =] theorem mutationMul_apply (mul₀ : M →ₗ[R] M →ₗ[R] M) (w x y : M) :
    mutationMul mul₀ w x y = mul₀ x (mul₀ w y) := rfl

/-- Mutating by `0` yields the zero multiplication. -/
@[simp] theorem mutationMul_zero (mul₀ : M →ₗ[R] M →ₗ[R] M) :
    mutationMul mul₀ (0 : M) = 0 := by ext x y; simp

/-- Vanishing criterion for `LieAlgebra.mutationMul`. -/
theorem mutationMul_eq_zero_iff (mul₀ : M →ₗ[R] M →ₗ[R] M) (w : M) :
    mutationMul mul₀ w = 0 ↔ ∀ x y : M, mul₀ x (mul₀ w y) = 0 := by simp [LinearMap.ext_iff]

/-- Every mutation of a commutative associative multiplication is commutative. -/
theorem isCommutative_mutationMul {mul₀ : M →ₗ[R] M →ₗ[R] M}
    (hcomm : ∀ a b : M, mul₀ a b = mul₀ b a)
    (hassoc : ∀ a b c : M, mul₀ (mul₀ a b) c = mul₀ a (mul₀ b c)) (w : M) :
    ∀ x y : M, mutationMul mul₀ w x y = mutationMul mul₀ w y x := fun x y ↦ by
  calc mul₀ x (mul₀ w y) = mul₀ (mul₀ x w) y := (hassoc x w y).symm
    _ = mul₀ (mul₀ w x) y := by rw [hcomm x w]
    _ = mul₀ y (mul₀ w x) := hcomm (mul₀ w x) y

/-- Every mutation of an associative multiplication is associative. -/
theorem isAssociative_mutationMul {mul₀ : M →ₗ[R] M →ₗ[R] M}
    (hassoc : ∀ a b c : M, mul₀ (mul₀ a b) c = mul₀ a (mul₀ b c)) (w : M) :
    ∀ x y z : M, mutationMul mul₀ w (mutationMul mul₀ w x y) z =
      mutationMul mul₀ w x (mutationMul mul₀ w y z) := fun x y z ↦ by
  calc mul₀ (mul₀ x (mul₀ w y)) (mul₀ w z)
      = mul₀ x (mul₀ (mul₀ w y) (mul₀ w z)) := hassoc x (mul₀ w y) (mul₀ w z)
    _ = mul₀ x (mul₀ w (mul₀ y (mul₀ w z))) := by rw [hassoc w y (mul₀ w z)]

/-- Conjugation by a Lie equivalence intertwines `mutationMul` via `e w`. -/
theorem conjMul_mutationMul {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) (mul₀ : L₁ →ₗ[R] L₁ →ₗ[R] L₁) (w : L₁) :
    conjMul e (mutationMul mul₀ w) = mutationMul (conjMul e mul₀) (e w) := by ext x y; simp

/-- Difference of two mutations equals the mutation by the difference of parameters. -/
theorem mutationMul_eq_sub (mul₀ : M →ₗ[R] M →ₗ[R] M) (w₁ w₂ : M) :
    mutationMul mul₀ w₁ - mutationMul mul₀ w₂ = mutationMul mul₀ (w₁ - w₂) := by
  ext x y; simp [LinearMap.sub_apply, map_sub]

end Mutation

/-! ### 4. Extensions by zero from complements of `[L, L]` into `Z(L)` -/

section ExtensionByZero

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Restrict a center-valued `R`-bilinear multiplication `mul` on `L` to a submodule `V`. -/
@[expose] def restrictToCenter (V : Submodule R L) (mul : L →ₗ[R] L →ₗ[R] L)
    (hmul_center : ∀ x y : L, mul x y ∈ LieAlgebra.center R L) :
    V →ₗ[R] V →ₗ[R] LieAlgebra.center R L :=
  LinearMap.mk₂ R (fun u v ↦ ⟨mul (u : L) (v : L), hmul_center (u : L) (v : L)⟩)
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])

/-- Definitional unfolding of `LieAlgebra.restrictToCenter`. -/
theorem restrictToCenter_def (V : Submodule R L) (mul : L →ₗ[R] L →ₗ[R] L)
    (hmul_center : ∀ x y : L, mul x y ∈ LieAlgebra.center R L) :
    restrictToCenter V mul hmul_center =
      LinearMap.mk₂ R (fun u v ↦ ⟨mul (u : L) (v : L), hmul_center (u : L) (v : L)⟩)
        (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
        (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul]) := rfl

/-- Evaluation of `LieAlgebra.restrictToCenter`. -/
@[simp, grind =] theorem restrictToCenter_apply (V : Submodule R L) (mul : L →ₗ[R] L →ₗ[R] L)
    (hmul_center : ∀ x y : L, mul x y ∈ LieAlgebra.center R L) (u v : V) :
    restrictToCenter V mul hmul_center u v = ⟨mul (u : L) (v : L), hmul_center (u : L) (v : L)⟩ :=
  rfl

variable {V : Submodule R L} (hV : IsCompl V (LieAlgebra.derivedSeries R L 1).toSubmodule)

private noncomputable def projV : L →ₗ[R] V :=
  LinearMap.linearProjOfIsCompl (LieAlgebra.derivedSeries R L 1).toSubmodule
    V.subtype V.injective_subtype ((Submodule.range_subtype V).symm ▸ hV)

private lemma projV_apply_val (v : V) : projV hV (v : L) = v :=
  LinearMap.linearProjOfIsCompl_apply_left _ V.subtype
    V.injective_subtype ((Submodule.range_subtype V).symm ▸ hV) v

private lemma projV_apply_of_mem_derived {d : L} (hd : d ∈ LieAlgebra.derivedSeries R L 1) :
    projV hV d = 0 := LinearMap.linearProjOfIsCompl_apply_right' _ V.subtype
  V.injective_subtype ((Submodule.range_subtype V).symm ▸ hV) d hd

private lemma sub_projV_mem_derived (x : L) :
    x - (projV hV x : L) ∈ LieAlgebra.derivedSeries R L 1 := by
  change x - (projV hV x : L) ∈ (LieAlgebra.derivedSeries R L 1).toSubmodule
  rw [← LinearMap.ker_linearProjOfIsCompl (q := (LieAlgebra.derivedSeries R L 1).toSubmodule)
    (i := V.subtype) (hi := V.injective_subtype) (h := (Submodule.range_subtype V).symm ▸ hV)]
  change projV hV (x - (projV hV x : L)) = 0; rw [map_sub, projV_apply_val, sub_self]

/-- Extend `star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L` on a complement `V` of `[L, L]` to `L`
by setting products with `[L, L]` to `0`. -/
@[expose] noncomputable def extensionByZero
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y ↦ ((star
      (LinearMap.linearProjOfIsCompl (LieAlgebra.derivedSeries R L 1).toSubmodule
        V.subtype V.injective_subtype ((Submodule.range_subtype V).symm ▸ hV) x)
      (LinearMap.linearProjOfIsCompl (LieAlgebra.derivedSeries R L 1).toSubmodule
        V.subtype V.injective_subtype ((Submodule.range_subtype V).symm ▸ hV) y) :
      LieAlgebra.center R L) : L))
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
    (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])

/-- Definitional evaluation of `LieAlgebra.extensionByZero`. -/
theorem extensionByZero_def (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (x y : L) :
    extensionByZero hV star x y = ((star
      (LinearMap.linearProjOfIsCompl (LieAlgebra.derivedSeries R L 1).toSubmodule
        V.subtype V.injective_subtype ((Submodule.range_subtype V).symm ▸ hV) x)
      (LinearMap.linearProjOfIsCompl (LieAlgebra.derivedSeries R L 1).toSubmodule
        V.subtype V.injective_subtype ((Submodule.range_subtype V).symm ▸ hV) y) :
      LieAlgebra.center R L) : L) := rfl

/-- Evaluation of `LieAlgebra.extensionByZero` on elements of `V`. -/
@[simp, grind =] theorem extensionByZero_apply
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (v₁ v₂ : V) :
    extensionByZero hV star (v₁ : L) (v₂ : L) = ((star v₁ v₂ : LieAlgebra.center R L) : L) := by
  change ((star (projV hV (v₁ : L)) (projV hV (v₂ : L)) : LieAlgebra.center R L) : L) = _
  rw [projV_apply_val, projV_apply_val]

/-- Evaluation of `LieAlgebra.extensionByZero` on `v₁ + d₁` and `v₂ + d₂` (`d₁, d₂ ∈ [L, L]`). -/
@[grind =] theorem extensionByZero_add_apply
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (v₁ v₂ : V) {d₁ d₂ : L}
    (hd₁ : d₁ ∈ LieAlgebra.derivedSeries R L 1) (hd₂ : d₂ ∈ LieAlgebra.derivedSeries R L 1) :
    extensionByZero hV star ((v₁ : L) + d₁) ((v₂ : L) + d₂) =
      ((star v₁ v₂ : LieAlgebra.center R L) : L) := by
  simp only [map_add, LinearMap.add_apply, extensionByZero_apply]
  have h01 : ∀ w : L, extensionByZero hV star d₁ w = 0 := fun w ↦ by
    change ((star (projV hV d₁) (projV hV w) : LieAlgebra.center R L) : L) = 0
    rw [projV_apply_of_mem_derived hV hd₁, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  have h02 : ∀ u : L, extensionByZero hV star u d₂ = 0 := fun u ↦ by
    change ((star (projV hV u) (projV hV d₂) : LieAlgebra.center R L) : L) = 0
    rw [projV_apply_of_mem_derived hV hd₂, map_zero, ZeroMemClass.coe_zero]
  rw [h01, h02, h02, add_zero, add_zero, add_zero]

/-- Every product under `LieAlgebra.extensionByZero` lies in `LieAlgebra.center R L`. -/
theorem extensionByZero_mem_center
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (x y : L) :
    extensionByZero hV star x y ∈ LieAlgebra.center R L := (star (projV hV x) (projV hV y)).property

/-- `extensionByZero hV star = 0` if and only if `star = 0`. -/
theorem extensionByZero_eq_zero_iff (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) :
    extensionByZero hV star = 0 ↔ star = 0 := by
  constructor
  · intro h0; refine LinearMap.ext fun v₁ ↦ LinearMap.ext fun v₂ ↦ Subtype.ext ?_
    have h := LinearMap.congr_fun (LinearMap.congr_fun h0 (v₁ : L)) (v₂ : L)
    rw [extensionByZero_apply, LinearMap.zero_apply, LinearMap.zero_apply] at h; exact h
  · rintro rfl; ext x y; change ((0 : LieAlgebra.center R L) : L) = 0; rfl

/-- `extensionByZero hV star` is commutative iff `star` is symmetric on `V`. -/
theorem isCommutative_extensionByZero_iff (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) :
    (∀ x y : L, extensionByZero hV star x y = extensionByZero hV star y x) ↔
      (∀ u v : V, star u v = star v u) := by
  constructor
  · intro hcomm u v; apply Subtype.ext; simpa [extensionByZero_apply] using hcomm (u : L) (v : L)
  · intro hcomm x y
    change ((star (projV hV x) (projV hV y) : LieAlgebra.center R L) : L) =
      ((star (projV hV y) (projV hV x) : LieAlgebra.center R L) : L); rw [hcomm]

/-- `extensionByZero hV star` is associative iff associativity holds on triples in `V`. -/
theorem isAssociative_extensionByZero_iff (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) :
    (∀ x y z : L, extensionByZero hV star (extensionByZero hV star x y) z =
      extensionByZero hV star x (extensionByZero hV star y z)) ↔
      (∀ u v w : V, extensionByZero hV star ((star u v : LieAlgebra.center R L) : L) (w : L) =
        extensionByZero hV star (u : L) ((star v w : LieAlgebra.center R L) : L)) := by
  constructor
  · intro hassoc u v w; simpa [extensionByZero_apply] using hassoc (u : L) (v : L) (w : L)
  · intro hassoc x y z; have h := hassoc (projV hV x) (projV hV y) (projV hV z)
    change ((star (projV hV ((star (projV hV x) (projV hV y) : LieAlgebra.center R L) : L))
      (projV hV (projV hV z : L)) : LieAlgebra.center R L) : L) = ((star (projV hV (projV hV x : L))
        (projV hV ((star (projV hV y) (projV hV z) : LieAlgebra.center R L) : L)) :
        LieAlgebra.center R L) : L) at h
    rw [projV_apply_val, projV_apply_val] at h; exact h

/-- When `Z(L) ≤ [L, L]`, every `extensionByZero hV star` is automatically associative. -/
theorem isAssociative_extensionByZero_of_center_le_derived
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L)
    (hcd : (LieAlgebra.center R L).toSubmodule ≤ (LieAlgebra.derivedSeries R L 1).toSubmodule) :
    ∀ x y z : L, extensionByZero hV star (extensionByZero hV star x y) z =
      extensionByZero hV star x (extensionByZero hV star y z) := by
  rw [isAssociative_extensionByZero_iff]; intro u v w
  change ((star (projV hV ((star u v : LieAlgebra.center R L) : L)) (projV hV (w : L)) :
    LieAlgebra.center R L) : L) = ((star (projV hV (u : L))
    (projV hV ((star v w : LieAlgebra.center R L) : L)) : LieAlgebra.center R L) : L)
  rw [projV_apply_of_mem_derived hV (hcd (star u v).property),
    projV_apply_of_mem_derived hV (hcd (star v w).property), map_zero, LinearMap.zero_apply,
    map_zero, ZeroMemClass.coe_zero]

/-- Any symmetric associative `star` extends by zero to a transposed Poisson multiplication. -/
theorem isTransposedPoissonMul_extensionByZero
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (hcomm : ∀ u v : V, star u v = star v u)
    (hassoc : ∀ u v w : V,
      extensionByZero hV star ((star u v : LieAlgebra.center R L) : L) (w : L) =
        extensionByZero hV star (u : L) ((star v w : LieAlgebra.center R L) : L)) :
    IsTransposedPoissonMul (extensionByZero hV star) := by
  refine ⟨(isCommutative_extensionByZero_iff hV star).mpr hcomm,
    (isAssociative_extensionByZero_iff hV star).mpr hassoc, fun x y z ↦ ?_⟩
  have hmul_br : extensionByZero hV star z ⁅x, y⁆ = 0 := by
    change ((star (projV hV z) (projV hV ⁅x, y⁆) : LieAlgebra.center R L) : L) = 0
    rw [projV_apply_of_mem_derived hV
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)),
      map_zero, ZeroMemClass.coe_zero]
  have hzx : ⁅extensionByZero hV star z x, y⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule (R := R) (L := L) (M := L) _).mp
      (extensionByZero_mem_center hV star z x) y, neg_zero]
  have hzy : ⁅x, extensionByZero hV star z y⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule (R := R) (L := L) (M := L) _).mp
      (extensionByZero_mem_center hV star z y) x
  rw [hmul_br, hzx, hzy, nsmul_zero, add_zero]

/-- Any symmetric associative `star` extends by zero to a standard Poisson multiplication. -/
theorem isPoissonMul_extensionByZero
    (star : V →ₗ[R] V →ₗ[R] LieAlgebra.center R L) (hcomm : ∀ u v : V, star u v = star v u)
    (hassoc : ∀ u v w : V,
      extensionByZero hV star ((star u v : LieAlgebra.center R L) : L) (w : L) =
        extensionByZero hV star (u : L) ((star v w : LieAlgebra.center R L) : L)) :
    IsPoissonMul (extensionByZero hV star) := by
  refine ⟨(isCommutative_extensionByZero_iff hV star).mpr hcomm,
    (isAssociative_extensionByZero_iff hV star).mpr hassoc, fun x y z ↦ ?_⟩
  have hxy : ⁅z, extensionByZero hV star x y⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule (R := R) (L := L) (M := L) _).mp
      (extensionByZero_mem_center hV star x y) z
  have hmul1 : extensionByZero hV star ⁅z, x⁆ y = 0 := by
    change ((star (projV hV ⁅z, x⁆) (projV hV y) : LieAlgebra.center R L) : L) = 0
    rw [projV_apply_of_mem_derived hV
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top z) (LieSubmodule.mem_top x)),
      map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  have hmul2 : extensionByZero hV star x ⁅z, y⁆ = 0 := by
    change ((star (projV hV x) (projV hV ⁅z, y⁆) : LieAlgebra.center R L) : L) = 0
    rw [projV_apply_of_mem_derived hV
      (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top z) (LieSubmodule.mem_top y)),
      map_zero, ZeroMemClass.coe_zero]
  rw [hxy, hmul1, hmul2, add_zero]

/-- Any center-valued multiplication annihilating `[L, L]` coincides with `extensionByZero`. -/
theorem eq_extensionByZero_of_mem_center_of_derived_zero
    (mul : L →ₗ[R] L →ₗ[R] L) (hmul_center : ∀ x y : L, mul x y ∈ LieAlgebra.center R L)
    (hmul_derived : ∀ x d : L, d ∈ LieAlgebra.derivedSeries R L 1 →
      mul x d = 0 ∧ mul d x = 0) :
    mul = extensionByZero hV (restrictToCenter V mul hmul_center) := by
  ext x y; set u : V := projV hV x; set v : V := projV hV y
  have hdx : x - (u : L) ∈ LieAlgebra.derivedSeries R L 1 := sub_projV_mem_derived hV x
  have hdy : y - (v : L) ∈ LieAlgebra.derivedSeries R L 1 := sub_projV_mem_derived hV y
  calc mul x y = mul ((u : L) + (x - (u : L))) ((v : L) + (y - (v : L))) := by
        rw [add_sub_cancel, add_sub_cancel]
    _ = mul (u : L) (v : L) := by
        simp only [map_add, LinearMap.add_apply, (hmul_derived _ _ hdx).2,
          (hmul_derived _ _ hdy).1, add_zero]
    _ = extensionByZero hV (restrictToCenter V mul hmul_center) x y := rfl

end ExtensionByZero

/-! ### 5. Concrete non-vacuity witness on `TauCeti.heisenberg ℚ` -/

section HeisenbergWitness

/-- The `(0, 2)` matrix coordinate functional on `TauCeti.heisenberg ℚ`. -/
@[expose] def heisenbergZCoord : TauCeti.heisenberg ℚ →ₗ[ℚ] ℚ where
  toFun A := (A : Matrix (Fin 3) (Fin 3) ℚ) 0 2
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =] theorem heisenbergZCoord_apply (A : TauCeti.heisenberg ℚ) :
    heisenbergZCoord A = (A : Matrix (Fin 3) (Fin 3) ℚ) 0 2 := rfl

/-- Two-dimensional complement `ker heisenbergZCoord` to `[heisenberg ℚ, heisenberg ℚ]`. -/
@[expose] def heisenbergComplement : Submodule ℚ (TauCeti.heisenberg ℚ) :=
  LinearMap.ker heisenbergZCoord

private lemma heisenbergZ_mem_derivedSeries_one :
    TauCeti.heisenbergZ ℚ ∈ LieAlgebra.derivedSeries ℚ (TauCeti.heisenberg ℚ) 1 := by
  rw [← TauCeti.lie_heisenbergX_heisenbergY]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

private lemma derivedSeries_one_heisenberg_le_span :
    (LieAlgebra.derivedSeries ℚ (TauCeti.heisenberg ℚ) 1).toSubmodule ≤
      ℚ ∙ TauCeti.heisenbergZ ℚ := by
  intro x hx
  have hle : LieAlgebra.derivedSeries ℚ (TauCeti.heisenberg ℚ) 1 ≤
      LieModule.lowerCentralSeries ℚ (TauCeti.heisenberg ℚ) (TauCeti.heisenberg ℚ) 1 :=
    LieModule.derivedSeries_le_lowerCentralSeries (R := ℚ) (L := TauCeti.heisenberg ℚ) 1
  rw [← TauCeti.lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ]; exact hle hx

/-- `heisenbergComplement` is complementary to `[heisenberg ℚ, heisenberg ℚ]`. -/
theorem isCompl_heisenbergComplement : IsCompl heisenbergComplement
    (LieAlgebra.derivedSeries ℚ (TauCeti.heisenberg ℚ) 1).toSubmodule := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff]
  refine ⟨fun x hx1 hx2 ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (derivedSeries_one_heisenberg_le_span hx2)
    have hz := hx1
    simp only [heisenbergComplement, LinearMap.mem_ker, heisenbergZCoord_apply,
      SetLike.val_smul, TauCeti.coe_heisenbergZ, Matrix.smul_apply, Matrix.single_apply_same,
      smul_eq_mul, mul_one] at hz; simp [hz]
  · rw [eq_top_iff]; intro A _
    rw [(sub_add_cancel A (heisenbergZCoord A • TauCeti.heisenbergZ ℚ)).symm]
    refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ heisenbergZ_mem_derivedSeries_one)
    simp [heisenbergComplement, TauCeti.coe_heisenbergZ]

/-- Symmetric `ℚ`-bilinear pairing `(u, v) ↦ (u 0 1 * v 0 1) • z` on `heisenbergComplement`. -/
@[expose] def heisenbergStar : heisenbergComplement →ₗ[ℚ] heisenbergComplement →ₗ[ℚ]
    LieAlgebra.center ℚ (TauCeti.heisenberg ℚ) :=
  LinearMap.mk₂ ℚ (fun u v ↦
      ⟨((u.val : Matrix (Fin 3) (Fin 3) ℚ) 0 1 * (v.val : Matrix (Fin 3) (Fin 3) ℚ) 0 1) •
        TauCeti.heisenbergZ ℚ,
       Submodule.smul_mem (LieAlgebra.center ℚ (TauCeti.heisenberg ℚ)).toSubmodule _
         (TauCeti.lie_heisenbergX_heisenbergY (R := ℚ) ▸
           TauCeti.lie_mem_center_heisenberg (R := ℚ)
             (TauCeti.heisenbergX ℚ) (TauCeti.heisenbergY ℚ))⟩)
    (fun _ _ _ ↦ by ext; simp [add_mul, add_smul]) (fun _ _ _ ↦ by ext; simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by ext; simp [mul_add, add_smul])
    (fun _ _ _ ↦ by ext; simp [mul_left_comm, mul_smul])

/-- Extension by zero of `heisenbergStar` to `TauCeti.heisenberg ℚ`. -/
@[expose] noncomputable def heisenbergExtMul :
    TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ →ₗ[ℚ] TauCeti.heisenberg ℚ :=
  extensionByZero isCompl_heisenbergComplement heisenbergStar

private lemma heisenbergExtMul_associative : ∀ u v w : heisenbergComplement,
    extensionByZero isCompl_heisenbergComplement heisenbergStar
      ((heisenbergStar u v : LieAlgebra.center ℚ (TauCeti.heisenberg ℚ)) :
        TauCeti.heisenberg ℚ) (w : TauCeti.heisenberg ℚ) =
    extensionByZero isCompl_heisenbergComplement heisenbergStar (u : TauCeti.heisenberg ℚ)
      ((heisenbergStar v w : LieAlgebra.center ℚ (TauCeti.heisenberg ℚ)) :
        TauCeti.heisenberg ℚ) := by
  have hcd : (LieAlgebra.center ℚ (TauCeti.heisenberg ℚ)).toSubmodule ≤
      (LieAlgebra.derivedSeries ℚ (TauCeti.heisenberg ℚ) 1).toSubmodule := by
    rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      Submodule.span_singleton_le_iff_mem]; exact heisenbergZ_mem_derivedSeries_one
  exact (isAssociative_extensionByZero_iff isCompl_heisenbergComplement heisenbergStar).mp
    (isAssociative_extensionByZero_of_center_le_derived
      isCompl_heisenbergComplement heisenbergStar hcd)

/-- `heisenbergExtMul` defines a nontrivial transposed Poisson algebra structure. -/
theorem isTransposedPoissonAlgebra_heisenbergExtMul :
    IsTransposedPoissonAlgebra heisenbergExtMul := by
  have hx_mem : TauCeti.heisenbergX ℚ ∈ heisenbergComplement := by
    simp [heisenbergComplement, TauCeti.coe_heisenbergX]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hxx := LinearMap.congr_fun
      (LinearMap.congr_fun h0 (TauCeti.heisenbergX ℚ)) (TauCeti.heisenbergX ℚ)
    have hval : heisenbergExtMul (TauCeti.heisenbergX ℚ) (TauCeti.heisenbergX ℚ) =
        TauCeti.heisenbergZ ℚ := by
      simpa [heisenbergExtMul, heisenbergStar, TauCeti.coe_heisenbergX] using
        extensionByZero_apply isCompl_heisenbergComplement heisenbergStar
          ⟨TauCeti.heisenbergX ℚ, hx_mem⟩ ⟨TauCeti.heisenbergX ℚ, hx_mem⟩
    rw [hval, LinearMap.zero_apply] at hxx; exact TauCeti.heisenbergZ_ne_zero hxx
  · refine ⟨TauCeti.heisenbergX ℚ, TauCeti.heisenbergY ℚ, ?_⟩
    rw [TauCeti.lie_heisenbergX_heisenbergY]; exact TauCeti.heisenbergZ_ne_zero
  · refine isTransposedPoissonMul_extensionByZero isCompl_heisenbergComplement heisenbergStar
      (fun u v ↦ by ext; simp [heisenbergStar, mul_comm]) heisenbergExtMul_associative

/-- `heisenbergExtMul` also defines a standard Poisson multiplication on `TauCeti.heisenberg ℚ`. -/
theorem isPoissonMul_heisenbergExtMul : IsPoissonMul heisenbergExtMul :=
  isPoissonMul_extensionByZero isCompl_heisenbergComplement heisenbergStar
    (fun u v ↦ by ext; simp [heisenbergStar, mul_comm]) heisenbergExtMul_associative

end HeisenbergWitness

end LieAlgebra
