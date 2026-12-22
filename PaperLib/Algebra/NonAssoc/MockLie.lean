module

public import PaperLib.Algebra.NonAssoc.Tortkara
public import PaperLib.Algebra.NonAssociative.Variety

/-!
# Mock-Lie (Jacobi–Jordan) Algebras and Matrix Derivation Subalgebras

Theory of Mock-Lie (Jacobi–Jordan) algebras over arbitrary commutative rings: commutative
non-associative algebras satisfying the Jacobi identity `J(x, y, z) = 0`. Covers core predicates,
equivalence transport, annihilator and product-space dimension invariance, operator identities for
left multiplication `L_x`, two-step nilpotency of finite-dimensional Mock-Lie algebras of dimension
at most `4` when `2` and `3` are invertible, basis and matrix Lie subalgebra criteria for
derivations of arbitrary non-associative algebras, and characteristic- and dimension-sharpness
witnesses.

## Main declarations

- `NonAssocAlg.IsCommutativeMul`, `NonAssocAlg.IsMockLieAlg`, `NonAssocAlg.IsTwoStepNilpotentAlg`,
  `NonAssocAlg.annihilatorSubmodule`, `NonAssocAlg.finrank_annihilatorSubmodule_congr`,
  `NonAssocAlg.finrank_mulSubmodule_top_congr`,
  `NonAssocAlg.isMockLieAlg_iff_satisfiesIdentities_jacobiJordanIdentities`,
  `NonAssocAlg.isTwoStepNilpotentAlg_iff_lowerCentralSubmodule_two_eq_bot`,
  `NonAssocAlg.IsTwoStepNilpotentAlg.isMockLieAlg`
- `NonAssocAlg.IsMockLieAlg.two_smul_mulLeft_sq`, `NonAssocAlg.IsMockLieAlg.three_smul_mul_sq_self`,
  `NonAssocAlg.IsMockLieAlg.twelve_smul_mulLeft_cube`,
  `NonAssocAlg.IsMockLieAlg.four_smul_mulLeft_cube`,
  `NonAssocAlg.IsMockLieAlg.mulLeft_cube_eq_zero`,
  `NonAssocAlg.IsMockLieAlg.isTwoStepNilpotentAlg_of_finrank_le_four`,
  `NonAssocAlg.IsMockLieAlg.mul_mul_mul_eq_zero_of_finrank_le_four`
- `NonAssocAlg.mem_derivationLieAlgebra_iff_basis`, `NonAssocAlg.derivationMatrixSubmodule`,
  `NonAssocAlg.derivationMatrixSubalgebra`, `NonAssocAlg.derivationLieAlgebraEquivMatrix`,
  `NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule`
- `NonAssocAlg.charThreeUnitMul`, `NonAssocAlg.charTwoNonNilpMul`,
  `NonAssocAlg.dimFiveNonTwoStepMul` and their Mock-Lie and non-two-step-nilpotency theorems

## References

* Imed Basdouri, Bouzid Mosbahi, *Matrix Representations of Derivations for Low-Dimensional
  Mock-Lie Algebras*, arXiv:2504.15064 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NonAssocAlg

/-! ### 1. Core Predicates, Varieties, Two-Step Nilpotency, and Invariants -/

section CorePredicates

/-- A multiplicative structure is *commutative* if `x * y = y * x` for all `x, y`. -/
@[expose] def IsCommutativeMul (A : Type*) [Mul A] : Prop := ∀ x y : A, x * y = y * x

/-- Definitional equality unfolding `IsCommutativeMul A`. -/
theorem isCommutativeMul_def (A : Type*) [Mul A] :
    IsCommutativeMul A = ∀ x y : A, x * y = y * x := rfl

/-- Characterization of `IsCommutativeMul A`. -/
theorem isCommutativeMul_iff (A : Type*) [Mul A] :
    IsCommutativeMul A ↔ ∀ x y : A, x * y = y * x := Iff.rfl

/-- Commutativity `x * y = y * x` in a commutative multiplication. -/
theorem IsCommutativeMul.mul_comm {A : Type*} [Mul A] (h : IsCommutativeMul A) (x y : A) :
    x * y = y * x := h x y

/-- A non-unital non-associative ring `A` is a *Mock-Lie* (or *Jacobi–Jordan*) algebra if its
multiplication is commutative and satisfies the Jacobi identity `algJacobian x y z = 0`. -/
@[expose] def IsMockLieAlg (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  IsCommutativeMul A ∧ ∀ x y z : A, algJacobian x y z = 0

/-- Definitional equality unfolding `IsMockLieAlg A`. -/
theorem isMockLieAlg_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsMockLieAlg A = (IsCommutativeMul A ∧ ∀ x y z : A, algJacobian x y z = 0) := rfl

/-- Characterization of `IsMockLieAlg A`. -/
theorem isMockLieAlg_iff (A : Type*) [NonUnitalNonAssocRing A] :
    IsMockLieAlg A ↔ IsCommutativeMul A ∧ ∀ x y z : A, algJacobian x y z = 0 := Iff.rfl

/-- Commutativity `x * y = y * x` in a Mock-Lie algebra. -/
theorem IsMockLieAlg.mul_comm {A : Type*} [NonUnitalNonAssocRing A] (h : IsMockLieAlg A) (x y : A) :
    x * y = y * x := h.1 x y

/-- The left-associated Jacobi identity `(x * y) * z + (y * z) * x + (z * x) * y = 0` in a
Mock-Lie algebra. -/
theorem IsMockLieAlg.jacobi {A : Type*} [NonUnitalNonAssocRing A] (h : IsMockLieAlg A)
    (x y z : A) : (x * y) * z + (y * z) * x + (z * x) * y = 0 := h.2 x y z

/-- The right-associated Jacobi identity `x * (y * z) + y * (z * x) + z * (x * y) = 0` in a
Mock-Lie algebra. -/
theorem IsMockLieAlg.jacobi_right {A : Type*} [NonUnitalNonAssocRing A] (h : IsMockLieAlg A)
    (x y z : A) : x * (y * z) + y * (z * x) + z * (x * y) = 0 := by
  rw [h.mul_comm x (y * z), h.mul_comm y (z * x), h.mul_comm z (x * y)]
  simpa [algJacobian_apply, add_assoc, add_left_comm, add_comm] using h.jacobi y z x

/-- A Mock-Lie algebra structure coincides with satisfying the variety `jacobiJordanIdentities`. -/
theorem isMockLieAlg_iff_satisfiesIdentities_jacobiJordanIdentities (R : Type*) {A : Type*}
    [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsMockLieAlg A ↔
      FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities
        (FreeNonUnitalNonAssocAlgebra.jacobiJordanIdentities R) A := by
  rw [isMockLieAlg_iff, isCommutativeMul_iff,
    FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_jacobiJordanIdentities_iff]
  refine and_congr_right fun hc ↦ ⟨fun hj x y z ↦ ?_, fun hj x y z ↦ ?_⟩
  · rw [hc x (y * z), hc y (z * x), hc z (x * y)]
    simpa [algJacobian_apply, add_assoc, add_left_comm, add_comm] using hj y z x
  · rw [algJacobian_apply, hc (x * y) z, hc (y * z) x, hc (z * x) y]
    simpa [add_assoc, add_left_comm, add_comm] using hj z x y

/-- A multiplicative structure with `0` is *two-step nilpotent* if all triple products
`(x * y) * z` and `x * (y * z)` vanish. -/
@[expose] def IsTwoStepNilpotentAlg (A : Type*) [Mul A] [Zero A] : Prop :=
  ∀ x y z : A, (x * y) * z = 0 ∧ x * (y * z) = 0

/-- Definitional equality unfolding `IsTwoStepNilpotentAlg A`. -/
theorem isTwoStepNilpotentAlg_def (A : Type*) [Mul A] [Zero A] :
    IsTwoStepNilpotentAlg A = ∀ x y z : A, (x * y) * z = 0 ∧ x * (y * z) = 0 := rfl

/-- Characterization of `IsTwoStepNilpotentAlg A`. -/
theorem isTwoStepNilpotentAlg_iff (A : Type*) [Mul A] [Zero A] :
    IsTwoStepNilpotentAlg A ↔ ∀ x y z : A, (x * y) * z = 0 ∧ x * (y * z) = 0 := Iff.rfl

/-- Every commutative two-step nilpotent algebra is a Mock-Lie algebra. -/
theorem IsTwoStepNilpotentAlg.isMockLieAlg {A : Type*} [NonUnitalNonAssocRing A]
    (hc : IsCommutativeMul A) (hn : IsTwoStepNilpotentAlg A) : IsMockLieAlg A :=
  ⟨hc, fun x y z ↦ by
    simp only [algJacobian_apply, (hn x y z).1, (hn y z x).1, (hn z x y).1, add_zero]⟩

/-- An `R`-algebra is two-step nilpotent if and only if the second term
`lowerCentralSubmodule R A 2` of its lower central series is `⊥`. -/
theorem isTwoStepNilpotentAlg_iff_lowerCentralSubmodule_two_eq_bot (R : Type*) {A : Type*}
    [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] :
    IsTwoStepNilpotentAlg A ↔ lowerCentralSubmodule R A 2 = ⊥ := by
  rw [isTwoStepNilpotentAlg_iff, lowerCentralSubmodule_succ, lowerCentralSubmodule_succ,
    lowerCentralSubmodule_zero, sup_idem, sup_eq_bot_iff, mulSubmodule_eq_bot_iff,
    mulSubmodule_eq_bot_iff]
  constructor
  · intro h
    refine ⟨fun u hu z _ ↦ ?_, fun x _ v hv ↦ ?_⟩
    · refine Submodule.span_induction (p := fun w _ ↦ w * z = 0) ?_ (zero_mul z)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
        (fun _ _ _ hw ↦ by rw [smul_mul_assoc, hw, smul_zero]) hu
      rintro _ ⟨x, _, y, _, rfl⟩; exact (h x y z).1
    · refine Submodule.span_induction (p := fun w _ ↦ x * w = 0) ?_ (mul_zero x)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
        (fun _ _ _ hw ↦ by rw [mul_smul_comm, hw, smul_zero]) hv
      rintro _ ⟨y, _, z, _, rfl⟩; exact (h x y z).2
  · intro ⟨hl, hr⟩ x y z
    exact ⟨hl (x * y) (mul_mem_mulSubmodule trivial trivial) z trivial,
      hr x trivial (y * z) (mul_mem_mulSubmodule trivial trivial)⟩

section EquivalenceTransport

/-- Commutativity of multiplication is invariant under multiplicative equivalences. -/
theorem isCommutativeMul_iff_of_equiv {A B F : Type*} [Mul A] [Mul B]
    [EquivLike F A B] [MulEquivClass F A B] (e : F) :
    IsCommutativeMul A ↔ IsCommutativeMul B := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ EquivLike.injective e ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x; obtain ⟨y, rfl⟩ := EquivLike.surjective e y
    rw [← map_mul, ← map_mul, h x y]
  · rw [map_mul, map_mul, h (e x) (e y)]

/-- The Mock-Lie algebra predicate is invariant under ring equivalences. -/
theorem isMockLieAlg_iff_of_equiv {A B F : Type*} [NonUnitalNonAssocRing A]
    [NonUnitalNonAssocRing B] [EquivLike F A B] [RingEquivClass F A B] (e : F) :
    IsMockLieAlg A ↔ IsMockLieAlg B := by
  rw [isMockLieAlg_iff, isMockLieAlg_iff, isCommutativeMul_iff_of_equiv e]
  refine and_congr_right fun _ ↦ ⟨fun h x y z ↦ ?_, fun h x y z ↦ EquivLike.injective e ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x; obtain ⟨y, rfl⟩ := EquivLike.surjective e y
    obtain ⟨z, rfl⟩ := EquivLike.surjective e z; rw [← map_algJacobian e, h x y z, map_zero]
  · rw [map_algJacobian e, h (e x) (e y) (e z), map_zero]

/-- Two-step nilpotency is invariant under ring equivalences. -/
theorem isTwoStepNilpotentAlg_iff_of_equiv {A B F : Type*} [NonUnitalNonAssocSemiring A]
    [NonUnitalNonAssocSemiring B] [EquivLike F A B] [RingEquivClass F A B] (e : F) :
    IsTwoStepNilpotentAlg A ↔ IsTwoStepNilpotentAlg B := by
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := EquivLike.surjective e x; obtain ⟨y, rfl⟩ := EquivLike.surjective e y
    obtain ⟨z, rfl⟩ := EquivLike.surjective e z
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (h x y z).1, (h x y z).2, map_zero]
    exact ⟨rfl, rfl⟩
  · refine ⟨EquivLike.injective e ?_, EquivLike.injective e ?_⟩
    · rw [map_mul, map_mul, (h (e x) (e y) (e z)).1, map_zero]
    · rw [map_mul, map_mul, (h (e x) (e y) (e z)).2, map_zero]

end EquivalenceTransport

section AnnihilatorAndProductCongr

/-- The two-sided annihilator submodule `{x : A | ∀ y : A, x * y = 0 ∧ y * x = 0}` of a
non-unital non-associative `R`-algebra `A`. -/
@[expose] def annihilatorSubmodule (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Submodule R A where
  carrier := {x | ∀ y : A, x * y = 0 ∧ y * x = 0}
  zero_mem' y := ⟨zero_mul y, mul_zero y⟩
  add_mem' hx hy y := by
    rw [add_mul, mul_add, (hx y).1, (hy y).1, (hx y).2, (hy y).2, add_zero]
    exact ⟨rfl, rfl⟩
  smul_mem' r _ hx y := by
    rw [smul_mul_assoc, mul_smul_comm, (hx y).1, (hx y).2, smul_zero]
    exact ⟨rfl, rfl⟩

/-- Membership characterization for `annihilatorSubmodule R A`. -/
theorem mem_annihilatorSubmodule_iff {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {x : A} : x ∈ annihilatorSubmodule R A ↔ ∀ y : A, x * y = 0 ∧ y * x = 0 := Iff.rfl

/-- In a commutative algebra, membership in `annihilatorSubmodule R A` reduces to left
annihilation `∀ y : A, x * y = 0`. -/
theorem IsCommutativeMul.mem_annihilatorSubmodule_iff {R A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (hc : IsCommutativeMul A) {x : A} :
    x ∈ annihilatorSubmodule R A ↔ ∀ y : A, x * y = 0 :=
  ⟨fun h y ↦ (h y).1, fun h y ↦ ⟨h y, by rw [hc y x]; exact h y⟩⟩

/-- Multiplicative `R`-linear equivalences preserve `Module.finrank` of `annihilatorSubmodule`. -/
theorem finrank_annihilatorSubmodule_congr {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [NonUnitalNonAssocSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) :
    Module.finrank R (annihilatorSubmodule R A) = Module.finrank R (annihilatorSubmodule R B) := by
  have hmap : (annihilatorSubmodule R A).map e.toLinearMap = annihilatorSubmodule R B := by
    ext b
    rw [Submodule.mem_map, mem_annihilatorSubmodule_iff]
    refine ⟨?_, fun hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩⟩
    · rintro ⟨a, ha, rfl⟩ y
      obtain ⟨y, rfl⟩ := e.surjective y
      change e a * e y = 0 ∧ e y * e a = 0
      rw [← he, ← he, (ha y).1, (ha y).2, map_zero]
      exact ⟨rfl, rfl⟩
    · rw [mem_annihilatorSubmodule_iff]
      intro y
      refine ⟨e.injective ?_, e.injective ?_⟩
      · rw [he, e.apply_symm_apply, (hb (e y)).1, map_zero]
      · rw [he, e.apply_symm_apply, (hb (e y)).2, map_zero]
  rw [← hmap]
  exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective
    (annihilatorSubmodule R A)).finrank_eq)

/-- Multiplicative `R`-linear equivalences preserve `Module.finrank` of the product space
`mulSubmodule R ⊤ ⊤`. -/
theorem finrank_mulSubmodule_top_congr {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A]
    [NonUnitalNonAssocSemiring B] [Module R B]
    (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) :
    Module.finrank R (mulSubmodule R (⊤ : Submodule R A) ⊤) =
      Module.finrank R (mulSubmodule R (⊤ : Submodule R B) ⊤) := by
  have htop : (⊤ : Submodule R A).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  have hmap : (mulSubmodule R (⊤ : Submodule R A) ⊤).map e.toLinearMap =
      mulSubmodule R (⊤ : Submodule R B) ⊤ := by
    rw [mulSubmodule_map e he, htop]
  rw [← hmap]
  exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective
    (mulSubmodule R (⊤ : Submodule R A) ⊤)).finrank_eq)

end AnnihilatorAndProductCongr

end CorePredicates

/-! ### 2. Operator Identities and Two-Step Nilpotency in Dimension at Most 4 -/

section NilpotencyDimFour

section OperatorIdentities
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocRing A] [Module R A]

/-- In a Mock-Lie `R`-algebra, `L_{x * x} = -((2 : R) • (L_x * L_x))`. -/
theorem IsMockLieAlg.two_smul_mulLeft_sq [SMulCommClass R A A]
    (hml : IsMockLieAlg A) (x : A) :
    LinearMap.mulLeft R (x * x) = -((2 : R) • (LinearMap.mulLeft R x * LinearMap.mulLeft R x)) := by
  ext y
  have hj := hml.jacobi x x y
  have h1 : (x * y) * x = x * (x * y) := hml.mul_comm (x * y) x
  have h2 : (y * x) * x = x * (x * y) := by rw [hml.mul_comm y x, hml.mul_comm (x * y) x]
  rw [h1, h2] at hj
  simp only [LinearMap.mulLeft_apply, LinearMap.neg_apply, two_smul]
  change x * x * y = -(LinearMap.mulLeft R x (LinearMap.mulLeft R x y) +
    LinearMap.mulLeft R x (LinearMap.mulLeft R x y))
  simp only [LinearMap.mulLeft_apply]
  exact eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hj)

/-- In a Mock-Lie `R`-algebra, `(3 : R) • ((x * x) * x) = 0`. -/
theorem IsMockLieAlg.three_smul_mul_sq_self (hml : IsMockLieAlg A) (x : A) :
    (3 : R) • ((x * x) * x) = 0 := by
  have hj := hml.jacobi x x x
  have h3 : (3 : R) • ((x * x) * x) = (x * x) * x + (x * x) * x + (x * x) * x := by
    rw [show (3 : R) = (3 : ℕ) by norm_num, Nat.cast_smul_eq_nsmul,
      show (3 : ℕ) • ((x * x) * x) = (x * x) * x + (x * x) * x + (x * x) * x from by
        simp [succ_nsmul, add_assoc]]
  rw [h3]
  exact hj

/-- In a Mock-Lie `R`-algebra, `(12 : R) • (L_x ^ 3) = 0`. -/
theorem IsMockLieAlg.twelve_smul_mulLeft_cube [IsScalarTower R A A] [SMulCommClass R A A]
    (hml : IsMockLieAlg A) (x : A) :
    (12 : R) • (LinearMap.mulLeft R x ^ 3) = 0 := by
  have h4 : (4 : R) • (LinearMap.mulLeft R x ^ 3) = LinearMap.mulLeft R ((x * x) * x) := by
    ext y
    have hj := hml.jacobi (x * x) x y
    have hl1 : (x * y) * (x * x) = -((2 : R) • (x * (x * (x * y)))) := by
      rw [hml.mul_comm (x * y) (x * x)]
      have := congrArg (fun f : A →ₗ[R] A ↦ f (x * y)) (hml.two_smul_mulLeft_sq x)
      simpa [LinearMap.mulLeft_apply, mul_apply_eq_comp] using this
    have hl2 : (y * (x * x)) * x = -((2 : R) • (x * (x * (x * y)))) := by
      rw [hml.mul_comm (y * (x * x)) x, hml.mul_comm y (x * x)]
      have := congrArg (fun f : A →ₗ[R] A ↦ f y) (hml.two_smul_mulLeft_sq x)
      simp only [LinearMap.mulLeft_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        mul_apply_eq_comp] at this
      rw [this, mul_neg, mul_smul_comm]
    rw [hl1, hl2] at hj
    have h4y : ((x * x) * x) * y =
        (2 : R) • (x * (x * (x * y))) + (2 : R) • (x * (x * (x * y))) := by
      apply eq_of_sub_eq_zero
      have hj' : ((x * x) * x) * y + (-((2 : R) • (x * (x * (x * y)))) +
          -((2 : R) • (x * (x * (x * y))))) = 0 := by simpa [add_assoc] using hj
      rw [eq_neg_of_add_eq_zero_left hj', neg_add, neg_neg, sub_self]
    simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, pow_succ, pow_zero, one_mul,
      mul_apply_eq_comp]
    rw [h4y, ← add_smul]
    norm_num
  have h3 := hml.three_smul_mul_sq_self (R := R) x
  have hm3 : LinearMap.mulLeft R ((3 : R) • ((x * x) * x)) = 0 := by
    rw [h3, LinearMap.mulLeft_zero_eq_zero]
  have hsmul : (3 : R) • LinearMap.mulLeft R ((x * x) * x) = 0 := by
    ext y
    simpa [LinearMap.mulLeft_apply, smul_mul_assoc] using congrArg (fun f : A →ₗ[R] A ↦ f y) hm3
  rw [← h4, smul_smul, show (3 : R) * 4 = 12 by norm_num] at hsmul
  exact hsmul

/-- Over a field `F` with `(3 : F) ≠ 0`, `(4 : F) • (L_x ^ 3) = 0` in any Mock-Lie algebra. -/
theorem IsMockLieAlg.four_smul_mulLeft_cube {F : Type*} [Field F] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hml : IsMockLieAlg A)
    (h3 : (3 : F) ≠ 0) (x : A) :
    (4 : F) • (LinearMap.mulLeft F x ^ 3) = 0 := by
  have h12 := hml.twelve_smul_mulLeft_cube (R := F) x
  rw [show (12 : F) = 3 * 4 by norm_num, ← smul_smul] at h12
  exact smul_eq_zero.mp h12 |>.resolve_left h3

/-- Over a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, `L_x ^ 3 = 0` in any Mock-Lie
algebra. -/
theorem IsMockLieAlg.mulLeft_cube_eq_zero {F : Type*} [Field F] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hml : IsMockLieAlg A)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (x : A) :
    LinearMap.mulLeft F x ^ 3 = 0 := by
  have h4 := hml.four_smul_mulLeft_cube h3 x
  have h4ne : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  exact (smul_eq_zero.mp h4).resolve_left h4ne

end OperatorIdentities

section DimFourTheorem
variable {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A] [Module.Finite F A]

private lemma mulLeft_sq_eq_zero_of_finrank_le_four (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hfin : Module.finrank F A ≤ 4) (hml : IsMockLieAlg A) (x : A) :
    LinearMap.mulLeft F x ^ 2 = 0 := by
  set T : A →ₗ[F] A := LinearMap.mulLeft F x
  have hT3 : T ^ 3 = 0 := hml.mulLeft_cube_eq_zero h2 h3 x
  by_contra hT2_ne
  let R1 : Submodule F A := LinearMap.range T
  let K1 : Submodule F A := LinearMap.ker T
  let R2 : Submodule F A := LinearMap.range (T ^ 2)
  have hR2_ne_bot : R2 ≠ ⊥ := by
    intro hbot
    apply hT2_ne
    ext y
    have hy : (T ^ 2) y ∈ R2 := LinearMap.mem_range_self (T ^ 2) y
    rw [hbot, Submodule.mem_bot] at hy
    exact hy
  have hR2_pos : 0 < Module.finrank F R2 :=
    Submodule.one_le_finrank_iff.mpr hR2_ne_bot
  have hR2_le_K1 : R2 ≤ K1 := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    have := congrArg (fun f : A →ₗ[F] A ↦ f y) hT3
    simpa [pow_succ, mul_apply_eq_comp] using this
  have hR2_le_R1 : R2 ≤ R1 := by
    rintro _ ⟨y, rfl⟩
    exact ⟨T y, by simp [pow_two, mul_apply_eq_comp]⟩
  have hR2_le_inf : R2 ≤ K1 ⊓ R1 := le_inf hR2_le_K1 hR2_le_R1
  have hT_maps_R1 : ∀ v ∈ R1, T v ∈ R1 := fun v _ ↦ LinearMap.mem_range_self T v
  let TR1 : R1 →ₗ[F] R1 := T.restrict hT_maps_R1
  have hrange_TR1_eq : (LinearMap.range TR1).map R1.subtype = R2 := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype, R2]
    constructor
    · rintro ⟨_, ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩, rfl⟩
      exact ⟨y, by simp [TR1, pow_two, mul_apply_eq_comp]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨T (T y), LinearMap.mem_range_self T (T y)⟩,
        ⟨⟨T y, LinearMap.mem_range_self T y⟩, rfl⟩, by simp [pow_two, mul_apply_eq_comp]⟩
  have hfin_range_TR1 : Module.finrank F (LinearMap.range TR1) = Module.finrank F R2 := by
    rw [← hrange_TR1_eq]
    exact (Submodule.equivMapOfInjective R1.subtype Subtype.val_injective
      (LinearMap.range TR1)).finrank_eq
  let eKer : LinearMap.ker TR1 ≃ₗ[F] ↥(K1 ⊓ R1) :=
    { toFun := fun v ↦ ⟨v.val.val, by
        refine ⟨?_, v.val.property⟩
        change v.val.val ∈ K1
        rw [LinearMap.mem_ker]
        have hv := v.property
        rw [LinearMap.mem_ker] at hv
        exact congrArg Subtype.val hv⟩
      invFun := fun v ↦ ⟨⟨v.val, v.property.2⟩, by
        rw [LinearMap.mem_ker]
        exact Subtype.ext (LinearMap.mem_ker.mp v.property.1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin_ker_TR1 : Module.finrank F (LinearMap.ker TR1) = Module.finrank F ↥(K1 ⊓ R1) :=
    eKer.finrank_eq
  have hrk1 : Module.finrank F R1 + Module.finrank F K1 = Module.finrank F A :=
    T.finrank_range_add_finrank_ker
  have hrk2 : Module.finrank F (LinearMap.range TR1) + Module.finrank F (LinearMap.ker TR1) =
      Module.finrank F R1 := TR1.finrank_range_add_finrank_ker
  rw [hfin_range_TR1, hfin_ker_TR1] at hrk2
  have hinf_le_K1 : Module.finrank F ↥(K1 ⊓ R1) ≤ Module.finrank F K1 :=
    Submodule.finrank_mono inf_le_left
  have hR2_le_inf_fin : Module.finrank F R2 ≤ Module.finrank F ↥(K1 ⊓ R1) :=
    Submodule.finrank_mono hR2_le_inf
  have hR2_eq_one : Module.finrank F R2 = 1 := by omega
  have hinf_eq_one : Module.finrank F ↥(K1 ⊓ R1) = 1 := by omega
  have hR2_eq_inf : R2 = K1 ⊓ R1 :=
    Submodule.eq_of_le_of_finrank_eq hR2_le_inf (hR2_eq_one.trans hinf_eq_one.symm)
  have hxx_ne : x * x ≠ 0 := by
    intro hxx
    have hLxx : LinearMap.mulLeft F (x * x) = 0 := by rw [hxx, LinearMap.mulLeft_zero_eq_zero]
    rw [hml.two_smul_mulLeft_sq x] at hLxx
    have h2T2 : (2 : F) • (T ^ 2) = 0 := by
      have := congrArg Neg.neg hLxx
      simpa [pow_two, T] using this
    exact hT2_ne ((smul_eq_zero.mp h2T2).resolve_left h2)
  have hxx_in_K1 : x * x ∈ K1 := by
    rw [LinearMap.mem_ker]
    change x * (x * x) = 0
    rw [hml.mul_comm x (x * x)]
    have h3xx := hml.three_smul_mul_sq_self (R := F) x
    exact (smul_eq_zero.mp h3xx).resolve_left h3
  have hxx_in_R1 : x * x ∈ R1 := LinearMap.mem_range_self T x
  have hxx_in_R2 : x * x ∈ R2 := by
    rw [hR2_eq_inf]
    exact ⟨hxx_in_K1, hxx_in_R1⟩
  obtain ⟨v, hv⟩ : ∃ v : A, (T ^ 2) v = x * x := hxx_in_R2
  have hLv_xx : LinearMap.mulLeft F v (x * x) = (-2 : F) • (x * x) := by
    have h1 := congrArg (fun f : A →ₗ[F] A ↦ f v) (hml.two_smul_mulLeft_sq x)
    simp only [LinearMap.mulLeft_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      mul_apply_eq_comp] at h1
    change v * (x * x) = (-2 : F) • (x * x)
    rw [hml.mul_comm v (x * x), h1, ← hv]
    simp [pow_two, T, LinearMap.mulLeft_apply, mul_apply_eq_comp, neg_smul]
  have hLv_cube : (LinearMap.mulLeft F v ^ 3) (x * x) = ((-2 : F) ^ 3) • (x * x) := by
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, hLv_xx, map_smul, smul_smul]
    ring_nf
  have hLv3 : LinearMap.mulLeft F v ^ 3 = 0 := hml.mulLeft_cube_eq_zero h2 h3 v
  rw [hLv3, LinearMap.zero_apply] at hLv_cube
  have hneg2_cube : (-2 : F) ^ 3 ≠ 0 := pow_ne_zero 3 (neg_ne_zero.mpr h2)
  exact hxx_ne ((smul_eq_zero.mp hLv_cube.symm).resolve_left hneg2_cube)

/-- Every finite-dimensional Mock-Lie algebra of dimension at most `4` over a field `F` with
`(2 : F) ≠ 0` and `(3 : F) ≠ 0` is two-step nilpotent. -/
theorem IsMockLieAlg.isTwoStepNilpotentAlg_of_finrank_le_four (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hfin : Module.finrank F A ≤ 4) (hml : IsMockLieAlg A) : IsTwoStepNilpotentAlg A := by
  have hsq : ∀ a b : A, (a * a) * b = 0 := by
    intro a b
    have hL := congrArg (fun f : A →ₗ[F] A ↦ f b) (hml.two_smul_mulLeft_sq a)
    have hT2 := congrArg (fun f : A →ₗ[F] A ↦ f b)
      (mulLeft_sq_eq_zero_of_finrank_le_four h2 h3 hfin hml a)
    simp only [LinearMap.mulLeft_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      pow_two, mul_apply_eq_comp, LinearMap.zero_apply] at hL hT2
    rw [hL, hT2, smul_zero, neg_zero]
  have hleft : ∀ x y z : A, (x * y) * z = 0 := by
    intro x y z
    have hpol := hsq (x + y) z
    rw [add_mul, mul_add, mul_add, hml.mul_comm y x, add_mul, add_mul, add_mul, hsq x z, hsq y z,
      zero_add, add_zero, ← two_smul F ((x * y) * z)] at hpol
    exact (smul_eq_zero.mp hpol).resolve_left h2
  intro x y z
  exact ⟨hleft x y z, by rw [hml.mul_comm x (y * z)]; exact hleft y z x⟩

/-- In a finite-dimensional Mock-Lie algebra of dimension at most `4` over a field `F` with
`(2 : F) ≠ 0` and `(3 : F) ≠ 0`, every triple product `(x * y) * z` and `x * (y * z)` vanishes.
-/
theorem IsMockLieAlg.mul_mul_mul_eq_zero_of_finrank_le_four (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hfin : Module.finrank F A ≤ 4) (hml : IsMockLieAlg A) (x y z : A) :
    (x * y) * z = 0 ∧ x * (y * z) = 0 :=
  hml.isTwoStepNilpotentAlg_of_finrank_le_four h2 h3 hfin x y z

end DimFourTheorem

end NilpotencyDimFour

/-! ### 3. Basis Derivation Criterion and Matrix Derivation Lie Subalgebra -/

section DerivationMatrix

section BasisCriterion
variable {R A ι : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- An `R`-linear endomorphism `D : Module.End R A` is a derivation of `A` if and only if it
satisfies the Leibniz rule on all pairs `(b i, b j)` of elements of an `R`-basis `b`. -/
theorem mem_derivationLieAlgebra_iff_basis (b : Module.Basis ι R A) {D : Module.End R A} :
    D ∈ TauCeti.derivationLieAlgebra R A ↔
      ∀ i j : ι, D (b i * b j) = D (b i) * b j + b i * D (b j) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  refine ⟨fun h i j ↦ h (b i) (b j), fun h x y ↦ ?_⟩
  have hy : ∀ i : ι, D (b i * y) = D (b i) * y + b i * D y := fun i ↦ by
    let M₁ : A →ₗ[R] A := D.comp (LinearMap.mulLeft R (b i))
    let M₂ : A →ₗ[R] A :=
      LinearMap.mulLeft R (D (b i)) + (LinearMap.mulLeft R (b i)).comp D
    have hM : M₁ = M₂ := b.ext fun j ↦ by
      simpa [M₁, M₂, LinearMap.mulLeft_apply] using h i j
    exact congrArg (fun f : A →ₗ[R] A ↦ f y) hM
  let L₁ : A →ₗ[R] A := D.comp (LinearMap.mulRight R y)
  let L₂ : A →ₗ[R] A :=
    (LinearMap.mulRight R y).comp D + LinearMap.mulRight R (D y)
  have hL : L₁ = L₂ := b.ext fun i ↦ by
    simpa [L₁, L₂, LinearMap.mulRight_apply] using hy i
  exact congrArg (fun f : A →ₗ[R] A ↦ f x) hL

end BasisCriterion

section MatrixSubalgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A ι : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]
  (b : Module.Basis ι R A) [Fintype ι] [DecidableEq ι]

/-- The `R`-submodule of matrices `M : Matrix ι ι R` whose associated endomorphism
`Matrix.toLin b b M` is a derivation of `A`. -/
@[expose] noncomputable def derivationMatrixSubmodule : Submodule R (Matrix ι ι R) :=
  (TauCeti.derivationLieAlgebra R A).toSubmodule.comap (Matrix.toLinAlgEquiv b).toLinearMap

@[simp, grind =] theorem mem_derivationMatrixSubmodule_iff {M : Matrix ι ι R} :
    M ∈ derivationMatrixSubmodule b ↔ Matrix.toLin b b M ∈ TauCeti.derivationLieAlgebra R A :=
  Iff.rfl

/-- An endomorphism `D : Module.End R A` is a derivation iff its matrix in basis `b` belongs to
`derivationMatrixSubmodule b`. -/
theorem mem_derivationMatrixSubmodule_iff_toMatrix {D : Module.End R A} :
    LinearMap.toMatrix b b D ∈ derivationMatrixSubmodule b ↔
      D ∈ TauCeti.derivationLieAlgebra R A := by
  rw [mem_derivationMatrixSubmodule_iff, Matrix.toLin_toMatrix]

/-- A matrix `M : Matrix ι ι R` belongs to `derivationMatrixSubmodule b` iff `Matrix.toLin b b M`
satisfies the Leibniz rule on all basis pairs `(b i, b j)`. -/
theorem mem_derivationMatrixSubmodule_iff_basis {M : Matrix ι ι R} :
    M ∈ derivationMatrixSubmodule b ↔
      ∀ i j : ι, Matrix.toLin b b M (b i * b j) =
        Matrix.toLin b b M (b i) * b j + b i * Matrix.toLin b b M (b j) := by
  rw [mem_derivationMatrixSubmodule_iff, mem_derivationLieAlgebra_iff_basis b]

/-- The Lie subalgebra of `Matrix ι ι R` (under the matrix commutator) consisting of matrices
representing derivations of `A` in the basis `b`. -/
@[expose] noncomputable def derivationMatrixSubalgebra : LieSubalgebra R (Matrix ι ι R) :=
  (TauCeti.derivationLieAlgebra R A).comap (Matrix.toLinAlgEquiv b).toAlgHom.toLieHom

@[simp, grind =] theorem mem_derivationMatrixSubalgebra_iff {M : Matrix ι ι R} :
    M ∈ derivationMatrixSubalgebra b ↔ Matrix.toLin b b M ∈ TauCeti.derivationLieAlgebra R A :=
  Iff.rfl

/-- The underlying `R`-submodule of `derivationMatrixSubalgebra b` is
`derivationMatrixSubmodule b`. -/
@[simp] theorem derivationMatrixSubalgebra_toSubmodule :
    (derivationMatrixSubalgebra b : Submodule R (Matrix ι ι R)) = derivationMatrixSubmodule b :=
  rfl

/-- Canonical Lie algebra isomorphism between `TauCeti.derivationLieAlgebra R A` and the matrix
Lie subalgebra `derivationMatrixSubalgebra b`. -/
@[expose] noncomputable def derivationLieAlgebraEquivMatrix :
    TauCeti.derivationLieAlgebra R A ≃ₗ⁅R⁆ derivationMatrixSubalgebra b :=
  (LieEquiv.ofSubalgebras (derivationMatrixSubalgebra b) (TauCeti.derivationLieAlgebra R A)
    (Matrix.toLinAlgEquiv b).toLieEquiv <| by
      ext D
      obtain ⟨M, rfl⟩ := (Matrix.toLinAlgEquiv b).toLieEquiv.surjective D
      simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
        exists_eq_right, mem_derivationMatrixSubalgebra_iff]
      rfl).symm

@[simp, grind =] theorem derivationLieAlgebraEquivMatrix_apply
    (D : TauCeti.derivationLieAlgebra R A) :
    ((derivationLieAlgebraEquivMatrix b D : derivationMatrixSubalgebra b) : Matrix ι ι R) =
      LinearMap.toMatrix b b (D : Module.End R A) := by
  change (((Matrix.toLinAlgEquiv b).toLieEquiv.symm (D : Module.End R A) : Matrix ι ι R)) = _
  rfl

@[simp, grind =] theorem derivationLieAlgebraEquivMatrix_symm_apply
    (M : derivationMatrixSubalgebra b) :
    (((derivationLieAlgebraEquivMatrix b).symm M : TauCeti.derivationLieAlgebra R A) :
      Module.End R A) = Matrix.toLin b b (M : Matrix ι ι R) :=
  rfl

/-- The dimension `Module.finrank R (TauCeti.derivationLieAlgebra R A)` equals
`Module.finrank R (derivationMatrixSubmodule b)`. -/
theorem finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule :
    Module.finrank R (TauCeti.derivationLieAlgebra R A) =
      Module.finrank R (derivationMatrixSubmodule b) :=
  (derivationLieAlgebraEquivMatrix b).toLinearEquiv.finrank_eq

end MatrixSubalgebra

end DerivationMatrix

/-! ### 4. Characteristic- and Dimension-Sharpness Witnesses -/

section Witnesses

private def basisVecFin {R : Type*} [CommRing R] {n : ℕ}
    (mul : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)) (i : Fin n) :
    LinearMap.BilinAlg mul := ⟨fun j ↦ if j = i then 1 else 0⟩

/-- One-dimensional commutative multiplication `x 0 * y 0` on `Fin 1 → ZMod 3`, demonstrating that
`IsMockLieAlg` does not imply `IsTwoStepNilpotentAlg` in characteristic `3`. -/
@[expose] def charThreeUnitMul :
    (Fin 1 → ZMod 3) →ₗ[ZMod 3] (Fin 1 → ZMod 3) →ₗ[ZMod 3] (Fin 1 → ZMod 3) where
  toFun x :=
    { toFun := fun y _ ↦ x 0 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i; simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp; ring }
  map_add' _ _ := by ext y i; fin_cases i; simp; ring
  map_smul' _ _ := by ext y i; fin_cases i; simp; ring

/-- Coordinate evaluation formula for `charThreeUnitMul`. -/
@[simp, grind =] theorem charThreeUnitMul_apply (x y : Fin 1 → ZMod 3) (i : Fin 1) :
    charThreeUnitMul x y i = x 0 * y 0 := rfl

/-- `charThreeUnitMul` defines a Mock-Lie algebra over `ZMod 3`. -/
theorem isMockLieAlg_charThreeUnit :
    IsMockLieAlg (LinearMap.BilinAlg charThreeUnitMul) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i; simp [charThreeUnitMul_apply, mul_comm]
  · ext i; fin_cases i
    simp only [algJacobian_apply, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
      LinearMap.BilinAlg.zero_val, Pi.zero_apply]
    have h3 : ∀ a : ZMod 3, a + a + a = 0 := by decide
    have hid : charThreeUnitMul (charThreeUnitMul x.val y.val) z.val 0 +
        charThreeUnitMul (charThreeUnitMul y.val z.val) x.val 0 +
        charThreeUnitMul (charThreeUnitMul z.val x.val) y.val 0 =
        (x.val 0 * y.val 0 * z.val 0) + (x.val 0 * y.val 0 * z.val 0) +
        (x.val 0 * y.val 0 * z.val 0) := by
      simp only [charThreeUnitMul_apply]
      ring
    exact hid.trans (h3 (x.val 0 * y.val 0 * z.val 0))

/-- `charThreeUnitMul` is not two-step nilpotent. -/
theorem not_isTwoStepNilpotentAlg_charThreeUnit :
    ¬ IsTwoStepNilpotentAlg (LinearMap.BilinAlg charThreeUnitMul) := by
  intro h
  let e0 := basisVecFin charThreeUnitMul 0
  have h0 := congrArg (fun v : LinearMap.BilinAlg charThreeUnitMul ↦ v.val 0) (h e0 e0 e0).1
  simp only [LinearMap.BilinAlg.mul_val, charThreeUnitMul_apply, LinearMap.BilinAlg.zero_val,
    Pi.zero_apply] at h0
  change (if (0 : Fin 1) = 0 then (1 : ZMod 3) else 0) * _ * _ = 0 at h0
  revert h0; decide

/-- Two-dimensional multiplication `(0, x 0 * y 1 + x 1 * y 0)` on `Fin 2 → ZMod 2`, demonstrating
that `IsMockLieAlg` does not imply `IsTwoStepNilpotentAlg` in characteristic `2`. -/
@[expose] def charTwoNonNilpMul :
    (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => 0 | 1 => x 0 * y 1 + x 1 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp; ring

/-- Coordinate evaluation formula for `charTwoNonNilpMul`. -/
@[simp, grind =] theorem charTwoNonNilpMul_apply (x y : Fin 2 → ZMod 2) (i : Fin 2) :
    charTwoNonNilpMul x y i = match i with | 0 => 0 | 1 => x 0 * y 1 + x 1 * y 0 := rfl

/-- `charTwoNonNilpMul` defines a Mock-Lie algebra over `ZMod 2`. -/
theorem isMockLieAlg_charTwoNonNilp :
    IsMockLieAlg (LinearMap.BilinAlg charTwoNonNilpMul) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp [charTwoNonNilpMul_apply]; ring
  · ext i; fin_cases i
    · simp [algJacobian_apply, charTwoNonNilpMul_apply]
    · simp only [algJacobian_apply, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.mul_val,
        LinearMap.BilinAlg.zero_val, Pi.zero_apply, Pi.add_apply]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      have hc : charTwoNonNilpMul (charTwoNonNilpMul x.val y.val) z.val 1 +
          charTwoNonNilpMul (charTwoNonNilpMul y.val z.val) x.val 1 +
          charTwoNonNilpMul (charTwoNonNilpMul z.val x.val) y.val 1 =
          (x.val 0 * y.val 1 * z.val 0 + x.val 0 * y.val 1 * z.val 0) +
          (x.val 1 * y.val 0 * z.val 0 + x.val 1 * y.val 0 * z.val 0) +
          (y.val 0 * z.val 1 * x.val 0 + y.val 0 * z.val 1 * x.val 0) := by
        simp only [charTwoNonNilpMul_apply]
        ring
      change charTwoNonNilpMul (charTwoNonNilpMul x.val y.val) z.val 1 +
          charTwoNonNilpMul (charTwoNonNilpMul y.val z.val) x.val 1 +
          charTwoNonNilpMul (charTwoNonNilpMul z.val x.val) y.val 1 = 0
      rw [hc, h2 (x.val 0 * y.val 1 * z.val 0), h2 (x.val 1 * y.val 0 * z.val 0),
        h2 (y.val 0 * z.val 1 * x.val 0), add_zero, add_zero]

/-- `charTwoNonNilpMul` is not two-step nilpotent. -/
theorem not_isTwoStepNilpotentAlg_charTwoNonNilp :
    ¬ IsTwoStepNilpotentAlg (LinearMap.BilinAlg charTwoNonNilpMul) := by
  intro h
  let e0 := basisVecFin charTwoNonNilpMul 0
  let e1 := basisVecFin charTwoNonNilpMul 1
  have h1 := congrArg (fun v : LinearMap.BilinAlg charTwoNonNilpMul ↦ v.val 1) (h e0 e1 e0).1
  simp only [LinearMap.BilinAlg.mul_val, charTwoNonNilpMul_apply, LinearMap.BilinAlg.zero_val,
    Pi.zero_apply] at h1
  dsimp [e0, e1, basisVecFin] at h1
  revert h1; decide

/-- Five-dimensional commutative Mock-Lie multiplication on `Fin 5 → R` with nonzero basis
products `e₀ * e₀ = e₁`, `e₀ * e₂ = e₃ = e₂ * e₀`, `e₁ * e₂ = 2 e₄ = e₂ * e₁`, and
`e₀ * e₃ = -e₄ = e₃ * e₀`. -/
@[expose] def dimFiveNonTwoStepMul (R : Type*) [CommRing R] :
    (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => 0
        | 1 => x 0 * y 0
        | 2 => 0
        | 3 => x 0 * y 2 + x 2 * y 0
        | 4 => 2 * (x 1 * y 2 + x 2 * y 1) - (x 0 * y 3 + x 3 * y 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring

/-- Coordinate evaluation formula for `dimFiveNonTwoStepMul`. -/
@[simp, grind =] theorem dimFiveNonTwoStepMul_apply (R : Type*) [CommRing R] (x y : Fin 5 → R)
    (i : Fin 5) :
    dimFiveNonTwoStepMul R x y i = match i with
      | 0 => 0
      | 1 => x 0 * y 0
      | 2 => 0
      | 3 => x 0 * y 2 + x 2 * y 0
      | 4 => 2 * (x 1 * y 2 + x 2 * y 1) - (x 0 * y 3 + x 3 * y 0) := rfl

/-- Over any commutative ring `R`, `dimFiveNonTwoStepMul R` defines a Mock-Lie algebra. -/
theorem isMockLieAlg_dimFiveNonTwoStep (R : Type*) [CommRing R] :
    IsMockLieAlg (LinearMap.BilinAlg (dimFiveNonTwoStepMul R)) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · ext i; fin_cases i <;> simp [dimFiveNonTwoStepMul_apply] <;> ring
  · ext i; fin_cases i <;> simp [algJacobian_apply, dimFiveNonTwoStepMul_apply]; ring

/-- Over any nontrivial commutative ring `R`, `dimFiveNonTwoStepMul R` is not two-step nilpotent,
showing that dimension `≤ 4` in `IsMockLieAlg.isTwoStepNilpotentAlg_of_finrank_le_four` is sharp.
-/
theorem not_isTwoStepNilpotentAlg_dimFiveNonTwoStep (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsTwoStepNilpotentAlg (LinearMap.BilinAlg (dimFiveNonTwoStepMul R)) := by
  intro h
  let e0 := basisVecFin (dimFiveNonTwoStepMul R) 0
  let e2 := basisVecFin (dimFiveNonTwoStepMul R) 2
  have h4 := congrArg (fun v : LinearMap.BilinAlg (dimFiveNonTwoStepMul R) ↦ v.val 4)
    (h e0 e0 e2).2
  simp only [LinearMap.BilinAlg.mul_val, dimFiveNonTwoStepMul_apply, LinearMap.BilinAlg.zero_val,
    Pi.zero_apply] at h4
  dsimp [e0, e2, basisVecFin] at h4
  simp at h4

end Witnesses

end NonAssocAlg
