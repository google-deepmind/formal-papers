module

public import PaperLib.Algebra.HomAlgebra.HomNovikov

/-!
# Quadratic Hom-Novikov Algebras, Higher Yau Twists, and Nilpotency

Coordinate-free `R`-bilinear theory of quadratic Hom-Novikov algebras over an arbitrary commutative
ring `R`, without characteristic or finite-dimensionality assumptions, following Bordemann (1997),
Zhu--Chen (2007), Benayadi--Makhlouf (2014), and Yuan--You (2012):

1. **Quadratic Hom-Novikov predicates and untwisted bridges**: twisted bilinear invariance
   `B (μ x y) (α z) = B (α x) (μ y z)` and equivalence at `LinearMap.id` with
   `HomAlgebra.IsBilinInvariant` and `NovikovPoisson.IsQuadraticNovikovBilin`.
2. **Sub-adjacent quadratic Hom-Lie algebras and quadratic Novikov Lie twists**: sub-adjacent
   quadratic Lie structure of quadratic Novikov algebras, `B`-self-adjoint automorphism twists, and
   sub-adjacent quadratic Hom-Lie structure `(commBilin μ, α, B_α)` of quadratic Hom-Novikov
   algebras with bijective `B`-self-adjoint twisting map.
3. **Regular/involutive untwisting, Yau twisting, and higher Yau twists**: untwisting via `α⁻¹` or
   an involution `α`, Yau twisting from quadratic Novikov algebras, and two-parameter higher twists
   `(twistBilin μ (α ^ n), α ^ (n + 1), twistBilinForm B (α ^ (2 * k)))` specialized to `k = n`,
   `n = 1`, and odd `n`.
4. **Central derived submodule and two-step Hom-Lie nilpotence**: inclusion
   `[A, A] ≤ novikovCenter μ ≤ homLieCenter (commBilin μ)` and `2`-step Hom-Lie nilpotence for
   every regular quadratic Hom-Novikov algebra (without assuming `B`-self-adjointness of `α`).
5. **Exponent-sharpness counterexample and noncommutative regular witness**: failure of
   `IsHomBilinInvariant` for `B_{α^{n+1}}` at every even `n` on `R × R`, and noncommutative
   witnesses `Q6 R` and `Q6 R × Q6 R` with nontrivial derived submodules over every nontrivial `R`.

## Main declarations

- `HomAlgebra.IsHomBilinInvariant`, `HomAlgebra.isHomBilinInvariant_id_iff`,
  `HomAlgebra.IsHomBilinInvariant.commBilin`, `HomAlgebra.IsQuadraticHomNovikov`,
  `HomAlgebra.isQuadraticHomNovikov_id_iff`, `HomAlgebra.IsMultiplicativeQuadraticHomNovikov`,
  `HomAlgebra.isMultiplicativeQuadraticHomNovikov_id_iff`.
- `HomAlgebra.isQuadraticLie_commBilin_of_isQuadraticNovikovBilin`,
  `HomAlgebra.isQuadraticHomLie_twistBilin_commBilin_of_isQuadraticNovikovBilin`,
  `HomAlgebra.IsQuadraticHomNovikov.isQuadraticHomLie_commBilin`,
  `HomAlgebra.IsMultiplicativeQuadraticHomNovikov.isQuadraticHomLie_commBilin`.
- `HomAlgebra.IsMultiplicativeQuadraticHomNovikov.isQuadraticNovikovBilin_twistBilin_symm`,
  `HomAlgebra.IsInvolutiveHomNovikov.isQuadraticNovikovBilin_twistBilin`,
  `HomAlgebra.IsMultiplicative.isMultiplicativeQuadraticHomNovikov_twistBilin_of_quadraticNovikov`,
  `HomAlgebra.isMultiplicativeQuadraticHomNovikov_twistBilin_of_isQuadraticNovikovBilin`,
  `HomAlgebra.IsTwistedSelfAdjoint.twistBilinForm_pow`,
  `HomAlgebra.IsTwistedSelfAdjoint.twistBilinForm_pow_two_mul`,
  `HomAlgebra.IsMultiplicativeQuadraticHomNovikov.twistBilin_pow_two_mul`,
  `HomAlgebra.IsMultiplicativeQuadraticHomNovikov.twistBilin_pow`,
  `HomAlgebra.IsMultiplicativeQuadraticHomNovikov.twistBilin_self_sq`,
  `HomAlgebra.IsMultiplicativeQuadraticHomNovikov.twistBilin_pow_of_odd`.
- `HomAlgebra.novikovCenter_twistBilin_equiv`,
  `HomAlgebra.novikovCenter_le_homLieCenter_commBilin`,
  `HomAlgebra.commBilin_mem_novikovCenter`,
  `HomAlgebra.derived_commBilin_le_novikovCenter`,
  `HomAlgebra.isStepNilpotentHomLie_two_commBilin`,
  `HomAlgebra.isStepNilpotentHomLie_two_commBilin_of_isQuadraticNovikovBilin`,
  `HomAlgebra.isStepNilpotentHomLie_two_twistBilin_commBilin_of_isQuadraticNovikovBilin`.
- `HomAlgebra.swapEquiv`, `HomAlgebra.swapProdMul`, `HomAlgebra.dotFormProd`,
  `HomAlgebra.isMultiplicativeQuadraticHomNovikov_swapProdMul`,
  `HomAlgebra.isInvolutiveHomNovikov_swapProdMul`,
  `HomAlgebra.isTwistedSelfAdjoint_dotFormProd_swapEquiv`,
  `HomAlgebra.not_isHomBilinInvariant_twistBilin_swapProdMul_of_even`,
  `HomAlgebra.Q6`, `HomAlgebra.q6Mul`, `HomAlgebra.q6Form`,
  `HomAlgebra.isQuadraticNovikovBilin_q6`, `HomAlgebra.commBilin_q6Mul_ne_zero`,
  `HomAlgebra.derived_commBilin_q6Mul_eq_novikovCenter`,
  `HomAlgebra.q6SwapEquiv`, `HomAlgebra.q6ProdMul`, `HomAlgebra.q6TwistMul`,
  `HomAlgebra.q6SumForm`, `HomAlgebra.isMultiplicativeQuadraticHomNovikov_q6TwistMul`,
  `HomAlgebra.isInvolutiveHomNovikov_q6TwistMul`,
  `HomAlgebra.isTwistedSelfAdjoint_q6SumForm_q6SwapEquiv`,
  `HomAlgebra.q6SwapEquiv_toLinearMap_ne_id`,
  `HomAlgebra.derived_commBilin_q6TwistMul_ne_bot`.

## References

* Lamei Yuan, Hong You, *Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras*, arXiv:1204.6373
  (2012) (source licensed under CC BY 3.0).
-/

public section

namespace HomAlgebra

/-! ### 1. Quadratic Hom-Novikov Predicates and Untwisted Bridges -/

section Predicates
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A bilinear form `B` on `A` is Hom-invariant with respect to `(μ, α)` if
`B (μ x y) (α z) = B (α x) (μ y z)` for all `x, y, z : A`. -/
@[expose] def IsHomBilinInvariant (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) : Prop :=
  ∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z)

/-- Definitional unfolding of `HomAlgebra.IsHomBilinInvariant`. -/
theorem isHomBilinInvariant_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) :
    IsHomBilinInvariant μ α B = ∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z) := rfl

/-- Pointwise characterization of `HomAlgebra.IsHomBilinInvariant`. -/
@[grind =] theorem isHomBilinInvariant_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} :
    IsHomBilinInvariant μ α B ↔ ∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z) := Iff.rfl

/-- Hom-invariance at `LinearMap.id` coincides with untwisted invariance `IsBilinInvariant`. -/
theorem isHomBilinInvariant_id_iff (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    IsHomBilinInvariant μ LinearMap.id B ↔ IsBilinInvariant μ B := by
  simp only [isHomBilinInvariant_iff, isBilinInvariant_iff, LinearMap.id_apply]

/-- Any symmetric `R`-bilinear form `B` that is Hom-invariant for `(μ, α)` is also Hom-invariant
for the commutator bracket `(commBilin μ, α)`. -/
theorem IsHomBilinInvariant.commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (hinv : IsHomBilinInvariant μ α B) (hB : B.IsSymm) :
    IsHomBilinInvariant (commBilin μ) α B := fun x y z ↦ by
  simp only [commBilin_apply, map_sub, LinearMap.sub_apply]
  rw [hinv x y z, hinv y x z, hB.eq (α y) (μ x z), hinv x z y]

/-- A quadruple `(A, μ, α, B)` is a *quadratic Hom-Novikov `R`-algebra* (Yuan--You) if `(μ, α)` is
a Hom-Novikov `R`-algebra and `B` is a symmetric, nondegenerate, Hom-invariant `R`-bilinear
form. -/
@[expose] def IsQuadraticHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) : Prop :=
  IsHomNovikov μ α ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsHomBilinInvariant μ α B

/-- Definitional unfolding of `HomAlgebra.IsQuadraticHomNovikov`. -/
theorem isQuadraticHomNovikov_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) :
    IsQuadraticHomNovikov μ α B =
      (IsHomNovikov μ α ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsHomBilinInvariant μ α B) := rfl

/-- Characterization of `HomAlgebra.IsQuadraticHomNovikov`. -/
@[simp, grind =] theorem isQuadraticHomNovikov_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} :
    IsQuadraticHomNovikov μ α B ↔
      IsHomNovikov μ α ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsHomBilinInvariant μ α B := Iff.rfl

/-- Underlying `IsHomNovikov` structure of a quadratic Hom-Novikov algebra. -/
theorem IsQuadraticHomNovikov.isHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticHomNovikov μ α B) : IsHomNovikov μ α := h.1

/-- Symmetry of the bilinear form in a quadratic Hom-Novikov algebra. -/
theorem IsQuadraticHomNovikov.isSymm {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticHomNovikov μ α B) : B.IsSymm := h.2.1

/-- Nondegeneracy of the bilinear form in a quadratic Hom-Novikov algebra. -/
theorem IsQuadraticHomNovikov.nondegenerate {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticHomNovikov μ α B) : B.Nondegenerate := h.2.2.1

/-- Hom-invariance of the bilinear form in a quadratic Hom-Novikov algebra. -/
theorem IsQuadraticHomNovikov.homInvariant {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (h : IsQuadraticHomNovikov μ α B) :
    IsHomBilinInvariant μ α B := h.2.2.2

/-- Quadratic Hom-Novikov structure at `LinearMap.id` is equivalent to
`NovikovPoisson.IsQuadraticNovikovBilin`. -/
theorem isQuadraticHomNovikov_id_iff (μ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    IsQuadraticHomNovikov μ LinearMap.id B ↔ NovikovPoisson.IsQuadraticNovikovBilin μ B := by
  rw [isQuadraticHomNovikov_iff, NovikovPoisson.isQuadraticNovikovBilin_iff, isHomNovikov_id_iff,
    isHomBilinInvariant_id_iff, isBilinInvariant_iff]

/-- A quadratic Hom-Novikov `R`-algebra `(μ, α, B)` is *multiplicative* if `(μ, α)` is a
multiplicative Hom-Novikov `R`-algebra. -/
@[expose] def IsMultiplicativeQuadraticHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) : Prop :=
  IsMultiplicativeHomNovikov μ α ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsHomBilinInvariant μ α B

/-- Definitional unfolding of `HomAlgebra.IsMultiplicativeQuadraticHomNovikov`. -/
theorem isMultiplicativeQuadraticHomNovikov_def (μ : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) :
    IsMultiplicativeQuadraticHomNovikov μ α B =
      (IsMultiplicativeHomNovikov μ α ∧ B.IsSymm ∧ B.Nondegenerate ∧
        IsHomBilinInvariant μ α B) := rfl

/-- Characterization of `HomAlgebra.IsMultiplicativeQuadraticHomNovikov`. -/
@[simp, grind =] theorem isMultiplicativeQuadraticHomNovikov_iff {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A} :
    IsMultiplicativeQuadraticHomNovikov μ α B ↔
      IsMultiplicativeHomNovikov μ α ∧ B.IsSymm ∧ B.Nondegenerate ∧
        IsHomBilinInvariant μ α B := Iff.rfl

/-- Underlying `IsMultiplicativeHomNovikov` structure of a multiplicative quadratic Hom-Novikov
algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.isMultiplicativeHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A}
    (h : IsMultiplicativeQuadraticHomNovikov μ α B) : IsMultiplicativeHomNovikov μ α := h.1

/-- Underlying `IsQuadraticHomNovikov` structure of a multiplicative quadratic Hom-Novikov
algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.isQuadraticHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A}
    (h : IsMultiplicativeQuadraticHomNovikov μ α B) : IsQuadraticHomNovikov μ α B :=
  ⟨h.1.isHomNovikov, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Underlying multiplicativity `IsMultiplicative μ α` of a multiplicative quadratic Hom-Novikov
algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.isMultiplicative {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A}
    (h : IsMultiplicativeQuadraticHomNovikov μ α B) : IsMultiplicative μ α :=
  h.1.isMultiplicative

/-- Symmetry of the bilinear form in a multiplicative quadratic Hom-Novikov algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.isSymm {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (h : IsMultiplicativeQuadraticHomNovikov μ α B) : B.IsSymm :=
  h.2.1

/-- Nondegeneracy of the bilinear form in a multiplicative quadratic Hom-Novikov algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.nondegenerate {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A}
    (h : IsMultiplicativeQuadraticHomNovikov μ α B) : B.Nondegenerate := h.2.2.1

/-- Hom-invariance of the bilinear form in a multiplicative quadratic Hom-Novikov algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.homInvariant {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A}
    (h : IsMultiplicativeQuadraticHomNovikov μ α B) : IsHomBilinInvariant μ α B := h.2.2.2

/-- Multiplicative quadratic Hom-Novikov structure at `LinearMap.id` is equivalent to
`NovikovPoisson.IsQuadraticNovikovBilin`. -/
theorem isMultiplicativeQuadraticHomNovikov_id_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) :
    IsMultiplicativeQuadraticHomNovikov μ LinearMap.id B ↔
      NovikovPoisson.IsQuadraticNovikovBilin μ B := by
  rw [isMultiplicativeQuadraticHomNovikov_iff, NovikovPoisson.isQuadraticNovikovBilin_iff,
    isMultiplicativeHomNovikov_id_iff, isHomBilinInvariant_id_iff, isBilinInvariant_iff]

end Predicates

/-! ### 2. Sub-Adjacent Quadratic Hom-Lie Algebras and Quadratic Novikov Lie Twists -/

section SubAdjacentQuadraticHomLie
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The sub-adjacent commutator algebra `(commBilin μ, B)` of any quadratic Novikov `R`-algebra
`(μ, B)` is a quadratic Lie `R`-algebra. -/
theorem isQuadraticLie_commBilin_of_isQuadraticNovikovBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ B) :
    IsQuadraticLie (commBilin μ) B := by
  have hHN := (isQuadraticHomNovikov_id_iff μ B).mpr hQ
  exact isQuadraticLie_iff.mpr
    ⟨hHN.isHomNovikov.isHomLie_commBilin, commBilin_self_eq_zero μ, hQ.isSymm, hQ.nondegenerate,
      (isHomBilinInvariant_id_iff (commBilin μ) B).mp (hHN.homInvariant.commBilin hQ.isSymm)⟩

/-- Twisting the sub-adjacent commutator bracket of a quadratic Novikov `R`-algebra `(μ, B)` by any
`B`-self-adjoint Novikov automorphism `α : A ≃ₗ[R] A` yields a quadratic Hom-Lie `R`-algebra
`(twistBilin (commBilin μ) α.toLinearMap, α.toLinearMap, twistBilinForm B α.toLinearMap)`. -/
theorem isQuadraticHomLie_twistBilin_commBilin_of_isQuadraticNovikovBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ B)
    {α : A ≃ₗ[R] A} (hmult : IsMultiplicative μ α.toLinearMap)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) :
    IsQuadraticHomLie (twistBilin (commBilin μ) α.toLinearMap) α.toLinearMap
      (twistBilinForm B α.toLinearMap) :=
  (isQuadraticLie_commBilin_of_isQuadraticNovikovBilin hQ).isQuadraticHomLie_twist
    hmult.commBilin hadj

/-- **Sub-adjacent quadratic Hom-Lie theorem** (Yuan--You): for any quadratic Hom-Novikov
`R`-algebra `(μ, α.toLinearMap, B)` whose twisting map `α : A ≃ₗ[R] A` is `B`-self-adjoint,
`(commBilin μ, α.toLinearMap, twistBilinForm B α.toLinearMap)` is a quadratic Hom-Lie `R`-algebra
(without requiring multiplicativity of `α`). -/
theorem IsQuadraticHomNovikov.isQuadraticHomLie_commBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : IsQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) :
    IsQuadraticHomLie (commBilin μ) α.toLinearMap (twistBilinForm B α.toLinearMap) := by
  refine isQuadraticHomLie_iff.mpr
    ⟨hQ.isHomNovikov.isHomLie_commBilin, twistBilinForm_isSymm hQ.isSymm hadj,
      twistBilinForm_nondegenerate hQ.nondegenerate α, isBilinInvariant_iff.mpr fun x y z ↦ ?_,
      twistBilinForm_isTwistedSelfAdjoint hadj⟩
  simp only [twistBilinForm_apply]
  rw [isTwistedSelfAdjoint_iff.mp hadj (commBilin μ x y) z,
    hQ.homInvariant.commBilin hQ.isSymm x y z]

/-- Regular specialization of `IsQuadraticHomNovikov.isQuadraticHomLie_commBilin` for a
multiplicative quadratic Hom-Novikov `R`-algebra `(μ, α.toLinearMap, B)`. -/
theorem IsMultiplicativeQuadraticHomNovikov.isQuadraticHomLie_commBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) :
    IsQuadraticHomLie (commBilin μ) α.toLinearMap (twistBilinForm B α.toLinearMap) :=
  hQ.isQuadraticHomNovikov.isQuadraticHomLie_commBilin hadj

end SubAdjacentQuadraticHomLie

/-! ### 3. Regular/Involutive Untwisting, Yau Twisting, and Higher Yau Twists -/

section TwistingAndHigherTwists
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma bijective_pow {α : Module.End R A} (hα : Function.Bijective α) (m : ℕ) :
    Function.Bijective (α ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact Function.bijective_id
  | succ k ih => rw [pow_succ']; exact hα.comp ih

private lemma end_pow_add_apply (α : Module.End R A) (m n : ℕ) (x : A) :
    (α ^ (m + n)) x = (α ^ m) ((α ^ n) x) := by
  rw [pow_add, mul_apply_eq_comp]

private lemma end_pow_succ_apply (α : Module.End R A) (n : ℕ) (x : A) :
    (α ^ (n + 1)) x = α ((α ^ n) x) := by
  rw [pow_succ', mul_apply_eq_comp]

/-- **Regular quadratic Hom-Novikov untwisting**: for any regular quadratic Hom-Novikov `R`-algebra
`(μ, α.toLinearMap, B)`, `(twistBilin μ α.symm.toLinearMap, B)` is an untwisted quadratic Novikov
`R`-algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.isQuadraticNovikovBilin_twistBilin_symm
    {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) :
    NovikovPoisson.IsQuadraticNovikovBilin (twistBilin μ α.symm.toLinearMap) B := by
  have hsymm := isMultiplicative_iff.mp hQ.isMultiplicative.symm
  refine NovikovPoisson.isQuadraticNovikovBilin_iff.mpr
    ⟨hQ.isMultiplicativeHomNovikov.isLeftNovikovBilin_twistBilin_symm, hQ.isSymm,
      hQ.nondegenerate, fun x y z ↦ ?_⟩
  calc
    B (twistBilin μ α.symm.toLinearMap x y) z
        = B (μ (α.symm x) (α.symm y)) (α.toLinearMap (α.symm z)) := by
          simp only [twistBilin_apply, hsymm x y, LinearEquiv.coe_toLinearMap, α.apply_symm_apply]
    _ = B (α.toLinearMap (α.symm x)) (μ (α.symm y) (α.symm z)) :=
          hQ.homInvariant (α.symm x) (α.symm y) (α.symm z)
    _ = B x (twistBilin μ α.symm.toLinearMap y z) := by
          simp only [twistBilin_apply, hsymm y z, LinearEquiv.coe_toLinearMap, α.apply_symm_apply]

/-- **Involutive quadratic Hom-Novikov untwisting**: if `(μ, α)` is an involutive Hom-Novikov
`R`-algebra and `(μ, α, B)` is quadratic Hom-Novikov, then `(twistBilin μ α, B)` is an untwisted
quadratic Novikov `R`-algebra (without requiring `B`-self-adjointness of `α`). -/
theorem IsInvolutiveHomNovikov.isQuadraticNovikovBilin_twistBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A}
    (hinv : IsInvolutiveHomNovikov μ α) (hQ : IsQuadraticHomNovikov μ α B) :
    NovikovPoisson.IsQuadraticNovikovBilin (twistBilin μ α) B := by
  have hMQ : IsMultiplicativeQuadraticHomNovikov μ hinv.toLinearEquiv.toLinearMap B := by
    rw [hinv.toLinearEquiv_toLinearMap]
    exact ⟨hinv.isMultiplicativeHomNovikov, hQ.isSymm, hQ.nondegenerate, hQ.homInvariant⟩
  simpa only [hinv.toLinearEquiv_symm, hinv.toLinearEquiv_toLinearMap] using
    hMQ.isQuadraticNovikovBilin_twistBilin_symm

/-- **Yau twisting of quadratic Novikov algebras**: for any quadratic Novikov `R`-algebra `(μ₀, B)`
and `μ₀`-multiplicative endomorphism `α`, `(twistBilin μ₀ α, α, B)` is a multiplicative quadratic
Hom-Novikov `R`-algebra. -/
theorem IsMultiplicative.isMultiplicativeQuadraticHomNovikov_twistBilin_of_quadraticNovikov
    {μ₀ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A} {α : Module.End R A}
    (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ₀ B) (hmult : IsMultiplicative μ₀ α) :
    IsMultiplicativeQuadraticHomNovikov (twistBilin μ₀ α) α B := by
  have hm := isMultiplicative_iff.mp hmult
  refine ⟨hmult.isMultiplicativeHomNovikov_twistBilin_of_leftNovikov hQ.isLeftNovikovBilin,
    hQ.isSymm, hQ.nondegenerate, fun x y z ↦ ?_⟩
  simp only [twistBilin_apply, hm x y, hm y z, hQ.invariant (α x) (α y) (α z)]

/-- Regular specialization of Yau twisting for a Novikov automorphism `α : A ≃ₗ[R] A` of a
quadratic Novikov `R`-algebra `(μ₀, B)`. -/
theorem isMultiplicativeQuadraticHomNovikov_twistBilin_of_isQuadraticNovikovBilin
    {μ₀ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A} {α : A ≃ₗ[R] A}
    (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ₀ B)
    (hmult : IsMultiplicative μ₀ α.toLinearMap) :
    IsMultiplicativeQuadraticHomNovikov (twistBilin μ₀ α.toLinearMap) α.toLinearMap B :=
  hmult.isMultiplicativeQuadraticHomNovikov_twistBilin_of_quadraticNovikov hQ

/-- If `α` is `B`-self-adjoint, then every power `α ^ l` is self-adjoint with respect to every
power-shifted form `twistBilinForm B (α ^ m)`. -/
theorem IsTwistedSelfAdjoint.twistBilinForm_pow {B : LinearMap.BilinForm R A}
    {α : Module.End R A} (hadj : IsTwistedSelfAdjoint B α) (m l : ℕ) :
    IsTwistedSelfAdjoint (twistBilinForm B (α ^ m)) (α ^ l) :=
  isTwistedSelfAdjoint_iff.mpr fun x y ↦ by
    simp only [twistBilinForm_apply, ← end_pow_add_apply, add_comm m l]
    rw [end_pow_add_apply, isTwistedSelfAdjoint_iff.mp (hadj.pow l) ((α ^ m) x) y]

/-- Even-power specialization of `IsTwistedSelfAdjoint.twistBilinForm_pow`: for `B`-self-adjoint
`α`, `α ^ (n + 1)` is self-adjoint with respect to `twistBilinForm B (α ^ (2 * k))` for all
`n k : ℕ`. -/
theorem IsTwistedSelfAdjoint.twistBilinForm_pow_two_mul {B : LinearMap.BilinForm R A}
    {α : Module.End R A} (hadj : IsTwistedSelfAdjoint B α) (n k : ℕ) :
    IsTwistedSelfAdjoint (twistBilinForm B (α ^ (2 * k))) (α ^ (n + 1)) :=
  hadj.twistBilinForm_pow (2 * k) (n + 1)

/-- **Two-parameter Hom-invariance of higher Yau twists**: if `B` is Hom-invariant for `(μ, α)`,
`α` is `μ`-multiplicative, and `α` is `B`-self-adjoint, then `twistBilinForm B (α ^ (2 * k))` is
Hom-invariant for `(twistBilin μ (α ^ n), α ^ (n + 1))` for all `n k : ℕ`. -/
theorem IsHomBilinInvariant.twistBilin_pow_two_mul {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    {B : LinearMap.BilinForm R A} (hinv : IsHomBilinInvariant μ α B)
    (hmult : IsMultiplicative μ α) (hadj : IsTwistedSelfAdjoint B α) (n k : ℕ) :
    IsHomBilinInvariant (twistBilin μ (α ^ n)) (α ^ (n + 1))
      (twistBilinForm B (α ^ (2 * k))) := fun x y z ↦ by
  have hadj_k := isTwistedSelfAdjoint_iff.mp (hadj.pow k)
  have hmult_kn := isMultiplicative_iff.mp (hmult.pow (k + n))
  have h2k : 2 * k = k + k := Nat.two_mul k
  have hkn1 : k + (n + 1) = (k + n) + 1 := by omega
  have hsum : k + ((k + n) + 1) = 2 * k + (n + 1) := by omega
  calc
    twistBilinForm B (α ^ (2 * k)) (twistBilin μ (α ^ n) x y) ((α ^ (n + 1)) z)
        = B ((α ^ k) ((α ^ k) ((α ^ n) (μ x y)))) ((α ^ (n + 1)) z) := by
          simp only [twistBilinForm_apply, twistBilin_apply, h2k, end_pow_add_apply]
    _ = B ((α ^ (k + n)) (μ x y)) ((α ^ (k + (n + 1))) z) := by
          rw [hadj_k, ← end_pow_add_apply, ← end_pow_add_apply]
    _ = B (μ ((α ^ (k + n)) x) ((α ^ (k + n)) y)) (α ((α ^ (k + n)) z)) := by
          rw [hmult_kn x y, hkn1, end_pow_succ_apply]
    _ = B (α ((α ^ (k + n)) x)) (μ ((α ^ (k + n)) y) ((α ^ (k + n)) z)) :=
          hinv ((α ^ (k + n)) x) ((α ^ (k + n)) y) ((α ^ (k + n)) z)
    _ = B ((α ^ ((k + n) + 1)) x) ((α ^ k) ((α ^ n) (μ y z))) := by
          rw [← end_pow_succ_apply α (k + n) x, ← hmult_kn y z, end_pow_add_apply α k n (μ y z)]
    _ = B ((α ^ (k + ((k + n) + 1))) x) ((α ^ n) (μ y z)) := by
          rw [← hadj_k, ← end_pow_add_apply]
    _ = twistBilinForm B (α ^ (2 * k)) ((α ^ (n + 1)) x) (twistBilin μ (α ^ n) y z) := by
          simp only [twistBilinForm_apply, twistBilin_apply, hsum, end_pow_add_apply]

/-- **Higher Yau twists of regular quadratic Hom-Novikov algebras** (two-parameter family): for any
regular quadratic Hom-Novikov `R`-algebra `(μ, α.toLinearMap, B)` with `B`-self-adjoint `α` and any
`n k : ℕ`, `(twistBilin μ (α.toLinearMap ^ n), α.toLinearMap ^ (n + 1),
twistBilinForm B (α.toLinearMap ^ (2 * k)))` is a regular quadratic Hom-Novikov `R`-algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.twistBilin_pow_two_mul {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) (n k : ℕ) :
    IsMultiplicativeQuadraticHomNovikov (twistBilin μ (α.toLinearMap ^ n))
      (α.toLinearMap ^ (n + 1)) (twistBilinForm B (α.toLinearMap ^ (2 * k))) :=
  ⟨hQ.isMultiplicativeHomNovikov.twistBilin_pow n,
    twistBilinForm_isSymm hQ.isSymm (hadj.pow (2 * k)),
    twistBilinForm_nondegenerate_of_bijective hQ.nondegenerate
      (bijective_pow α.bijective (2 * k)),
    hQ.homInvariant.twistBilin_pow_two_mul hQ.isMultiplicative hadj n k⟩

/-- Diagonal `k = n` specialization of `twistBilin_pow_two_mul`: for every `n : ℕ`,
`(twistBilin μ (α.toLinearMap ^ n), α.toLinearMap ^ (n + 1),
twistBilinForm B (α.toLinearMap ^ (2 * n)))` is a regular quadratic Hom-Novikov `R`-algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.twistBilin_pow {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) (n : ℕ) :
    IsMultiplicativeQuadraticHomNovikov (twistBilin μ (α.toLinearMap ^ n))
      (α.toLinearMap ^ (n + 1)) (twistBilinForm B (α.toLinearMap ^ (2 * n))) :=
  hQ.twistBilin_pow_two_mul hadj n n

/-- First higher Yau twist (`n = 1` specialization of `twistBilin_pow`):
`(twistBilin μ α.toLinearMap, α.toLinearMap ^ 2, twistBilinForm B (α.toLinearMap ^ 2))` is a
regular quadratic Hom-Novikov `R`-algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.twistBilin_self_sq {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) :
    IsMultiplicativeQuadraticHomNovikov (twistBilin μ α.toLinearMap)
      (α.toLinearMap ^ 2) (twistBilinForm B (α.toLinearMap ^ 2)) := by
  simpa only [pow_one, mul_one] using hQ.twistBilin_pow hadj 1

/-- Odd-degree specialization of `twistBilin_pow_two_mul`: when `Odd n`, `n + 1` is even, so
`(twistBilin μ (α.toLinearMap ^ n), α.toLinearMap ^ (n + 1),
twistBilinForm B (α.toLinearMap ^ (n + 1)))` is a regular quadratic Hom-Novikov `R`-algebra. -/
theorem IsMultiplicativeQuadraticHomNovikov.twistBilin_pow_of_odd {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : IsTwistedSelfAdjoint B α.toLinearMap) {n : ℕ} (hn : Odd n) :
    IsMultiplicativeQuadraticHomNovikov (twistBilin μ (α.toLinearMap ^ n))
      (α.toLinearMap ^ (n + 1)) (twistBilinForm B (α.toLinearMap ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  simpa only [hm] using hQ.twistBilin_pow_two_mul hadj (2 * m + 1) (m + 1)

end TwistingAndHigherTwists

/-! ### 4. Central Derived Submodule and Two-Step Hom-Lie Nilpotence -/

section Nilpotency
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Twisting an `R`-bilinear operation `μ` by a linear equivalence `α : A ≃ₗ[R] A` leaves the
two-sided annihilator center `NovikovPoisson.novikovCenter` unchanged. -/
theorem novikovCenter_twistBilin_equiv (μ : A →ₗ[R] A →ₗ[R] A) (α : A ≃ₗ[R] A) :
    NovikovPoisson.novikovCenter (twistBilin μ α.toLinearMap) = NovikovPoisson.novikovCenter μ := by
  ext x
  simp only [NovikovPoisson.mem_novikovCenter_iff, twistBilin_apply, LinearEquiv.coe_toLinearMap,
    map_eq_zero_iff α α.injective]

/-- Unconditional inclusion of the two-sided multiplication center `NovikovPoisson.novikovCenter μ`
in the Hom-Lie center `homLieCenter (commBilin μ)`. -/
theorem novikovCenter_le_homLieCenter_commBilin (μ : A →ₗ[R] A →ₗ[R] A) :
    NovikovPoisson.novikovCenter μ ≤ homLieCenter (commBilin μ) := fun x hx ↦ by
  rw [mem_homLieCenter_iff]
  intro y
  obtain ⟨hxy, hyx⟩ := NovikovPoisson.mem_novikovCenter_iff.mp hx y
  rw [commBilin_apply, hxy, hyx, sub_self]

/-- In any regular quadratic Hom-Novikov `R`-algebra `(μ, α.toLinearMap, B)` (without assuming
`B`-self-adjointness of `α`), every commutator `commBilin μ y z` belongs to
`NovikovPoisson.novikovCenter μ`. -/
theorem commBilin_mem_novikovCenter {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (y z : A) :
    commBilin μ y z ∈ NovikovPoisson.novikovCenter μ := by
  have hQ₀ := hQ.isQuadraticNovikovBilin_twistBilin_symm
  have hmem := hQ₀.comm_mem_novikovCenter (α y) (α z)
  rw [novikovCenter_twistBilin_equiv] at hmem
  have hmult (u v : A) : μ (α u) (α v) = α (μ u v) :=
    (isMultiplicative_iff.mp hQ.isMultiplicative u v).symm
  have heq : twistBilin μ α.symm.toLinearMap (α y) (α z) -
      twistBilin μ α.symm.toLinearMap (α z) (α y) = commBilin μ y z := by
    simp only [twistBilin_apply, commBilin_apply, LinearEquiv.coe_toLinearMap]
    rw [hmult y z, hmult z y, α.symm_apply_apply, α.symm_apply_apply]
  rwa [heq] at hmem

/-- In any regular quadratic Hom-Novikov `R`-algebra `(μ, α.toLinearMap, B)`, the derived submodule
`[A, A] = Submodule.map₂ (commBilin μ) ⊤ ⊤` is contained in `NovikovPoisson.novikovCenter μ`. -/
theorem derived_commBilin_le_novikovCenter {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) :
    Submodule.map₂ (commBilin μ) ⊤ ⊤ ≤ NovikovPoisson.novikovCenter μ :=
  Submodule.map₂_le.mpr fun y _ z _ ↦ commBilin_mem_novikovCenter hQ y z

/-- **Two-step Hom-Lie nilpotence**: for any regular quadratic Hom-Novikov `R`-algebra
`(μ, α.toLinearMap, B)`, the sub-adjacent Hom-Lie bracket `commBilin μ` is `2`-step nilpotent. -/
theorem isStepNilpotentHomLie_two_commBilin {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) :
    IsStepNilpotentHomLie (commBilin μ) 2 :=
  isStepNilpotentHomLie_two_of_derived_le_center (isSkewBilin_commBilin μ)
    ((derived_commBilin_le_novikovCenter hQ).trans (novikovCenter_le_homLieCenter_commBilin μ))

/-- Untwisted specialization: the sub-adjacent Lie bracket `commBilin μ` of any quadratic Novikov
`R`-algebra `(μ, B)` is `2`-step nilpotent. -/
theorem isStepNilpotentHomLie_two_commBilin_of_isQuadraticNovikovBilin {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ B) :
    IsStepNilpotentHomLie (commBilin μ) 2 :=
  isStepNilpotentHomLie_two_commBilin (α := LinearEquiv.refl R A)
    ((isMultiplicativeQuadraticHomNovikov_id_iff μ B).mpr hQ)

/-- For any quadratic Novikov `R`-algebra `(μ, B)` and Novikov automorphism `α : A ≃ₗ[R] A`, the
twisted commutator bracket `twistBilin (commBilin μ) α.toLinearMap` is `2`-step Hom-Lie
nilpotent. -/
theorem isStepNilpotentHomLie_two_twistBilin_commBilin_of_isQuadraticNovikovBilin
    {μ : A →ₗ[R] A →ₗ[R] A} {B : LinearMap.BilinForm R A} {α : A ≃ₗ[R] A}
    (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ B)
    (hmult : IsMultiplicative μ α.toLinearMap) :
    IsStepNilpotentHomLie (twistBilin (commBilin μ) α.toLinearMap) 2 := by
  rw [← commBilin_twistBilin]
  exact isStepNilpotentHomLie_two_commBilin
    (isMultiplicativeQuadraticHomNovikov_twistBilin_of_isQuadraticNovikovBilin hQ hmult)

end Nilpotency

/-! ### 5. Exponent-Sharpness Counterexample (`R × R`) and Noncommutative Witness (`Q6 R`) -/

section ExponentSharpness
variable (R : Type*) [CommRing R]

/-- Coordinate-swap `R`-linear equivalence `(x.1, x.2) ↦ (x.2, x.1)` on `R × R`. -/
@[expose] def swapEquiv : (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.2, x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (x.2, x.1)
  left_inv _ := Prod.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl

/-- Definitional evaluation of `HomAlgebra.swapEquiv`. -/
theorem swapEquiv_def (x : R × R) : swapEquiv R x = (x.2, x.1) := rfl

@[simp, grind =] theorem swapEquiv_apply (x : R × R) : swapEquiv R x = (x.2, x.1) := rfl

@[simp, grind =] theorem swapEquiv_symm : (swapEquiv R).symm = swapEquiv R := rfl

/-- `swapEquiv R` is an involution: `(swapEquiv R).toLinearMap ∘ (swapEquiv R).toLinearMap = id`. -/
theorem swapEquiv_comp_self :
    (swapEquiv R).toLinearMap.comp (swapEquiv R).toLinearMap = LinearMap.id := by
  apply LinearMap.ext; intro x; ext <;> rfl

/-- Even powers of `(swapEquiv R).toLinearMap` equal `LinearMap.id`. -/
theorem swapEquiv_pow_of_even {n : ℕ} (hn : Even n) :
    (swapEquiv R).toLinearMap ^ n = LinearMap.id := by
  obtain ⟨k, rfl⟩ := hn
  have hsq : (swapEquiv R).toLinearMap ^ 2 = 1 := by rw [sq]; exact swapEquiv_comp_self R
  rw [← two_mul, pow_mul, hsq, one_pow]; rfl

/-- Odd powers `(swapEquiv R).toLinearMap ^ (n + 1)` (for `Even n`) equal
`(swapEquiv R).toLinearMap`. -/
theorem swapEquiv_pow_succ_of_even {n : ℕ} (hn : Even n) :
    (swapEquiv R).toLinearMap ^ (n + 1) = (swapEquiv R).toLinearMap := by
  rw [pow_succ', swapEquiv_pow_of_even R hn]; rfl

/-- Swapped coordinatewise `R`-bilinear multiplication `(x, y) ↦ (x.2 * y.2, x.1 * y.1)` on
`R × R`. -/
@[expose] def swapProdMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ (x.2 * y.2, x.1 * y.1))
    (fun _ _ _ ↦ by ext <;> simp [add_mul])
    (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add])
    (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

/-- Definitional evaluation of `HomAlgebra.swapProdMul`. -/
theorem swapProdMul_def (x y : R × R) : swapProdMul R x y = (x.2 * y.2, x.1 * y.1) := rfl

@[simp, grind =]
theorem swapProdMul_apply (x y : R × R) : swapProdMul R x y = (x.2 * y.2, x.1 * y.1) := rfl

/-- Standard symmetric dot-product form `(x, y) ↦ x.1 * y.1 + x.2 * y.2` on `R × R`. -/
@[expose] def dotFormProd : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun x y ↦ x.1 * y.1 + x.2 * y.2)
    (fun x₁ x₂ y ↦ by dsimp; ring)
    (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by dsimp; ring)
    (fun r x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Definitional evaluation of `HomAlgebra.dotFormProd`. -/
theorem dotFormProd_def (x y : R × R) : dotFormProd R x y = x.1 * y.1 + x.2 * y.2 := rfl

@[simp, grind =]
theorem dotFormProd_apply (x y : R × R) : dotFormProd R x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- `(swapProdMul R, (swapEquiv R).toLinearMap)` is an involutive Hom-Novikov `R`-algebra on
`R × R`. -/
theorem isInvolutiveHomNovikov_swapProdMul :
    IsInvolutiveHomNovikov (swapProdMul R) (swapEquiv R).toLinearMap := by
  refine ⟨⟨isHomNovikov_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    isMultiplicative_iff.mpr fun x y ↦ ?_⟩, swapEquiv_comp_self R⟩ <;>
    (ext <;> simp <;> ring)

/-- `(swapEquiv R).toLinearMap` is self-adjoint with respect to `dotFormProd R`. -/
theorem isTwistedSelfAdjoint_dotFormProd_swapEquiv :
    IsTwistedSelfAdjoint (dotFormProd R) (swapEquiv R).toLinearMap :=
  isTwistedSelfAdjoint_iff.mpr fun x y ↦ by
    simp only [dotFormProd_apply, LinearEquiv.coe_toLinearMap, swapEquiv_apply]
    ring

/-- `(swapProdMul R, (swapEquiv R).toLinearMap, dotFormProd R)` is a regular quadratic Hom-Novikov
`R`-algebra over every commutative ring `R`. -/
theorem isMultiplicativeQuadraticHomNovikov_swapProdMul :
    IsMultiplicativeQuadraticHomNovikov (swapProdMul R) (swapEquiv R).toLinearMap
      (dotFormProd R) := by
  have hsymm : (dotFormProd R).IsSymm := ⟨fun x y ↦ by simp only [dotFormProd_apply]; ring⟩
  have hleft : LinearMap.SeparatingLeft (dotFormProd R) := fun x hx ↦
    Prod.ext (by simpa using hx (1, 0)) (by simpa using hx (0, 1))
  refine ⟨(isInvolutiveHomNovikov_swapProdMul R).isMultiplicativeHomNovikov, hsymm,
    ⟨hleft, fun y hy ↦ hleft y fun z ↦ (hsymm.eq y z).trans (hy z)⟩, fun x y z ↦ ?_⟩
  simp only [dotFormProd_apply, swapProdMul_apply, LinearEquiv.coe_toLinearMap, swapEquiv_apply]
  ring

end ExponentSharpness

section ExponentSharpnessNontrivial
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- **Sharpness of even exponents in `twistBilinForm B (α ^ (2 * n))`**: over any nontrivial
commutative ring `R` and for every even `n : ℕ`, replacing `α ^ (2 * n)` by `α ^ (n + 1)` on
`(swapProdMul R, swapEquiv R, dotFormProd R)` violates `IsHomBilinInvariant`, witnessed on
`(1, 0), (1, 0), (0, 1)`. -/
theorem not_isHomBilinInvariant_twistBilin_swapProdMul_of_even {n : ℕ} (hn : Even n) :
    ¬ IsHomBilinInvariant
        (twistBilin (swapProdMul R) ((swapEquiv R).toLinearMap ^ n))
        ((swapEquiv R).toLinearMap ^ (n + 1))
        (twistBilinForm (dotFormProd R) ((swapEquiv R).toLinearMap ^ (n + 1))) := by
  rw [swapEquiv_pow_of_even R hn, swapEquiv_pow_succ_of_even R hn, twistBilin_id]
  intro hinv
  have h10 := hinv (1, 0) (1, 0) (0, 1)
  simp only [twistBilinForm_apply, dotFormProd_apply, swapProdMul_apply,
      LinearEquiv.coe_toLinearMap,
    swapEquiv_apply, mul_one, mul_zero, add_zero] at h10
  exact one_ne_zero h10

end ExponentSharpnessNontrivial

section NoncommutativeWitness

/-- Underlying rank-`6` free `R`-module `(Fin 3 → R) × (Fin 3 → R)` of the noncommutative
quadratic Novikov algebra `Q₆(R)`. -/
abbrev Q6 (R : Type*) : Type _ := (Fin 3 → R) × (Fin 3 → R)

section Q6Defs
variable (R : Type*) [CommRing R]

private def q6Delta (j : Fin 3) : Fin 3 → R := fun i ↦ if i = j then 1 else 0

/-- Noncommutative `R`-bilinear multiplication on `Q6 R` with cyclic basis products
`e₀ * e₁ = f₂`, `e₁ * e₂ = f₀`, `e₂ * e₀ = f₁` and all other basis products zero. -/
@[expose] def q6Mul : Q6 R →ₗ[R] Q6 R →ₗ[R] Q6 R :=
  LinearMap.mk₂ R (fun x y ↦ (0, fun i ↦ x.1 (i + 1) * y.1 (i + 2)))
    (fun _ _ _ ↦ by ext i <;> simp [add_mul])
    (fun _ _ _ ↦ by ext i <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext i <;> simp [mul_add])
    (fun _ _ _ ↦ by ext i <;> simp [mul_left_comm])

/-- Definitional evaluation of `HomAlgebra.q6Mul`. -/
theorem q6Mul_def (x y : Q6 R) : q6Mul R x y = (0, fun i ↦ x.1 (i + 1) * y.1 (i + 2)) := rfl

@[simp, grind =]
theorem q6Mul_apply (x y : Q6 R) : q6Mul R x y = (0, fun i ↦ x.1 (i + 1) * y.1 (i + 2)) := rfl

/-- Symmetric hyperbolic `R`-bilinear form `∑ i : Fin 3, (x.1 i * y.2 i + x.2 i * y.1 i)` on
`Q6 R`. -/
@[expose] def q6Form : LinearMap.BilinForm R (Q6 R) :=
  LinearMap.mk₂ R (fun x y ↦ ∑ i : Fin 3, (x.1 i * y.2 i + x.2 i * y.1 i))
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Definitional evaluation of `HomAlgebra.q6Form`. -/
theorem q6Form_def (x y : Q6 R) :
    q6Form R x y = ∑ i : Fin 3, (x.1 i * y.2 i + x.2 i * y.1 i) := rfl

@[simp, grind =]
theorem q6Form_apply (x y : Q6 R) :
    q6Form R x y = ∑ i : Fin 3, (x.1 i * y.2 i + x.2 i * y.1 i) := rfl

/-- `(q6Mul R, q6Form R)` is a quadratic Novikov `R`-algebra on `Q6 R` over every commutative ring
`R`. -/
theorem isQuadraticNovikovBilin_q6 :
    NovikovPoisson.IsQuadraticNovikovBilin (q6Mul R) (q6Form R) := by
  have hLN : NovikovPoisson.IsLeftNovikovBilin (q6Mul R) :=
    NovikovPoisson.isLeftNovikovBilin_iff.mpr ⟨fun x y z ↦ by ext i <;> simp,
      fun x y z ↦ by ext i <;> simp⟩
  have hsymm : (q6Form R).IsSymm := ⟨fun x y ↦ by
    simp only [q6Form_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring⟩
  have hleft : LinearMap.SeparatingLeft (q6Form R) := fun x hx ↦ by
    ext j
    · have hj := hx (0, q6Delta R j)
      simp only [q6Form_apply, q6Delta, Pi.zero_apply, mul_zero, add_zero, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      exact hj
    · have hj := hx (q6Delta R j, 0)
      simp only [q6Form_apply, q6Delta, Pi.zero_apply, mul_zero, zero_add, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      exact hj
  refine NovikovPoisson.isQuadraticNovikovBilin_iff.mpr
    ⟨hLN, hsymm, ⟨hleft, fun y hy ↦ hleft y fun z ↦ (hsymm.eq y z).trans (hy z)⟩,
      fun x y z ↦ ?_⟩
  simp only [q6Form_apply, q6Mul_apply, Fin.sum_univ_three, Pi.zero_apply, zero_mul, mul_zero,
    zero_add, add_zero]
  change x.1 1 * y.1 2 * z.1 0 + x.1 2 * y.1 0 * z.1 1 + x.1 0 * y.1 1 * z.1 2 =
    x.1 0 * (y.1 1 * z.1 2) + x.1 1 * (y.1 2 * z.1 0) + x.1 2 * (y.1 0 * z.1 1)
  ring

/-- The two-sided Novikov center of `q6Mul R` equals the second-factor submodule `{x | x.1 = 0}`. -/
theorem novikovCenter_q6Mul :
    NovikovPoisson.novikovCenter (q6Mul R) =
      LinearMap.ker (LinearMap.fst R (Fin 3 → R) (Fin 3 → R)) := by
  ext x
  simp only [NovikovPoisson.mem_novikovCenter_iff, LinearMap.mem_ker, LinearMap.fst_apply]
  refine ⟨fun hx ↦ funext fun j ↦ ?_, fun hx y ↦ ?_⟩
  · have hj := congr(($((hx (q6Delta R (j + 1), 0)).1)).2 (j + 2))
    have h1 : j + 2 + 1 = j := by omega
    have h2 : j + 2 + 2 = j + 1 := by omega
    simp only [q6Mul_apply, Prod.snd_zero, Pi.zero_apply, h1, h2, q6Delta, ↓reduceIte,
      mul_one] at hj
    exact hj
  · exact ⟨by ext i <;> simp [hx], by ext i <;> simp [hx]⟩

/-- The derived submodule `[Q6 R, Q6 R]` of `commBilin (q6Mul R)` equals
`NovikovPoisson.novikovCenter (q6Mul R)`. -/
theorem derived_commBilin_q6Mul_eq_novikovCenter :
    Submodule.map₂ (commBilin (q6Mul R)) ⊤ ⊤ = NovikovPoisson.novikovCenter (q6Mul R) := by
  refine le_antisymm
    (derived_commBilin_le_novikovCenter (α := LinearEquiv.refl R (Q6 R))
      ((isMultiplicativeQuadraticHomNovikov_id_iff (q6Mul R) (q6Form R)).mpr
        (isQuadraticNovikovBilin_q6 R))) ?_
  rw [novikovCenter_q6Mul]
  intro x hx
  have hx1 : x.1 = 0 := hx
  have hgen (a b : Fin 3) : commBilin (q6Mul R) (q6Delta R a, 0) (q6Delta R b, 0) ∈
      Submodule.map₂ (commBilin (q6Mul R)) ⊤ ⊤ :=
    Submodule.apply_mem_map₂ _ trivial trivial
  have hx_eq : x = x.2 0 • commBilin (q6Mul R) (q6Delta R 1, 0) (q6Delta R 2, 0) +
      x.2 1 • commBilin (q6Mul R) (q6Delta R 2, 0) (q6Delta R 0, 0) +
      x.2 2 • commBilin (q6Mul R) (q6Delta R 0, 0) (q6Delta R 1, 0) := by
    refine Prod.ext (by simp [hx1]) (funext fun ⟨i, hi⟩ ↦ ?_)
    match i, hi with
    | 0, _ | 1, _ | 2, _ => simp [commBilin_apply, q6Delta]
  rw [hx_eq]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hgen 1 2)) (Submodule.smul_mem _ _ (hgen 2 0)))
    (Submodule.smul_mem _ _ (hgen 0 1))

/-- Factor-swap `R`-linear equivalence `(u, v) ↦ (v, u)` on `Q6 R × Q6 R`. -/
@[expose] def q6SwapEquiv : (Q6 R × Q6 R) ≃ₗ[R] (Q6 R × Q6 R) :=
  LinearEquiv.prodComm R (Q6 R) (Q6 R)

/-- Definitional unfolding of `HomAlgebra.q6SwapEquiv`. -/
theorem q6SwapEquiv_def : q6SwapEquiv R = LinearEquiv.prodComm R (Q6 R) (Q6 R) := rfl

@[simp, grind =] theorem q6SwapEquiv_apply (x : Q6 R × Q6 R) : q6SwapEquiv R x = (x.2, x.1) := rfl

@[simp, grind =] theorem q6SwapEquiv_symm : (q6SwapEquiv R).symm = q6SwapEquiv R := rfl

/-- Direct-product `R`-bilinear Novikov multiplication `(x, y) ↦ (q6Mul R x.1 y.1, q6Mul R x.2 y.2)`
on `Q6 R × Q6 R`. -/
@[expose] def q6ProdMul : (Q6 R × Q6 R) →ₗ[R] (Q6 R × Q6 R) →ₗ[R] (Q6 R × Q6 R) :=
  LinearMap.mk₂ R (fun x y ↦ (q6Mul R x.1 y.1, q6Mul R x.2 y.2))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
      Prod.mk_add_mk])
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      Prod.smul_mk])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk])
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk])

/-- Definitional evaluation of `HomAlgebra.q6ProdMul`. -/
theorem q6ProdMul_def (x y : Q6 R × Q6 R) :
    q6ProdMul R x y = (q6Mul R x.1 y.1, q6Mul R x.2 y.2) := rfl

@[simp, grind =]
theorem q6ProdMul_apply (x y : Q6 R × Q6 R) :
    q6ProdMul R x y = (q6Mul R x.1 y.1, q6Mul R x.2 y.2) := rfl

/-- Yau-twisted `R`-bilinear multiplication `twistBilin (q6ProdMul R) (q6SwapEquiv R).toLinearMap`
on `Q6 R × Q6 R`, sending `(x, y)` to `(q6Mul R x.2 y.2, q6Mul R x.1 y.1)`. -/
@[expose] def q6TwistMul : (Q6 R × Q6 R) →ₗ[R] (Q6 R × Q6 R) →ₗ[R] (Q6 R × Q6 R) :=
  twistBilin (q6ProdMul R) (q6SwapEquiv R).toLinearMap

/-- Definitional unfolding of `HomAlgebra.q6TwistMul`. -/
theorem q6TwistMul_def :
    q6TwistMul R = twistBilin (q6ProdMul R) (q6SwapEquiv R).toLinearMap := rfl

@[simp, grind =]
theorem q6TwistMul_apply (x y : Q6 R × Q6 R) :
    q6TwistMul R x y = (q6Mul R x.2 y.2, q6Mul R x.1 y.1) := rfl

/-- Orthogonal direct-sum hyperbolic form `q6Form R x.1 y.1 + q6Form R x.2 y.2` on
`Q6 R × Q6 R`. -/
@[expose] def q6SumForm : LinearMap.BilinForm R (Q6 R × Q6 R) :=
  LinearMap.mk₂ R (fun x y ↦ q6Form R x.1 y.1 + q6Form R x.2 y.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_add])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, mul_add])

/-- Definitional evaluation of `HomAlgebra.q6SumForm`. -/
theorem q6SumForm_def (x y : Q6 R × Q6 R) :
    q6SumForm R x y = q6Form R x.1 y.1 + q6Form R x.2 y.2 := rfl

@[simp, grind =]
theorem q6SumForm_apply (x y : Q6 R × Q6 R) :
    q6SumForm R x y = q6Form R x.1 y.1 + q6Form R x.2 y.2 := rfl

private lemma isQuadraticNovikovBilin_q6ProdMul :
    NovikovPoisson.IsQuadraticNovikovBilin (q6ProdMul R) (q6SumForm R) := by
  have hQ := isQuadraticNovikovBilin_q6 R
  have hsymm : (q6SumForm R).IsSymm := ⟨fun x y ↦ by
    simp only [q6SumForm_apply, hQ.isSymm.eq x.1 y.1, hQ.isSymm.eq x.2 y.2]⟩
  have hleft : LinearMap.SeparatingLeft (q6SumForm R) := fun x hx ↦
    Prod.ext
      (hQ.nondegenerate.1 x.1 fun u ↦ by simpa [q6SumForm_apply] using hx (u, 0))
      (hQ.nondegenerate.1 x.2 fun v ↦ by simpa [q6SumForm_apply] using hx (0, v))
  refine NovikovPoisson.isQuadraticNovikovBilin_iff.mpr
    ⟨NovikovPoisson.isLeftNovikovBilin_iff.mpr
      ⟨fun x y z ↦ Prod.ext (hQ.isLeftNovikovBilin.mul_right_comm x.1 y.1 z.1)
        (hQ.isLeftNovikovBilin.mul_right_comm x.2 y.2 z.2),
       fun x y z ↦ Prod.ext (hQ.isLeftNovikovBilin.assoc_symm x.1 y.1 z.1)
        (hQ.isLeftNovikovBilin.assoc_symm x.2 y.2 z.2)⟩,
      hsymm, ⟨hleft, fun y hy ↦ hleft y fun z ↦ (hsymm.eq y z).trans (hy z)⟩,
      fun x y z ↦ by
        simp only [q6SumForm_apply, q6ProdMul_apply, hQ.invariant x.1 y.1 z.1,
          hQ.invariant x.2 y.2 z.2]⟩

private lemma isMultiplicative_q6ProdMul_q6SwapEquiv :
    IsMultiplicative (q6ProdMul R) (q6SwapEquiv R).toLinearMap :=
  isMultiplicative_iff.mpr fun _ _ ↦ rfl

/-- `(q6TwistMul R, (q6SwapEquiv R).toLinearMap, q6SumForm R)` is a regular quadratic Hom-Novikov
`R`-algebra on `Q6 R × Q6 R` over every commutative ring `R`. -/
theorem isMultiplicativeQuadraticHomNovikov_q6TwistMul :
    IsMultiplicativeQuadraticHomNovikov (q6TwistMul R) (q6SwapEquiv R).toLinearMap
      (q6SumForm R) :=
  isMultiplicativeQuadraticHomNovikov_twistBilin_of_isQuadraticNovikovBilin
    (isQuadraticNovikovBilin_q6ProdMul R)
    (isMultiplicative_q6ProdMul_q6SwapEquiv R)

/-- `(q6TwistMul R, (q6SwapEquiv R).toLinearMap)` is an involutive Hom-Novikov `R`-algebra on
`Q6 R × Q6 R`. -/
theorem isInvolutiveHomNovikov_q6TwistMul :
    IsInvolutiveHomNovikov (q6TwistMul R) (q6SwapEquiv R).toLinearMap :=
  ⟨(isMultiplicativeQuadraticHomNovikov_q6TwistMul R).isMultiplicativeHomNovikov,
    by apply LinearMap.ext; intro x; ext <;> rfl⟩

/-- `(q6SwapEquiv R).toLinearMap` is self-adjoint with respect to `q6SumForm R`. -/
theorem isTwistedSelfAdjoint_q6SumForm_q6SwapEquiv :
    IsTwistedSelfAdjoint (q6SumForm R) (q6SwapEquiv R).toLinearMap :=
  isTwistedSelfAdjoint_iff.mpr fun x y ↦ by
    simp only [q6SumForm_apply, LinearEquiv.coe_toLinearMap, q6SwapEquiv_apply, add_comm]

end Q6Defs

section Q6Nontrivial
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `q6Mul R` is noncommutative
(`commBilin (q6Mul R) ≠ 0`). -/
theorem commBilin_q6Mul_ne_zero : commBilin (q6Mul R) ≠ 0 := by
  intro h0
  have h2 := congr(($(h0) (q6Delta R 0, 0) (q6Delta R 1, 0)).2 2)
  have hcalc : ((2 : Fin 3) + 1) = 0 ∧ ((2 : Fin 3) + 2) = 1 := ⟨rfl, rfl⟩
  simp only [commBilin_apply, q6Mul_apply, Prod.snd_sub, Pi.sub_apply, LinearMap.zero_apply,
    Prod.snd_zero, Pi.zero_apply, hcalc.1, hcalc.2, q6Delta] at h2
  norm_num at h2

/-- Over any nontrivial commutative ring `R`, `[Q6 R, Q6 R]` is nonzero. -/
theorem derived_commBilin_q6Mul_ne_bot :
    Submodule.map₂ (commBilin (q6Mul R)) ⊤ ⊤ ≠ ⊥ := by
  rw [derived_commBilin_q6Mul_eq_novikovCenter, novikovCenter_q6Mul]
  intro hbot
  have hmem : ((0, q6Delta R 0) : Q6 R) ∈ LinearMap.ker (LinearMap.fst R _ _) := rfl
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 : (1 : R) = 0 := by simpa [q6Delta] using congr(($hmem).2 0)
  exact one_ne_zero h0

/-- Over any nontrivial commutative ring `R`, the swap twisting map on `Q6 R × Q6 R` is distinct
from `LinearMap.id`. -/
theorem q6SwapEquiv_toLinearMap_ne_id :
    (q6SwapEquiv R).toLinearMap ≠ LinearMap.id := by
  intro hid
  have h1 := congr(($(hid) ((q6Delta R 0, 0), 0)).2.1 0)
  simp only [LinearEquiv.coe_toLinearMap, q6SwapEquiv_apply, LinearMap.id_apply, Prod.fst_zero,
    Pi.zero_apply, q6Delta, ↓reduceIte] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring `R`, the sub-adjacent Hom-Lie derived submodule of
`q6TwistMul R` on `Q6 R × Q6 R` is nonzero (`≠ ⊥`). -/
theorem derived_commBilin_q6TwistMul_ne_bot :
    Submodule.map₂ (commBilin (q6TwistMul R)) ⊤ ⊤ ≠ ⊥ := by
  intro hbot
  have hmem : commBilin (q6TwistMul R) ((0, 0), (q6Delta R 0, 0)) ((0, 0), (q6Delta R 1, 0)) ∈
      Submodule.map₂ (commBilin (q6TwistMul R)) ⊤ ⊤ :=
    Submodule.apply_mem_map₂ _ trivial trivial
  rw [hbot, Submodule.mem_bot] at hmem
  have h2 := congr(($hmem).1.2 2)
  have hcalc : ((2 : Fin 3) + 1) = 0 ∧ ((2 : Fin 3) + 2) = 1 := ⟨rfl, rfl⟩
  simp only [commBilin_apply, q6TwistMul_apply, q6Mul_apply, Prod.fst_sub, Prod.snd_sub,
    Pi.sub_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, hcalc.1, hcalc.2, q6Delta] at h2
  norm_num at h2

end Q6Nontrivial
end NoncommutativeWitness
end HomAlgebra
