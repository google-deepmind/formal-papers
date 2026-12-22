module

public import PaperLib.Algebra.HomAlgebra.HomNovikov

/-!
# Hom-Novikov--Poisson Algebras, Tensor Products, and Shifted Group Algebras

Coordinate-free `R`-bilinear theory of Hom-Novikov--Poisson algebras over an arbitrary commutative
ring `R`, without characteristic or finite-dimensionality restrictions, following Yau (2009/2011),
Yuan--You (2012), and Xu (1996/1997): Hom-Novikov--Poisson predicates and swapped interchange
identities (`HomAlgebra.IsHomNovikovPoisson`, `HomAlgebra.IsMultiplicativeHomNovikovPoisson`); Yau
twisting and regular/involutive untwisting (`HomAlgebra.IsHomNovikovPoisson.twistBilin`,
`HomAlgebra.IsMultiplicativeHomNovikovPoisson.isNovikovPoissonBilin_twistBilin_symm`); tensor
products and twist-tensor commutation (`HomAlgebra.IsHomNovikovPoisson.tensor`,
`HomAlgebra.tensorCdot_twistBilin`, `HomAlgebra.tensorStar_twistBilin`); affine derivation
constructions and polynomial sharpness (`HomAlgebra.isHomNovikovPoisson_rightOpMul_of_derivation`,
`HomAlgebra.not_isMultiplicative_rightOpMul_derivative_two_smul_id`); and characteristic-free
unital double twists instantiated on shifted group algebras `Δ →₀ R`
(`HomAlgebra.commute_xuDerivation_of_isNovikovPoissonEnd`, `HomAlgebra.shiftedGroupHomStar`).

## Main declarations

- `HomAlgebra.IsHomNovikovPoisson`, `HomAlgebra.isHomNovikovPoisson_id_iff`,
  `HomAlgebra.IsHomNovikovPoisson.star_cdot_comm_left`,
  `HomAlgebra.IsHomNovikovPoisson.cdot_star_right`,
  `HomAlgebra.IsMultiplicativeHomNovikovPoisson`,
  `HomAlgebra.isMultiplicativeHomNovikovPoisson_id_iff`.
- `HomAlgebra.IsHomNovikovPoisson.twistBilin`,
  `HomAlgebra.IsMultiplicativeHomNovikovPoisson.twistBilin_of_commute`,
  `HomAlgebra.isMultiplicativeHomNovikovPoisson_twistBilin_of_novikovPoisson`,
  `HomAlgebra.IsMultiplicativeHomNovikovPoisson.isNovikovPoissonBilin_twistBilin_symm`,
  `HomAlgebra.IsMultiplicativeHomNovikovPoisson.isNovikovPoissonBilin_twistBilin_of_comp_self`.
- `HomAlgebra.IsCommHomAssoc.tensor`, `HomAlgebra.IsHomNovikovPoisson.tensor`,
  `HomAlgebra.IsMultiplicativeHomNovikovPoisson.tensor`, `HomAlgebra.tensorCdot_twistBilin`,
  `HomAlgebra.tensorStar_twistBilin`,
  `HomAlgebra.isMultiplicativeHomNovikovPoisson_tensor_twistBilin`.
- `HomAlgebra.cdot_rightOpMul_add_smul_sub_eq`,
  `HomAlgebra.isHomNovikovPoisson_rightOpMul_add_smul_of_derivation`,
  `HomAlgebra.isMultiplicativeHomNovikovPoisson_rightOpMul_add_smul_of_derivation`,
  `HomAlgebra.isHomNovikovPoisson_rightOpMul_of_derivation`,
  `HomAlgebra.isMultiplicativeHomNovikovPoisson_rightOpMul_of_derivation`,
  `HomAlgebra.isHomNovikovPoisson_polynomial_two_smul_id`,
  `HomAlgebra.not_isMultiplicative_mul_polynomial_two_smul_id`,
  `HomAlgebra.not_isMultiplicative_rightOpMul_derivative_two_smul_id`.
- `HomAlgebra.IsBilinDerivation.apply_eq_zero_of_idempotent`,
  `HomAlgebra.commute_xuDerivation_of_isNovikovPoissonEnd`,
  `HomAlgebra.isBilinDerivation_twistBilin_xuDerivation`,
  `HomAlgebra.isMultiplicativeHomNovikovPoisson_twistBilin_xuDerivation`,
  `HomAlgebra.shiftedGroupCdot`, `HomAlgebra.shiftedGroupDeriv`, `HomAlgebra.shiftedGroupStar`,
  `HomAlgebra.shiftedGroupTwist`, `HomAlgebra.shiftedGroupHomCdot`,
  `HomAlgebra.shiftedGroupHomStar`, `HomAlgebra.isNovikovPoissonBilin_shiftedGroup`,
  `HomAlgebra.xuDerivation_shiftedGroup`, `HomAlgebra.shiftedGroupTwistEquiv`,
  `HomAlgebra.isMultiplicativeHomNovikovPoisson_shiftedGroup`,
  `HomAlgebra.shiftedGroupHomStar_single_one`.

## References

* Lamei Yuan, Hong You, *Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras*, arXiv:1204.6373
  (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace HomAlgebra

/-! ### 1. Core Hom-Novikov--Poisson Predicates and Interchange Identities -/

section Predicates
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A pair `(cdot, star)` of `R`-bilinear operations with twisting map `α` defines a
*Hom-Novikov--Poisson `R`-algebra* (Yau) if `(cdot, α)` is commutative Hom-associative,
`(star, α)` is Hom-Novikov, `star (cdot x y) (α z) = cdot (α x) (star y z)`, and
`cdot (star x y) (α z) - star (α x) (cdot y z) = cdot (star y x) (α z) - star (α y) (cdot x z)`
for all `x, y, z : A`. -/
def IsHomNovikovPoisson (cdot star : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : Prop :=
  IsCommHomAssoc cdot α ∧ IsHomNovikov star α ∧
    (∀ x y z : A, star (cdot x y) (α z) = cdot (α x) (star y z)) ∧
    (∀ x y z : A, cdot (star x y) (α z) - star (α x) (cdot y z) =
      cdot (star y x) (α z) - star (α y) (cdot x z))

theorem isHomNovikovPoisson_def (cdot star : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsHomNovikovPoisson cdot star α = (IsCommHomAssoc cdot α ∧ IsHomNovikov star α ∧
      (∀ x y z : A, star (cdot x y) (α z) = cdot (α x) (star y z)) ∧
      (∀ x y z : A, cdot (star x y) (α z) - star (α x) (cdot y z) =
        cdot (star y x) (α z) - star (α y) (cdot x z))) := rfl

@[simp, grind =] theorem isHomNovikovPoisson_iff {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} : IsHomNovikovPoisson cdot star α ↔
      IsCommHomAssoc cdot α ∧ IsHomNovikov star α ∧
        (∀ x y z : A, star (cdot x y) (α z) = cdot (α x) (star y z)) ∧
        (∀ x y z : A, cdot (star x y) (α z) - star (α x) (cdot y z) =
          cdot (star y x) (α z) - star (α y) (cdot x z)) := Iff.rfl

/-- Underlying commutative Hom-associative structure `(cdot, α)`. -/
theorem IsHomNovikovPoisson.isCommHomAssoc {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikovPoisson cdot star α) : IsCommHomAssoc cdot α := h.1

/-- Underlying Hom-Novikov structure `(star, α)`. -/
theorem IsHomNovikovPoisson.isHomNovikov {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikovPoisson cdot star α) : IsHomNovikov star α := h.2.1

/-- Twisted mixed associativity `star (cdot x y) (α z) = cdot (α x) (star y z)`. -/
theorem IsHomNovikovPoisson.star_cdot_assoc {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikovPoisson cdot star α) (x y z : A) :
    star (cdot x y) (α z) = cdot (α x) (star y z) := h.2.2.1 x y z

/-- Twisted mixed Leibniz symmetry
`cdot (star x y) (α z) - star (α x) (cdot y z) = cdot (star y x) (α z) - star (α y) (cdot x z)`. -/
theorem IsHomNovikovPoisson.leibniz_symm {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikovPoisson cdot star α) (x y z : A) :
    cdot (star x y) (α z) - star (α x) (cdot y z) =
      cdot (star y x) (α z) - star (α y) (cdot x z) := h.2.2.2 x y z

/-- Swapped-left mixed associativity `star (cdot x y) (α z) = cdot (α y) (star x z)`. -/
theorem IsHomNovikovPoisson.star_cdot_comm_left {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsHomNovikovPoisson cdot star α) (x y z : A) :
    star (cdot x y) (α z) = cdot (α y) (star x z) := by
  rw [isCommBilin_iff.mp h.isCommHomAssoc.isCommBilin x y, h.star_cdot_assoc y x z]

/-- Right-factor interchange `cdot (star x y) (α z) = star (cdot x z) (α y)`. -/
theorem IsHomNovikovPoisson.cdot_star_right {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsHomNovikovPoisson cdot star α) (x y z : A) :
    cdot (star x y) (α z) = star (cdot x z) (α y) := by
  have hcomm := isCommBilin_iff.mp h.isCommHomAssoc.isCommBilin
  rw [hcomm (star x y) (α z), ← h.star_cdot_assoc z x y, hcomm z x]

/-- Commutative Hom-associativity at `LinearMap.id` is equivalent to
`NovikovPoisson.IsCommAssocBilin`. -/
theorem isCommHomAssoc_id_iff (cdot : A →ₗ[R] A →ₗ[R] A) :
    IsCommHomAssoc cdot LinearMap.id ↔ NovikovPoisson.IsCommAssocBilin cdot := by
  simp only [isCommHomAssoc_iff, isHomAssoc_iff, isCommBilin_iff,
    NovikovPoisson.isCommAssocBilin_iff, LinearMap.id_apply]
  exact ⟨fun ⟨ha, hc⟩ ↦ ⟨hc, fun x y z ↦ (ha x y z).symm⟩,
    fun ⟨hc, ha⟩ ↦ ⟨fun x y z ↦ (ha x y z).symm, hc⟩⟩

/-- A Hom-Novikov--Poisson structure with twisting map `LinearMap.id` is equivalent to
`NovikovPoisson.IsNovikovPoissonBilin`. -/
theorem isHomNovikovPoisson_id_iff (cdot star : A →ₗ[R] A →ₗ[R] A) :
    IsHomNovikovPoisson cdot star LinearMap.id ↔
      NovikovPoisson.IsNovikovPoissonBilin cdot star := by
  rw [isHomNovikovPoisson_iff, isCommHomAssoc_id_iff, isHomNovikov_id_iff,
    NovikovPoisson.isNovikovPoissonBilin_def]
  simp only [LinearMap.id_apply]

/-- A Hom-Novikov--Poisson `R`-algebra `(cdot, star, α)` is *multiplicative* if `α` preserves both
`cdot` and `star`. -/
def IsMultiplicativeHomNovikovPoisson (cdot star : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    Prop := IsHomNovikovPoisson cdot star α ∧ NovikovPoisson.IsNovikovPoissonEnd cdot star α

theorem isMultiplicativeHomNovikovPoisson_def (cdot star : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) : IsMultiplicativeHomNovikovPoisson cdot star α =
      (IsHomNovikovPoisson cdot star α ∧ NovikovPoisson.IsNovikovPoissonEnd cdot star α) := rfl

@[simp, grind =] theorem isMultiplicativeHomNovikovPoisson_iff {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} : IsMultiplicativeHomNovikovPoisson cdot star α ↔
      IsHomNovikovPoisson cdot star α ∧ NovikovPoisson.IsNovikovPoissonEnd cdot star α := Iff.rfl

/-- Underlying `IsHomNovikovPoisson` structure of a multiplicative Hom-Novikov--Poisson algebra. -/
theorem IsMultiplicativeHomNovikovPoisson.isHomNovikovPoisson {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsMultiplicativeHomNovikovPoisson cdot star α) :
    IsHomNovikovPoisson cdot star α := h.1

/-- Underlying `NovikovPoisson.IsNovikovPoissonEnd` property of `α`. -/
theorem IsMultiplicativeHomNovikovPoisson.isNovikovPoissonEnd {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsMultiplicativeHomNovikovPoisson cdot star α) :
    NovikovPoisson.IsNovikovPoissonEnd cdot star α := h.2

/-- Multiplicativity of `α` with respect to `cdot`. -/
theorem IsMultiplicativeHomNovikovPoisson.isMultiplicative_cdot {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsMultiplicativeHomNovikovPoisson cdot star α) :
    IsMultiplicative cdot α := isMultiplicative_iff.mpr h.isNovikovPoissonEnd.map_cdot

/-- Multiplicativity of `α` with respect to `star`. -/
theorem IsMultiplicativeHomNovikovPoisson.isMultiplicative_star {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsMultiplicativeHomNovikovPoisson cdot star α) :
    IsMultiplicative star α := isMultiplicative_iff.mpr h.isNovikovPoissonEnd.map_star

/-- Underlying multiplicative Hom-associative structure `(cdot, α)`. -/
theorem IsMultiplicativeHomNovikovPoisson.isMultiplicativeHomAssoc {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : IsMultiplicativeHomNovikovPoisson cdot star α) :
    IsMultiplicativeHomAssoc cdot α :=
  isMultiplicativeHomAssoc_iff.mpr
    ⟨h.isHomNovikovPoisson.isCommHomAssoc.isHomAssoc, h.isMultiplicative_cdot⟩

/-- Underlying multiplicative Hom-Novikov structure `(star, α)`. -/
theorem IsMultiplicativeHomNovikovPoisson.isMultiplicativeHomNovikov
    {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomNovikovPoisson cdot star α) : IsMultiplicativeHomNovikov star α :=
  isMultiplicativeHomNovikov_iff.mpr ⟨h.isHomNovikovPoisson.isHomNovikov, h.isMultiplicative_star⟩

/-- Multiplicative Hom-Novikov--Poisson structure at `LinearMap.id` is equivalent to
`NovikovPoisson.IsNovikovPoissonBilin`. -/
theorem isMultiplicativeHomNovikovPoisson_id_iff (cdot star : A →ₗ[R] A →ₗ[R] A) :
    IsMultiplicativeHomNovikovPoisson cdot star LinearMap.id ↔
      NovikovPoisson.IsNovikovPoissonBilin cdot star := by
  rw [isMultiplicativeHomNovikovPoisson_iff, isHomNovikovPoisson_id_iff,
    and_iff_left (NovikovPoisson.isNovikovPoissonEnd_id cdot star)]

end Predicates

/-! ### 2. Yau Twisting and Regular or Involutive Untwisting -/

section TwistingAndUntwisting
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma isNovikovPoissonEnd_iff_isMultiplicative {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} : NovikovPoisson.IsNovikovPoissonEnd cdot star α ↔
      IsMultiplicative cdot α ∧ IsMultiplicative star α := by
  rw [NovikovPoisson.isNovikovPoissonEnd_iff, isMultiplicative_iff, isMultiplicative_iff]

/-- **Yau twisting of Hom-Novikov--Poisson algebras**: if `(cdot, star, α)` is a
Hom-Novikov--Poisson `R`-algebra and `β` is a Novikov--Poisson endomorphism of `(cdot, star)`, then
`(twistBilin cdot β, twistBilin star β, β.comp α)` is a Hom-Novikov--Poisson `R`-algebra. -/
theorem IsHomNovikovPoisson.twistBilin {cdot star : A →ₗ[R] A →ₗ[R] A} {α β : Module.End R A}
    (h : IsHomNovikovPoisson cdot star α) (hβ : NovikovPoisson.IsNovikovPoissonEnd cdot star β) :
    IsHomNovikovPoisson (HomAlgebra.twistBilin cdot β) (HomAlgebra.twistBilin star β)
      (β.comp α) := by
  obtain ⟨hβ_cdot, hβ_star⟩ := isNovikovPoissonEnd_iff_isMultiplicative.mp hβ
  refine isHomNovikovPoisson_iff.mpr
    ⟨isCommHomAssoc_iff.mpr ⟨hβ_cdot.isHomAssoc_twistBilin h.isCommHomAssoc.isHomAssoc,
        h.isCommHomAssoc.isCommBilin.twistBilin β⟩,
      hβ_star.isHomNovikov_twistBilin h.isHomNovikov, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [twistBilin_apply, LinearMap.comp_apply, ← hβ.map_star, ← hβ.map_cdot,
      h.star_cdot_assoc x y z]
  · simp only [twistBilin_apply, LinearMap.comp_apply, ← hβ.map_cdot, ← hβ.map_star, ← map_sub,
      h.leibniz_symm x y z]

/-- Twisting a multiplicative Hom-Novikov--Poisson `R`-algebra `(cdot, star, α)` along a
Novikov--Poisson endomorphism `β` commuting with `α` produces a multiplicative Hom-Novikov--Poisson
`R`-algebra `(twistBilin cdot β, twistBilin star β, β.comp α)`. -/
theorem IsMultiplicativeHomNovikovPoisson.twistBilin_of_commute {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α β : Module.End R A} (h : IsMultiplicativeHomNovikovPoisson cdot star α)
    (hβ : NovikovPoisson.IsNovikovPoissonEnd cdot star β) (hcomm : Commute β α) :
    IsMultiplicativeHomNovikovPoisson (HomAlgebra.twistBilin cdot β)
      (HomAlgebra.twistBilin star β) (β.comp α) := by
  obtain ⟨hβ_cdot, hβ_star⟩ := isNovikovPoissonEnd_iff_isMultiplicative.mp hβ
  exact ⟨h.isHomNovikovPoisson.twistBilin hβ,
    isNovikovPoissonEnd_iff_isMultiplicative.mpr
      ⟨hβ_cdot.twistBilin_self.comp (h.isMultiplicative_cdot.twistBilin_of_commute hcomm),
        hβ_star.twistBilin_self.comp (h.isMultiplicative_star.twistBilin_of_commute hcomm)⟩⟩

/-- **Yau twist from a Novikov--Poisson algebra**: every untwisted Novikov--Poisson `R`-algebra
`(cdot, star)` with Novikov--Poisson endomorphism `α` twists to a multiplicative
Hom-Novikov--Poisson `R`-algebra `(twistBilin cdot α, twistBilin star α, α)`. -/
theorem isMultiplicativeHomNovikovPoisson_twistBilin_of_novikovPoisson
    {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star)
    (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    IsMultiplicativeHomNovikovPoisson (twistBilin cdot α) (twistBilin star α) α :=
  ((isMultiplicativeHomNovikovPoisson_id_iff cdot star).mpr hNP).twistBilin_of_commute hα
    (Commute.one_right α)

/-- **Regular Hom-Novikov--Poisson untwisting**: if `(cdot, star, α.toLinearMap)` is a
multiplicative Hom-Novikov--Poisson `R`-algebra for `α : A ≃ₗ[R] A`, then
`(twistBilin cdot α.symm.toLinearMap, twistBilin star α.symm.toLinearMap)` is an untwisted
Novikov--Poisson `R`-algebra. -/
theorem IsMultiplicativeHomNovikovPoisson.isNovikovPoissonBilin_twistBilin_symm
    {cdot star : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsMultiplicativeHomNovikovPoisson cdot star α.toLinearMap) :
    NovikovPoisson.IsNovikovPoissonBilin (HomAlgebra.twistBilin cdot α.symm.toLinearMap)
      (HomAlgebra.twistBilin star α.symm.toLinearMap) := by
  rw [← isHomNovikovPoisson_id_iff, ← α.symm_comp]
  exact h.isHomNovikovPoisson.twistBilin
    (isNovikovPoissonEnd_iff_isMultiplicative.mpr
      ⟨h.isMultiplicative_cdot.symm, h.isMultiplicative_star.symm⟩)

/-- **Involutive Hom-Novikov--Poisson untwisting**: if `(cdot, star, α)` is a multiplicative
Hom-Novikov--Poisson `R`-algebra with `α.comp α = LinearMap.id`, then
`(twistBilin cdot α, twistBilin star α)` is an untwisted Novikov--Poisson `R`-algebra. -/
theorem IsMultiplicativeHomNovikovPoisson.isNovikovPoissonBilin_twistBilin_of_comp_self
    {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : IsMultiplicativeHomNovikovPoisson cdot star α) (hinv : α.comp α = LinearMap.id) :
    NovikovPoisson.IsNovikovPoissonBilin (HomAlgebra.twistBilin cdot α)
      (HomAlgebra.twistBilin star α) :=
  IsMultiplicativeHomNovikovPoisson.isNovikovPoissonBilin_twistBilin_symm
    (α := LinearEquiv.ofLinearMap α α hinv hinv) h

end TwistingAndUntwisting

/-! ### 3. Tensor Products of Hom-Novikov--Poisson Algebras -/

section TensorProduct
open TensorProduct
variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂]
  [Module R A₂]

private def homTrilinLeft {M : Type*} [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M →ₗ[R] M) (φ : Module.End R M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  LinearMap.llcomp R M M (M →ₗ[R] M) (f.compl₂ φ) ∘ₗ g

private def homTrilinRight {M : Type*} [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M →ₗ[R] M) (φ : Module.End R M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M :=
  (LinearMap.llcomp R M (M →ₗ[R] M) (M →ₗ[R] M)).flip g ∘ₗ
    (LinearMap.llcomp R M M M ∘ₗ (f ∘ₗ φ))

private def trilinSwapRight {M : Type*} [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) : M →ₗ[R] M →ₗ[R] M →ₗ[R] M where
  toFun x := (T x).flip
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma tensor_bilin_ext {P : Type*} [AddCommGroup P] [Module R P]
    {B₁ B₂ : (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] P}
    (h : ∀ x₁ x₂ y₁ y₂, B₁ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) = B₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂)) :
    B₁ = B₂ :=
  TensorProduct.ext' fun x₁ x₂ ↦ TensorProduct.ext' fun y₁ y₂ ↦ h x₁ x₂ y₁ y₂

private lemma tensor_trilin_ext {P : Type*} [AddCommGroup P] [Module R P]
    {T₁ T₂ : (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] (A₁ ⊗[R] A₂) →ₗ[R] P}
    (h : ∀ x₁ x₂ y₁ y₂ z₁ z₂,
      T₁ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (z₁ ⊗ₜ[R] z₂) =
        T₂ (x₁ ⊗ₜ[R] x₂) (y₁ ⊗ₜ[R] y₂) (z₁ ⊗ₜ[R] z₂)) : T₁ = T₂ :=
  TensorProduct.ext' fun x₁ x₂ ↦ TensorProduct.ext' fun y₁ y₂ ↦
    TensorProduct.ext' fun z₁ z₂ ↦ h x₁ x₂ y₁ y₂ z₁ z₂

/-- The tensor product of two commutative Hom-associative `R`-algebras `(cdot₁, α₁)` and
`(cdot₂, α₂)` is commutative Hom-associative under `TensorProduct.map α₁ α₂`. -/
theorem IsCommHomAssoc.tensor {cdot₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {cdot₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsCommHomAssoc cdot₁ α₁) (h₂ : IsCommHomAssoc cdot₂ α₂) :
    IsCommHomAssoc (NovikovPoisson.tensorCdot cdot₁ cdot₂) (TensorProduct.map α₁ α₂) := by
  let cdot := NovikovPoisson.tensorCdot cdot₁ cdot₂
  let φ := TensorProduct.map α₁ α₂
  have hcomm_map : cdot = cdot.flip := tensor_bilin_ext fun x₁ x₂ y₁ y₂ ↦ by
    simp only [cdot, LinearMap.flip_apply, NovikovPoisson.tensorCdot_tmul,
      isCommBilin_iff.mp h₁.isCommBilin x₁ y₁, isCommBilin_iff.mp h₂.isCommBilin x₂ y₂]
  have hassoc_map : homTrilinRight cdot cdot φ = homTrilinLeft cdot cdot φ :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      change cdot (φ (x₁ ⊗ₜ x₂)) (cdot (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂)) =
        cdot (cdot (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (φ (z₁ ⊗ₜ z₂))
      simp only [cdot, φ, TensorProduct.map_tmul, NovikovPoisson.tensorCdot_tmul,
        isHomAssoc_iff.mp h₁.isHomAssoc x₁ y₁ z₁, isHomAssoc_iff.mp h₂.isHomAssoc x₂ y₂ z₂]
  exact isCommHomAssoc_iff.mpr
    ⟨isHomAssoc_iff.mpr fun x y z ↦
        DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hassoc_map x) y) z,
      isCommBilin_iff.mpr fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hcomm_map x) y⟩

/-- **Tensor product of Hom-Novikov--Poisson algebras** (Yau): for any Hom-Novikov--Poisson
`R`-algebras `(cdot₁, star₁, α₁)` on `A₁` and `(cdot₂, star₂, α₂)` on `A₂`,
`(NovikovPoisson.tensorCdot cdot₁ cdot₂, NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂,
TensorProduct.map α₁ α₂)` is a Hom-Novikov--Poisson `R`-algebra on `A₁ ⊗[R] A₂`. -/
theorem IsHomNovikovPoisson.tensor {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α₁ : Module.End R A₁}
    {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsHomNovikovPoisson cdot₁ star₁ α₁) (h₂ : IsHomNovikovPoisson cdot₂ star₂ α₂) :
    IsHomNovikovPoisson (NovikovPoisson.tensorCdot cdot₁ cdot₂)
      (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂) (TensorProduct.map α₁ α₂) := by
  let cdot := NovikovPoisson.tensorCdot cdot₁ cdot₂
  let star := NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂
  let φ := TensorProduct.map α₁ α₂
  have hc₁ := isCommBilin_iff.mp h₁.isCommHomAssoc.isCommBilin
  have hc₂ := isCommBilin_iff.mp h₂.isCommHomAssoc.isCommBilin
  have ha₁ := isHomAssoc_iff.mp h₁.isCommHomAssoc.isHomAssoc
  have ha₂ := isHomAssoc_iff.mp h₂.isCommHomAssoc.isHomAssoc
  have hrc_map : homTrilinLeft star star φ = trilinSwapRight (homTrilinLeft star star φ) :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      change star (star (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (φ (z₁ ⊗ₜ z₂)) =
        star (star (x₁ ⊗ₜ x₂) (z₁ ⊗ₜ z₂)) (φ (y₁ ⊗ₜ y₂))
      simp only [star, φ, TensorProduct.map_tmul, NovikovPoisson.tensorStar_tmul, map_add,
        LinearMap.add_apply]
      rw [h₁.isHomNovikov.mul_right_comm x₁ y₁ z₁,
        h₂.isCommHomAssoc.isHomNovikov.mul_right_comm x₂ y₂ z₂,
        h₁.isCommHomAssoc.isHomNovikov.mul_right_comm x₁ y₁ z₁,
        h₂.isHomNovikov.mul_right_comm x₂ y₂ z₂, ← h₂.cdot_star_right x₂ z₂ y₂,
        ← h₁.cdot_star_right x₁ z₁ y₁, ← h₂.cdot_star_right x₂ y₂ z₂,
        ← h₁.cdot_star_right x₁ y₁ z₁]; abel
  have hls_map : homTrilinLeft star star φ - homTrilinRight star star φ =
      (homTrilinLeft star star φ - homTrilinRight star star φ).flip :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      have key : ∀ a₁ b₁ : A₁, ∀ a₂ b₂ : A₂,
          star (star (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)) (φ (z₁ ⊗ₜ[R] z₂)) -
              star (φ (a₁ ⊗ₜ[R] a₂)) (star (b₁ ⊗ₜ[R] b₂) (z₁ ⊗ₜ[R] z₂)) =
            (star₁ (star₁ a₁ b₁) (α₁ z₁) - star₁ (α₁ a₁) (star₁ b₁ z₁)) ⊗ₜ[R]
                cdot₂ (cdot₂ a₂ b₂) (α₂ z₂) +
              (cdot₁ (star₁ a₁ b₁) (α₁ z₁) - star₁ (α₁ a₁) (cdot₁ b₁ z₁)) ⊗ₜ[R]
                star₂ (cdot₂ a₂ b₂) (α₂ z₂) +
              star₁ (cdot₁ a₁ b₁) (α₁ z₁) ⊗ₜ[R]
                (cdot₂ (star₂ a₂ b₂) (α₂ z₂) - star₂ (α₂ a₂) (cdot₂ b₂ z₂)) +
              cdot₁ (cdot₁ a₁ b₁) (α₁ z₁) ⊗ₜ[R]
                (star₂ (star₂ a₂ b₂) (α₂ z₂) - star₂ (α₂ a₂) (star₂ b₂ z₂)) := fun a₁ b₁ a₂ b₂ ↦ by
        simp only [star, φ, TensorProduct.map_tmul, NovikovPoisson.tensorStar_tmul, map_add,
          LinearMap.add_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        rw [ha₂ a₂ b₂ z₂, ha₁ a₁ b₁ z₁, ← h₁.star_cdot_assoc a₁ b₁ z₁,
          ← h₂.star_cdot_assoc a₂ b₂ z₂]; abel
      change star (star (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (φ (z₁ ⊗ₜ z₂)) -
          star (φ (x₁ ⊗ₜ x₂)) (star (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂)) =
        star (star (y₁ ⊗ₜ y₂) (x₁ ⊗ₜ x₂)) (φ (z₁ ⊗ₜ z₂)) -
          star (φ (y₁ ⊗ₜ y₂)) (star (x₁ ⊗ₜ x₂) (z₁ ⊗ₜ z₂))
      rw [key x₁ y₁ x₂ y₂, key y₁ x₁ y₂ x₂, h₁.isHomNovikov.assoc_symm x₁ y₁ z₁, hc₂ x₂ y₂,
        h₁.leibniz_symm x₁ y₁ z₁, hc₁ x₁ y₁, h₂.leibniz_symm x₂ y₂ z₂,
        h₂.isHomNovikov.assoc_symm x₂ y₂ z₂]
  have hnp1_map : homTrilinLeft star cdot φ = homTrilinRight cdot star φ :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      change star (cdot (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (φ (z₁ ⊗ₜ z₂)) =
        cdot (φ (x₁ ⊗ₜ x₂)) (star (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂))
      simp only [cdot, star, φ, TensorProduct.map_tmul, NovikovPoisson.tensorCdot_tmul,
        NovikovPoisson.tensorStar_tmul, map_add]
      rw [h₁.star_cdot_assoc x₁ y₁ z₁, ← ha₂ x₂ y₂ z₂, ← ha₁ x₁ y₁ z₁,
        h₂.star_cdot_assoc x₂ y₂ z₂]
  have hnp2_map : homTrilinLeft cdot star φ - homTrilinRight star cdot φ =
      (homTrilinLeft cdot star φ - homTrilinRight star cdot φ).flip :=
    tensor_trilin_ext fun x₁ x₂ y₁ y₂ z₁ z₂ ↦ by
      have key : ∀ a₁ b₁ : A₁, ∀ a₂ b₂ : A₂,
          cdot (star (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂)) (φ (z₁ ⊗ₜ[R] z₂)) -
              star (φ (a₁ ⊗ₜ[R] a₂)) (cdot (b₁ ⊗ₜ[R] b₂) (z₁ ⊗ₜ[R] z₂)) =
            (cdot₁ (star₁ a₁ b₁) (α₁ z₁) - star₁ (α₁ a₁) (cdot₁ b₁ z₁)) ⊗ₜ[R]
                cdot₂ (cdot₂ a₂ b₂) (α₂ z₂) +
              cdot₁ (cdot₁ a₁ b₁) (α₁ z₁) ⊗ₜ[R]
                (cdot₂ (star₂ a₂ b₂) (α₂ z₂) - star₂ (α₂ a₂) (cdot₂ b₂ z₂)) := fun a₁ b₁ a₂ b₂ ↦ by
        simp only [cdot, star, φ, TensorProduct.map_tmul, NovikovPoisson.tensorCdot_tmul,
          NovikovPoisson.tensorStar_tmul, map_add, LinearMap.add_apply, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub]
        rw [ha₂ a₂ b₂ z₂, ha₁ a₁ b₁ z₁]; abel
      change cdot (star (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)) (φ (z₁ ⊗ₜ z₂)) -
          star (φ (x₁ ⊗ₜ x₂)) (cdot (y₁ ⊗ₜ y₂) (z₁ ⊗ₜ z₂)) =
        cdot (star (y₁ ⊗ₜ y₂) (x₁ ⊗ₜ x₂)) (φ (z₁ ⊗ₜ z₂)) -
          star (φ (y₁ ⊗ₜ y₂)) (cdot (x₁ ⊗ₜ x₂) (z₁ ⊗ₜ z₂))
      rw [key x₁ y₁ x₂ y₂, key y₁ x₁ y₂ x₂, h₁.leibniz_symm x₁ y₁ z₁, hc₂ x₂ y₂, hc₁ x₁ y₁,
        h₂.leibniz_symm x₂ y₂ z₂]
  exact isHomNovikovPoisson_iff.mpr
    ⟨h₁.isCommHomAssoc.tensor h₂.isCommHomAssoc,
      isHomNovikov_iff.mpr
        ⟨fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hrc_map x) y) z,
          fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hls_map x) y) z⟩,
      fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hnp1_map x) y) z,
      fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hnp2_map x) y) z⟩

/-- The tensor product of two multiplicative Hom-Novikov--Poisson `R`-algebras is a multiplicative
Hom-Novikov--Poisson `R`-algebra under `TensorProduct.map α₁ α₂`. -/
theorem IsMultiplicativeHomNovikovPoisson.tensor {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {α₁ : Module.End R A₁} {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α₂ : Module.End R A₂}
    (h₁ : IsMultiplicativeHomNovikovPoisson cdot₁ star₁ α₁)
    (h₂ : IsMultiplicativeHomNovikovPoisson cdot₂ star₂ α₂) :
    IsMultiplicativeHomNovikovPoisson (NovikovPoisson.tensorCdot cdot₁ cdot₂)
      (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂) (TensorProduct.map α₁ α₂) :=
  ⟨h₁.isHomNovikovPoisson.tensor h₂.isHomNovikovPoisson,
    h₁.isNovikovPoissonEnd.tensorMap h₂.isNovikovPoissonEnd⟩

/-- Yau twisting commutes with `NovikovPoisson.tensorCdot` for arbitrary `R`-linear endomorphisms
`α₁` and `α₂`. -/
theorem tensorCdot_twistBilin (cdot₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (cdot₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂)
    (α₁ : Module.End R A₁) (α₂ : Module.End R A₂) :
    NovikovPoisson.tensorCdot (twistBilin cdot₁ α₁) (twistBilin cdot₂ α₂) =
      twistBilin (NovikovPoisson.tensorCdot cdot₁ cdot₂) (TensorProduct.map α₁ α₂) :=
  tensor_bilin_ext fun x₁ x₂ y₁ y₂ ↦ by
    simp only [NovikovPoisson.tensorCdot_tmul, twistBilin_apply, TensorProduct.map_tmul]

/-- Yau twisting commutes with `NovikovPoisson.tensorStar` for arbitrary `R`-linear endomorphisms
`α₁` and `α₂`. -/
theorem tensorStar_twistBilin (cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α₁ : Module.End R A₁) (α₂ : Module.End R A₂) :
    NovikovPoisson.tensorStar (twistBilin cdot₁ α₁) (twistBilin star₁ α₁)
        (twistBilin cdot₂ α₂) (twistBilin star₂ α₂) =
      twistBilin (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂)
        (TensorProduct.map α₁ α₂) :=
  tensor_bilin_ext fun x₁ x₂ y₁ y₂ ↦ by
    simp only [NovikovPoisson.tensorStar_tmul, twistBilin_apply, map_add, TensorProduct.map_tmul]

/-- For Novikov--Poisson `R`-algebras `(cdot₁, star₁)` and `(cdot₂, star₂)` with endomorphisms
`α₁` and `α₂`, the tensor product of their Yau twists coincides with the Yau twist of their tensor
product and forms a multiplicative Hom-Novikov--Poisson `R`-algebra. -/
theorem isMultiplicativeHomNovikovPoisson_tensor_twistBilin
    {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    {α₁ : Module.End R A₁} {α₂ : Module.End R A₂}
    (h₁ : NovikovPoisson.IsNovikovPoissonBilin cdot₁ star₁)
    (h₂ : NovikovPoisson.IsNovikovPoissonBilin cdot₂ star₂)
    (hα₁ : NovikovPoisson.IsNovikovPoissonEnd cdot₁ star₁ α₁)
    (hα₂ : NovikovPoisson.IsNovikovPoissonEnd cdot₂ star₂ α₂) :
    IsMultiplicativeHomNovikovPoisson
      (NovikovPoisson.tensorCdot (twistBilin cdot₁ α₁) (twistBilin cdot₂ α₂))
      (NovikovPoisson.tensorStar (twistBilin cdot₁ α₁) (twistBilin star₁ α₁)
        (twistBilin cdot₂ α₂) (twistBilin star₂ α₂))
      (TensorProduct.map α₁ α₂) := by
  rw [tensorCdot_twistBilin, tensorStar_twistBilin]
  exact isMultiplicativeHomNovikovPoisson_twistBilin_of_novikovPoisson (h₁.tensor h₂)
    (hα₁.tensorMap hα₂)

end TensorProduct

/-! ### 4. Hom-Associative Derivation Construction and Sharpness -/

section DerivationConstruction
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Explicit mixed-Leibniz defect identity for `star_lam := NovikovPoisson.rightOpMul cdot d +
lam • cdot` on any Hom-associative algebra `(cdot, α)` with derivation `d`. -/
theorem cdot_rightOpMul_add_smul_sub_eq {cdot : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A}
    (hassoc : IsHomAssoc cdot α) (hd : IsBilinDerivation cdot d) (lam : R) (x y z : A) :
    cdot ((NovikovPoisson.rightOpMul cdot d + lam • cdot) x y) (α z) -
        (NovikovPoisson.rightOpMul cdot d + lam • cdot) (α x) (cdot y z) =
      -cdot (cdot x y) (α (d z)) := by
  have ha := isHomAssoc_iff.mp hassoc
  simp only [LinearMap.add_apply, LinearMap.smul_apply, NovikovPoisson.rightOpMul_apply,
    isBilinDerivation_iff.mp hd y z, map_add, map_smul]
  rw [ha x (d y) z, ha x y (d z), ha x y z]; abel

/-- **Hom-associative derivation Hom-Novikov--Poisson construction** (Yau; Yuan--You): if
`(cdot, α)` is commutative Hom-associative, `d` is a derivation of `cdot` commuting with `α`, and
`lam : R`, then `(cdot, NovikovPoisson.rightOpMul cdot d + lam • cdot, α)` is a
Hom-Novikov--Poisson `R`-algebra. -/
theorem isHomNovikovPoisson_rightOpMul_add_smul_of_derivation {cdot : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : IsCommHomAssoc cdot α) (hcomm : Commute d α)
    (hd : IsBilinDerivation cdot d) (lam : R) :
    IsHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d + lam • cdot) α := by
  have ha := isHomAssoc_iff.mp hCA.isHomAssoc
  have hc := isCommBilin_iff.mp hCA.isCommBilin
  have hd_apply := isBilinDerivation_iff.mp hd
  have hdα : ∀ w : A, d (α w) = α (d w) := fun w ↦ congr($(hcomm.eq) w)
  let star := NovikovPoisson.rightOpMul cdot d + lam • cdot
  have hrc : ∀ x y z : A, star (star x y) (α z) = star (star x z) (α y) := fun x y z ↦ by
    have expand : ∀ u v : A, star (star x u) (α v) =
        cdot (α x) (cdot (d u) (d v)) +
          lam • (cdot (α x) (cdot u (d v)) + cdot (α x) (cdot (d u) v)) +
          (lam * lam) • cdot (α x) (cdot u v) := fun u v ↦ by
      simp only [star, LinearMap.add_apply, LinearMap.smul_apply, NovikovPoisson.rightOpMul_apply,
        hdα, map_add, map_smul, smul_add, smul_smul]
      rw [← ha x (d u) (d v), ← ha x u (d v), ← ha x (d u) v, ← ha x u v]; abel
    rw [expand y z, expand z y, hc (d y) (d z), hc y (d z), hc (d y) z, hc y z,
      add_comm (cdot (α x) (cdot (d z) y))]
  have hls : ∀ x y z : A,
      star (star x y) (α z) - star (α x) (star y z) =
        -cdot (cdot x y) (α (d (d z))) - lam • cdot (cdot x y) (α (d z)) := fun x y z ↦ by
    simp only [star, LinearMap.add_apply, LinearMap.smul_apply, NovikovPoisson.rightOpMul_apply,
      hdα, map_add, map_smul, hd_apply y (d z), hd_apply y z, smul_add, smul_smul]
    rw [← ha x (d y) (d z), ← ha x y (d z), ← ha x (d y) z, ← ha x y z, ha x y (d (d z)),
      ha x y (d z)]; abel
  refine isHomNovikovPoisson_iff.mpr ⟨hCA, isHomNovikov_iff.mpr ⟨hrc, fun x y z ↦ ?_⟩,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hls x y z, hls y x z, hc x y]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, NovikovPoisson.rightOpMul_apply, hdα,
      map_add, map_smul]; rw [← ha x y (d z), ← ha x y z]
  · rw [cdot_rightOpMul_add_smul_sub_eq hCA.isHomAssoc hd lam x y z,
      cdot_rightOpMul_add_smul_sub_eq hCA.isHomAssoc hd lam y x z, hc x y]

/-- Multiplicative refinement of `isHomNovikovPoisson_rightOpMul_add_smul_of_derivation`. -/
theorem isMultiplicativeHomNovikovPoisson_rightOpMul_add_smul_of_derivation
    {cdot : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A} (hCA : IsCommHomAssoc cdot α)
    (hmult : IsMultiplicative cdot α) (hcomm : Commute d α) (hd : IsBilinDerivation cdot d)
    (lam : R) :
    IsMultiplicativeHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d + lam • cdot) α :=
  ⟨isHomNovikovPoisson_rightOpMul_add_smul_of_derivation hCA hcomm hd lam,
    isNovikovPoissonEnd_iff_isMultiplicative.mpr ⟨hmult, isMultiplicative_iff.mpr fun x y ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        isMultiplicative_iff.mp (hmult.rightOpMul_of_commute hcomm) x y,
        isMultiplicative_iff.mp hmult x y]⟩⟩

/-- Specialization of `isHomNovikovPoisson_rightOpMul_add_smul_of_derivation` at `lam = 0`. -/
theorem isHomNovikovPoisson_rightOpMul_of_derivation {cdot : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : IsCommHomAssoc cdot α) (hcomm : Commute d α)
    (hd : IsBilinDerivation cdot d) :
    IsHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d) α := by
  simpa only [zero_smul, add_zero] using
    isHomNovikovPoisson_rightOpMul_add_smul_of_derivation hCA hcomm hd 0

/-- Specialization of `isMultiplicativeHomNovikovPoisson_rightOpMul_add_smul_of_derivation` at
`lam = 0`. -/
theorem isMultiplicativeHomNovikovPoisson_rightOpMul_of_derivation {cdot : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : IsCommHomAssoc cdot α) (hmult : IsMultiplicative cdot α)
    (hcomm : Commute d α) (hd : IsBilinDerivation cdot d) :
    IsMultiplicativeHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d) α := by
  simpa only [zero_smul, add_zero] using
    isMultiplicativeHomNovikovPoisson_rightOpMul_add_smul_of_derivation hCA hmult hcomm hd 0

end DerivationConstruction

section PolynomialSharpness

/-- Ordinary polynomial multiplication `LinearMap.mul R (Polynomial R)` is commutative
Hom-associative with respect to `(2 : R) • LinearMap.id`. -/
theorem isCommHomAssoc_polynomial_two_smul_id (R : Type*) [CommRing R] :
    IsCommHomAssoc (LinearMap.mul R (Polynomial R))
      ((2 : R) • (LinearMap.id : Module.End R (Polynomial R))) :=
  isCommHomAssoc_iff.mpr ⟨isHomAssoc_iff.mpr fun f g h ↦ by
    simp only [LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_apply, smul_mul_assoc,
      mul_smul_comm, mul_assoc], isCommBilin_mul⟩

/-- Formal differentiation `Polynomial.derivative` is a bilinear derivation of
`LinearMap.mul R (Polynomial R)`. -/
theorem isBilinDerivation_polynomial_derivative (R : Type*) [CommRing R] :
    IsBilinDerivation (LinearMap.mul R (Polynomial R))
      (Polynomial.derivative : Module.End R (Polynomial R)) :=
  isBilinDerivation_iff.mpr fun f g ↦ by
    simpa only [LinearMap.mul_apply', add_comm (f * Polynomial.derivative g)] using
      Polynomial.derivative_mul

/-- Formal differentiation `Polynomial.derivative` commutes with `(2 : R) • LinearMap.id`. -/
theorem commute_polynomial_derivative_two_smul_id (R : Type*) [CommRing R] :
    Commute (Polynomial.derivative : Module.End R (Polynomial R)) ((2 : R) • LinearMap.id) := by
  ext f; simp

/-- On `Polynomial R`, `(LinearMap.mul R (Polynomial R),
NovikovPoisson.rightOpMul (LinearMap.mul R (Polynomial R)) Polynomial.derivative,
(2 : R) • LinearMap.id)` is a Hom-Novikov--Poisson `R`-algebra over every commutative ring `R`. -/
theorem isHomNovikovPoisson_polynomial_two_smul_id (R : Type*) [CommRing R] :
    IsHomNovikovPoisson (LinearMap.mul R (Polynomial R))
      (NovikovPoisson.rightOpMul (LinearMap.mul R (Polynomial R)) Polynomial.derivative)
      ((2 : R) • (LinearMap.id : Module.End R (Polynomial R))) :=
  isHomNovikovPoisson_rightOpMul_of_derivation (isCommHomAssoc_polynomial_two_smul_id R)
    (commute_polynomial_derivative_two_smul_id R) (isBilinDerivation_polynomial_derivative R)

/-- Whenever `(2 : R) ≠ 0`, `(2 : R) • LinearMap.id` is not multiplicative for
`LinearMap.mul R (Polynomial R)`, witnessed on `(1, Polynomial.X)`. -/
theorem not_isMultiplicative_mul_polynomial_two_smul_id {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    ¬ IsMultiplicative (LinearMap.mul R (Polynomial R))
        ((2 : R) • (LinearMap.id : Module.End R (Polynomial R))) := fun h ↦ by
  have h1X := congr($(isMultiplicative_iff.mp h 1 Polynomial.X).coeff 1)
  simp only [LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_apply, one_mul,
    smul_mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_one, smul_eq_mul,
      mul_one] at h1X
  exact h2 (by calc (2 : R) = 2 * 2 - 2 := by ring
    _ = 2 - 2 := by rw [← h1X]
    _ = 0 := sub_self 2)

/-- **Sharpness of `IsMultiplicative cdot α`**: whenever `(2 : R) ≠ 0`, `(2 : R) • LinearMap.id` is
not multiplicative for
`NovikovPoisson.rightOpMul (LinearMap.mul R (Polynomial R)) Polynomial.derivative`, witnessed on
`(1, Polynomial.X)`. -/
theorem not_isMultiplicative_rightOpMul_derivative_two_smul_id {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    ¬ IsMultiplicative
        (NovikovPoisson.rightOpMul (LinearMap.mul R (Polynomial R)) Polynomial.derivative)
        ((2 : R) • (LinearMap.id : Module.End R (Polynomial R))) := fun h ↦ by
  have h1X := congr($(isMultiplicative_iff.mp h 1 Polynomial.X).coeff 0)
  simp only [NovikovPoisson.rightOpMul_apply, LinearMap.mul_apply', LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, Polynomial.derivative_X, mul_one,
      AddMonoidAlgebra.coeff_smul_apply,
    (AddMonoidAlgebra.coeff_one_zero (M := ℕ)), smul_eq_mul] at h1X
  exact h2 (by calc (2 : R) = 2 * 2 - 2 := by ring
    _ = 2 - 2 := by rw [← h1X]
    _ = 0 := sub_self 2)

end PolynomialSharpness

/-! ### 5. Unital Endomorphism Double Twist and Shifted Group-Algebra Model -/

section UnitalDoubleTwist
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Characteristic-free idempotent annihilation**: in any commutative associative `R`-bilinear
algebra `(A, cdot)`, every derivation `d` of `cdot` vanishes on every `cdot`-idempotent `p`
(`cdot p p = p`). -/
theorem IsBilinDerivation.apply_eq_zero_of_idempotent {cdot : A →ₗ[R] A →ₗ[R] A}
    {d : Module.End R A} (hCA : NovikovPoisson.IsCommAssocBilin cdot)
    (hd : IsBilinDerivation cdot d) {p : A} (hp : cdot p p = p) : d p = 0 := by
  have hdp : d p = cdot p (d p) + cdot p (d p) :=
    (congrArg d hp.symm).trans <| (isBilinDerivation_iff.mp hd p p).trans <| by
      rw [hCA.comm (d p) p]
  have hpdp : cdot p (d p) = cdot p (d p) + cdot p (d p) :=
    (congrArg (cdot p) hdp).trans <| (map_add (cdot p) _ _).trans <| by
      rw [← hCA.assoc p p (d p), hp]
  have hpdp0 : cdot p (d p) = 0 := by
    calc cdot p (d p) = (cdot p (d p) + cdot p (d p)) - cdot p (d p) := by abel
      _ = cdot p (d p) - cdot p (d p) := by rw [← hpdp]
      _ = 0 := sub_self _
  rw [hdp, hpdp0, add_zero]

/-- **Unconditional commutation of Xu's derivation with Novikov--Poisson endomorphisms**: in any
Novikov--Poisson `R`-algebra `(cdot, star)` with left `cdot`-identity `e`, Xu's derivation
`NovikovPoisson.xuDerivation cdot star e` commutes with *every* Novikov--Poisson endomorphism `α`
(even without assuming `α e = e`). -/
theorem commute_xuDerivation_of_isNovikovPoissonEnd {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {e : A} (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star)
    (he : ∀ x : A, cdot e x = x) (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    Commute (NovikovPoisson.xuDerivation cdot star e) α := by
  let d := NovikovPoisson.xuDerivation cdot star e
  have hCA := hNP.isCommAssocBilin
  have hd : IsBilinDerivation cdot d :=
    isBilinDerivation_iff.mpr (NovikovPoisson.xuDerivation_map_mul hNP he)
  have hdαe : d (α e) = 0 :=
    hd.apply_eq_zero_of_idempotent hCA (by rw [← hα.map_cdot e e, he e])
  have hstar_eq := NovikovPoisson.star_eq_shiftedRightOpMul_xuDerivation hNP he
  ext x; change d (α x) = α (d x)
  have hd_αx : d (α x) = cdot (α e) (d (α x)) :=
    (congrArg d (by rw [← hα.map_cdot e x, he x] : cdot (α e) (α x) = α x).symm).trans <|
      (isBilinDerivation_iff.mp hd (α e) (α x)).trans <| by
        rw [hdαe, map_zero, LinearMap.zero_apply, zero_add]
  have hstar1 : star (α e) (α x) =
      cdot (α e) (d (α x)) + cdot (cdot (star e e) (α e)) (α x) := by
    simpa only [NovikovPoisson.shiftedRightOpMul_apply] using congr($hstar_eq (α e) (α x))
  have hstar2 : star (α x) (α e) = cdot (cdot (star e e) (α e)) (α x) := by
    have h0 : star (α x) (α e) =
        cdot (α x) (d (α e)) + cdot (cdot (star e e) (α x)) (α e) := by
      simpa only [NovikovPoisson.shiftedRightOpMul_apply] using congr($hstar_eq (α x) (α e))
    rw [h0, hdαe, map_zero, zero_add, hCA.assoc (star e e) (α x) (α e), hCA.comm (α x) (α e),
      ← hCA.assoc (star e e) (α e) (α x)]
  rw [hd_αx, NovikovPoisson.xuDerivation_eq_sub hNP he x, map_sub, hα.map_star, hα.map_star,
    hstar1, hstar2, add_sub_cancel_right]

/-- In any Novikov--Poisson `R`-algebra `(cdot, star)` with left `cdot`-identity `e` and
Novikov--Poisson endomorphism `α`, `NovikovPoisson.xuDerivation cdot star e` is a derivation of
`twistBilin cdot α`. -/
theorem isBilinDerivation_twistBilin_xuDerivation {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {e : A} (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star)
    (he : ∀ x : A, cdot e x = x) (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    IsBilinDerivation (twistBilin cdot α) (NovikovPoisson.xuDerivation cdot star e) :=
  (isBilinDerivation_iff.mpr (NovikovPoisson.xuDerivation_map_mul hNP he)).twistBilin_of_commute
    (commute_xuDerivation_of_isNovikovPoissonEnd hNP he hα)

/-- **Unital Novikov--Poisson endomorphism double twist**: for any Novikov--Poisson `R`-algebra
`(cdot, star)` with left `cdot`-identity `e` and any Novikov--Poisson endomorphism `α`, setting
`bullet := twistBilin cdot α` and `∂ := NovikovPoisson.xuDerivation cdot star e` makes
`(bullet, NovikovPoisson.rightOpMul bullet ∂, α)` a multiplicative Hom-Novikov--Poisson
`R`-algebra. -/
theorem isMultiplicativeHomNovikovPoisson_twistBilin_xuDerivation {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {e : A} (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star)
    (he : ∀ x : A, cdot e x = x) (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    IsMultiplicativeHomNovikovPoisson (twistBilin cdot α)
      (NovikovPoisson.rightOpMul (twistBilin cdot α) (NovikovPoisson.xuDerivation cdot star e))
      α := by
  have hα_cdot : IsMultiplicative cdot α := isMultiplicative_iff.mpr hα.map_cdot
  have hCA_id : IsCommHomAssoc cdot LinearMap.id :=
    (isCommHomAssoc_id_iff cdot).mpr hNP.isCommAssocBilin
  exact isMultiplicativeHomNovikovPoisson_rightOpMul_of_derivation
    (isCommHomAssoc_iff.mpr ⟨hα_cdot.isHomAssoc_twistBilin_of_assoc hCA_id.isHomAssoc,
      hCA_id.isCommBilin.twistBilin α⟩)
    hα_cdot.twistBilin_self (commute_xuDerivation_of_isNovikovPoissonEnd hNP he hα)
    (isBilinDerivation_twistBilin_xuDerivation hNP he hα)

end UnitalDoubleTwist

private lemma finsupp_lhom_ext_one {R Δ N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {F G : (Δ →₀ R) →ₗ[R] N} (h : ∀ a : Δ, F (Finsupp.single a 1) = G (Finsupp.single a 1)) :
    F = G := Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring (h a)

private lemma finsupp_bilin_ext_one {R Δ N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {B₁ B₂ : (Δ →₀ R) →ₗ[R] (Δ →₀ R) →ₗ[R] N}
    (h : ∀ a b : Δ, B₁ (Finsupp.single a 1) (Finsupp.single b 1) =
      B₂ (Finsupp.single a 1) (Finsupp.single b 1)) : B₁ = B₂ :=
  finsupp_lhom_ext_one fun a ↦ finsupp_lhom_ext_one fun b ↦ h a b

section ShiftedGroupAlgebraDefs
variable (R : Type*) [CommRing R] {Δ : Type*} [AddCommGroup Δ]

/-- Shifted group-algebra `R`-bilinear multiplication on `Δ →₀ R` sending
`Finsupp.single a r` and `Finsupp.single b s` to `Finsupp.single (a + b + q) (r * s)`. -/
noncomputable def shiftedGroupCdot (q : Δ) : (Δ →₀ R) →ₗ[R] (Δ →₀ R) →ₗ[R] (Δ →₀ R) :=
  Finsupp.lsum R fun a ↦
    LinearMap.id.smulRight (Finsupp.lsum R fun b ↦ Finsupp.lsingle (a + b + q))

theorem shiftedGroupCdot_def (q : Δ) : shiftedGroupCdot R q =
    Finsupp.lsum R fun a ↦
      LinearMap.id.smulRight (Finsupp.lsum R fun b ↦ Finsupp.lsingle (a + b + q)) := rfl

@[simp, grind =] theorem shiftedGroupCdot_single (q a b : Δ) (r s : R) :
    shiftedGroupCdot R q (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q) (r * s) := by
  simp only [shiftedGroupCdot_def, Finsupp.lsum_single, LinearMap.smulRight_apply,
    LinearMap.id_apply, LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
    smul_eq_mul]

/-- Shifted additive-character derivation `x_a ↦ f(a + q) x_a` on `Δ →₀ R`. -/
noncomputable def shiftedGroupDeriv (q : Δ) (f : Δ →+ R) : Module.End R (Δ →₀ R) :=
  Finsupp.lsum R fun a ↦ f (a + q) • Finsupp.lsingle a

theorem shiftedGroupDeriv_def (q : Δ) (f : Δ →+ R) :
    shiftedGroupDeriv R q f = Finsupp.lsum R fun a ↦ f (a + q) • Finsupp.lsingle a := rfl

@[simp, grind =] theorem shiftedGroupDeriv_single (q a : Δ) (f : Δ →+ R) (r : R) :
    shiftedGroupDeriv R q f (Finsupp.single a r) = Finsupp.single a (f (a + q) * r) := by
  simp only [shiftedGroupDeriv_def, Finsupp.lsum_single, LinearMap.smul_apply,
    Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]

/-- Shifted group-algebra Novikov product `x_a * x_b = f(b + q) x_{a + b + q}` on `Δ →₀ R`. -/
noncomputable def shiftedGroupStar (q : Δ) (f : Δ →+ R) :
    (Δ →₀ R) →ₗ[R] (Δ →₀ R) →ₗ[R] (Δ →₀ R) :=
  NovikovPoisson.rightOpMul (shiftedGroupCdot R q) (shiftedGroupDeriv R q f)

theorem shiftedGroupStar_def (q : Δ) (f : Δ →+ R) : shiftedGroupStar R q f =
    NovikovPoisson.rightOpMul (shiftedGroupCdot R q) (shiftedGroupDeriv R q f) := rfl

@[simp, grind =] theorem shiftedGroupStar_single (q a b : Δ) (f : Δ →+ R) (r s : R) :
    shiftedGroupStar R q f (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q) (r * (f (b + q) * s)) := by
  rw [shiftedGroupStar_def, NovikovPoisson.rightOpMul_apply, shiftedGroupDeriv_single,
    shiftedGroupCdot_single]

/-- Shifted multiplicative-character twisting map `x_a ↦ χ(a + q) x_a` on `Δ →₀ R`. -/
noncomputable def shiftedGroupTwist (q : Δ) (χ : Δ → R) : Module.End R (Δ →₀ R) :=
  Finsupp.lsum R fun a ↦ χ (a + q) • Finsupp.lsingle a

theorem shiftedGroupTwist_def (q : Δ) (χ : Δ → R) :
    shiftedGroupTwist R q χ = Finsupp.lsum R fun a ↦ χ (a + q) • Finsupp.lsingle a := rfl

@[simp, grind =] theorem shiftedGroupTwist_single (q a : Δ) (χ : Δ → R) (r : R) :
    shiftedGroupTwist R q χ (Finsupp.single a r) = Finsupp.single a (χ (a + q) * r) := by
  simp only [shiftedGroupTwist_def, Finsupp.lsum_single, LinearMap.smul_apply,
    Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul]

/-- Yau-twisted commutative Hom-associative product `x_a • x_b = χ(a + b + 2q) x_{a + b + q}` on
`Δ →₀ R`. -/
noncomputable def shiftedGroupHomCdot (q : Δ) (χ : Δ → R) :
    (Δ →₀ R) →ₗ[R] (Δ →₀ R) →ₗ[R] (Δ →₀ R) :=
  twistBilin (shiftedGroupCdot R q) (shiftedGroupTwist R q χ)

theorem shiftedGroupHomCdot_def (q : Δ) (χ : Δ → R) :
    shiftedGroupHomCdot R q χ = twistBilin (shiftedGroupCdot R q) (shiftedGroupTwist R q χ) := rfl

@[simp, grind =] theorem shiftedGroupHomCdot_single (q a b : Δ) (χ : Δ → R) (r s : R) :
    shiftedGroupHomCdot R q χ (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q) (χ (a + b + 2 • q) * (r * s)) := by
  rw [shiftedGroupHomCdot_def, twistBilin_apply, shiftedGroupCdot_single, shiftedGroupTwist_single,
    show a + b + q + q = a + b + 2 • q by rw [two_nsmul, add_assoc]]

/-- Double-twisted Hom-Novikov product `x_a ⋆ x_b = χ(a + b + 2q) f(b + q) x_{a + b + q}` on
`Δ →₀ R`. -/
noncomputable def shiftedGroupHomStar (q : Δ) (f : Δ →+ R) (χ : Δ → R) :
    (Δ →₀ R) →ₗ[R] (Δ →₀ R) →ₗ[R] (Δ →₀ R) :=
  NovikovPoisson.rightOpMul (shiftedGroupHomCdot R q χ) (shiftedGroupDeriv R q f)

theorem shiftedGroupHomStar_def (q : Δ) (f : Δ →+ R) (χ : Δ → R) : shiftedGroupHomStar R q f χ =
    NovikovPoisson.rightOpMul (shiftedGroupHomCdot R q χ) (shiftedGroupDeriv R q f) := rfl

@[simp, grind =] theorem shiftedGroupHomStar_single (q a b : Δ) (f : Δ →+ R) (χ : Δ → R)
    (r s : R) : shiftedGroupHomStar R q f χ (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q) (χ (a + b + 2 • q) * (r * (f (b + q) * s))) := by
  rw [shiftedGroupHomStar_def, NovikovPoisson.rightOpMul_apply, shiftedGroupDeriv_single,
    shiftedGroupHomCdot_single]

/-- `Finsupp.single (-q) 1` is a left identity for `shiftedGroupCdot R q`. -/
@[simp, grind =] theorem shiftedGroupCdot_single_neg_one_left (q : Δ) (x : Δ →₀ R) :
    shiftedGroupCdot R q (Finsupp.single (-q) 1) x = x := by
  have hid : shiftedGroupCdot R q (Finsupp.single (-q) 1) = LinearMap.id :=
    finsupp_lhom_ext_one fun a ↦ by
      rw [shiftedGroupCdot_single, mul_one, LinearMap.id_apply]; congr 1; abel
  exact DFunLike.congr_fun hid x

/-- `shiftedGroupCdot R q` is commutative and associative on `Δ →₀ R`. -/
theorem isCommAssocBilin_shiftedGroupCdot (q : Δ) :
    NovikovPoisson.IsCommAssocBilin (shiftedGroupCdot R q) := by
  have hcomm : shiftedGroupCdot R q = (shiftedGroupCdot R q).flip :=
    finsupp_bilin_ext_one fun a b ↦ by
      rw [LinearMap.flip_apply, shiftedGroupCdot_single, shiftedGroupCdot_single, add_comm a b]
  have hassoc :
      LinearMap.llcomp R (Δ →₀ R) (Δ →₀ R) ((Δ →₀ R) →ₗ[R] (Δ →₀ R))
          (shiftedGroupCdot R q) ∘ₗ shiftedGroupCdot R q =
        (LinearMap.llcomp R (Δ →₀ R) ((Δ →₀ R) →ₗ[R] (Δ →₀ R))
            ((Δ →₀ R) →ₗ[R] (Δ →₀ R))).flip (shiftedGroupCdot R q) ∘ₗ
          (LinearMap.llcomp R (Δ →₀ R) (Δ →₀ R) (Δ →₀ R) ∘ₗ shiftedGroupCdot R q) :=
    finsupp_lhom_ext_one fun a ↦ finsupp_bilin_ext_one fun b c ↦ by
      change shiftedGroupCdot R q
          (shiftedGroupCdot R q (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
        shiftedGroupCdot R q (Finsupp.single a 1)
          (shiftedGroupCdot R q (Finsupp.single b 1) (Finsupp.single c 1))
      simp only [shiftedGroupCdot_single, mul_one]; congr 1; abel
  exact NovikovPoisson.isCommAssocBilin_iff.mpr
    ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hcomm x) y,
      fun x y z ↦ DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hassoc x) y) z⟩

/-- `Finsupp.single (-q) 1` is a right identity for `shiftedGroupCdot R q`. -/
@[simp, grind =] theorem shiftedGroupCdot_single_neg_one_right (q : Δ) (x : Δ →₀ R) :
    shiftedGroupCdot R q x (Finsupp.single (-q) 1) = x :=
  (isCommAssocBilin_shiftedGroupCdot R q).cdot_right_id (shiftedGroupCdot_single_neg_one_left R q)
    x

/-- `shiftedGroupDeriv R q f` is a derivation of `shiftedGroupCdot R q`. -/
theorem isBilinDerivation_shiftedGroupDeriv (q : Δ) (f : Δ →+ R) :
    IsBilinDerivation (shiftedGroupCdot R q) (shiftedGroupDeriv R q f) := by
  have hder : LinearMap.compr₂ (shiftedGroupCdot R q) (shiftedGroupDeriv R q f) =
      (shiftedGroupCdot R q).comp (shiftedGroupDeriv R q f) +
        (shiftedGroupCdot R q).compl₂ (shiftedGroupDeriv R q f) :=
    finsupp_bilin_ext_one fun a b ↦ by
      change shiftedGroupDeriv R q f
          (shiftedGroupCdot R q (Finsupp.single a 1) (Finsupp.single b 1)) =
        shiftedGroupCdot R q (shiftedGroupDeriv R q f (Finsupp.single a 1)) (Finsupp.single b 1) +
          shiftedGroupCdot R q (Finsupp.single a 1) (shiftedGroupDeriv R q f (Finsupp.single b 1))
      simp only [shiftedGroupCdot_single, shiftedGroupDeriv_single, mul_one, one_mul,
        ← Finsupp.single_add]
      rw [show a + b + q + q = (a + q) + (b + q) by abel, f.map_add]
  exact isBilinDerivation_iff.mpr fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hder x) y

/-- `(shiftedGroupCdot R q, shiftedGroupStar R q f)` is a Novikov--Poisson `R`-algebra on
`Δ →₀ R`. -/
theorem isNovikovPoissonBilin_shiftedGroup (q : Δ) (f : Δ →+ R) :
    NovikovPoisson.IsNovikovPoissonBilin (shiftedGroupCdot R q) (shiftedGroupStar R q f) :=
  NovikovPoisson.isNovikovPoissonBilin_rightOpMul_of_derivation
    (isCommAssocBilin_shiftedGroupCdot R q)
    (isBilinDerivation_iff.mp (isBilinDerivation_shiftedGroupDeriv R q f))

/-- Applying `NovikovPoisson.xuDerivation` at the identity `Finsupp.single (-q) 1` recovers
`shiftedGroupDeriv R q f`. -/
@[simp, grind =] theorem xuDerivation_shiftedGroup (q : Δ) (f : Δ →+ R) :
    NovikovPoisson.xuDerivation (shiftedGroupCdot R q) (shiftedGroupStar R q f)
        (Finsupp.single (-q) 1) = shiftedGroupDeriv R q f :=
  finsupp_lhom_ext_one fun a ↦ by
    simp only [NovikovPoisson.xuDerivation_apply, shiftedGroupStar_single,
      shiftedGroupDeriv_single, neg_add_cancel, f.map_zero, mul_zero, Finsupp.single_zero,
      map_zero, LinearMap.zero_apply, sub_zero, one_mul, mul_one]; congr 1; abel

/-- Explicit basis evaluation `x_a • x_b = χ(a + b + 2q) x_{a + b + q}`. -/
theorem shiftedGroupHomCdot_single_one (q a b : Δ) (χ : Δ → R) :
    shiftedGroupHomCdot R q χ (Finsupp.single a 1) (Finsupp.single b 1) =
      Finsupp.single (a + b + q) (χ (a + b + 2 • q)) := by
  rw [shiftedGroupHomCdot_single, mul_one, mul_one]

/-- Explicit basis evaluation `x_a ⋆ x_b = χ(a + b + 2q) f(b + q) x_{a + b + q}`. -/
theorem shiftedGroupHomStar_single_one (q a b : Δ) (f : Δ →+ R) (χ : Δ → R) :
    shiftedGroupHomStar R q f χ (Finsupp.single a 1) (Finsupp.single b 1) =
      Finsupp.single (a + b + q) (χ (a + b + 2 • q) * f (b + q)) := by
  rw [shiftedGroupHomStar_single, mul_one, one_mul]

/-- When `χ : Δ → R` satisfies `χ (a + b) = χ a * χ b` and `χ 0 = 1`, `shiftedGroupTwist R q χ`
upgrades to an `R`-linear automorphism `(Δ →₀ R) ≃ₗ[R] (Δ →₀ R)` with inverse
`x_a ↦ χ (-(a + q)) x_a`. -/
noncomputable def shiftedGroupTwistEquiv (q : Δ) (χ : Δ → R)
    (hχ_add : ∀ a b : Δ, χ (a + b) = χ a * χ b) (hχ_zero : χ 0 = 1) :
    (Δ →₀ R) ≃ₗ[R] (Δ →₀ R) :=
  LinearEquiv.ofLinearMap (shiftedGroupTwist R q χ)
    (Finsupp.lsum R fun a ↦ χ (-(a + q)) • Finsupp.lsingle a)
    (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsum_single, LinearMap.smul_apply,
        Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, mul_one, shiftedGroupTwist_single,
        LinearMap.id_apply, ← hχ_add, add_neg_cancel, hχ_zero])
    (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, shiftedGroupTwist_single, mul_one, Finsupp.lsum_single,
        LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul,
        LinearMap.id_apply, ← hχ_add, neg_add_cancel, hχ_zero])

@[simp, grind =] theorem shiftedGroupTwistEquiv_toLinearMap (q : Δ) (χ : Δ → R)
    (hχ_add : ∀ a b : Δ, χ (a + b) = χ a * χ b) (hχ_zero : χ 0 = 1) :
    (shiftedGroupTwistEquiv R q χ hχ_add hχ_zero).toLinearMap = shiftedGroupTwist R q χ := rfl

@[simp, grind =] theorem shiftedGroupTwistEquiv_apply (q : Δ) (χ : Δ → R)
    (hχ_add : ∀ a b : Δ, χ (a + b) = χ a * χ b) (hχ_zero : χ 0 = 1) (x : Δ →₀ R) :
    shiftedGroupTwistEquiv R q χ hχ_add hχ_zero x = shiftedGroupTwist R q χ x := rfl

end ShiftedGroupAlgebraDefs

section ShiftedGroupAlgebraTwist
variable {R Δ : Type*} [CommRing R] [AddCommGroup Δ]

/-- When `χ : Δ → R` satisfies `χ (a + b) = χ a * χ b`, `shiftedGroupTwist R q χ` is a
Novikov--Poisson endomorphism of `(shiftedGroupCdot R q, shiftedGroupStar R q f)`. -/
theorem isNovikovPoissonEnd_shiftedGroupTwist {q : Δ} (f : Δ →+ R) {χ : Δ → R}
    (hχ_add : ∀ a b : Δ, χ (a + b) = χ a * χ b) :
    NovikovPoisson.IsNovikovPoissonEnd (shiftedGroupCdot R q) (shiftedGroupStar R q f)
      (shiftedGroupTwist R q χ) := by
  let α := shiftedGroupTwist R q χ
  let cdot := shiftedGroupCdot R q
  let star := shiftedGroupStar R q f
  have hcdot : LinearMap.compr₂ cdot α = (cdot.compl₂ α) ∘ₗ α :=
    finsupp_bilin_ext_one fun a b ↦ by
      change α (cdot (Finsupp.single a 1) (Finsupp.single b 1)) =
        cdot (α (Finsupp.single a 1)) (α (Finsupp.single b 1))
      simp only [α, cdot, shiftedGroupCdot_single, shiftedGroupTwist_single, mul_one]
      rw [show a + b + q + q = (a + q) + (b + q) by abel, hχ_add]
  have hstar : LinearMap.compr₂ star α = (star.compl₂ α) ∘ₗ α :=
    finsupp_bilin_ext_one fun a b ↦ by
      change α (star (Finsupp.single a 1) (Finsupp.single b 1)) =
        star (α (Finsupp.single a 1)) (α (Finsupp.single b 1))
      simp only [α, star, shiftedGroupStar_single, shiftedGroupTwist_single, mul_one, one_mul]
      rw [show a + b + q + q = (a + q) + (b + q) by abel, hχ_add]; congr 1; ring
  exact NovikovPoisson.isNovikovPoissonEnd_iff.mpr
    ⟨fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hcdot x) y,
      fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hstar x) y⟩

/-- When `χ 0 = 1`, `shiftedGroupTwist R q χ` fixes the identity `Finsupp.single (-q) 1`. -/
theorem shiftedGroupTwist_single_neg_one (q : Δ) {χ : Δ → R} (hχ_zero : χ 0 = 1) :
    shiftedGroupTwist R q χ (Finsupp.single (-q) 1) = Finsupp.single (-q) 1 := by
  rw [shiftedGroupTwist_single, neg_add_cancel, hχ_zero, one_mul]

/-- **Shifted group-algebra Hom-Novikov--Poisson model**: when `χ : Δ → R` satisfies
`χ (a + b) = χ a * χ b`, `(shiftedGroupHomCdot R q χ, shiftedGroupHomStar R q f χ,
shiftedGroupTwist R q χ)` is a multiplicative Hom-Novikov--Poisson `R`-algebra on `Δ →₀ R`. -/
theorem isMultiplicativeHomNovikovPoisson_shiftedGroup (q : Δ) (f : Δ →+ R) {χ : Δ → R}
    (hχ_add : ∀ a b : Δ, χ (a + b) = χ a * χ b) :
    IsMultiplicativeHomNovikovPoisson (shiftedGroupHomCdot R q χ) (shiftedGroupHomStar R q f χ)
      (shiftedGroupTwist R q χ) := by
  rw [shiftedGroupHomCdot_def, shiftedGroupHomStar_def, shiftedGroupHomCdot_def,
    ← xuDerivation_shiftedGroup R q f]
  exact isMultiplicativeHomNovikovPoisson_twistBilin_xuDerivation
    (isNovikovPoissonBilin_shiftedGroup R q f) (shiftedGroupCdot_single_neg_one_left R q)
    (isNovikovPoissonEnd_shiftedGroupTwist f hχ_add)

end ShiftedGroupAlgebraTwist

end HomAlgebra
