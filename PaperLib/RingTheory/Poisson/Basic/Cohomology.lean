module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Poisson Derivations and Lichnerowicz First Poisson Cohomology

Building on `PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra`, this module develops
evaluation maps on derivations (`Derivation.evalLinear`), Poisson derivations
(`Derivation.IsPoissonDerivation`), the Lie subalgebra `LinearMap.poissonDerivations` and Lie ideal
of Hamiltonian derivations `LinearMap.IsPoissonBracket.hamiltonianLieIdeal`, Lichnerowicz first
Poisson cohomology `LinearMap.IsPoissonBracket.FirstPoissonCohomology`, the four-term exact
sequence `0 → Z_Pois(P) → P → Der_Pois(P) → H¹_Pois(P) → 0`, and `[Nontrivial R]` positive and
negative separation witnesses.

## Main declarations

- `Derivation.evalLinear`, `Derivation.IsPoissonDerivation`, `LinearMap.poissonDerivations`,
  `LinearMap.IsPoissonBracket.hamiltonianPoissonDerivation`,
  `LinearMap.IsPoissonBracket.commutator_hamiltonianPoissonDerivation`,
  `LinearMap.IsPoissonBracket.hamiltonianLieIdeal`,
  `LinearMap.IsPoissonBracket.FirstPoissonCohomology`,
  `LinearMap.IsPoissonBracket.exact_poissonCenter_hamiltonianPoissonDerivation`,
  `LinearMap.IsPoissonBracket.exact_hamiltonianPoissonDerivation_mkFirstPoissonCohomology`.
-/

public section

/-! ### Poisson derivations and Lichnerowicz first Poisson cohomology -/

namespace Derivation

section EvalLinear

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [AddCommMonoid M]
  [Algebra R A] [Module A M] [Module R M] [SMulCommClass R A M]

/-- Evaluation of `R`-derivations `Derivation R A M` at a fixed element `a : A`, bundled as an
`A`-linear map `Derivation R A M →ₗ[A] M`. -/
def evalLinear (a : A) : Derivation R A M →ₗ[A] M where
  toFun D := D a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation formula for `Derivation.evalLinear`. -/
@[simp, grind =]
theorem evalLinear_apply (a : A) (D : Derivation R A M) :
    evalLinear a D = D a := by rfl

end EvalLinear

section PoissonDerivation

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- An `R`-derivation `D : Derivation R P P` is a Poisson derivation for `B : P →ₗ[R] P →ₗ[R] P`
if `D (B f g) = B (D f) g + B f (D g)` for all `f, g : P`. -/
def IsPoissonDerivation (B : P →ₗ[R] P →ₗ[R] P) (D : Derivation R P P) : Prop :=
  ∀ f g : P, D (B f g) = B (D f) g + B f (D g)

/-- Characterization of Poisson derivations `Derivation.IsPoissonDerivation`. -/
@[grind =]
theorem isPoissonDerivation_iff (B : P →ₗ[R] P →ₗ[R] P) (D : Derivation R P P) :
    D.IsPoissonDerivation B ↔ ∀ f g : P, D (B f g) = B (D f) g + B f (D g) := Iff.rfl

/-- The zero derivation is a Poisson derivation for any `B`. -/
theorem isPoissonDerivation_zero (B : P →ₗ[R] P →ₗ[R] P) :
    (0 : Derivation R P P).IsPoissonDerivation B := fun _ _ ↦ by simp

/-- Sum of two Poisson derivations is a Poisson derivation. -/
theorem IsPoissonDerivation.add {B : P →ₗ[R] P →ₗ[R] P} {D₁ D₂ : Derivation R P P}
    (h₁ : D₁.IsPoissonDerivation B) (h₂ : D₂.IsPoissonDerivation B) :
    (D₁ + D₂).IsPoissonDerivation B := fun f g ↦ by
  simp only [add_apply, h₁ f g, h₂ f g, map_add, LinearMap.add_apply]; abel

/-- Negation of a Poisson derivation is a Poisson derivation. -/
theorem IsPoissonDerivation.neg {B : P →ₗ[R] P →ₗ[R] P} {D : Derivation R P P}
    (hD : D.IsPoissonDerivation B) : (-D).IsPoissonDerivation B := fun f g ↦ by
  simp only [neg_apply, hD f g, map_neg, LinearMap.neg_apply]; abel

/-- Scalar multiple `r • D` of a Poisson derivation by `r : R` is a Poisson derivation. -/
theorem IsPoissonDerivation.smul {B : P →ₗ[R] P →ₗ[R] P} {D : Derivation R P P}
    (hD : D.IsPoissonDerivation B) (r : R) : (r • D).IsPoissonDerivation B := fun f g ↦ by
  simp only [smul_apply, hD f g, LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_add]

/-- The commutator `⁅D₁, D₂⁆` of two Poisson derivations is a Poisson derivation. -/
theorem IsPoissonDerivation.lie {B : P →ₗ[R] P →ₗ[R] P} {D₁ D₂ : Derivation R P P}
    (h₁ : D₁.IsPoissonDerivation B) (h₂ : D₂.IsPoissonDerivation B) :
    ⁅D₁, D₂⁆.IsPoissonDerivation B := fun f g ↦ by
  simp only [commutator_apply, h₂ f g, map_add, h₁ (D₂ f) g, h₁ f (D₂ g),
    h₁ f g, h₂ (D₁ f) g, h₂ f (D₁ g), map_sub, LinearMap.sub_apply]; abel

/-- Intertwining identity `⁅D, H_f⁆ = H_{D f}` between a Poisson derivation `D` and any Hamiltonian
derivation `hB.hamiltonianDerivation f`. -/
theorem IsPoissonDerivation.commutator_hamiltonianDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {D : Derivation R P P} (hD : D.IsPoissonDerivation B) (f : P) :
    ⁅D, hB.hamiltonianDerivation f⁆ = hB.hamiltonianDerivation (D f) := by
  ext g
  simp only [commutator_apply, LinearMap.IsPoissonBracket.hamiltonianDerivation_apply, hD f g]
  abel

/-- Every Poisson derivation preserves the Poisson center `hB.poissonCenter`. -/
theorem IsPoissonDerivation.apply_mem_poissonCenter {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {D : Derivation R P P} (hD : D.IsPoissonDerivation B) {f : P}
    (hf : f ∈ hB.poissonCenter) : D f ∈ hB.poissonCenter := by
  rw [LinearMap.IsPoissonBracket.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero] at hf ⊢
  rw [← hD.commutator_hamiltonianDerivation hB f, hf, lie_zero]

end PoissonDerivation

end Derivation

namespace LinearMap

section FirstPoissonCohomology

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Every Hamiltonian derivation `hB.hamiltonianDerivation f` is a Poisson derivation, by the
adjoint derivation form of the Jacobi identity. -/
theorem IsPoissonBracket.isPoissonDerivation_hamiltonianDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (f : P) :
    (hB.hamiltonianDerivation f).IsPoissonDerivation B := by
  intro g h
  simpa only [hamiltonianDerivation_apply] using hB.leibniz_bracket f g h

/-- The Lie subalgebra `poissonDerivations` of `Derivation R P P` consisting of all Poisson
derivations of `(P, B)`. -/
def poissonDerivations (B : P →ₗ[R] P →ₗ[R] P) :
    LieSubalgebra R (Derivation R P P) where
  carrier := {D : Derivation R P P | D.IsPoissonDerivation B}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := Derivation.isPoissonDerivation_zero B
  smul_mem' r _ hD := hD.smul r
  lie_mem' h₁ h₂ := h₁.lie h₂

/-- Carrier set equality for `LinearMap.poissonDerivations`. -/
theorem poissonDerivations_def (B : P →ₗ[R] P →ₗ[R] P) :
    (B.poissonDerivations : Set (Derivation R P P)) =
      {D : Derivation R P P | D.IsPoissonDerivation B} := by rfl

/-- Membership in `B.poissonDerivations` is equivalent to `D.IsPoissonDerivation B`. -/
@[simp, grind =]
theorem mem_poissonDerivations_iff (B : P →ₗ[R] P →ₗ[R] P) {D : Derivation R P P} :
    D ∈ B.poissonDerivations ↔ D.IsPoissonDerivation B := Iff.rfl

/-- The Lie ideal of Hamiltonian derivations inside `B.poissonDerivations`. -/
def IsPoissonBracket.hamiltonianLieIdeal {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    LieIdeal R B.poissonDerivations where
  carrier := {D : B.poissonDerivations | ∃ f : P, D.val = hB.hamiltonianDerivation f}
  add_mem' := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ ⟨f₁ + f₂, by simp [hf₁, hf₂]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun r _ ⟨f, hf⟩ ↦ ⟨r • f, by simp [hf]⟩
  lie_mem := fun {D E} ⟨f, hf⟩ ↦ ⟨D.val f, by
    change ⁅D.val, E.val⁆ = hB.hamiltonianDerivation (D.val f)
    rw [hf]; exact D.property.commutator_hamiltonianDerivation hB f⟩

/-- Carrier set equality for `IsPoissonBracket.hamiltonianLieIdeal`. -/
theorem IsPoissonBracket.hamiltonianLieIdeal_def {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) :
    (hB.hamiltonianLieIdeal : Set B.poissonDerivations) =
      {D : B.poissonDerivations | ∃ f : P, D.val = hB.hamiltonianDerivation f} := by rfl

/-- Membership in `hB.hamiltonianLieIdeal` characterizes derivations equal to a Hamiltonian
derivation. -/
@[grind =]
theorem IsPoissonBracket.mem_hamiltonianLieIdeal_iff {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {D : B.poissonDerivations} :
    D ∈ hB.hamiltonianLieIdeal ↔ ∃ f : P, D.val = hB.hamiltonianDerivation f := Iff.rfl

/-- Lichnerowicz first Poisson cohomology `H¹_π(P) = Der_π(P) / Ham(P)` of `(P, B)`, carrying its
inherited `R`-Lie algebra structure as the quotient of `B.poissonDerivations` by
`hB.hamiltonianLieIdeal`. -/
@[expose]
def IsPoissonBracket.FirstPoissonCohomology {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) : Type _ :=
  B.poissonDerivations ⧸ hB.hamiltonianLieIdeal
deriving AddCommGroup, Module R, LieRing, LieAlgebra R

/-- Canonical quotient Lie algebra homomorphism from `B.poissonDerivations` onto
`hB.FirstPoissonCohomology`. -/
def IsPoissonBracket.mkFirstPoissonCohomology {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) : B.poissonDerivations →ₗ⁅R⁆ hB.FirstPoissonCohomology :=
  hB.hamiltonianLieIdeal.mkQ

/-- Definitional unfolding of `IsPoissonBracket.mkFirstPoissonCohomology`. -/
theorem IsPoissonBracket.mkFirstPoissonCohomology_def {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) :
    hB.mkFirstPoissonCohomology = hB.hamiltonianLieIdeal.mkQ := by rfl

/-- The canonical projection `hB.mkFirstPoissonCohomology` onto first Poisson cohomology is
surjective. -/
theorem IsPoissonBracket.surjective_mkFirstPoissonCohomology {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) : Function.Surjective hB.mkFirstPoissonCohomology :=
  LieIdeal.surjective_mkQ hB.hamiltonianLieIdeal

/-- A Poisson derivation vanishes in first Poisson cohomology iff it is Hamiltonian. -/
@[grind =]
theorem IsPoissonBracket.mkFirstPoissonCohomology_eq_zero_iff {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) {D : B.poissonDerivations} :
    hB.mkFirstPoissonCohomology D = 0 ↔ ∃ f : P, D.val = hB.hamiltonianDerivation f := by
  exact (LieIdeal.mkQ_eq_zero hB.hamiltonianLieIdeal).trans hB.mem_hamiltonianLieIdeal_iff

/-- The `R`-linear Hamiltonian derivation map `P →ₗ[R] B.poissonDerivations`. -/
def IsPoissonBracket.hamiltonianPoissonDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) : P →ₗ[R] B.poissonDerivations where
  toFun f := ⟨hB.hamiltonianDerivation f, hB.isPoissonDerivation_hamiltonianDerivation f⟩
  map_add' f g := Subtype.ext (map_add hB.hamiltonianDerivation f g)
  map_smul' r f := Subtype.ext (map_smul hB.hamiltonianDerivation r f)

/-- Evaluation formula for `IsPoissonBracket.hamiltonianPoissonDerivation`. -/
theorem IsPoissonBracket.hamiltonianPoissonDerivation_def {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (f : P) :
    hB.hamiltonianPoissonDerivation f =
      ⟨hB.hamiltonianDerivation f,
        B.mem_poissonDerivations_iff.mpr (hB.isPoissonDerivation_hamiltonianDerivation f)⟩ := by
  rfl

/-- Underlying `Derivation R P P` of `hB.hamiltonianPoissonDerivation f`. -/
@[simp, grind =]
theorem IsPoissonBracket.coe_hamiltonianPoissonDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (f : P) :
    (hB.hamiltonianPoissonDerivation f : Derivation R P P) = hB.hamiltonianDerivation f := by rfl

/-- `hamiltonianPoissonDerivation` intertwines `B` with the commutator in `poissonDerivations`. -/
theorem IsPoissonBracket.commutator_hamiltonianPoissonDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) (f g : P) :
    ⁅hB.hamiltonianPoissonDerivation f, hB.hamiltonianPoissonDerivation g⁆ =
      hB.hamiltonianPoissonDerivation (B f g) :=
  Subtype.ext (hB.commutator_hamiltonianDerivation f g)

/-- The kernel of `hB.hamiltonianPoissonDerivation` is `hB.poissonCenter.toSubmodule`. -/
theorem IsPoissonBracket.ker_hamiltonianPoissonDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) :
    LinearMap.ker hB.hamiltonianPoissonDerivation = hB.poissonCenter.toSubmodule := by
  ext f; simp [Subtype.ext_iff, hB.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero]

/-- The image of `hB.hamiltonianPoissonDerivation` is `hB.hamiltonianLieIdeal.toSubmodule`. -/
theorem IsPoissonBracket.range_hamiltonianPoissonDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) :
    LinearMap.range hB.hamiltonianPoissonDerivation = hB.hamiltonianLieIdeal.toSubmodule := by
  ext D; simp only [LinearMap.mem_range, Subtype.ext_iff, coe_hamiltonianPoissonDerivation,
    LieSubmodule.mem_toSubmodule, mem_hamiltonianLieIdeal_iff, eq_comm]

/-- Exactness at `P` of `0 → Z_Pois(P) → P → Der_Pois(P) → H¹_Pois(P) → 0`. -/
theorem IsPoissonBracket.exact_poissonCenter_hamiltonianPoissonDerivation {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) :
    Function.Exact hB.poissonCenter.toSubmodule.subtype hB.hamiltonianPoissonDerivation := by
  rw [LinearMap.exact_iff, hB.ker_hamiltonianPoissonDerivation, Submodule.range_subtype]

/-- Exactness at `Der_Pois(P)` of `0 → Z_Pois(P) → P → Der_Pois(P) → H¹_Pois(P) → 0`. -/
theorem IsPoissonBracket.exact_hamiltonianPoissonDerivation_mkFirstPoissonCohomology
    {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsPoissonBracket) :
    Function.Exact hB.hamiltonianPoissonDerivation hB.mkFirstPoissonCohomology.toLinearMap := by
  rw [LinearMap.exact_iff, hB.range_hamiltonianPoissonDerivation]; ext D
  simp [LieHom.coe_toLinearMap, mkFirstPoissonCohomology_eq_zero_iff, mem_hamiltonianLieIdeal_iff]

end FirstPoissonCohomology

/-! ### `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses

/-- On `(Polynomial R, 0)`, formal differentiation `Polynomial.derivative'` is a Poisson
derivation. -/
theorem isPoissonDerivation_polynomial_derivative_zero (R : Type*) [CommRing R] :
    (Polynomial.derivative' : Derivation R (Polynomial R) (Polynomial R)).IsPoissonDerivation
      (0 : Polynomial R →ₗ[R] Polynomial R →ₗ[R] Polynomial R) :=
  fun _ _ ↦ by simp

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over `[Nontrivial R]`, the class of `Polynomial.derivative'` in the first Poisson cohomology of
`(Polynomial R, 0)` is nonzero. -/
theorem mkFirstPoissonCohomology_polynomial_derivative_ne_zero :
    (isPoissonBracket_zero (R := R) (P := Polynomial R)).mkFirstPoissonCohomology
      ⟨Polynomial.derivative',
        (mem_poissonDerivations_iff (0 : Polynomial R →ₗ[R] Polynomial R →ₗ[R] Polynomial R)).mpr
          (isPoissonDerivation_polynomial_derivative_zero R)⟩ ≠ 0 := by
  rw [ne_eq, IsPoissonBracket.mkFirstPoissonCohomology_eq_zero_iff]
  rintro ⟨f, hf⟩; simpa using Derivation.congr_fun hf Polynomial.X

/-- Over `[Nontrivial R]`, the Lichnerowicz first Poisson cohomology of `(Polynomial R, 0)` is
nontrivial. -/
theorem IsPoissonBracket.nontrivial_firstPoissonCohomology_polynomial_zero :
    Nontrivial (isPoissonBracket_zero (R := R) (P := Polynomial R)).FirstPoissonCohomology :=
  ⟨⟨(isPoissonBracket_zero (R := R) (P := Polynomial R)).mkFirstPoissonCohomology
      ⟨Polynomial.derivative',
        (mem_poissonDerivations_iff (0 : Polynomial R →ₗ[R] Polynomial R →ₗ[R] Polynomial R)).mpr
          (isPoissonDerivation_polynomial_derivative_zero R)⟩,
    0, mkFirstPoissonCohomology_polynomial_derivative_ne_zero R⟩⟩

/-- Negative witness for `Derivation.IsPoissonDerivation`: over `[Nontrivial R]`, the derivation on
`SymmetricAlgebra R (TauCeti.heisenberg R)` extending `X ↦ X, Y ↦ 0, Z ↦ 0` is not a Poisson
derivation for `SymmetricAlgebra.liePoissonBracket`. -/
theorem not_isPoissonDerivation_heisenberg_projX :
    let eX : Module.End R (TauCeti.heisenberg R) :=
      (LinearMap.toSpanSingleton R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)).comp
        (LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 0 ∘ₗ
          (TauCeti.heisenbergEquivFun R).toLinearMap)
    ¬ (SymmetricAlgebra.derivationOfEnd R (TauCeti.heisenberg R) eX).IsPoissonDerivation
        (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R)) := by
  intro eX hD
  let x := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)
  let y := SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R)
  have hxy := hD x y
  have hlhs : SymmetricAlgebra.derivationOfEnd R (TauCeti.heisenberg R) eX
      (SymmetricAlgebra.liePoissonBracket R (TauCeti.heisenberg R) x y) = 0 := by
    simp [x, y, eX]
  have hdx : SymmetricAlgebra.derivationOfEnd R (TauCeti.heisenberg R) eX x = x := by simp [x, eX]
  have hdy : SymmetricAlgebra.derivationOfEnd R (TauCeti.heisenberg R) eX y = 0 := by simp [y, eX]
  rw [hlhs, hdx, hdy, map_zero, add_zero] at hxy
  exact SymmetricAlgebra.liePoissonBracket_heisenbergX_heisenbergY_ne_zero R hxy.symm

end Witnesses

end LinearMap
