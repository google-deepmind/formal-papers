module

public import PaperLib.Geometry.Manifold.Bivector
public import TauCeti.RingTheory.Derivation.FirstOrder

/-!
# Algebraic Kirillov–Lichnerowicz Jacobi Brackets and Conformal Gauge Invariance

A Kirillov–Lichnerowicz Jacobi bracket on a commutative `R`-algebra `A` is an alternating
`R`-bilinear Lie bracket `J : A →ₗ[R] A →ₗ[R] A` whose adjoint operators `g ↦ J f g` belong to
`TauCeti.firstOrderOperators R A`. This module develops the purely algebraic theory: the modified
Leibniz equivalence, specialization to Poisson brackets, the Lichnerowicz decomposition
`(Λ_J, E_J)` and Hamiltonian Lie homomorphism, the Schouten–Lichnerowicz compatibility criterion,
Heisenberg derivation pairs, and conformal gauge invariance `J^u`.

## Main declarations

- `LinearMap.IsJacobiBracket`, `LinearMap.isJacobiBracket_iff_leibniz`,
  `LinearMap.isPoissonBracket_iff_isJacobiBracket_apply_one_left`,
  `LinearMap.isPoissonBracket_iff_isJacobiBracket_apply_one_right`: algebraic Jacobi brackets,
  modified Leibniz rule, and specialization to Poisson brackets.
- `LinearMap.IsJacobiBracket.reebDerivation`, `LinearMap.IsJacobiBracket.biderivationPart`,
  `LinearMap.IsJacobiBracket.jacobiHamiltonianDerivation`,
  `LinearMap.IsJacobiBracket.commutator_jacobiHamiltonianDerivation`,
  `LinearMap.IsJacobiBracket.reebDerivation_apply_bracket`: Lichnerowicz decomposition and
  semidirect Lie homomorphism identities.
- `LinearMap.jacobiOfBiderivationReeb`, `LinearMap.isJacobiBracket_jacobiOfBiderivationReeb_iff`,
  `LinearMap.heisenbergJacobiBracket`, `LinearMap.isJacobiBracket_heisenbergJacobiBracket`:
  Schouten–Lichnerowicz compatibility criterion and Heisenberg derivation Jacobi brackets
  (building on `LinearMap.IsAlternatingBiderivation` and `LinearMap.wedgeBiderivation` from
  `PaperLib.Geometry.Manifold.Bivector`).
- `LinearMap.jacobiConformalGauge`,
  `LinearMap.IsJacobiBracket.isJacobiBracket_jacobiConformalGauge`,
  `LinearMap.IsJacobiBracket.isPoissonBracket_jacobiConformalGauge_iff`: conformal gauge invariance
  and conformal Poisson gauge characterization.

## References

* Adérito Araújo, Gonçalo Inocêncio Oliveira, João Nuno Mestre, *Jacobi Hamiltonian Integrators:
  construction and applications*, arXiv:2601.20799 (2026) (source licensed under CC BY 4.0).
-/

public section

attribute [local instance] LieRing.ofAssociativeRing

namespace LinearMap

section AlgebraicJacobiAndGauge

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An `R`-bilinear map `J : A →ₗ[R] A →ₗ[R] A` on a commutative `R`-algebra `A` is an algebraic
Kirillov–Lichnerowicz Jacobi bracket if it is alternating (`J f f = 0`), satisfies the cyclic
Jacobi identity, and acts in its second argument as a first-order differential operator
`J f ∈ TauCeti.firstOrderOperators R A` for every `f : A`. -/
def IsJacobiBracket (J : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ f : A, J f f = 0) ∧
    (∀ f g h : A, J f (J g h) + J g (J h f) + J h (J f g) = 0) ∧
    (∀ f : A, J f ∈ TauCeti.firstOrderOperators R A)

/-- Unfolding characterization of `LinearMap.IsJacobiBracket`. -/
@[simp, grind =] theorem isJacobiBracket_iff (J : A →ₗ[R] A →ₗ[R] A) :
    J.IsJacobiBracket ↔
      (∀ f : A, J f f = 0) ∧
        (∀ f g h : A, J f (J g h) + J g (J h f) + J h (J f g) = 0) ∧
        (∀ f : A, J f ∈ TauCeti.firstOrderOperators R A) := Iff.rfl

/-- Alternating diagonal property `J f f = 0` of a Jacobi bracket. -/
theorem IsJacobiBracket.apply_self {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) (f : A) :
    J f f = 0 := hJ.1 f

/-- Cyclic Jacobi identity `J f (J g h) + J g (J h f) + J h (J f g) = 0` of a Jacobi bracket. -/
theorem IsJacobiBracket.jacobi {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) (f g h : A) :
    J f (J g h) + J g (J h f) + J h (J f g) = 0 := hJ.2.1 f g h

/-- First-order operator property `J f ∈ TauCeti.firstOrderOperators R A` of a Jacobi bracket. -/
theorem IsJacobiBracket.firstOrder {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) (f : A) :
    J f ∈ TauCeti.firstOrderOperators R A := hJ.2.2 f

/-- Modified Leibniz characterization of `LinearMap.IsJacobiBracket`: an `R`-bilinear map `J` is a
Jacobi bracket if and only if it is alternating, satisfies the cyclic Jacobi identity, and obeys
`J f (g * h) = g * J f h + h * J f g - g * h * J f 1` for all `f, g, h : A`. -/
theorem isJacobiBracket_iff_leibniz (J : A →ₗ[R] A →ₗ[R] A) :
    J.IsJacobiBracket ↔
      (∀ f : A, J f f = 0) ∧
        (∀ f g h : A, J f (J g h) + J g (J h f) + J h (J f g) = 0) ∧
        (∀ f g h : A, J f (g * h) = g * J f h + h * J f g - g * h * J f 1) := by
  rw [isJacobiBracket_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  rw [mem_firstOrderOperators, forall_lie_lie_mulLeft_eq_zero_iff]

/-- Right modified Leibniz rule `J f (g * h) = g * J f h + h * J f g - g * h * J f 1` of a Jacobi
bracket. -/
theorem IsJacobiBracket.leibniz_right {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket)
    (f g h : A) : J f (g * h) = g * J f h + h * J f g - g * h * J f 1 :=
  ((isJacobiBracket_iff_leibniz J).mp hJ).2.2 f g h

/-- Skew-symmetry `J f g = -J g f` of a Jacobi bracket over an arbitrary commutative ring `R`. -/
theorem IsJacobiBracket.skew {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) (f g : A) :
    J f g = -J g f := by
  have h := hJ.apply_self (f + g)
  simp only [map_add, LinearMap.add_apply, hJ.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Left modified Leibniz rule `J (f * g) h = f * J g h + g * J f h - f * g * J 1 h` of a Jacobi
bracket. -/
theorem IsJacobiBracket.leibniz_left {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket)
    (f g h : A) : J (f * g) h = f * J g h + g * J f h - f * g * J 1 h := by
  rw [hJ.skew (f * g) h, hJ.leibniz_right h f g, hJ.skew h f, hJ.skew h g, hJ.skew h 1]; ring

/-- Adjoint Lie bracket form `J f (J g h) - J g (J f h) = J (J f g) h` of the Jacobi identity. -/
theorem IsJacobiBracket.commutator_apply {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket)
    (f g h : A) : J f (J g h) - J g (J f h) = J (J f g) h := by
  have hjac := hJ.jacobi f g h
  rw [hJ.skew h f, hJ.skew h (J f g), map_neg] at hjac
  linear_combination hjac

/-- Every algebraic Poisson bracket is a Jacobi bracket. -/
theorem IsPoissonBracket.isJacobiBracket {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) :
    B.IsJacobiBracket := by
  rw [isJacobiBracket_iff_leibniz]
  refine ⟨hB.apply_self, hB.jacobi, fun f g h ↦ ?_⟩
  rw [hB.leibniz_right, hB.apply_one_right, mul_zero, sub_zero]; ring

/-- An `R`-bilinear map `J` is a Poisson bracket if and only if it is a Jacobi bracket satisfying
`J 1 g = 0` for every `g : A`. -/
theorem isPoissonBracket_iff_isJacobiBracket_apply_one_left (J : A →ₗ[R] A →ₗ[R] A) :
    J.IsPoissonBracket ↔ J.IsJacobiBracket ∧ ∀ g : A, J 1 g = 0 := by
  refine ⟨fun hJ ↦ ⟨hJ.isJacobiBracket, hJ.apply_one_left⟩, fun ⟨hJ, hone⟩ ↦ ?_⟩
  rw [isPoissonBracket_iff]
  refine ⟨hJ.apply_self, hJ.jacobi, fun f g h ↦ ?_⟩
  rw [hJ.leibniz_right, hJ.skew f 1, hone f, neg_zero, mul_zero, sub_zero]; ring

/-- An `R`-bilinear map `J` is a Poisson bracket if and only if it is a Jacobi bracket satisfying
`J f 1 = 0` for every `f : A`. -/
theorem isPoissonBracket_iff_isJacobiBracket_apply_one_right (J : A →ₗ[R] A →ₗ[R] A) :
    J.IsPoissonBracket ↔ J.IsJacobiBracket ∧ ∀ f : A, J f 1 = 0 := by
  rw [isPoissonBracket_iff_isJacobiBracket_apply_one_left]
  refine and_congr_right fun hJ ↦ forall_congr' fun f ↦ ?_
  rw [hJ.skew 1 f, neg_eq_zero]

/-- The zero `R`-bilinear map is a Jacobi bracket on any commutative `R`-algebra. -/
theorem isJacobiBracket_zero : (0 : A →ₗ[R] A →ₗ[R] A).IsJacobiBracket :=
  isPoissonBracket_zero.isJacobiBracket

/-- Over a nontrivial commutative `R`-algebra `A`, ring multiplication is not a Jacobi bracket. -/
theorem not_isJacobiBracket_mul [Nontrivial A] : ¬ (LinearMap.mul R A).IsJacobiBracket :=
  fun h ↦ one_ne_zero (α := A) (by simpa using h.apply_self 1)

/-- The Reeb `R`-derivation `E_J(g) = J 1 g` associated to a Jacobi bracket `J`. -/
def IsJacobiBracket.reebDerivation {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) :
    Derivation R A A :=
  Derivation.mk' (J 1) fun g h ↦ by
    simp only [smul_eq_mul, hJ.leibniz_right 1 g h, hJ.apply_self 1, mul_zero, sub_zero]

/-- Definitional characterization of `IsJacobiBracket.reebDerivation`. -/
theorem IsJacobiBracket.reebDerivation_def {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) :
    hJ.reebDerivation.toLinearMap = J 1 := by rfl

/-- Evaluating the Reeb derivation `hJ.reebDerivation` on `g` returns `J 1 g`. -/
@[simp, grind =] theorem IsJacobiBracket.reebDerivation_apply {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (g : A) : hJ.reebDerivation g = J 1 g := by rfl

/-- Evaluating `J f 1` negates the Reeb derivation `hJ.reebDerivation f`. -/
theorem IsJacobiBracket.apply_one_right_eq_neg_reebDerivation {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f : A) : J f 1 = -hJ.reebDerivation f :=
  hJ.skew f 1

/-- The `R`-linear map assigning to each `f : A` its Jacobi Hamiltonian derivation
`X_f(g) = J f g - J f 1 * g` (the derivation part of the first-order operator `J f`). -/
def IsJacobiBracket.jacobiHamiltonianDerivation {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) : A →ₗ[R] Derivation R A A where
  toFun f :=
    (J f).derivationOfDoubleCommutator ((mem_firstOrderOperators (J f)).mp (hJ.firstOrder f))
  map_add' f₁ f₂ := by
    ext g
    simp only [_root_.add_apply, derivationOfDoubleCommutator_apply, map_add, LinearMap.add_apply]
    ring
  map_smul' r f := by
    ext g
    simp only [_root_.smul_apply, derivationOfDoubleCommutator_apply, LinearMap.map_smul,
      LinearMap.smul_apply, RingHom.id_apply, smul_sub, smul_mul_assoc]

/-- Definitional characterization of `IsJacobiBracket.jacobiHamiltonianDerivation` via
`LinearMap.derivationOfDoubleCommutator`. -/
theorem IsJacobiBracket.jacobiHamiltonianDerivation_def {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f : A) :
    hJ.jacobiHamiltonianDerivation f =
      (J f).derivationOfDoubleCommutator ((mem_firstOrderOperators (J f)).mp (hJ.firstOrder f)) :=
  by rfl

/-- Evaluation formula `X_f(g) = J f g - J f 1 * g` for
`IsJacobiBracket.jacobiHamiltonianDerivation`. -/
@[simp, grind =] theorem IsJacobiBracket.jacobiHamiltonianDerivation_apply {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f g : A) :
    hJ.jacobiHamiltonianDerivation f g = J f g - J f 1 * g := by
  rw [jacobiHamiltonianDerivation_def, derivationOfDoubleCommutator_apply]

/-- Expressing `hJ.jacobiHamiltonianDerivation f g` via `hJ.reebDerivation`:
`X_f(g) = J f g + E_J(f) * g`. -/
theorem IsJacobiBracket.jacobiHamiltonianDerivation_apply_eq_add_reebDerivation
    {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) (f g : A) :
    hJ.jacobiHamiltonianDerivation f g = J f g + hJ.reebDerivation f * g := by
  rw [jacobiHamiltonianDerivation_apply, hJ.apply_one_right_eq_neg_reebDerivation, neg_mul,
    sub_neg_eq_add]

/-- The Hamiltonian derivation of `1` is the Reeb derivation `E_J`. -/
@[simp, grind =] theorem IsJacobiBracket.jacobiHamiltonianDerivation_one {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) : hJ.jacobiHamiltonianDerivation 1 = hJ.reebDerivation := by
  ext g; simp [hJ.apply_self 1]

/-- Under `TauCeti.firstOrderOperatorsEquivDerivationProd`, `J f` splits into
`(hJ.jacobiHamiltonianDerivation f, -hJ.reebDerivation f)`. -/
theorem IsJacobiBracket.firstOrderOperatorsEquivDerivationProd_apply {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f : A) :
    TauCeti.firstOrderOperatorsEquivDerivationProd R A ⟨J f, hJ.firstOrder f⟩ =
      (hJ.jacobiHamiltonianDerivation f, -hJ.reebDerivation f) := by
  refine Prod.ext (Derivation.ext fun g ↦ ?_) ?_
  · rw [TauCeti.firstOrderOperatorsEquivDerivationProd_fst_apply,
      jacobiHamiltonianDerivation_apply]
  · rw [TauCeti.firstOrderOperatorsEquivDerivationProd_snd]
    exact hJ.apply_one_right_eq_neg_reebDerivation f

/-- The Lichnerowicz biderivation part `Λ_J(f, g) = J f g - f * E_J(g) + g * E_J(f)` of `J`. -/
def IsJacobiBracket.biderivationPart {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) :
    A →ₗ[R] A →ₗ[R] A where
  toFun f := J f - f • hJ.reebDerivation.toLinearMap + mulRight R (hJ.reebDerivation f)
  map_add' f₁ f₂ := by
    ext g
    simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      mulRight_apply, Derivation.coeFn_coe, smul_eq_mul]; ring
  map_smul' r f := by
    ext g
    simp only [RingHom.id_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      mulRight_apply, Derivation.coeFn_coe, J.map_smul, hJ.reebDerivation.map_smul, smul_eq_mul]
    simp only [Algebra.smul_def]; ring

/-- Definitional evaluation formula for `IsJacobiBracket.biderivationPart`. -/
theorem IsJacobiBracket.biderivationPart_def {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket)
    (f g : A) :
    hJ.biderivationPart f g = J f g - f * hJ.reebDerivation g + g * hJ.reebDerivation f := by rfl

/-- Expanded evaluation formula `Λ_J(f, g) = J f g - f * J 1 g + g * J 1 f` for
`IsJacobiBracket.biderivationPart`. -/
@[simp, grind =] theorem IsJacobiBracket.biderivationPart_apply {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f g : A) :
    hJ.biderivationPart f g = J f g - f * J 1 g + g * J 1 f := by rfl

/-- Lichnerowicz reconstruction `J f g = Λ_J(f, g) + f * E_J(g) - g * E_J(f)`. -/
theorem IsJacobiBracket.eq_biderivationPart_add_reebDerivation {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f g : A) :
    J f g = hJ.biderivationPart f g + f * hJ.reebDerivation g - g * hJ.reebDerivation f := by
  simp only [biderivationPart_apply, reebDerivation_apply]; ring

/-- Semidirect product commutator formula on `TauCeti.firstOrderOperators R A`. -/
theorem lie_mem_firstOrderOperators_apply {D₁ D₂ : Module.End R A}
    (h₁ : D₁ ∈ TauCeti.firstOrderOperators R A)
    (h₂ : D₂ ∈ TauCeti.firstOrderOperators R A) (h : A) :
    ⁅D₁, D₂⁆ h =
      ⁅D₁.derivationOfDoubleCommutator ((mem_firstOrderOperators D₁).mp h₁),
        D₂.derivationOfDoubleCommutator ((mem_firstOrderOperators D₂).mp h₂)⁆ h +
      (D₁.derivationOfDoubleCommutator ((mem_firstOrderOperators D₁).mp h₁) (D₂ 1) -
        D₂.derivationOfDoubleCommutator ((mem_firstOrderOperators D₂).mp h₂) (D₁ 1)) * h := by
  have hd₁ := (forall_lie_lie_mulLeft_eq_zero_iff D₁).mp ((mem_firstOrderOperators D₁).mp h₁)
  have hd₂ := (forall_lie_lie_mulLeft_eq_zero_iff D₂).mp ((mem_firstOrderOperators D₂).mp h₂)
  change D₁ (D₂ h) - D₂ (D₁ h) = _
  simp only [Derivation.commutator_apply, derivationOfDoubleCommutator_apply, map_sub]
  rw [hd₁ (D₂ 1) h, hd₂ (D₁ 1) h]; ring

/-- `TauCeti.firstOrderOperators R A` is closed under the commutator bracket of `Module.End R A`. -/
theorem lie_mem_firstOrderOperators {D₁ D₂ : Module.End R A}
    (h₁ : D₁ ∈ TauCeti.firstOrderOperators R A)
    (h₂ : D₂ ∈ TauCeti.firstOrderOperators R A) :
    ⁅D₁, D₂⁆ ∈ TauCeti.firstOrderOperators R A := by
  have heq : ⁅D₁, D₂⁆ =
      ⁅D₁.derivationOfDoubleCommutator ((mem_firstOrderOperators D₁).mp h₁),
        D₂.derivationOfDoubleCommutator ((mem_firstOrderOperators D₂).mp h₂)⁆.toLinearMap +
      mulLeft R (D₁.derivationOfDoubleCommutator ((mem_firstOrderOperators D₁).mp h₁) (D₂ 1) -
        D₂.derivationOfDoubleCommutator ((mem_firstOrderOperators D₂).mp h₂) (D₁ 1)) := by
    ext h; exact lie_mem_firstOrderOperators_apply h₁ h₂ h
  rw [heq]
  exact Derivation.add_mulLeft_mem_firstOrderOperators _ _

/-- Extraction of the derivation part commutes with Lie brackets on
`TauCeti.firstOrderOperators R A`. -/
theorem derivationOfDoubleCommutator_lie {D₁ D₂ : Module.End R A}
    (h₁ : D₁ ∈ TauCeti.firstOrderOperators R A)
    (h₂ : D₂ ∈ TauCeti.firstOrderOperators R A) :
    ⁅D₁, D₂⁆.derivationOfDoubleCommutator
        ((mem_firstOrderOperators ⁅D₁, D₂⁆).mp (lie_mem_firstOrderOperators h₁ h₂)) =
      ⁅D₁.derivationOfDoubleCommutator ((mem_firstOrderOperators D₁).mp h₁),
        D₂.derivationOfDoubleCommutator ((mem_firstOrderOperators D₂).mp h₂)⁆ := by
  ext h
  rw [derivationOfDoubleCommutator_apply, lie_mem_firstOrderOperators_apply h₁ h₂ h,
    lie_mem_firstOrderOperators_apply h₁ h₂ 1, Derivation.map_one_eq_zero]; ring

/-- The commutator of two Jacobi Hamiltonian derivations is the Jacobi Hamiltonian derivation of
their bracket: `⁅X_f, X_g⁆ = X_{J f g}`. -/
theorem IsJacobiBracket.commutator_jacobiHamiltonianDerivation {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f g : A) :
    ⁅hJ.jacobiHamiltonianDerivation f, hJ.jacobiHamiltonianDerivation g⁆ =
      hJ.jacobiHamiltonianDerivation (J f g) := by
  have hcomm : ⁅J f, J g⁆ = J (J f g) := LinearMap.ext fun h ↦ hJ.commutator_apply f g h
  rw [hJ.jacobiHamiltonianDerivation_def f, hJ.jacobiHamiltonianDerivation_def g,
    ← derivationOfDoubleCommutator_lie (hJ.firstOrder f) (hJ.firstOrder g)]
  ext h
  rw [derivationOfDoubleCommutator_apply, hJ.jacobiHamiltonianDerivation_apply, hcomm]

/-- Action of the Reeb derivation on a Jacobi bracket:
`E_J(J f g) = X_f(E_J(g)) - X_g(E_J(f))`. -/
theorem IsJacobiBracket.reebDerivation_apply_bracket {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (f g : A) :
    hJ.reebDerivation (J f g) =
      hJ.jacobiHamiltonianDerivation f (hJ.reebDerivation g) -
        hJ.jacobiHamiltonianDerivation g (hJ.reebDerivation f) := by
  have h1 := lie_mem_firstOrderOperators_apply (hJ.firstOrder f) (hJ.firstOrder g) 1
  have hcomm1 : ⁅J f, J g⁆ 1 = J (J f g) 1 := hJ.commutator_apply f g 1
  rw [hcomm1, Derivation.map_one_eq_zero, zero_add, mul_one,
    ← hJ.jacobiHamiltonianDerivation_def f, ← hJ.jacobiHamiltonianDerivation_def g,
    hJ.apply_one_right_eq_neg_reebDerivation (J f g),
    hJ.apply_one_right_eq_neg_reebDerivation g,
    hJ.apply_one_right_eq_neg_reebDerivation f, map_neg, map_neg] at h1
  linear_combination -h1

/-! ### Schouten–Lichnerowicz compatibility, Heisenberg brackets, and conformal gauge -/

/-- For every Jacobi bracket `J`, `hJ.biderivationPart` is an alternating `R`-biderivation. -/
theorem IsJacobiBracket.isAlternatingBiderivation_biderivationPart {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) : hJ.biderivationPart.IsAlternatingBiderivation := by
  rw [isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ by simp [hJ.apply_self f], fun f g h ↦ ?_⟩
  simp only [biderivationPart_apply, hJ.leibniz_right f g h, hJ.leibniz_right 1 g h,
    hJ.apply_self 1, hJ.skew f 1]; ring

/-- Diagonal vanishing `Λ_J(f, f) = 0` of the Lichnerowicz biderivation part. -/
theorem IsJacobiBracket.biderivationPart_self {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket)
    (f : A) : hJ.biderivationPart f f = 0 :=
  hJ.isAlternatingBiderivation_biderivationPart.apply_self f

/-- Skew-symmetry `Λ_J(f, g) = -Λ_J(g, f)` of the Lichnerowicz biderivation part. -/
theorem IsJacobiBracket.biderivationPart_skew {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket)
    (f g : A) : hJ.biderivationPart f g = -hJ.biderivationPart g f :=
  hJ.isAlternatingBiderivation_biderivationPart.skew f g

/-- The `R`-bilinear bracket `J_{Λ, E}(f, g) = Λ f g + f * E g - g * E f` assembled from an
`R`-bilinear map `Λ` and an `R`-derivation `E`. -/
def jacobiOfBiderivationReeb (Λ : A →ₗ[R] A →ₗ[R] A) (E : Derivation R A A) :
    A →ₗ[R] A →ₗ[R] A where
  toFun f := Λ f + f • E.toLinearMap - mulRight R (E f)
  map_add' f₁ f₂ := by
    ext g
    simp only [map_add, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      mulRight_apply, Derivation.coeFn_coe, smul_eq_mul]; ring
  map_smul' r f := by
    ext g
    simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      mulRight_apply, Derivation.coeFn_coe, Λ.map_smul, E.map_smul, smul_eq_mul]
    simp only [Algebra.smul_def]; ring

/-- Evaluation formula `jacobiOfBiderivationReeb Λ E f g = Λ f g + f * E g - g * E f`. -/
@[simp, grind =] theorem jacobiOfBiderivationReeb_apply (Λ : A →ₗ[R] A →ₗ[R] A)
    (E : Derivation R A A) (f g : A) :
    jacobiOfBiderivationReeb Λ E f g = Λ f g + f * E g - g * E f := by rfl

/-- Reassembling `(hJ.biderivationPart, hJ.reebDerivation)` recovers `J`. -/
@[simp] theorem IsJacobiBracket.jacobiOfBiderivationReeb_biderivationPart {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) :
    jacobiOfBiderivationReeb hJ.biderivationPart hJ.reebDerivation = J := by
  ext f g; exact (hJ.eq_biderivationPart_add_reebDerivation f g).symm

/-- Schouten–Lichnerowicz compatibility criterion: for an alternating `R`-biderivation `Λ` and an
`R`-derivation `E`, `jacobiOfBiderivationReeb Λ E` is a Jacobi bracket if and only if `E` acts as
a derivation of `Λ` and `Λ f (Λ g h) + Λ g (Λ h f) + Λ h (Λ f g) + Λ f g * E h + Λ g h * E f +
Λ h f * E g = 0` for all `f, g, h : A`. -/
theorem isJacobiBracket_jacobiOfBiderivationReeb_iff {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (E : Derivation R A A) :
    (jacobiOfBiderivationReeb Λ E).IsJacobiBracket ↔
      (∀ f g : A, E (Λ f g) = Λ (E f) g + Λ f (E g)) ∧
        (∀ f g h : A, Λ f (Λ g h) + Λ g (Λ h f) + Λ h (Λ f g) +
          Λ f g * E h + Λ g h * E f + Λ h f * E g = 0) := by
  rw [isJacobiBracket_iff_leibniz]
  have hself : ∀ f : A, jacobiOfBiderivationReeb Λ E f f = 0 := fun f ↦ by
    simp only [jacobiOfBiderivationReeb_apply, hΛ.apply_self, zero_add, sub_self]
  have hleib : ∀ f g h : A, jacobiOfBiderivationReeb Λ E f (g * h) =
      g * jacobiOfBiderivationReeb Λ E f h + h * jacobiOfBiderivationReeb Λ E f g -
        g * h * jacobiOfBiderivationReeb Λ E f 1 := fun f g h ↦ by
    simp only [jacobiOfBiderivationReeb_apply, hΛ.leibniz_right, hΛ.apply_one_right,
      Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul]; ring
  have hone : ∀ f g : A,
      jacobiOfBiderivationReeb Λ E f (jacobiOfBiderivationReeb Λ E g 1) +
        jacobiOfBiderivationReeb Λ E g (jacobiOfBiderivationReeb Λ E 1 f) +
        jacobiOfBiderivationReeb Λ E 1 (jacobiOfBiderivationReeb Λ E f g) =
      E (Λ f g) - Λ (E f) g - Λ f (E g) := fun f g ↦ by
    simp only [jacobiOfBiderivationReeb_apply, hΛ.apply_one_right, hΛ.apply_one_left,
      Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero, sub_zero, zero_sub, one_mul,
      map_neg, map_sub, map_add, Derivation.leibniz, smul_eq_mul]
    rw [hΛ.skew g (E f)]; ring
  have hgen : (∀ f g : A, E (Λ f g) = Λ (E f) g + Λ f (E g)) → ∀ f g h : A,
      jacobiOfBiderivationReeb Λ E f (jacobiOfBiderivationReeb Λ E g h) +
        jacobiOfBiderivationReeb Λ E g (jacobiOfBiderivationReeb Λ E h f) +
        jacobiOfBiderivationReeb Λ E h (jacobiOfBiderivationReeb Λ E f g) =
      Λ f (Λ g h) + Λ g (Λ h f) + Λ h (Λ f g) + Λ f g * E h + Λ g h * E f + Λ h f * E g := by
    intro hEΛ f g h
    simp only [jacobiOfBiderivationReeb_apply, map_sub, map_add, hΛ.leibniz_right,
      Derivation.leibniz, smul_eq_mul, hEΛ]
    rw [hΛ.skew (E g) h, hΛ.skew (E h) f, hΛ.skew (E f) g,
      hΛ.skew h (E g), hΛ.skew f (E h), hΛ.skew g (E f),
      hΛ.skew h f, hΛ.skew f g, hΛ.skew g h]; ring
  refine ⟨fun ⟨_, hjac, _⟩ ↦ ?_, fun ⟨hEΛ, hSN⟩ ↦ ⟨hself, fun f g h ↦ ?_, hleib⟩⟩
  · have hEΛ : ∀ f g : A, E (Λ f g) = Λ (E f) g + Λ f (E g) := fun f g ↦ by
      linear_combination (hone f g).symm.trans (hjac f g 1)
    exact ⟨hEΛ, fun f g h ↦ (hgen hEΛ f g h).symm.trans (hjac f g h)⟩
  · exact (hgen hEΛ f g h).trans (hSN f g h)

/-- The Heisenberg Jacobi bracket `J(f, g) = (D₂ f * D₁ g - D₁ f * D₂ g) + f * ⁅D₁, D₂⁆ g -
g * ⁅D₁, D₂⁆ f` associated to two `R`-derivations `D₁, D₂`. -/
def heisenbergJacobiBracket (D₁ D₂ : Derivation R A A) : A →ₗ[R] A →ₗ[R] A :=
  jacobiOfBiderivationReeb (wedgeBiderivation D₁ D₂) ⁅D₁, D₂⁆

/-- Definitional unfolding of `LinearMap.heisenbergJacobiBracket`. -/
theorem heisenbergJacobiBracket_def (D₁ D₂ : Derivation R A A) :
    heisenbergJacobiBracket D₁ D₂ =
      jacobiOfBiderivationReeb (wedgeBiderivation D₁ D₂) ⁅D₁, D₂⁆ := by rfl

/-- Expanded evaluation formula for `LinearMap.heisenbergJacobiBracket`. -/
@[simp, grind =] theorem heisenbergJacobiBracket_apply (D₁ D₂ : Derivation R A A) (f g : A) :
    heisenbergJacobiBracket D₁ D₂ f g =
      D₂ f * D₁ g - D₁ f * D₂ g + f * ⁅D₁, D₂⁆ g - g * ⁅D₁, D₂⁆ f := by
  rw [heisenbergJacobiBracket_def, jacobiOfBiderivationReeb_apply, wedgeBiderivation_apply]

/-- Heisenberg derivation pair construction: for any `D₁, D₂ : Derivation R A A` whose commutator
`E = ⁅D₁, D₂⁆` commutes with `D₁` and `D₂`, `heisenbergJacobiBracket D₁ D₂` is a Jacobi bracket. -/
theorem isJacobiBracket_heisenbergJacobiBracket {D₁ D₂ : Derivation R A A}
    (h₁ : ⁅⁅D₁, D₂⁆, D₁⁆ = 0) (h₂ : ⁅⁅D₁, D₂⁆, D₂⁆ = 0) :
    (heisenbergJacobiBracket D₁ D₂).IsJacobiBracket := by
  rw [heisenbergJacobiBracket_def,
    isJacobiBracket_jacobiOfBiderivationReeb_iff
      (isAlternatingBiderivation_wedgeBiderivation D₁ D₂)]
  have hc₁ : ∀ a : A, ⁅D₁, D₂⁆ (D₁ a) = D₁ (⁅D₁, D₂⁆ a) := fun a ↦ by
    have ha := Derivation.congr_fun h₁ a
    rw [Derivation.commutator_apply, zero_apply] at ha
    exact sub_eq_zero.mp ha
  have hc₂ : ∀ a : A, ⁅D₁, D₂⁆ (D₂ a) = D₂ (⁅D₁, D₂⁆ a) := fun a ↦ by
    have ha := Derivation.congr_fun h₂ a
    rw [Derivation.commutator_apply, zero_apply] at ha
    exact sub_eq_zero.mp ha
  refine ⟨fun f g ↦ ?_, fun f g h ↦ ?_⟩
  · simp only [wedgeBiderivation_apply, map_sub, Derivation.leibniz, smul_eq_mul, hc₁, hc₂]; ring
  · simp only [wedgeBiderivation_apply, map_sub, Derivation.leibniz, smul_eq_mul,
      Derivation.commutator_apply]; ring

/-- The conformal gauge transform `J^u(f, g) = u⁻¹ * J (u * f) (u * g)` of `J` by `u : Aˣ`. -/
def jacobiConformalGauge (J : A →ₗ[R] A →ₗ[R] A) (u : Aˣ) : A →ₗ[R] A →ₗ[R] A where
  toFun f := mulLeft R ↑u⁻¹ ∘ₗ J (↑u * f) ∘ₗ mulLeft R ↑u
  map_add' f₁ f₂ := by ext g; simp [mul_add]
  map_smul' r f := by ext g; simp [mul_smul_comm r (u : A) f]

/-- Evaluation formula `jacobiConformalGauge J u f g = u⁻¹ * J (u * f) (u * g)`. -/
@[simp, grind =] theorem jacobiConformalGauge_apply (J : A →ₗ[R] A →ₗ[R] A) (u : Aˣ) (f g : A) :
    jacobiConformalGauge J u f g = ↑u⁻¹ * J (↑u * f) (↑u * g) := by rfl

/-- Conformal gauge transformation by `1 : Aˣ` is the identity. -/
@[simp] theorem jacobiConformalGauge_one (J : A →ₗ[R] A →ₗ[R] A) :
    jacobiConformalGauge J 1 = J := by ext f g; simp

/-- Conformal gauge transformations compose multiplicatively: `(J^u)^v = J^{u * v}`. -/
@[simp] theorem jacobiConformalGauge_mul (J : A →ₗ[R] A →ₗ[R] A) (u v : Aˣ) :
    jacobiConformalGauge (jacobiConformalGauge J u) v = jacobiConformalGauge J (u * v) := by
  ext f g
  simp only [jacobiConformalGauge_apply, mul_inv_rev, Units.val_mul]
  rw [← mul_assoc (u : A) (v : A) f, ← mul_assoc (u : A) (v : A) g]; ring

/-- Conformal gauge invariance: if `J` is a Jacobi bracket on `A` and `u : Aˣ`, then
`jacobiConformalGauge J u` is a Jacobi bracket on `A`. -/
theorem IsJacobiBracket.isJacobiBracket_jacobiConformalGauge {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (u : Aˣ) : (jacobiConformalGauge J u).IsJacobiBracket := by
  rw [isJacobiBracket_iff_leibniz]
  have hcancel : ∀ x : A, (u : A) * (↑u⁻¹ * x) = x := fun x ↦ by
    rw [← mul_assoc, u.mul_inv, one_mul]
  refine ⟨fun f ↦ by rw [jacobiConformalGauge_apply, hJ.apply_self, mul_zero], fun f g h ↦ ?_,
    fun f g h ↦ ?_⟩
  · simp only [jacobiConformalGauge_apply, hcancel]
    rw [← mul_add, ← mul_add, hJ.jacobi, mul_zero]
  · simp only [jacobiConformalGauge_apply]
    have hmul : (u : A) * (g * h) = (↑u * g) * h := (mul_assoc _ _ _).symm
    rw [hmul, hJ.leibniz_right (↑u * f) (↑u * g) h, mul_one]
    have h2 : ↑u⁻¹ * ((↑u * g) * J (↑u * f) h + h * J (↑u * f) (↑u * g) -
        (↑u * g) * h * J (↑u * f) 1) =
        (↑u⁻¹ * ↑u) * g * J (↑u * f) h + h * (↑u⁻¹ * J (↑u * f) (↑u * g)) -
          (↑u⁻¹ * ↑u) * g * h * J (↑u * f) 1 := by ring
    have hh := hJ.leibniz_right (↑u * f) (↑u) h
    have hh' : J (↑u * f) h =
        ↑u⁻¹ * (J (↑u * f) (↑u * h) - h * J (↑u * f) (↑u) + ↑u * h * J (↑u * f) 1) := by
      calc
        J (↑u * f) h = ↑u⁻¹ * (↑u * J (↑u * f) h) := by rw [← mul_assoc, u.inv_mul, one_mul]
        _ = ↑u⁻¹ * (J (↑u * f) (↑u * h) - h * J (↑u * f) (↑u) + ↑u * h * J (↑u * f) 1) := by
          congr 1; linear_combination -hh
    have h3 : (1 : A) * g * (↑u⁻¹ * (J (↑u * f) (↑u * h) - h * J (↑u * f) (↑u) +
        ↑u * h * J (↑u * f) 1)) =
        g * (↑u⁻¹ * J (↑u * f) (↑u * h)) - g * h * (↑u⁻¹ * J (↑u * f) (↑u)) +
          (↑u⁻¹ * ↑u) * g * h * J (↑u * f) 1 := by ring
    rw [h2, u.inv_mul, hh', h3, u.inv_mul]; ring

/-- Evaluation of the conformal gauge transform on `1`: `(J^u)(f, 1) = -X_u(f)`. -/
theorem IsJacobiBracket.jacobiConformalGauge_apply_one_right {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (u : Aˣ) (f : A) :
    jacobiConformalGauge J u f 1 = -hJ.jacobiHamiltonianDerivation (u : A) f := by
  rw [jacobiConformalGauge_apply, mul_one, hJ.skew (↑u * f) (u : A),
    hJ.leibniz_right (u : A) (u : A) f, hJ.apply_self (u : A), mul_zero, add_zero,
    jacobiHamiltonianDerivation_apply]
  have h : ↑u⁻¹ * -(↑u * J (u : A) f - ↑u * f * J (u : A) 1) =
      -(↑u⁻¹ * ↑u) * (J (u : A) f - J (u : A) 1 * f) := by ring
  rw [h, u.inv_mul]; ring

/-- `jacobiConformalGauge J u` is a Poisson bracket if and only if `X_u = 0`. -/
theorem IsJacobiBracket.isPoissonBracket_jacobiConformalGauge_iff {J : A →ₗ[R] A →ₗ[R] A}
    (hJ : J.IsJacobiBracket) (u : Aˣ) :
    (jacobiConformalGauge J u).IsPoissonBracket ↔ hJ.jacobiHamiltonianDerivation (u : A) = 0 := by
  rw [isPoissonBracket_iff_isJacobiBracket_apply_one_right]
  refine ⟨fun ⟨_, hone⟩ ↦ ?_, fun hu ↦ ⟨hJ.isJacobiBracket_jacobiConformalGauge u, fun f ↦ ?_⟩⟩
  · ext f
    have hf := hone f
    rw [hJ.jacobiConformalGauge_apply_one_right, neg_eq_zero] at hf
    exact hf
  · rw [hJ.jacobiConformalGauge_apply_one_right, hu, zero_apply, neg_zero]

end AlgebraicJacobiAndGauge

end LinearMap
