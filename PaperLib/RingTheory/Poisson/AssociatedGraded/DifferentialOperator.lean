module

public import PaperLib.RingTheory.DifferentialOperator.Basic
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Semiclassical

/-!
# Symbol Poisson Algebra of Grothendieck Differential Operators and Witnesses

Building on `PaperLib.RingTheory.Poisson.AssociatedGraded.Semiclassical` and
`PaperLib.RingTheory.DifferentialOperator.Basic`, this module equips Grothendieck's order
filtration `TauCeti.differentialOperators R B B B` and the finite-order subalgebra
`DifferentialOperator.endSubalgebra R B` with commutator degree `1` and degree-`-1` graded symbol
Poisson brackets (`symbolPoissonBracket`, `endSymbolPoissonBracket`) intertwined by the canonical
graded Poisson `R`-algebra isomorphism `associatedGradedEndEquiv`, together with concrete `ℤ[X]`
and `R[X]` symbol calculations and `[Nontrivial R]` separation witnesses.

## Main declarations

- `DifferentialOperator.instIsRingFiltrationDifferentialOperators`,
  `DifferentialOperator.hasCommutatorDegree_differentialOperators`,
  `DifferentialOperator.instIsAlmostCommutativeDifferentialOperators`.
- `DifferentialOperator.endSubalgebra`, `DifferentialOperator.endFiltration`,
  `DifferentialOperator.hasCommutatorDegree_endFiltration`,
  `DifferentialOperator.isFilteredAlgHom_endSubalgebra_val`,
  `DifferentialOperator.associatedGradedEndEquiv`.
- `DifferentialOperator.symbolPoissonBracket`,
  `DifferentialOperator.isGradedPoissonBracket_symbolPoissonBracket`,
  `DifferentialOperator.endSymbolPoissonBracket`,
  `DifferentialOperator.isGradedPoissonBracket_endSymbolPoissonBracket`,
  `DifferentialOperator.isPoissonAlgHom_associatedGradedEndEquiv`.
- `DifferentialOperator.lsmul_X_mem_zero_polynomial`,
  `DifferentialOperator.derivative_mem_one_polynomial`,
  `DifferentialOperator.symbolPoissonBracket_derivative_lsmul_X_polynomial`,
  `DifferentialOperator.symbolPoissonBracket_derivative_lsmul_X_intPolynomial`,
  `DifferentialOperator.endSymbolPoissonBracket_derivative_lsmul_X_intPolynomial`,
  `DifferentialOperator.not_hasCommutatorDegree_two_differentialOperators`,
  `DifferentialOperator.not_isGradedPoissonBracket_two_symbolPoissonBracket`,
  `DifferentialOperator.isFilteredAlgHom_and_not_isFilteredAlgHom_polynomial`.
-/

public section

open scoped DirectSum

/-! ### Symbol Poisson algebra of Grothendieck differential operators and witnesses -/

namespace DifferentialOperator

private lemma linearMap_ext_symbol {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] {F : ℕ → Submodule R A}
    {f g : Algebra.Filtration.AssociatedGraded F →ₗ[R] M}
    (h : ∀ (n : ℕ) (x : F n),
      f (Algebra.Filtration.symbol F n x) = g (Algebra.Filtration.symbol F n x)) : f = g :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by
    obtain ⟨x, rfl⟩ := Algebra.Filtration.principalSymbol_surjective F n u
    exact h n x

section GrothendieckSymbolPoisson
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

/-- Grothendieck's order filtration `TauCeti.differentialOperators R B B B` on `Module.End R B` is
an increasing ring filtration. -/
instance instIsRingFiltrationDifferentialOperators :
    IsRingFiltration (TauCeti.differentialOperators R B B B)
      (Algebra.Filtration.prev (TauCeti.differentialOperators R B B B)) :=
  Algebra.Filtration.isRingFiltration TauCeti.differentialOperators_mono

/-- Grothendieck's order filtration `TauCeti.differentialOperators R B B B` on `Module.End R B` has
commutator degree `1`. -/
theorem hasCommutatorDegree_differentialOperators :
    Algebra.Filtration.HasCommutatorDegree (TauCeti.differentialOperators R B B B) 1 := by
  rw [Algebra.Filtration.hasCommutatorDegree_iff]
  refine ⟨le_rfl, fun {i j P Q} hP hQ ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact lie_eq_zero_of_mem_zero hP hQ
  · exact lie_mem hP hQ hij

/-- `TauCeti.differentialOperators R B B B` is an almost-commutative filtration on `Module.End R B`.
-/
instance instIsAlmostCommutativeDifferentialOperators :
    Algebra.Filtration.IsAlmostCommutative (TauCeti.differentialOperators R B B B) :=
  (hasCommutatorDegree_differentialOperators R B).isAlmostCommutative

/-- The unital associative `R`-subalgebra `⋃ m, differentialOperators R B B B m` of finite-order
Grothendieck differential endomorphisms inside `Module.End R B`. -/
def endSubalgebra : Subalgebra R (Module.End R B) where
  carrier := ⋃ m : ℕ, (TauCeti.differentialOperators R B B B m : Set (Module.End R B))
  mul_mem' {P Q} hP hQ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hQ
    exact Set.mem_iUnion.mpr ⟨i + j, SetLike.mul_mem_graded hi hj⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, SetLike.one_mem_graded _⟩
  add_mem' {P Q} hP hQ := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hQ
    exact Set.mem_iUnion.mpr ⟨max i j, add_mem
      (TauCeti.differentialOperators_mono (le_max_left i j) hi)
      (TauCeti.differentialOperators_mono (le_max_right i j) hj)⟩
  algebraMap_mem' r := Set.mem_iUnion.mpr
    ⟨0, Algebra.Filtration.algebraMap_mem_zero (TauCeti.differentialOperators R B B B) r⟩

/-- Carrier description of `DifferentialOperator.endSubalgebra R B`. -/
theorem endSubalgebra_def :
    (endSubalgebra R B : Set (Module.End R B)) =
      ⋃ m : ℕ, (TauCeti.differentialOperators R B B B m : Set (Module.End R B)) := by rfl

/-- Membership in `endSubalgebra R B` holds iff `P` lies in `differentialOperators R B B B m`
for some `m : ℕ`. -/
@[grind =]
theorem mem_endSubalgebra_iff {P : Module.End R B} :
    P ∈ endSubalgebra R B ↔ ∃ m : ℕ, P ∈ TauCeti.differentialOperators R B B B m :=
  Set.mem_iUnion

/-- Order filtration on `endSubalgebra R B` induced by `TauCeti.differentialOperators R B B B`. -/
def endFiltration (m : ℕ) :
    @Submodule R (endSubalgebra R B) _
      (@AddCommGroup.toAddCommMonoid _ (endSubalgebra R B).toRing.toAddCommGroup)
      inferInstance where
  carrier := {P : endSubalgebra R B |
    (P : Module.End R B) ∈ TauCeti.differentialOperators R B B B m}
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' r _ ha := Submodule.smul_mem _ r ha

/-- Carrier description of `DifferentialOperator.endFiltration R B m`. -/
theorem endFiltration_def (m : ℕ) :
    (endFiltration R B m : Set (endSubalgebra R B)) =
      {P : endSubalgebra R B |
        (P : Module.End R B) ∈ TauCeti.differentialOperators R B B B m} := by rfl

/-- Membership in `endFiltration R B m` reduces to differential order `≤ m` in `Module.End R B`.
-/
@[simp, grind =]
theorem mem_endFiltration_iff {m : ℕ} {P : endSubalgebra R B} :
    P ∈ endFiltration R B m ↔ (P : Module.End R B) ∈ TauCeti.differentialOperators R B B B m :=
  Iff.rfl

/-- Graded monoid structure on `endFiltration R B`. -/
instance instGradedMonoidEndFiltration : SetLike.GradedMonoid (endFiltration R B) where
  one_mem := SetLike.one_mem_graded (TauCeti.differentialOperators R B B B)
  mul_mem _ _ _ _ hP hQ :=
    SetLike.mul_mem_graded (A := TauCeti.differentialOperators R B B B) hP hQ

/-- `endFiltration R B` is an increasing ring filtration on `endSubalgebra R B`. -/
instance instIsRingFiltrationEndFiltration :
    IsRingFiltration (endFiltration R B)
      (Algebra.Filtration.prev (A := endSubalgebra R B) (endFiltration R B)) :=
  Algebra.Filtration.isRingFiltration (A := endSubalgebra R B)
    fun _ _ hmn _ hP ↦ TauCeti.differentialOperators_mono hmn hP

/-- `endFiltration R B` on `endSubalgebra R B` has commutator degree `1`. -/
theorem hasCommutatorDegree_endFiltration :
    Algebra.Filtration.HasCommutatorDegree (A := endSubalgebra R B) (endFiltration R B) 1 := by
  rw [Algebra.Filtration.hasCommutatorDegree_iff]
  refine ⟨le_rfl, fun {i j P Q} hP hQ ↦ ⟨fun hij ↦ Subtype.ext ?_, fun hij ↦ ?_⟩⟩
  · exact (hasCommutatorDegree_differentialOperators R B).commutator_eq_zero_of_lt hP hQ hij
  · exact (hasCommutatorDegree_differentialOperators R B).commutator_mem_of_le hP hQ hij

/-- `endFiltration R B` is an almost-commutative filtration on `endSubalgebra R B`. -/
instance instIsAlmostCommutativeEndFiltration :
    Algebra.Filtration.IsAlmostCommutative (A := endSubalgebra R B) (endFiltration R B) :=
  (hasCommutatorDegree_endFiltration R B).isAlmostCommutative

/-- Subalgebra inclusion `(endSubalgebra R B).val` is a filtered `R`-algebra homomorphism. -/
theorem isFilteredAlgHom_endSubalgebra_val :
    Algebra.Filtration.IsFilteredAlgHom (A := endSubalgebra R B) (B := Module.End R B)
      (endFiltration R B) (TauCeti.differentialOperators R B B B) (endSubalgebra R B).val :=
  (Algebra.Filtration.isFilteredAlgHom_iff _ _ _).mpr fun _ _ hP ↦ hP

private def liftGradedPieceEnd (n : ℕ) :
    Algebra.Filtration.GradedPiece (TauCeti.differentialOperators R B B B) n →ₗ[R]
      Algebra.Filtration.GradedPiece (A := endSubalgebra R B) (endFiltration R B) n :=
  Submodule.mapQ _ _
    { toFun := fun P ↦ ⟨⟨P.val, (mem_endSubalgebra_iff R B).mpr ⟨n, P.property⟩⟩, P.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun P hP ↦ by
      cases n with
      | zero =>
        rw [Submodule.mem_comap, Algebra.Filtration.prev_zero, Submodule.mem_bot] at hP
        rw [Submodule.mem_comap, Submodule.mem_comap, Algebra.Filtration.prev_zero,
          Submodule.mem_bot]
        exact Subtype.ext hP
      | succ n =>
        rw [Submodule.mem_comap, Algebra.Filtration.prev_succ] at hP
        rw [Submodule.mem_comap, Submodule.mem_comap, Algebra.Filtration.prev_succ]
        exact hP)

/-- Canonical graded `R`-algebra isomorphism between `AssociatedGraded (endFiltration R B)` and
`AssociatedGraded (TauCeti.differentialOperators R B B B)`. -/
noncomputable def associatedGradedEndEquiv :
    Algebra.Filtration.AssociatedGraded (A := endSubalgebra R B) (endFiltration R B) ≃ₐ[R]
      Algebra.Filtration.AssociatedGraded (TauCeti.differentialOperators R B B B) :=
  let fwd := Algebra.Filtration.mapAssociatedGraded (A := endSubalgebra R B) (B := Module.End R B)
    (isFilteredAlgHom_endSubalgebra_val R B)
  let inv : Algebra.Filtration.AssociatedGraded (TauCeti.differentialOperators R B B B) →ₗ[R]
      Algebra.Filtration.AssociatedGraded (A := endSubalgebra R B) (endFiltration R B) :=
    DirectSum.toModule R ℕ _ fun n ↦ DirectSum.lof R ℕ _ n ∘ₗ liftGradedPieceEnd R B n
  have hlinv : inv.comp fwd.toLinearMap = LinearMap.id :=
    linearMap_ext_symbol (A := endSubalgebra R B) fun n P ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply, fwd,
        Algebra.Filtration.mapAssociatedGraded_symbol]
      rw [Algebra.Filtration.symbol_def, LinearMap.comp_apply, DirectSum.toModule_lof,
        LinearMap.comp_apply]
      rfl
  have hrinv : fwd.toLinearMap.comp inv = LinearMap.id :=
    linearMap_ext_symbol fun n P ↦ by
      change fwd (inv (DirectSum.lof R ℕ _ n (Algebra.Filtration.principalSymbol _ n P))) = _
      rw [DirectSum.toModule_lof, LinearMap.comp_apply]
      exact Algebra.Filtration.mapAssociatedGraded_symbol (A := endSubalgebra R B)
        (B := Module.End R B) (isFilteredAlgHom_endSubalgebra_val R B)
        ⟨⟨P.val, (mem_endSubalgebra_iff R B).mpr ⟨n, P.property⟩⟩, P.property⟩
  AlgEquiv.ofLinearEquiv
    { toLinearMap := fwd.toLinearMap, invFun := inv
      left_inv := LinearMap.congr_fun hlinv, right_inv := LinearMap.congr_fun hrinv }
    (map_mul fwd)

/-- Action of `associatedGradedEndEquiv R B` on homogeneous symbols of `endFiltration R B`. -/
@[simp, grind =]
theorem associatedGradedEndEquiv_symbol {n : ℕ} (P : endFiltration R B n) :
    associatedGradedEndEquiv R B
        (Algebra.Filtration.symbol (A := endSubalgebra R B) (endFiltration R B) n P) =
      Algebra.Filtration.symbol (TauCeti.differentialOperators R B B B) n
        ⟨P.val.val, (mem_endFiltration_iff R B).mp P.property⟩ :=
  Algebra.Filtration.mapAssociatedGraded_symbol (A := endSubalgebra R B) (B := Module.End R B)
    (isFilteredAlgHom_endSubalgebra_val R B) P

/-- Action of `(associatedGradedEndEquiv R B).symm` on homogeneous symbols of
`TauCeti.differentialOperators R B B B`. -/
@[simp, grind =]
theorem associatedGradedEndEquiv_symm_symbol {n : ℕ}
    (P : TauCeti.differentialOperators R B B B n) :
    (associatedGradedEndEquiv R B).symm
        (Algebra.Filtration.symbol (TauCeti.differentialOperators R B B B) n P) =
      Algebra.Filtration.symbol (A := endSubalgebra R B) (endFiltration R B) n
        ⟨⟨P.val, (mem_endSubalgebra_iff R B).mpr ⟨n, P.property⟩⟩,
          (mem_endFiltration_iff R B).mpr P.property⟩ :=
  (associatedGradedEndEquiv R B).symm_apply_eq.mpr
    (associatedGradedEndEquiv_symbol R B
      ⟨⟨P.val, (mem_endSubalgebra_iff R B).mpr ⟨n, P.property⟩⟩,
        (mem_endFiltration_iff R B).mpr P.property⟩).symm

/-- Canonical degree-`-1` graded symbol Poisson bracket on
`AssociatedGraded (TauCeti.differentialOperators R B B B)`. -/
noncomputable def symbolPoissonBracket :
    Algebra.Filtration.AssociatedGraded (TauCeti.differentialOperators R B B B) →ₗ[R]
      Algebra.Filtration.AssociatedGraded (TauCeti.differentialOperators R B B B) →ₗ[R]
        Algebra.Filtration.AssociatedGraded (TauCeti.differentialOperators R B B B) :=
  Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_differentialOperators R B)

/-- Definitional unfolding of `DifferentialOperator.symbolPoissonBracket`. -/
theorem symbolPoissonBracket_def :
    symbolPoissonBracket R B =
      Algebra.Filtration.semiclassicalBracket (hasCommutatorDegree_differentialOperators R B) := by
  rfl

/-- `symbolPoissonBracket R B` is a graded Poisson bracket of homogeneous degree `-1`. -/
theorem isGradedPoissonBracket_symbolPoissonBracket :
    LinearMap.IsGradedPoissonBracket (R := R)
      (G := Algebra.Filtration.GradedPiece (TauCeti.differentialOperators R B B B))
      (symbolPoissonBracket R B) 1 :=
  Algebra.Filtration.isGradedPoissonBracket_semiclassicalBracket
    (hasCommutatorDegree_differentialOperators R B)

/-- Canonical degree-`-1` graded symbol Poisson bracket on `AssociatedGraded (endFiltration R B)`.
-/
noncomputable def endSymbolPoissonBracket :
    Algebra.Filtration.AssociatedGraded (A := endSubalgebra R B) (endFiltration R B) →ₗ[R]
      Algebra.Filtration.AssociatedGraded (A := endSubalgebra R B) (endFiltration R B) →ₗ[R]
        Algebra.Filtration.AssociatedGraded (A := endSubalgebra R B) (endFiltration R B) :=
  Algebra.Filtration.semiclassicalBracket (A := endSubalgebra R B)
    (hasCommutatorDegree_endFiltration R B)

/-- Definitional unfolding of `DifferentialOperator.endSymbolPoissonBracket`. -/
theorem endSymbolPoissonBracket_def :
    endSymbolPoissonBracket R B =
      Algebra.Filtration.semiclassicalBracket (A := endSubalgebra R B)
        (hasCommutatorDegree_endFiltration R B) := by rfl

/-- `endSymbolPoissonBracket R B` is a graded Poisson bracket of homogeneous degree `-1`. -/
theorem isGradedPoissonBracket_endSymbolPoissonBracket :
    LinearMap.IsGradedPoissonBracket (R := R)
      (G := Algebra.Filtration.GradedPiece (A := endSubalgebra R B) (endFiltration R B))
      (endSymbolPoissonBracket R B) 1 :=
  Algebra.Filtration.isGradedPoissonBracket_semiclassicalBracket (A := endSubalgebra R B)
    (hasCommutatorDegree_endFiltration R B)

/-- `associatedGradedEndEquiv R B` is a Poisson `R`-algebra isomorphism intertwining
`endSymbolPoissonBracket R B` and `symbolPoissonBracket R B`. -/
theorem isPoissonAlgHom_associatedGradedEndEquiv :
    LinearMap.IsPoissonAlgHom (endSymbolPoissonBracket R B) (symbolPoissonBracket R B)
      (associatedGradedEndEquiv R B).toAlgHom :=
  Algebra.Filtration.isPoissonAlgHom_mapAssociatedGraded (A := endSubalgebra R B)
    (B := Module.End R B) (hasCommutatorDegree_endFiltration R B)
    (hasCommutatorDegree_differentialOperators R B) (isFilteredAlgHom_endSubalgebra_val R B)
end GrothendieckSymbolPoisson

/-! ### Concrete symbol calculation on `ℤ[X]` and `[Nontrivial R]` separation witnesses -/
section Witnesses

open Polynomial

/-- Over any commutative ring `R`, multiplication by `X` on `R[X]` has differential order at most
`0`. -/
theorem lsmul_X_mem_zero_polynomial (R : Type*) [CommRing R] :
    Algebra.lsmul R R R[X] (X : R[X]) ∈ TauCeti.differentialOperators R R[X] R[X] R[X] 0 :=
  (LinearMap.lsmul R[X] R[X] (X : R[X])).restrictScalars_mem_differentialOperators_zero

/-- In particular, multiplication by `X` on `ℤ[X]` has differential order at most `0` over `ℤ`. -/
theorem lsmul_X_mem_zero_intPolynomial :
    Algebra.lsmul ℤ ℤ ℤ[X] (X : ℤ[X]) ∈ TauCeti.differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X] 0 :=
  lsmul_X_mem_zero_polynomial ℤ

/-- Over any commutative ring `R`, formal differentiation `derivative` on `R[X]` has differential
order at most `1`. -/
theorem derivative_mem_one_polynomial (R : Type*) [CommRing R] :
    (derivative : Module.End R R[X]) ∈ TauCeti.differentialOperators R R[X] R[X] R[X] 1 := by
  have h : ((derivative' : Derivation R R[X] R[X]) : R[X] →ₗ[R] R[X]) = derivative :=
    LinearMap.ext derivative'_apply
  exact h ▸ (derivative' (R := R)).mem_differentialOperators_one

private lemma commutator_derivative_lsmul_X (R : Type*) [CommRing R] :
    (derivative : Module.End R R[X]) * Algebra.lsmul R R R[X] (X : R[X]) -
      Algebra.lsmul R R R[X] (X : R[X]) * (derivative : Module.End R R[X]) = 1 :=
  LinearMap.ext fun p ↦ by
    change derivative ((X : R[X]) * p) - (X : R[X]) * derivative p = p
    rw [derivative_mul, derivative_X, one_mul]; ring

/-- Over `[CommRing R] [Nontrivial R]`, `{σ_1(∂_X), σ_0(m_X)}_gr = σ_0(1) ≠ 0` in the associated
graded symbol algebra of `TauCeti.differentialOperators R R[X] R[X] R[X]`. -/
theorem symbolPoissonBracket_derivative_lsmul_X_polynomial (R : Type*) [CommRing R]
    [Nontrivial R] :
    let F := TauCeti.differentialOperators R R[X] R[X] R[X]
    let s1 := Algebra.Filtration.symbol F 1 ⟨derivative, derivative_mem_one_polynomial R⟩
    let s0 :=
      Algebra.Filtration.symbol F 0 ⟨Algebra.lsmul R R R[X] X, lsmul_X_mem_zero_polynomial R⟩
    let e0 := Algebra.Filtration.symbol F 0 ⟨1, SetLike.one_mem_graded F⟩
    symbolPoissonBracket R R[X] s1 s0 = e0 ∧ e0 ≠ 0 := by
  intro F s1 s0 e0
  refine ⟨?_, fun h0 ↦ ?_⟩
  · rw [symbolPoissonBracket_def,
      Algebra.Filtration.semiclassicalBracket_symbol_of_le _ _ _ (by omega)]
    exact congrArg (Algebra.Filtration.symbol F 0)
      (Subtype.ext (commutator_derivative_lsmul_X R))
  · rw [Algebra.Filtration.symbol_eq_zero_iff, Algebra.Filtration.prev_zero,
      Submodule.mem_bot] at h0
    exact one_ne_zero (α := R[X]) (LinearMap.congr_fun h0 1)

/-- On `B = ℤ[X]` over `R = ℤ`, `{σ_1(∂_X), σ_0(m_X)}_gr = σ_0(id) ≠ 0` in
`AssociatedGraded (TauCeti.differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X])`. -/
theorem symbolPoissonBracket_derivative_lsmul_X_intPolynomial :
    let F := TauCeti.differentialOperators ℤ ℤ[X] ℤ[X] ℤ[X]
    let s1 := Algebra.Filtration.symbol F 1 ⟨derivative, derivative_mem_one_intPolynomial⟩
    let s0 := Algebra.Filtration.symbol F 0
      ⟨Algebra.lsmul ℤ ℤ ℤ[X] X, lsmul_X_mem_zero_intPolynomial⟩
    let e0 := Algebra.Filtration.symbol F 0 ⟨LinearMap.id, id_mem_zero_intPolynomial⟩
    symbolPoissonBracket ℤ ℤ[X] s1 s0 = e0 ∧ e0 ≠ 0 := by
  intro F s1 s0 e0
  have hid : (⟨LinearMap.id, id_mem_zero_intPolynomial⟩ : F 0) = ⟨1, SetLike.one_mem_graded F⟩ :=
    Subtype.ext rfl
  have hs1 : s1 = Algebra.Filtration.symbol F 1 ⟨derivative, derivative_mem_one_polynomial ℤ⟩ :=
    congrArg (Algebra.Filtration.symbol F 1) (Subtype.ext rfl)
  change symbolPoissonBracket ℤ ℤ[X] s1 s0 = Algebra.Filtration.symbol F 0 _ ∧
    Algebra.Filtration.symbol F 0 _ ≠ 0
  rw [hs1, hid]
  exact symbolPoissonBracket_derivative_lsmul_X_polynomial ℤ

/-- On `B = ℤ[X]` over `R = ℤ`, `{σ_1(∂_X), σ_0(m_X)}_gr = σ_0(1) ≠ 0` in
`AssociatedGraded (endFiltration ℤ ℤ[X])`. -/
theorem endSymbolPoissonBracket_derivative_lsmul_X_intPolynomial :
    let F := endFiltration ℤ ℤ[X]
    let dX : F 1 := ⟨⟨derivative, (mem_endSubalgebra_iff ℤ ℤ[X]).mpr
      ⟨1, derivative_mem_one_intPolynomial⟩⟩,
      (mem_endFiltration_iff ℤ ℤ[X]).mpr derivative_mem_one_intPolynomial⟩
    let mX : F 0 := ⟨⟨Algebra.lsmul ℤ ℤ ℤ[X] X, (mem_endSubalgebra_iff ℤ ℤ[X]).mpr
      ⟨0, lsmul_X_mem_zero_intPolynomial⟩⟩,
      (mem_endFiltration_iff ℤ ℤ[X]).mpr lsmul_X_mem_zero_intPolynomial⟩
    let idX : F 0 := ⟨1, SetLike.one_mem_graded F⟩
    endSymbolPoissonBracket ℤ ℤ[X]
        (Algebra.Filtration.symbol (A := endSubalgebra ℤ ℤ[X]) F 1 dX)
        (Algebra.Filtration.symbol (A := endSubalgebra ℤ ℤ[X]) F 0 mX) =
      Algebra.Filtration.symbol (A := endSubalgebra ℤ ℤ[X]) F 0 idX ∧
      Algebra.Filtration.symbol (A := endSubalgebra ℤ ℤ[X]) F 0 idX ≠ 0 := by
  intro F dX mX idX
  obtain ⟨hbr, hne⟩ := symbolPoissonBracket_derivative_lsmul_X_intPolynomial
  have hmap := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (isPoissonAlgHom_associatedGradedEndEquiv ℤ ℤ[X])
  refine ⟨(associatedGradedEndEquiv ℤ ℤ[X]).injective ?_, fun h0 ↦ hne ?_⟩
  · have h1 := hmap (Algebra.Filtration.symbol (A := endSubalgebra ℤ ℤ[X]) F 1 dX)
      (Algebra.Filtration.symbol (A := endSubalgebra ℤ ℤ[X]) F 0 mX)
    simp only [F, AlgEquiv.coe_toAlgHom, associatedGradedEndEquiv_symbol] at h1 ⊢
    exact h1.trans hbr
  · have h1 := congrArg (associatedGradedEndEquiv ℤ ℤ[X]) h0
    rw [associatedGradedEndEquiv_symbol, map_zero] at h1
    exact h1

/-- Negative witness for `HasCommutatorDegree`: over `[Nontrivial R]`, Grothendieck's order
filtration on `Module.End R R[X]` has commutator degree `1` and fails commutator degree `2`. -/
theorem not_hasCommutatorDegree_two_differentialOperators (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ Algebra.Filtration.HasCommutatorDegree
        (TauCeti.differentialOperators R R[X] R[X] R[X]) 2 := by
  intro h2
  have hcomm := h2.commutator_eq_zero_of_lt (derivative_mem_one_polynomial R)
    (lsmul_X_mem_zero_polynomial R) (by omega : 1 + 0 < 2)
  rw [commutator_derivative_lsmul_X R] at hcomm
  exact one_ne_zero (α := R[X]) (LinearMap.congr_fun hcomm 1)

/-- Negative witness for `IsGradedPoissonBracket`: over `[Nontrivial R]`,
`symbolPoissonBracket R R[X]` is a graded Poisson bracket of degree `-1` that is not of degree
`-2`. -/
theorem not_isGradedPoissonBracket_two_symbolPoissonBracket (R : Type*) [CommRing R]
    [Nontrivial R] :
    ¬ LinearMap.IsGradedPoissonBracket (R := R)
        (G := Algebra.Filtration.GradedPiece (TauCeti.differentialOperators R R[X] R[X] R[X]))
        (symbolPoissonBracket R R[X]) 2 := by
  intro h2
  let F := TauCeti.differentialOperators R R[X] R[X] R[X]
  have hzero := (((LinearMap.isGradedPoissonBracket_iff _ 2).mp h2).2.2 1 0
    (Algebra.Filtration.principalSymbol F 1 ⟨derivative, derivative_mem_one_polynomial R⟩)
    (Algebra.Filtration.principalSymbol F 0
      ⟨Algebra.lsmul R R R[X] X, lsmul_X_mem_zero_polynomial R⟩)).1 (by omega)
  obtain ⟨heq, hne⟩ := symbolPoissonBracket_derivative_lsmul_X_polynomial R
  exact hne (heq.symm.trans hzero)

private noncomputable def constThenTopFiltration (R : Type*) [CommRing R] : ℕ → Submodule R R[X]
  | 0 => (⊥ : Subalgebra R R[X]).toSubmodule
  | _ + 1 => ⊤

private instance instGradedOneConstThenTop (R : Type*) [CommRing R] :
    SetLike.GradedOne (constThenTopFiltration R) where
  one_mem := (⊥ : Subalgebra R R[X]).one_mem

private instance instGradedMulConstThenTop (R : Type*) [CommRing R] :
    SetLike.GradedMul (constThenTopFiltration R) where
  mul_mem i j _ _ ha hb := by
    cases i with
    | zero =>
      cases j with
      | zero => exact (⊥ : Subalgebra R R[X]).mul_mem ha hb
      | succ _ => trivial
    | succ k =>
      have htop : constThenTopFiltration R (k + 1 + j) = ⊤ := by rw [Nat.succ_add]; rfl
      rw [htop]; trivial

private instance instGradedMonoidConstThenTop (R : Type*) [CommRing R] :
    SetLike.GradedMonoid (constThenTopFiltration R) where

/-- Positive and negative witnesses for `Algebra.Filtration.IsFilteredAlgHom`: over
`[Nontrivial R]`, between increasing ring filtrations on `R[X]`, `AlgHom.id R R[X]` is filtered
from `constThenTopFiltration R` to `fun _ ↦ ⊤` and not filtered in the reverse direction. -/
theorem isFilteredAlgHom_and_not_isFilteredAlgHom_polynomial (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ (F₁ F₂ : ℕ → Submodule R R[X]),
      IsRingFiltration F₁ (Algebra.Filtration.prev F₁) ∧
      IsRingFiltration F₂ (Algebra.Filtration.prev F₂) ∧
      Algebra.Filtration.IsFilteredAlgHom F₁ F₂ (AlgHom.id R R[X]) ∧
      ¬ Algebra.Filtration.IsFilteredAlgHom F₂ F₁ (AlgHom.id R R[X]) := by
  let F₁ := constThenTopFiltration R
  let F₂ : ℕ → Submodule R R[X] := fun _ ↦ ⊤
  have hmono₁ : Monotone F₁ := monotone_nat_of_le_succ fun n ↦ by cases n <;> exact le_top
  let _ : SetLike.GradedOne F₂ := ⟨trivial⟩
  let _ : SetLike.GradedMul F₂ := ⟨fun _ _ _ _ _ _ ↦ trivial⟩
  let _ : SetLike.GradedMonoid F₂ := {}
  refine ⟨F₁, F₂, Algebra.Filtration.isRingFiltration hmono₁,
    Algebra.Filtration.isRingFiltration monotone_const,
    (Algebra.Filtration.isFilteredAlgHom_iff F₁ F₂ _).mpr fun _ _ _ ↦ trivial, fun hrev ↦ ?_⟩
  have hX : (X : R[X]) ∈ (⊥ : Subalgebra R R[X]) :=
    (Algebra.Filtration.isFilteredAlgHom_iff F₂ F₁ _).mp hrev 0 (by trivial : (X : R[X]) ∈ F₂ 0)
  obtain ⟨r, hr⟩ := _root_.Algebra.mem_bot.mp hX
  simpa using congrArg (fun p : R[X] ↦ p.coeff 1) hr
end Witnesses
end DifferentialOperator
