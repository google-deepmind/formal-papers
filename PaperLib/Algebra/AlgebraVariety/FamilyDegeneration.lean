module

public import PaperLib.Algebra.AlgebraVariety.Degeneration
public import PaperLib.Algebra.AlgebraVariety.DerivationBound
public import PaperLib.Algebra.NonAssoc.Novikov

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Parametrized Algebra Families, Family Degenerations, and Polynomial Orbit Irreducibility

Foundational theory of left-symmetric and Novikov varieties, parametrized families, family
degenerations, complex parametrized basis/index criteria, and Zariski irreducibility of polynomial
orbit families on finite-dimensional algebra varieties `AlgStruct K n`:

1. **Left-symmetric and Novikov identities and varieties**: Polynomial identities `leftSymmIdentity`
   and `rightCommIdentity`, bridges to `LinearMap.IsLeftSymmetric`, `LeftPreLieRing`, and
   `LeftNovikovRing`, nilpotent identity sets `nilpotentLeftSymmIdentities` and
   `nilpotentNovikovIdentities`, and Zariski-closed `GL_n`-invariant varieties
   `nilpotentLeftSymmVariety` and `nilpotentNovikovVariety`.
2. **Family degenerations and parametrized basis/index criteria**: Orbit unions `orbitUnion`,
   family degenerations `FamilyDegeneratesTo`, preorder and Zariski-closedness properties,
   derivation-dimension obstructions for families, and complex analytic parametrized basis/index
   criteria `IsFamilyParametrizedBasis` and `EventuallyIsFamilyParametrizedBasis`.
3. **Polynomial orbit families**: Open-parameter Zariski density and Zariski irreducibility of
   `orbitUnion (polyFamily P) {x | MvPolynomial.aeval x δ ≠ 0}` over infinite fields.
4. **Null-filiform Novikov witness**: The 3-dimensional null-filiform Novikov algebra
   `nullFiliformNovikovStruct R` (`e₀ * e₀ = e₁`, `e₀ * e₁ = e₁ * e₀ = e₂`) and its membership in
   `nilpotentNovikovVariety K 3`.

## Main declarations

- `AlgebraVariety.leftSymmIdentity`, `AlgebraVariety.rightCommIdentity`,
  `AlgebraVariety.nilpotentLeftSymmIdentities`, `AlgebraVariety.nilpotentNovikovIdentities`,
  `AlgebraVariety.nilpotentLeftSymmVariety`, `AlgebraVariety.nilpotentNovikovVariety`
- `AlgebraVariety.orbitUnion`, `AlgebraVariety.FamilyDegeneratesTo`,
  `AlgebraVariety.finrank_derivationLieAlgebra_ge_of_familyDegeneratesTo`,
  `AlgebraVariety.not_familyDegeneratesTo_of_finrank_derivationLieAlgebra_lt`,
  `AlgebraVariety.IsFamilyParametrizedBasis`, `AlgebraVariety.EventuallyIsFamilyParametrizedBasis`,
  `AlgebraVariety.eventuallyIsFamilyParametrizedBasis_of_basisMul_tendsto`
- `AlgebraVariety.polyFamily`, `AlgebraVariety.zariskiClosure_orbitUnion_polyFamily_aeval_ne_zero`,
  `AlgebraVariety.isIrreducible_orbitUnion_polyFamily_aeval_ne_zero`,
  `AlgebraVariety.isIrreducible_zariskiClosure_orbitUnion_polyFamily_aeval_ne_zero`
- `AlgebraVariety.nullFiliformNovikovStruct`,
  `AlgebraVariety.nullFiliformNovikovStruct_mem_nilpotentNovikovVariety`

## References

* Jobir Adashev, Ivan Kaygorodov, Abror Khudoyberdiyev, Aloberdi Sattarov, *The algebraic and
  geometric classification of nilpotent left-symmetric algebras*, arXiv:2106.00336 (2021)
  (source licensed under CC0 1.0).
-/

open scoped Matrix

namespace AlgebraVariety

@[expose] public section

/-! ### 1. Left-Symmetric and Novikov Polynomial Identities and Varieties -/

section LSANovikovIdentities

/-- The left-symmetric (left pre-Lie) polynomial identity
`((x₀ * x₁) * x₂ - x₀ * (x₁ * x₂)) - ((x₁ * x₀) * x₂ - x₁ * (x₀ * x₂)) = 0` of arity `3`. -/
noncomputable def leftSymmIdentity (R : Type*) [CommRing R] : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  ⟨3, ((x 0 * x 1) * x 2 - x 0 * (x 1 * x 2)) - ((x 1 * x 0) * x 2 - x 1 * (x 0 * x 2))⟩

theorem leftSymmIdentity_def (R : Type*) [CommRing R] :
    leftSymmIdentity R =
      let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
      ⟨3, ((x 0 * x 1) * x 2 - x 0 * (x 1 * x 2)) -
        ((x 1 * x 0) * x 2 - x 1 * (x 0 * x 2))⟩ := rfl

/-- The right-commutative polynomial identity `(x₀ * x₁) * x₂ - (x₀ * x₂) * x₁ = 0` of arity `3`. -/
noncomputable def rightCommIdentity (R : Type*) [CommRing R] : AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  ⟨3, (x 0 * x 1) * x 2 - (x 0 * x 2) * x 1⟩

theorem rightCommIdentity_def (R : Type*) [CommRing R] :
    rightCommIdentity R =
      let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
      ⟨3, (x 0 * x 1) * x 2 - (x 0 * x 2) * x 1⟩ := rfl

section IdentityChar
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

@[simp, grind =] theorem satisfiesIdentity_leftSymmIdentity_iff :
    SatisfiesIdentity (leftSymmIdentity R) A ↔
      ∀ x y z : A, (x * y) * z - x * (y * z) = (y * x) * z - y * (x * z) := by
  change (∀ v : Fin 3 → A,
    FreeNonUnitalNonAssocAlgebra.lift R v (leftSymmIdentity R).poly = 0) ↔ _
  simp only [leftSymmIdentity_def, map_sub, map_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply,
    sub_eq_zero]
  exact ⟨fun h x y z ↦ by simpa using h ![x, y, z], fun h v ↦ h (v 0) (v 1) (v 2)⟩

@[simp, grind =] theorem satisfiesIdentity_rightCommIdentity_iff :
    SatisfiesIdentity (rightCommIdentity R) A ↔ ∀ x y z : A, (x * y) * z = (x * z) * y := by
  change (∀ v : Fin 3 → A,
    FreeNonUnitalNonAssocAlgebra.lift R v (rightCommIdentity R).poly = 0) ↔ _
  simp only [rightCommIdentity_def, map_sub, map_mul, FreeNonUnitalNonAssocAlgebra.lift_of_apply,
    sub_eq_zero]
  exact ⟨fun h x y z ↦ by simpa using h ![x, y, z], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- Construct a `LeftPreLieRing` structure on `A` from `SatisfiesIdentity (leftSymmIdentity R) A`.
-/
@[instance_reducible]
def leftPreLieRingOfSatisfiesIdentity (h : SatisfiesIdentity (leftSymmIdentity R) A) :
    LeftPreLieRing A where
  assoc_symm' x y z := by
    simpa only [associator_apply] using satisfiesIdentity_leftSymmIdentity_iff.mp h x y z

/-- Construct a `LeftPreLieAlgebra R A` structure from `SatisfiesIdentity (leftSymmIdentity R) A`.
-/
@[instance_reducible]
def leftPreLieAlgebraOfSatisfiesIdentity (h : SatisfiesIdentity (leftSymmIdentity R) A) :
    @LeftPreLieAlgebra R _ A (leftPreLieRingOfSatisfiesIdentity h) :=
  @LeftPreLieAlgebra.mk R _ A (leftPreLieRingOfSatisfiesIdentity h) _ _ _

/-- Construct a `LeftNovikovRing` structure on `A` from `leftSymmIdentity` and `rightCommIdentity`.
-/
@[instance_reducible]
def leftNovikovRingOfSatisfiesIdentity (hls : SatisfiesIdentity (leftSymmIdentity R) A)
    (hrc : SatisfiesIdentity (rightCommIdentity R) A) : LeftNovikovRing A :=
  let _ := leftPreLieRingOfSatisfiesIdentity hls
  { mul_right_comm' := fun x y z ↦ satisfiesIdentity_rightCommIdentity_iff.mp hrc x y z }

/-- Construct a `LeftNovikovAlgebra R A` structure from `leftSymmIdentity` and `rightCommIdentity`.
-/
@[instance_reducible]
def leftNovikovAlgebraOfSatisfiesIdentity (hls : SatisfiesIdentity (leftSymmIdentity R) A)
    (hrc : SatisfiesIdentity (rightCommIdentity R) A) :
    @LeftNovikovAlgebra R A _ (leftNovikovRingOfSatisfiesIdentity hls hrc) :=
  let _ := leftNovikovRingOfSatisfiesIdentity hls hrc
  { smul_assoc := smul_mul_assoc, smul_comm := fun r x y ↦ (mul_smul_comm r x y).symm }
end IdentityChar

/-- Every `LeftPreLieAlgebra R A` satisfies `leftSymmIdentity R`. -/
theorem satisfiesIdentity_leftSymmIdentity_of_leftPreLieRing (R A : Type*) [CommRing R]
    [LeftPreLieRing A] [LeftPreLieAlgebra R A] : SatisfiesIdentity (leftSymmIdentity R) A :=
  satisfiesIdentity_leftSymmIdentity_iff.mpr fun x y z ↦ by
    simpa only [associator_apply] using LeftPreLieRing.assoc_symm x y z

/-- Every `LeftNovikovAlgebra R A` satisfies both `leftSymmIdentity R` and `rightCommIdentity R`. -/
theorem satisfiesIdentity_of_leftNovikovRing (R A : Type*) [CommRing R]
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] :
    SatisfiesIdentity (leftSymmIdentity R) A ∧ SatisfiesIdentity (rightCommIdentity R) A :=
  ⟨satisfiesIdentity_leftSymmIdentity_of_leftPreLieRing R A,
    satisfiesIdentity_rightCommIdentity_iff.mpr LeftNovikovRing.mul_right_comm⟩

/-- On `c.Alg`, `leftSymmIdentity R` is equivalent to `LinearMap.IsLeftSymmetric c.toBilinMap`. -/
theorem satisfiesIdentity_leftSymmIdentity_alg_iff {R : Type*} [CommRing R] {n : ℕ}
    {c : AlgStruct R n} :
    SatisfiesIdentity (leftSymmIdentity R) c.Alg ↔ LinearMap.IsLeftSymmetric c.toBilinMap := by
  rw [satisfiesIdentity_leftSymmIdentity_iff, LinearMap.isLeftSymmetric_iff]
  refine ⟨fun h u v w ↦ congrArg LinearMap.BilinAlg.val
      (h (LinearMap.toBilinAlg c.toBilinMap u) (LinearMap.toBilinAlg c.toBilinMap v)
        (LinearMap.toBilinAlg c.toBilinMap w)),
    fun h x y z ↦ LinearMap.BilinAlg.ext (h x.val y.val z.val)⟩

/-- Polynomial identity set cutting out `n`-dimensional nilpotent left-symmetric algebras. -/
noncomputable def nilpotentLeftSymmIdentities (R : Type*) [CommRing R] (n : ℕ) :
    Set (AlgIdentity R) :=
  insert (leftSymmIdentity R) (nilpotentIdentities R (2 ^ n))

theorem nilpotentLeftSymmIdentities_def (R : Type*) [CommRing R] (n : ℕ) :
    nilpotentLeftSymmIdentities R n =
      insert (leftSymmIdentity R) (nilpotentIdentities R (2 ^ n)) := rfl

/-- Polynomial identity set cutting out `n`-dimensional nilpotent Novikov algebras. -/
noncomputable def nilpotentNovikovIdentities (R : Type*) [CommRing R] (n : ℕ) :
    Set (AlgIdentity R) :=
  insert (rightCommIdentity R) (nilpotentLeftSymmIdentities R n)

theorem nilpotentNovikovIdentities_def (R : Type*) [CommRing R] (n : ℕ) :
    nilpotentNovikovIdentities R n =
      insert (rightCommIdentity R) (nilpotentLeftSymmIdentities R n) := rfl

section NilpotentLSANovikovSat
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {n : ℕ}

@[simp, grind =] theorem satisfiesIdentities_nilpotentLeftSymmIdentities_iff :
    SatisfiesIdentities (nilpotentLeftSymmIdentities R n) A ↔
      SatisfiesIdentity (leftSymmIdentity R) A ∧
        SatisfiesIdentities (nilpotentIdentities R (2 ^ n)) A := by
  change (∀ id ∈ insert (leftSymmIdentity R) (nilpotentIdentities R (2 ^ n)),
    SatisfiesIdentity id A) ↔ _
  exact ⟨fun h ↦ ⟨h _ (Set.mem_insert _ _), fun id hid ↦ h id (Set.mem_insert_of_mem _ hid)⟩,
    fun ⟨h₁, h₂⟩ id hid ↦ (Set.mem_insert_iff.mp hid).elim (fun e ↦ e ▸ h₁) (h₂ id)⟩

@[simp, grind =] theorem satisfiesIdentities_nilpotentNovikovIdentities_iff :
    SatisfiesIdentities (nilpotentNovikovIdentities R n) A ↔
      SatisfiesIdentity (rightCommIdentity R) A ∧
        SatisfiesIdentity (leftSymmIdentity R) A ∧
        SatisfiesIdentities (nilpotentIdentities R (2 ^ n)) A := by
  rw [← satisfiesIdentities_nilpotentLeftSymmIdentities_iff (n := n)]
  change (∀ id ∈ insert (rightCommIdentity R) (nilpotentLeftSymmIdentities R n),
    SatisfiesIdentity id A) ↔ _
  exact ⟨fun h ↦ ⟨h _ (Set.mem_insert _ _), fun id hid ↦ h id (Set.mem_insert_of_mem _ hid)⟩,
    fun ⟨h₁, h₂⟩ id hid ↦ (Set.mem_insert_iff.mp hid).elim (fun e ↦ e ▸ h₁) (h₂ id)⟩
end NilpotentLSANovikovSat

/-- The variety of `n`-dimensional nilpotent left-symmetric algebras over `K`. -/
noncomputable def nilpotentLeftSymmVariety (K : Type*) [Field K] (n : ℕ) : Set (AlgStruct K n) :=
  varietyOfIdentities n (nilpotentLeftSymmIdentities K n)

theorem nilpotentLeftSymmVariety_def (K : Type*) [Field K] (n : ℕ) :
    nilpotentLeftSymmVariety K n = varietyOfIdentities n (nilpotentLeftSymmIdentities K n) := rfl

@[simp, grind =] theorem mem_nilpotentLeftSymmVariety_iff {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} :
    c ∈ nilpotentLeftSymmVariety K n ↔
      SatisfiesIdentities (nilpotentLeftSymmIdentities K n) c.Alg := Iff.rfl

/-- The variety of `n`-dimensional nilpotent Novikov algebras over `K`. -/
noncomputable def nilpotentNovikovVariety (K : Type*) [Field K] (n : ℕ) : Set (AlgStruct K n) :=
  varietyOfIdentities n (nilpotentNovikovIdentities K n)

theorem nilpotentNovikovVariety_def (K : Type*) [Field K] (n : ℕ) :
    nilpotentNovikovVariety K n = varietyOfIdentities n (nilpotentNovikovIdentities K n) := rfl

@[simp, grind =] theorem mem_nilpotentNovikovVariety_iff {K : Type*} [Field K] {n : ℕ}
    {c : AlgStruct K n} :
    c ∈ nilpotentNovikovVariety K n ↔
      SatisfiesIdentities (nilpotentNovikovIdentities K n) c.Alg := Iff.rfl

section VarietyProperties
variable {K : Type*} [Field K] {n : ℕ}

/-- The variety of `n`-dimensional nilpotent left-symmetric algebras is Zariski-closed. -/
theorem isZariskiClosed_nilpotentLeftSymmVariety : IsZariskiClosed (nilpotentLeftSymmVariety K n) :=
  isZariskiClosed_varietyOfIdentities n (nilpotentLeftSymmIdentities K n)

/-- The variety of `n`-dimensional nilpotent Novikov algebras is Zariski-closed. -/
theorem isZariskiClosed_nilpotentNovikovVariety : IsZariskiClosed (nilpotentNovikovVariety K n) :=
  isZariskiClosed_varietyOfIdentities n (nilpotentNovikovIdentities K n)

/-- The variety of `n`-dimensional nilpotent left-symmetric algebras is `GL_n(K)`-invariant. -/
theorem isInvariant_nilpotentLeftSymmVariety (g : Matrix.GeneralLinearGroup (Fin n) K)
    (c : AlgStruct K n) :
    conjAction g c ∈ nilpotentLeftSymmVariety K n ↔ c ∈ nilpotentLeftSymmVariety K n :=
  isInvariant_varietyOfIdentities g c

/-- The variety of `n`-dimensional nilpotent Novikov algebras is `GL_n(K)`-invariant. -/
theorem isInvariant_nilpotentNovikovVariety (g : Matrix.GeneralLinearGroup (Fin n) K)
    (c : AlgStruct K n) :
    conjAction g c ∈ nilpotentNovikovVariety K n ↔ c ∈ nilpotentNovikovVariety K n :=
  isInvariant_varietyOfIdentities g c

/-- Every `n`-dimensional nilpotent Novikov algebra is a nilpotent left-symmetric algebra. -/
theorem nilpotentNovikovVariety_subset_nilpotentLeftSymmVariety :
    nilpotentNovikovVariety K n ⊆ nilpotentLeftSymmVariety K n := fun _ hc ↦ by
  rw [mem_nilpotentNovikovVariety_iff, satisfiesIdentities_nilpotentNovikovIdentities_iff] at hc
  rw [mem_nilpotentLeftSymmVariety_iff, satisfiesIdentities_nilpotentLeftSymmIdentities_iff]
  exact hc.2

/-- The zero structure constant tensor belongs to `nilpotentNovikovVariety K n`. -/
theorem zero_mem_nilpotentNovikovVariety : (0 : AlgStruct K n) ∈ nilpotentNovikovVariety K n := by
  have hmul (x y : (0 : AlgStruct K n).Alg) : x * y = 0 := by
    ext k; simp [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
  rw [mem_nilpotentNovikovVariety_iff, satisfiesIdentities_nilpotentNovikovIdentities_iff]
  refine ⟨satisfiesIdentity_rightCommIdentity_iff.mpr fun _ _ _ ↦ by simp [hmul],
    satisfiesIdentity_leftSymmIdentity_iff.mpr fun _ _ _ ↦ by simp [hmul], ?_⟩
  rw [satisfiesIdentities_nilpotentIdentities_iff]; intro w hw v
  induction w using FreeMagma.recOnMul with
  | ih1 _ => simp at hw | ih2 _ _ _ _ => rw [map_mul, hmul]

/-- The zero structure constant tensor belongs to `nilpotentLeftSymmVariety K n`. -/
theorem zero_mem_nilpotentLeftSymmVariety : (0 : AlgStruct K n) ∈ nilpotentLeftSymmVariety K n :=
  nilpotentNovikovVariety_subset_nilpotentLeftSymmVariety zero_mem_nilpotentNovikovVariety

/-- Every member of `nilpotentLeftSymmVariety K n` has a left-symmetric bilinear multiplication. -/
theorem isLeftSymmetric_of_mem_nilpotentLeftSymmVariety {c : AlgStruct K n}
    (hc : c ∈ nilpotentLeftSymmVariety K n) : LinearMap.IsLeftSymmetric c.toBilinMap := by
  rw [mem_nilpotentLeftSymmVariety_iff, satisfiesIdentities_nilpotentLeftSymmIdentities_iff,
    satisfiesIdentity_leftSymmIdentity_alg_iff] at hc
  exact hc.1

/-- `LeftNovikovRing` structure on `c.Alg` for any `c ∈ nilpotentNovikovVariety K n`. -/
@[instance_reducible]
def leftNovikovRingOfMemNilpotentNovikovVariety {c : AlgStruct K n}
    (hc : c ∈ nilpotentNovikovVariety K n) : LeftNovikovRing c.Alg := by
  rw [mem_nilpotentNovikovVariety_iff, satisfiesIdentities_nilpotentNovikovIdentities_iff] at hc
  exact leftNovikovRingOfSatisfiesIdentity hc.2.1 hc.1
end VarietyProperties
end LSANovikovIdentities

/-! ### 2. Family Degenerations and Parametrized Basis/Index Criteria -/

section OrbitUnion
variable {R : Type*} [CommRing R] {n : ℕ} {α : Type*}

/-- The union `⋃ a ∈ I, orbit (μ a)` of `GL_n(R)`-orbits of a parametrized family `μ` over `I`. -/
def orbitUnion (μ : α → AlgStruct R n) (I : Set α) : Set (AlgStruct R n) := ⋃ a ∈ I, orbit (μ a)

theorem orbitUnion_def (μ : α → AlgStruct R n) (I : Set α) :
    orbitUnion μ I = ⋃ a ∈ I, orbit (μ a) := rfl

@[simp, grind =] theorem mem_orbitUnion_iff {μ : α → AlgStruct R n} {I : Set α}
    {c : AlgStruct R n} : c ∈ orbitUnion μ I ↔ ∃ a ∈ I, c ∈ orbit (μ a) := by simp [orbitUnion]

@[simp] theorem orbitUnion_empty (μ : α → AlgStruct R n) : orbitUnion μ (∅ : Set α) = ∅ := by
  ext c; simp [mem_orbitUnion_iff]

@[simp] theorem orbitUnion_singleton (μ : α → AlgStruct R n) (a : α) :
    orbitUnion μ ({a} : Set α) = orbit (μ a) := by ext c; simp [mem_orbitUnion_iff]

/-- Every member `a ∈ I` has its `GL_n(R)`-orbit contained in `orbitUnion μ I`. -/
theorem orbit_subset_orbitUnion {μ : α → AlgStruct R n} {I : Set α} {a : α} (ha : a ∈ I) :
    orbit (μ a) ⊆ orbitUnion μ I := fun _ hc ↦ mem_orbitUnion_iff.mpr ⟨a, ha, hc⟩

/-- Monotonicity of `orbitUnion` in the parameter set `I`. -/
theorem orbitUnion_mono {μ : α → AlgStruct R n} {I₁ I₂ : Set α} (h : I₁ ⊆ I₂) :
    orbitUnion μ I₁ ⊆ orbitUnion μ I₂ := fun _ hc ↦ by
  rcases mem_orbitUnion_iff.mp hc with ⟨a, ha, hca⟩; exact mem_orbitUnion_iff.mpr ⟨a, h ha, hca⟩

/-- Left conjugation by `g ∈ GL_n(R)` maps `orbitUnion μ I` onto itself. -/
theorem conjAction_image_orbitUnion (g : Matrix.GeneralLinearGroup (Fin n) R)
    (μ : α → AlgStruct R n) (I : Set α) : conjAction g '' orbitUnion μ I = orbitUnion μ I := by
  ext d; refine ⟨fun ⟨x, hx, hgx⟩ ↦ ?_, fun hd ↦ ?_⟩
  · rcases mem_orbitUnion_iff.mp hx with ⟨a, ha, hxa⟩
    refine mem_orbitUnion_iff.mpr ⟨a, ha, ?_⟩; rw [← conjAction_image_orbit g (μ a)]
    exact ⟨x, hxa, hgx⟩
  · rcases mem_orbitUnion_iff.mp hd with ⟨a, ha, hda⟩
    rw [← conjAction_image_orbit g (μ a)] at hda; rcases hda with ⟨x, hx, hgx⟩
    exact ⟨x, mem_orbitUnion_iff.mpr ⟨a, ha, hx⟩, hgx⟩
end OrbitUnion

section FamilyDegeneration
variable {K : Type*} [Field K] {n : ℕ} {α : Type*}

/-- The Zariski closure of any orbit union `orbitUnion μ I` is `GL_n(K)`-invariant. -/
theorem conjAction_mem_zariskiClosure_orbitUnion (g : Matrix.GeneralLinearGroup (Fin n) K)
    {μ : α → AlgStruct K n} {I : Set α} {c : AlgStruct K n}
    (hc : c ∈ MvPolynomial.zariskiClosure K (orbitUnion μ I)) :
    conjAction g c ∈ MvPolynomial.zariskiClosure K (orbitUnion μ I) := by
  rw [← conjAction_image_orbitUnion g μ I, zariskiClosure_image_conjAction]; exact ⟨c, hc, rfl⟩

/-- The family `(μ, I)` degenerates to `c` if `c` lies in the Zariski closure of `orbitUnion μ I`.
-/
def FamilyDegeneratesTo (μ : α → AlgStruct K n) (I : Set α) (c : AlgStruct K n) : Prop :=
  c ∈ MvPolynomial.zariskiClosure K (orbitUnion μ I)

theorem familyDegeneratesTo_def {μ : α → AlgStruct K n} {I : Set α} {c : AlgStruct K n} :
    FamilyDegeneratesTo μ I c ↔ c ∈ MvPolynomial.zariskiClosure K (orbitUnion μ I) := Iff.rfl

/-- Polynomial characterization of family degeneration. -/
theorem familyDegeneratesTo_iff {μ : α → AlgStruct K n} {I : Set α} {c : AlgStruct K n} :
    FamilyDegeneratesTo μ I c ↔
      ∀ p : MvPolynomial (Fin n × Fin n × Fin n) K,
        (∀ a ∈ I, ∀ g : Matrix.GeneralLinearGroup (Fin n) K,
          MvPolynomial.aeval (conjAction g (μ a)) p = 0) → MvPolynomial.aeval c p = 0 := by
  rw [familyDegeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]
  refine ⟨fun h p hp ↦ h p fun x hx ↦ ?_, fun h p hp ↦ h p fun a ha g ↦ ?_⟩
  · rcases mem_orbitUnion_iff.mp hx with ⟨a, ha, g, rfl⟩; exact hp a ha g
  · exact hp _ (mem_orbitUnion_iff.mpr ⟨a, ha, g, rfl⟩)

@[simp] theorem not_familyDegeneratesTo_empty (μ : α → AlgStruct K n) (c : AlgStruct K n) :
    ¬ FamilyDegeneratesTo μ (∅ : Set α) c := by
  rw [familyDegeneratesTo_def, orbitUnion_empty, MvPolynomial.zariskiClosure_empty]
  exact Set.notMem_empty c

@[simp] theorem familyDegeneratesTo_singleton_iff {μ : α → AlgStruct K n} {a : α}
    {c : AlgStruct K n} : FamilyDegeneratesTo μ ({a} : Set α) c ↔ DegeneratesTo (μ a) c := by
  rw [familyDegeneratesTo_def, orbitUnion_singleton, degeneratesTo_def]

/-- If `a ∈ I` and `μ a` degenerates to `c`, then `(μ, I)` degenerates to `c`. -/
theorem FamilyDegeneratesTo.of_mem {μ : α → AlgStruct K n} {I : Set α} {a : α} {c : AlgStruct K n}
    (ha : a ∈ I) (hdeg : DegeneratesTo (μ a) c) : FamilyDegeneratesTo μ I c :=
  (MvPolynomial.zariskiClosure K).monotone (orbit_subset_orbitUnion ha) (degeneratesTo_def.mp hdeg)

/-- Every member `μ a` with `a ∈ I` is a degeneration of `(μ, I)`. -/
theorem FamilyDegeneratesTo.self_of_mem {μ : α → AlgStruct K n} {I : Set α} {a : α} (ha : a ∈ I) :
    FamilyDegeneratesTo μ I (μ a) := FamilyDegeneratesTo.of_mem ha (DegeneratesTo.refl (μ a))

/-- Transitivity of family degeneration with single degeneration. -/
theorem FamilyDegeneratesTo.trans_degeneratesTo {μ : α → AlgStruct K n} {I : Set α}
    {c₁ c₂ : AlgStruct K n} (h₁ : FamilyDegeneratesTo μ I c₁) (h₂ : DegeneratesTo c₁ c₂) :
    FamilyDegeneratesTo μ I c₂ := by
  refine (((MvPolynomial.zariskiClosure K).isClosed_closure _).closure_le_iff.mpr ?_)
    (degeneratesTo_def.mp h₂)
  rintro _ ⟨g, rfl⟩; exact conjAction_mem_zariskiClosure_orbitUnion g h₁

/-- Monotonicity of family degeneration in the index subset `I`. -/
theorem FamilyDegeneratesTo.mono {μ : α → AlgStruct K n} {I₁ I₂ : Set α} (hsub : I₁ ⊆ I₂)
    {c : AlgStruct K n} (h : FamilyDegeneratesTo μ I₁ c) : FamilyDegeneratesTo μ I₂ c :=
  (MvPolynomial.zariskiClosure K).monotone (orbitUnion_mono hsub) h

/-- Family degeneration depends only on the `GL_n(K)`-isomorphism class of `c`. -/
theorem FamilyDegeneratesTo.congr_right {μ : α → AlgStruct K n} {I : Set α}
    {c₁ c₂ : AlgStruct K n} (hiso : Isomorphic c₁ c₂) :
    FamilyDegeneratesTo μ I c₁ ↔ FamilyDegeneratesTo μ I c₂ :=
  ⟨fun h ↦ h.trans_degeneratesTo (DegeneratesTo.of_isomorphic hiso),
   fun h ↦ h.trans_degeneratesTo (DegeneratesTo.of_isomorphic hiso.symm)⟩

/-- Every `GL_n(K)`-invariant Zariski-closed subset containing `{μ a | a ∈ I}` contains all family
degenerations of `(μ, I)`. -/
theorem FamilyDegeneratesTo.mem_of_isZariskiClosed {μ : α → AlgStruct K n} {I : Set α}
    {V : Set (AlgStruct K n)} (hV : IsZariskiClosed V)
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ x ∈ V, conjAction g x ∈ V)
    (hμ : ∀ a ∈ I, μ a ∈ V) {c : AlgStruct K n} (hdeg : FamilyDegeneratesTo μ I c) : c ∈ V := by
  refine (hV.closure_le_iff.mpr fun x hx ↦ ?_) hdeg
  rcases mem_orbitUnion_iff.mp hx with ⟨a, ha, g, rfl⟩; exact hinv g (μ a) (hμ a ha)

/-- **Derivation-dimension lower bound for family degenerations.** -/
theorem finrank_derivationLieAlgebra_ge_of_familyDegeneratesTo {μ : α → AlgStruct K n}
    {I : Set α} {d : ℕ}
    (hd : ∀ a ∈ I, d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K (μ a).Alg))
    {c : AlgStruct K n} (hdeg : FamilyDegeneratesTo μ I c) :
    d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) :=
  hdeg.mem_of_isZariskiClosed (isZariskiClosed_finrank_derivationLieAlgebra_ge d)
    (fun g x hx ↦ by
      change d ≤ Module.finrank K (TauCeti.derivationLieAlgebra K (conjAction g x).Alg)
      rwa [← finrank_derivationLieAlgebra_eq_of_isomorphic (c₁ := x) ⟨g, rfl⟩]) hd

/-- **Derivation-dimension obstruction for family degenerations.** -/
theorem not_familyDegeneratesTo_of_finrank_derivationLieAlgebra_lt {μ : α → AlgStruct K n}
    {I : Set α} {c : AlgStruct K n}
    (hlt : ∀ a ∈ I, Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) <
      Module.finrank K (TauCeti.derivationLieAlgebra K (μ a).Alg)) :
    ¬ FamilyDegeneratesTo μ I c := fun hdeg ↦ by
  have hge := finrank_derivationLieAlgebra_ge_of_familyDegeneratesTo
    (d := Module.finrank K (TauCeti.derivationLieAlgebra K c.Alg) + 1)
    (fun a ha ↦ Nat.succ_le_of_lt (hlt a ha)) hdeg
  omega
end FamilyDegeneration

section ComplexFamilyParametrizedBasis
variable {n : ℕ} {α : Type*}

/-- Global complex parametrized basis and index pair `(f, a)` for `(μ, I) → c` on `ℂ \ {0}`. -/
def IsFamilyParametrizedBasis (μ : α → AlgStruct ℂ n) (I : Set α) (c : AlgStruct ℂ n)
    (f : ℂ → α) (a : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ t : ℂ, t ≠ 0 → f t ∈ I ∧ (a t).det ≠ 0) ∧
    Filter.Tendsto (fun t ↦ paramBasisStruct (μ (f t)) a t) (nhdsWithin 0 {0}ᶜ) (nhds c)

theorem isFamilyParametrizedBasis_def {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n}
    {f : ℂ → α} {a : ℂ → Matrix (Fin n) (Fin n) ℂ} :
    IsFamilyParametrizedBasis μ I c f a ↔
      (∀ t : ℂ, t ≠ 0 → f t ∈ I ∧ (a t).det ≠ 0) ∧
        Filter.Tendsto (fun t ↦ paramBasisStruct (μ (f t)) a t)
          (nhdsWithin 0 {0}ᶜ) (nhds c) := Iff.rfl

/-- Coordinatewise characterization of `IsFamilyParametrizedBasis`. -/
theorem isFamilyParametrizedBasis_iff {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n}
    {f : ℂ → α} {a : ℂ → Matrix (Fin n) (Fin n) ℂ} :
    IsFamilyParametrizedBasis μ I c f a ↔
      (∀ t : ℂ, t ≠ 0 → f t ∈ I ∧ (a t).det ≠ 0) ∧
        ∀ i j k : Fin n, Filter.Tendsto (fun t ↦ paramBasisStruct (μ (f t)) a t (i, j, k))
          (nhdsWithin 0 {0}ᶜ) (nhds (c (i, j, k))) := by
  rw [isFamilyParametrizedBasis_def, tendsto_pi_nhds]
  exact and_congr_right fun _ ↦ ⟨fun h i j k ↦ h (i, j, k), fun h ⟨i, j, k⟩ ↦ h i j k⟩

/-- Punctured-neighborhood complex parametrized basis and index pair `(f, a)` for `(μ, I) → c`. -/
def EventuallyIsFamilyParametrizedBasis (μ : α → AlgStruct ℂ n) (I : Set α) (c : AlgStruct ℂ n)
    (f : ℂ → α) (a : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ I ∧ (a t).det ≠ 0) ∧
    Filter.Tendsto (fun t ↦ paramBasisStruct (μ (f t)) a t) (nhdsWithin 0 {0}ᶜ) (nhds c)

theorem eventuallyIsFamilyParametrizedBasis_def {μ : α → AlgStruct ℂ n} {I : Set α}
    {c : AlgStruct ℂ n} {f : ℂ → α} {a : ℂ → Matrix (Fin n) (Fin n) ℂ} :
    EventuallyIsFamilyParametrizedBasis μ I c f a ↔
      (∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ I ∧ (a t).det ≠ 0) ∧
        Filter.Tendsto (fun t ↦ paramBasisStruct (μ (f t)) a t)
          (nhdsWithin 0 {0}ᶜ) (nhds c) := Iff.rfl

/-- Coordinatewise characterization of `EventuallyIsFamilyParametrizedBasis`. -/
theorem eventuallyIsFamilyParametrizedBasis_iff {μ : α → AlgStruct ℂ n} {I : Set α}
    {c : AlgStruct ℂ n} {f : ℂ → α} {a : ℂ → Matrix (Fin n) (Fin n) ℂ} :
    EventuallyIsFamilyParametrizedBasis μ I c f a ↔
      (∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ I ∧ (a t).det ≠ 0) ∧
        ∀ i j k : Fin n, Filter.Tendsto (fun t ↦ paramBasisStruct (μ (f t)) a t (i, j, k))
          (nhdsWithin 0 {0}ᶜ) (nhds (c (i, j, k))) := by
  rw [eventuallyIsFamilyParametrizedBasis_def, tendsto_pi_nhds]
  exact and_congr_right fun _ ↦ ⟨fun h i j k ↦ h (i, j, k), fun h ⟨i, j, k⟩ ↦ h i j k⟩

/-- Every global family parametrized basis defines a punctured-neighborhood one. -/
theorem IsFamilyParametrizedBasis.eventuallyIsFamilyParametrizedBasis
    {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n} {f : ℂ → α}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : IsFamilyParametrizedBasis μ I c f a) :
    EventuallyIsFamilyParametrizedBasis μ I c f a :=
  ⟨by filter_upwards [self_mem_nhdsWithin] with t ht using h.1 t ht, h.2⟩

/-- Punctured-neighborhood parametrized basis criterion over `ℂ`. -/
theorem EventuallyIsFamilyParametrizedBasis.familyDegeneratesTo
    {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n} {f : ℂ → α}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : EventuallyIsFamilyParametrizedBasis μ I c f a) :
    FamilyDegeneratesTo μ I c := by
  rw [familyDegeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]; intro p hp
  have hcont : Continuous (fun d : AlgStruct ℂ n ↦ MvPolynomial.aeval d p) := by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.continuous_eval (p := p)
  exact tendsto_nhds_unique ((hcont.tendsto c).comp h.2) (tendsto_const_nhds.congr' <| by
    filter_upwards [h.1] with t ⟨hft, hdet⟩
    exact (hp _ (mem_orbitUnion_iff.mpr ⟨f t, hft, paramBasisStruct_mem_orbit hdet⟩)).symm)

/-- Global parametrized basis criterion over `ℂ`. -/
theorem IsFamilyParametrizedBasis.familyDegeneratesTo
    {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n} {f : ℂ → α}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : IsFamilyParametrizedBasis μ I c f a) :
    FamilyDegeneratesTo μ I c :=
  h.eventuallyIsFamilyParametrizedBasis.familyDegeneratesTo

/-- Direct certificate for `EventuallyIsFamilyParametrizedBasis` from punctured-neighborhood
multiplication-table relations `E_i^t * E_j^t = ∑ k, cₜ t (i, j, k) • E_k^t` and coordinatewise
limits `cₜ t → c`. -/
theorem eventuallyIsFamilyParametrizedBasis_of_basisMul_tendsto
    {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n} {f : ℂ → α}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hvalid : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ I ∧ (a t).det ≠ 0) (cₜ : ℂ → AlgStruct ℂ n)
    (hmul : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, ∀ i j : Fin n,
      (μ (f t)).toBilinMap (a t i) (a t j) = ∑ k, cₜ t (i, j, k) • a t k)
    (htend : ∀ i j k : Fin n,
      Filter.Tendsto (fun t ↦ cₜ t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (c (i, j, k)))) :
    EventuallyIsFamilyParametrizedBasis μ I c f a :=
  eventuallyIsFamilyParametrizedBasis_iff.mpr ⟨hvalid, fun i j k ↦ (htend i j k).congr' <| by
    filter_upwards [hvalid, hmul] with t ⟨_, hdet⟩ ht
    exact congrFun ((paramBasisStruct_eq_iff hdet).mpr ht).symm (i, j, k)⟩

/-- Direct certificate for `IsFamilyParametrizedBasis` from global `t ≠ 0` multiplication-table
relations and coordinatewise limits. -/
theorem isFamilyParametrizedBasis_of_basisMul_tendsto
    {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n} {f : ℂ → α}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hvalid : ∀ t : ℂ, t ≠ 0 → f t ∈ I ∧ (a t).det ≠ 0) (cₜ : ℂ → AlgStruct ℂ n)
    (hmul : ∀ t : ℂ, t ≠ 0 → ∀ i j : Fin n,
      (μ (f t)).toBilinMap (a t i) (a t j) = ∑ k, cₜ t (i, j, k) • a t k)
    (htend : ∀ i j k : Fin n,
      Filter.Tendsto (fun t ↦ cₜ t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (c (i, j, k)))) :
    IsFamilyParametrizedBasis μ I c f a :=
  isFamilyParametrizedBasis_iff.mpr ⟨hvalid, fun i j k ↦ (htend i j k).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrFun ((paramBasisStruct_eq_iff (hvalid t ht).2).mpr (hmul t ht)).symm (i, j, k)⟩

/-- Direct family degeneration certificate over `ℂ` from a punctured-neighborhood parametrized
basis/index pair and its coordinatewise multiplication-table limits. -/
theorem familyDegeneratesTo_of_basisMul_tendsto
    {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n} {f : ℂ → α}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hvalid : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ I ∧ (a t).det ≠ 0) (cₜ : ℂ → AlgStruct ℂ n)
    (hmul : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, ∀ i j : Fin n,
      (μ (f t)).toBilinMap (a t i) (a t j) = ∑ k, cₜ t (i, j, k) • a t k)
    (htend : ∀ i j k : Fin n,
      Filter.Tendsto (fun t ↦ cₜ t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (c (i, j, k)))) :
    FamilyDegeneratesTo μ I c :=
  (eventuallyIsFamilyParametrizedBasis_of_basisMul_tendsto hvalid cₜ hmul htend).familyDegeneratesTo
end ComplexFamilyParametrizedBasis

/-! ### 3. Polynomial Orbit Families: Open-Parameter Density and Zariski Irreducibility -/

section PolynomialFamilies

/-- Polynomial family of `n`-dimensional structure constant tensors over `R` parametrized by
`σ → R`. -/
noncomputable def polyFamily {R σ : Type*} [CommSemiring R] {n : ℕ}
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ R) : (σ → R) → AlgStruct R n :=
  fun x ijk ↦ MvPolynomial.aeval x (P ijk)

theorem polyFamily_def {R σ : Type*} [CommSemiring R] {n : ℕ}
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ R) :
    polyFamily P = fun x ijk ↦ MvPolynomial.aeval x (P ijk) := rfl

@[simp, grind =] theorem polyFamily_apply {R σ : Type*} [CommSemiring R] {n : ℕ}
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ R) (x : σ → R) (ijk : Fin n × Fin n × Fin n) :
    polyFamily P x ijk = MvPolynomial.aeval x (P ijk) := rfl

section InfiniteFieldPolyFamily
variable {K σ : Type*} [Field K] [Infinite K] {n : ℕ}

/-- Over an infinite field `K`, every nonzero polynomial `δ : MvPolynomial σ K` has a nonvanishing
point in `σ → K`. -/
theorem nonempty_aeval_ne_zero {δ : MvPolynomial σ K} (hδ : δ ≠ 0) :
    {x : σ → K | MvPolynomial.aeval x δ ≠ 0}.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hvan : δ ∈ MvPolynomial.vanishingIdeal K (Set.univ.pi fun _ : σ ↦ (Set.univ : Set K)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro x _; by_contra hne
    exact Set.notMem_empty x (hemp ▸ hne)
  rw [MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ), Ideal.mem_bot] at hvan
  exact hδ hvan

/-- Over an infinite field `K`, `{x : σ → K | aeval x δ ≠ 0}` (`δ ≠ 0`) has vanishing ideal `⊥`. -/
theorem vanishingIdeal_aeval_ne_zero {δ : MvPolynomial σ K} (hδ : δ ≠ 0) :
    MvPolynomial.vanishingIdeal K {x : σ → K | MvPolynomial.aeval x δ ≠ 0} = ⊥ := by
  rw [eq_bot_iff]; intro p hp; rw [Ideal.mem_bot]
  have hprod : δ * p ∈
      MvPolynomial.vanishingIdeal K (Set.univ.pi fun _ : σ ↦ (Set.univ : Set K)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro x _; rw [map_mul]
    by_cases hx : MvPolynomial.aeval x δ = 0
    · rw [hx, zero_mul]
    · rw [MvPolynomial.mem_vanishingIdeal_iff.mp hp x hx, mul_zero]
  rw [MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ), Ideal.mem_bot] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left hδ

/-- Over an infinite field `K`, `{x : σ → K | aeval x δ ≠ 0}` (`δ ≠ 0`) is Zariski-dense. -/
theorem zariskiClosure_aeval_ne_zero {δ : MvPolynomial σ K} (hδ : δ ≠ 0) :
    MvPolynomial.zariskiClosure K {x : σ → K | MvPolynomial.aeval x δ ≠ 0} = Set.univ := by
  rw [MvPolynomial.zariskiClosure_apply, vanishingIdeal_aeval_ne_zero hδ,
    MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

/-- Removing the zero locus of any nonzero polynomial `δ : MvPolynomial σ K` leaves the Zariski
closure of `orbitUnion (polyFamily P)` unchanged. -/
theorem zariskiClosure_orbitUnion_polyFamily_aeval_ne_zero
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K) {δ : MvPolynomial σ K} (hδ : δ ≠ 0) :
    MvPolynomial.zariskiClosure K
        (orbitUnion (polyFamily P) {x : σ → K | MvPolynomial.aeval x δ ≠ 0}) =
      MvPolynomial.zariskiClosure K (orbitUnion (polyFamily P) Set.univ) := by
  refine subset_antisymm
    ((MvPolynomial.zariskiClosure K).monotone (orbitUnion_mono (Set.subset_univ _)))
    (((MvPolynomial.zariskiClosure K).isClosed_closure _).closure_le_iff.mpr fun c hc ↦ ?_)
  rcases mem_orbitUnion_iff.mp hc with ⟨x₀, _, g, rfl⟩
  let Pg : (Fin n × Fin n × Fin n) → MvPolynomial σ K := fun ijk ↦
    ∑ a, ∑ b, ∑ r,
      MvPolynomial.C (g.val ijk.2.2 r * (g⁻¹).val a ijk.1 * (g⁻¹).val b ijk.2.1) * P (a, b, r)
  have hPg (x : σ → K) :
      (fun ijk ↦ MvPolynomial.aeval x (Pg ijk)) = conjAction g (polyFamily P x) := by
    ext ⟨i, j, k⟩; simp [Pg, conjAction_apply]
  have hx₀ : x₀ ∈ MvPolynomial.zariskiClosure K {x : σ → K | MvPolynomial.aeval x δ ≠ 0} := by
    rw [zariskiClosure_aeval_ne_zero hδ]; exact Set.mem_univ x₀
  have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image Pg
    {x : σ → K | MvPolynomial.aeval x δ ≠ 0} ⟨x₀, hx₀, rfl⟩
  dsimp only at himg; rw [hPg x₀] at himg
  refine (MvPolynomial.zariskiClosure K).monotone ?_ himg
  rintro _ ⟨x, hx, rfl⟩; exact mem_orbitUnion_iff.mpr ⟨x, hx, g, (hPg x).symm⟩

/-- Family degeneration from `(polyFamily P, {x | aeval x δ ≠ 0})` (`δ ≠ 0`) is equivalent to
family degeneration from `(polyFamily P, Set.univ)`. -/
theorem familyDegeneratesTo_polyFamily_aeval_ne_zero_iff
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K)
    {δ : MvPolynomial σ K} (hδ : δ ≠ 0) {c : AlgStruct K n} :
    FamilyDegeneratesTo (polyFamily P) {x : σ → K | MvPolynomial.aeval x δ ≠ 0} c ↔
      FamilyDegeneratesTo (polyFamily P) Set.univ c := by
  rw [familyDegeneratesTo_def, familyDegeneratesTo_def,
    zariskiClosure_orbitUnion_polyFamily_aeval_ne_zero P hδ]

private def mkGLFamily {A : Matrix (Fin n) (Fin n) K} (hdet : A.det ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  ⟨A, A.det⁻¹ • A.adjugate,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]⟩

variable (K σ n) in
private noncomputable def familyGenericMat :
    Matrix (Fin n) (Fin n) (MvPolynomial ((Fin n × Fin n) ⊕ σ) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))

private noncomputable def clearDenomFamilyPoly (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K)
    (q : MvPolynomial (Fin n × Fin n × Fin n) K) : MvPolynomial ((Fin n × Fin n) ⊕ σ) K :=
  let M := familyGenericMat K σ n
  let N (p : Fin n × Fin n × Fin n) : MvPolynomial ((Fin n × Fin n) ⊕ σ) K :=
    ∑ a, ∑ b, ∑ r, M p.2.2 r * M.adjugate a p.1 * M.adjugate b p.2.1 *
      MvPolynomial.rename Sum.inr (P (a, b, r))
  ∑ m ∈ q.support, MvPolynomial.C (q.coeff m) *
    M.det ^ (2 * (q.totalDegree - m.sum fun _ e ↦ e)) * ∏ p ∈ m.support, (N p) ^ (m p)

omit [Infinite K] in
private lemma eval_familyGenericDet (A : Matrix (Fin n) (Fin n) K) (x : σ → K) :
    MvPolynomial.aeval (R := K) (Sum.elim (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) x)
      (familyGenericMat K σ n).det = A.det := by
  let ev := MvPolynomial.aeval (R := K) (Sum.elim (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) x)
  change ev (familyGenericMat K σ n).det = A.det; rw [AlgHom.map_det]
  congr 1; ext i j; simp [familyGenericMat, ev, AlgHom.mapMatrix_apply]

omit [Infinite K] in
private lemma clearDenomFamily_eval_conjAction (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K)
    (q : MvPolynomial (Fin n × Fin n × Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0) (x : σ → K) :
    MvPolynomial.aeval (Sum.elim (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) x)
        (clearDenomFamilyPoly P q) =
      A.det ^ (2 * q.totalDegree) *
        MvPolynomial.aeval (conjAction (mkGLFamily hdet) (polyFamily P x)) q := by
  let ev := MvPolynomial.aeval (R := K) (Sum.elim (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) x)
  have hM : ev.mapMatrix (familyGenericMat K σ n) = A := by
    ext i j; simp [familyGenericMat, ev, AlgHom.mapMatrix_apply]
  have hD : ev (familyGenericMat K σ n).det = A.det := eval_familyGenericDet A x
  have hAdj : ev.mapMatrix (familyGenericMat K σ n).adjugate = A.adjugate := by
    rw [AlgHom.map_adjugate, hM]
  have hP (t : Fin n × Fin n × Fin n) :
      ev (MvPolynomial.rename Sum.inr (P t)) = polyFamily P x t := by
    simp [ev, MvPolynomial.aeval_rename, Function.comp_def]
  have hN (p : Fin n × Fin n × Fin n) :
      ev (∑ a, ∑ b, ∑ r, familyGenericMat K σ n p.2.2 r *
        (familyGenericMat K σ n).adjugate a p.1 * (familyGenericMat K σ n).adjugate b p.2.1 *
        MvPolynomial.rename Sum.inr (P (a, b, r))) =
        A.det ^ 2 * conjAction (mkGLFamily hdet) (polyFamily P x) p := by
    rcases p with ⟨i, j, k⟩; simp only [map_sum, map_mul, hP]
    rw [conjAction_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hAdj_e (u v : Fin n) : ev ((familyGenericMat K σ n).adjugate u v) = A.adjugate u v :=
      congrFun (congrFun hAdj u) v
    change ev (familyGenericMat K σ n k r) * ev ((familyGenericMat K σ n).adjugate a i) *
      ev ((familyGenericMat K σ n).adjugate b j) * polyFamily P x (a, b, r) =
      A.det ^ 2 * (A k r * (A.det⁻¹ * A.adjugate a i) * (A.det⁻¹ * A.adjugate b j) *
        polyFamily P x (a, b, r))
    rw [show ev (familyGenericMat K σ n k r) = A k r by simp [familyGenericMat, ev],
      hAdj_e a i, hAdj_e b j]; field_simp [hdet]
  change ev (clearDenomFamilyPoly P q) =
    A.det ^ (2 * q.totalDegree) *
      MvPolynomial.aeval (conjAction (mkGLFamily hdet) (polyFamily P x)) q
  rw [clearDenomFamilyPoly, map_sum]
  conv_rhs => rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : (m.sum fun _ e ↦ e) ≤ q.totalDegree :=
    Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) hm
  simp only [map_mul, map_pow, map_prod, hD, hN, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [show ev (MvPolynomial.C (q.coeff m)) = q.coeff m by simp [ev],
    show ∑ z ∈ m.support, 2 * m z = 2 * m.sum fun _ e ↦ e by rw [Finsupp.sum, Finset.mul_sum],
    Finset.prod_subset (Finset.subset_univ _) fun z _ hz ↦ by
      simp [Finsupp.notMem_support_iff.mp hz],
    mul_assoc (q.coeff m), ← mul_assoc (A.det ^ _), ← pow_add, ← mul_add,
    Nat.sub_add_cancel hdeg]
  ring

/-- **Zariski irreducibility of polynomial orbit families.** Over an infinite field `K`, for any
polynomial family `P` and nonzero `δ : MvPolynomial σ K`,
`orbitUnion (polyFamily P) {x | aeval x δ ≠ 0}` is Zariski-irreducible. -/
theorem isIrreducible_orbitUnion_polyFamily_aeval_ne_zero
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K) {δ : MvPolynomial σ K} (hδ : δ ≠ 0) :
    @IsIrreducible _ (zariskiTopology K n)
      (orbitUnion (polyFamily P) {x : σ → K | MvPolynomial.aeval x δ ≠ 0}) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  obtain ⟨x₀, hx₀⟩ := nonempty_aeval_ne_zero hδ
  refine ⟨⟨polyFamily P x₀, mem_orbitUnion_iff.mpr ⟨x₀, hx₀, self_mem_orbit _⟩⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ hZ₁ hZ₂ hsub ↦ ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnot₁, hnot₂⟩
  rcases isZariskiClosed_iff_exists_ideal.mp (isClosed_zariskiTopology_iff.mp hZ₁) with ⟨I₁, rfl⟩
  rcases isZariskiClosed_iff_exists_ideal.mp (isClosed_zariskiTopology_iff.mp hZ₂) with ⟨I₂, rfl⟩
  rw [Set.not_subset] at hnot₁ hnot₂
  rcases hnot₁ with ⟨c₁, hc₁, hnc₁⟩; rcases hnot₂ with ⟨c₂, hc₂, hnc₂⟩
  rcases mem_orbitUnion_iff.mp hc₁ with ⟨x₁, hx₁, g₁, rfl⟩
  rcases mem_orbitUnion_iff.mp hc₂ with ⟨x₂, hx₂, g₂, rfl⟩
  rw [MvPolynomial.mem_zeroLocus_iff] at hnc₁ hnc₂; push Not at hnc₁ hnc₂
  rcases hnc₁ with ⟨p₁, hp₁I, hp₁ne⟩; rcases hnc₂ with ⟨p₂, hp₂I, hp₂ne⟩
  let δ' : MvPolynomial ((Fin n × Fin n) ⊕ σ) K := MvPolynomial.rename Sum.inr δ
  have hvan : (familyGenericMat K σ n).det * δ' *
      clearDenomFamilyPoly P p₁ * clearDenomFamilyPoly P p₂ ∈
      MvPolynomial.vanishingIdeal K
        (Set.univ.pi fun _ : (Fin n × Fin n) ⊕ σ ↦ (Set.univ : Set K)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro f _
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ f (Sum.inl (i, j))
    let x : σ → K := fun s ↦ f (Sum.inr s)
    rw [show f = Sum.elim (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) x by ext z; cases z <;> rfl,
      map_mul, map_mul, map_mul]
    by_cases hdet : A.det = 0
    · rw [eval_familyGenericDet A x, hdet, zero_mul, zero_mul, zero_mul]
    · by_cases hδx : MvPolynomial.aeval x δ = 0
      · have hδ' : MvPolynomial.aeval (Sum.elim (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) x) δ' =
            MvPolynomial.aeval x δ := by simp [δ', MvPolynomial.aeval_rename, Function.comp_def]
        rw [hδ', hδx, mul_zero, zero_mul, zero_mul]
      · rcases hsub (mem_orbitUnion_iff.mpr ⟨x, hδx, mkGLFamily hdet, rfl⟩) with hmem₁ | hmem₂
        · rw [clearDenomFamily_eval_conjAction P p₁ A hdet x,
            (MvPolynomial.mem_zeroLocus_iff.mp hmem₁) p₁ hp₁I, mul_zero, mul_zero, zero_mul]
        · rw [clearDenomFamily_eval_conjAction P p₂ A hdet x,
            (MvPolynomial.mem_zeroLocus_iff.mp hmem₂) p₂ hp₂I, mul_zero, mul_zero]
  rw [MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ), Ideal.mem_bot] at hvan
  have hDne : (familyGenericMat K σ n).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (MvPolynomial.aeval (R := K)
      (Sum.elim (fun ij : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) K) ij.1 ij.2) x₀)) h0
    rw [eval_familyGenericDet (1 : Matrix (Fin n) (Fin n) K) x₀, Matrix.det_one, map_zero] at h1
    exact one_ne_zero h1
  have hδ'ne : δ' ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (MvPolynomial.aeval (R := K)
      (Sum.elim (fun ij : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) K) ij.1 ij.2) x₀)) h0
    simp only [δ', MvPolynomial.aeval_rename, Function.comp_def, Sum.elim_inr, map_zero] at h1
    exact hx₀ h1
  have hQne (x : σ → K) (g : Matrix.GeneralLinearGroup (Fin n) K)
      (q : MvPolynomial (Fin n × Fin n × Fin n) K)
      (hq : MvPolynomial.aeval (conjAction g (polyFamily P x)) q ≠ 0) :
      clearDenomFamilyPoly P q ≠ 0 := fun h0 ↦ by
    have hdet : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit |>.ne_zero
    have hev := clearDenomFamily_eval_conjAction P q g.val hdet x
    rw [show mkGLFamily hdet = g from Units.ext rfl, h0, map_zero] at hev
    exact mul_ne_zero (pow_ne_zero _ hdet) hq hev.symm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hDne hδ'ne) (hQne x₁ g₁ p₁ hp₁ne))
    (hQne x₂ g₂ p₂ hp₂ne) hvan

/-- Over an infinite field `K`, `orbitUnion (polyFamily P) Set.univ` is Zariski-irreducible. -/
theorem isIrreducible_orbitUnion_polyFamily_univ (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K) :
    @IsIrreducible _ (zariskiTopology K n) (orbitUnion (polyFamily P) Set.univ) := by
  have huniv : {x : σ → K | MvPolynomial.aeval x (1 : MvPolynomial σ K) ≠ 0} = Set.univ := by
    ext x; simp
  rw [← huniv]; exact isIrreducible_orbitUnion_polyFamily_aeval_ne_zero P one_ne_zero

/-- Over an infinite field `K`, the Zariski closure of
`orbitUnion (polyFamily P) {x | aeval x δ ≠ 0}` (`δ ≠ 0`) is Zariski-irreducible. -/
theorem isIrreducible_zariskiClosure_orbitUnion_polyFamily_aeval_ne_zero
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K) {δ : MvPolynomial σ K} (hδ : δ ≠ 0) :
    @IsIrreducible _ (zariskiTopology K n) (MvPolynomial.zariskiClosure K
      (orbitUnion (polyFamily P) {x : σ → K | MvPolynomial.aeval x δ ≠ 0})) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rw [← closure_zariskiTopology_eq]
  exact (isIrreducible_orbitUnion_polyFamily_aeval_ne_zero P hδ).closure

/-- Over an infinite field `K`, the Zariski closure of `orbitUnion (polyFamily P) Set.univ` is
Zariski-irreducible. -/
theorem isIrreducible_zariskiClosure_orbitUnion_polyFamily_univ
    (P : (Fin n × Fin n × Fin n) → MvPolynomial σ K) :
    @IsIrreducible _ (zariskiTopology K n)
      (MvPolynomial.zariskiClosure K (orbitUnion (polyFamily P) Set.univ)) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rw [← closure_zariskiTopology_eq]; exact (isIrreducible_orbitUnion_polyFamily_univ P).closure
end InfiniteFieldPolyFamily
end PolynomialFamilies

/-! ### 4. Concrete Null-Filiform Novikov Witness -/

section Witness

/-- The 3-dimensional null-filiform commutative associative (hence Novikov) algebra structure
`e₀ * e₀ = e₁`, `e₀ * e₁ = e₂`, `e₁ * e₀ = e₂` over `R`. -/
def nullFiliformNovikovStruct (R : Type*) [CommRing R] : AlgStruct R 3
  | (0, 0, 1) => 1
  | (0, 1, 2) => 1
  | (1, 0, 2) => 1
  | _ => 0

theorem nullFiliformNovikovStruct_def (R : Type*) [CommRing R] (ijk : Fin 3 × Fin 3 × Fin 3) :
    nullFiliformNovikovStruct R ijk =
      if ijk = (0, 0, 1) ∨ ijk = (0, 1, 2) ∨ ijk = (1, 0, 2) then 1 else 0 := by
  rcases ijk with ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

@[simp, grind =] theorem nullFiliformNovikovStruct_apply (R : Type*) [CommRing R] (i j k : Fin 3) :
    nullFiliformNovikovStruct R (i, j, k) =
      if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2)
      then 1 else 0 := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- Over any field `K`, `nullFiliformNovikovStruct K` belongs to `nilpotentNovikovVariety K 3`. -/
theorem nullFiliformNovikovStruct_mem_nilpotentNovikovVariety (K : Type*) [Field K] :
    nullFiliformNovikovStruct K ∈ nilpotentNovikovVariety K 3 := by
  have hmul (x y : (nullFiliformNovikovStruct K).Alg) :
      (x * y).val 0 = 0 ∧ (x * y).val 1 = x.val 0 * y.val 0 ∧
      (x * y).val 2 = x.val 0 * y.val 1 + x.val 1 * y.val 0 := by
    simp only [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three, nullFiliformNovikovStruct_apply]
  have hassoc (x y z : (nullFiliformNovikovStruct K).Alg) : (x * y) * z = x * (y * z) := by
    ext k; fin_cases k <;> simp [(hmul _ _).1, (hmul _ _).2.1, (hmul _ _).2.2]; ring
  have hcomm (x y : (nullFiliformNovikovStruct K).Alg) : x * y = y * x := by
    ext k; fin_cases k <;> simp [(hmul _ _).1, (hmul _ _).2.1, (hmul _ _).2.2] <;> ring
  rw [mem_nilpotentNovikovVariety_iff, satisfiesIdentities_nilpotentNovikovIdentities_iff]
  refine ⟨satisfiesIdentity_rightCommIdentity_iff.mpr fun x y z ↦ by
      rw [hassoc, hcomm y z, ← hassoc],
    satisfiesIdentity_leftSymmIdentity_iff.mpr fun x y z ↦ by
      rw [hassoc, hassoc, sub_self, sub_self],
    satisfiesIdentities_nilpotentIdentities_of_le (m₁ := 3) (by norm_num) ?_⟩
  rw [satisfiesIdentities_nilpotentIdentities_iff]; intro w hw v
  have hwpos : ∀ u : FreeMagma (Fin 4), 1 ≤ magmaWeight u := fun u ↦ by
    induction u using FreeMagma.recOnMul with | ih1 _ => simp | ih2 _ _ _ _ => simp; omega
  have hw2 : ∀ u : FreeMagma (Fin 4), 2 ≤ magmaWeight u → (FreeMagma.lift v u).val 0 = 0 := by
    intro u; induction u using FreeMagma.recOnMul with
    | ih1 _ => intro h; simp at h | ih2 _ _ _ _ => intro _; rw [map_mul]; exact (hmul _ _).1
  have hw3 : ∀ u : FreeMagma (Fin 4), 3 ≤ magmaWeight u →
      (FreeMagma.lift v u).val 0 = 0 ∧ (FreeMagma.lift v u).val 1 = 0 := by
    intro u; induction u using FreeMagma.recOnMul with
    | ih1 _ => intro h; simp at h
    | ih2 u₁ u₂ _ _ =>
      intro h; simp only [magmaWeight_mul] at h
      have hp1 := hwpos u₁; have hp2 := hwpos u₂
      rw [map_mul]; refine ⟨(hmul _ _).1, ?_⟩; rw [(hmul _ _).2.1]
      rcases (show 2 ≤ magmaWeight u₁ ∨ 2 ≤ magmaWeight u₂ by omega) with h1 | h2
      · rw [hw2 u₁ h1, zero_mul]
      · rw [hw2 u₂ h2, mul_zero]
  induction w using FreeMagma.recOnMul with
  | ih1 _ => simp at hw
  | ih2 w₁ w₂ _ _ =>
    simp only [magmaWeight_mul] at hw
    have hp1 := hwpos w₁; have hp2 := hwpos w₂
    rw [map_mul]; ext k; fin_cases k
    · exact (hmul _ _).1
    · change ((FreeMagma.lift v w₁) * (FreeMagma.lift v w₂)).val 1 = 0
      rw [(hmul _ _).2.1]
      rcases (show 2 ≤ magmaWeight w₁ ∨ 2 ≤ magmaWeight w₂ by omega) with h1 | h2
      · rw [hw2 w₁ h1, zero_mul]
      · rw [hw2 w₂ h2, mul_zero]
    · change ((FreeMagma.lift v w₁) * (FreeMagma.lift v w₂)).val 2 = 0
      rw [(hmul _ _).2.2]
      rcases (show 3 ≤ magmaWeight w₁ ∨ 3 ≤ magmaWeight w₂ ∨
          (2 ≤ magmaWeight w₁ ∧ 2 ≤ magmaWeight w₂) by omega) with h1 | h2 | ⟨h1, h2⟩
      · rw [(hw3 w₁ h1).1, (hw3 w₁ h1).2, zero_mul, zero_mul, add_zero]
      · rw [(hw3 w₂ h2).1, (hw3 w₂ h2).2, mul_zero, mul_zero, add_zero]
      · rw [hw2 w₁ h1, hw2 w₂ h2, zero_mul, mul_zero, add_zero]

end Witness

end

end AlgebraVariety
