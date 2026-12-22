module

public import PaperLib.RingTheory.SegreSubalgebra.Grading
public import PaperLib.RingTheory.SegreSubalgebra.Presentation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Segre Graded Presentation, Determinantal Quotient, and Affine Chart Equivalences

Let `R` be a commutative ring and let `σ` and `τ` be index types. Equipping the Segre coordinate
subalgebra `MvPolynomial.segreSubalgebra R σ τ` of `MvPolynomial (σ ⊕ τ) R` with its diagonal
bidegree `ℕ`-grading (`MvPolynomial.SegreSubalgebra.gradedAlgebraLeft`, induced by the left weight
`Sum.elim 1 0`), each generator `MvPolynomial.SegreSubalgebra.gen i j` (`X_i Y_j`) is homogeneous
of degree `1`. In this module we construct the surjective Segre graded homomorphism, the induced
closed immersion `Proj (S_{R, σ, τ}) ⟶ Proj R[W_{i, j}]` over `Spec R`, the canonical isomorphism
with `Proj (R[W_{i, j}] ⧸ determinantalIdeal R σ τ (Fin 2))`, the general polynomial
dehomogenization `R[X_a]_{(X_i)} ≃ₐ[R] R[U_a | a ≠ i]`, and the Segre affine chart `R`-algebra
isomorphism `(R[X_a]_{(X_i)} ⊗[R] R[Y_b]_{(Y_j)}) ≃ₐ[R] S_{R, σ, τ\,(X_i Y_j)}`.

## Main declarations

- `AlgebraicGeometry.segreGradedHom`, `AlgebraicGeometry.segreSubalgebraToProj`:
  surjective graded homomorphism lifting `MvPolynomial.segreHom R σ τ` and the induced closed
  immersion `Proj (S_{R, σ, τ}) ⟶ Proj R[W_{i, j}]` over `Spec R`.
- `AlgebraicGeometry.segreDeterminantalHomogeneousIdeal`,
  `AlgebraicGeometry.segreProjIsoQuotientDeterminantal`:
  the `2 × 2` determinantal homogeneous ideal and the canonical isomorphism over
  `Proj R[W_{i, j}]` between `Proj (S_{R, σ, τ})` and
  `Proj (R[W_{i, j}] ⧸ determinantalIdeal R σ τ (Fin 2))`.
- `AlgebraicGeometry.mvPolynomialAwayXAlgEquiv`, `AlgebraicGeometry.segreAwayAlgEquiv`:
  general dehomogenization `R[X_a]_{(X_i)} ≃ₐ[R] R[U_a | a ≠ i]` for arbitrary index types and
  the Segre chart `R`-algebra isomorphism
  `(R[X_a]_{(X_i)} ⊗[R] R[Y_b]_{(Y_j)}) ≃ₐ[R] S_{R, σ, τ\,(X_i Y_j)}`.
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.SegreSubalgebra.gradedAlgebraLeft

local notation3 "segreGrading(" R ", " σ ", " τ ")" =>
  (MvPolynomial.segreSubalgebra R σ τ).grading
    (MvPolynomial.weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))

universe u

namespace AlgebraicGeometry

section GradedSegreHom

section Algebraic

variable (R σ τ : Type*) [CommRing R]

variable {R σ τ} in
/-- Each Segre generator `SegreSubalgebra.gen i j` has degree `1` in the diagonal bidegree
`ℕ`-grading on `MvPolynomial.segreSubalgebra R σ τ`. -/
theorem segreGen_mem_grading_one (i : σ) (j : τ) :
    SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j ∈ segreGrading(R, σ, τ) 1 := by
  rw [Subalgebra.mem_grading_iff, SegreSubalgebra.coe_gen, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_left_segreGen i j

variable {R σ τ} in
/-- Quadratic minor relation `gen i₁ j₁ * gen i₂ j₂ = gen i₁ j₂ * gen i₂ j₁` in
`MvPolynomial.segreSubalgebra R σ τ`. -/
theorem segreGen_mul_swap (i₁ i₂ : σ) (j₁ j₂ : τ) :
    SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i₁ j₁ * SegreSubalgebra.gen i₂ j₂ =
      SegreSubalgebra.gen i₁ j₂ * SegreSubalgebra.gen i₂ j₁ := by
  apply Subtype.ext
  simp only [MulMemClass.coe_mul, SegreSubalgebra.coe_gen, segreGen_def]
  ring

/-- The surjective `ℕ`-graded ring homomorphism from `MvPolynomial (σ × τ) R` (with total-degree
grading) onto `MvPolynomial.segreSubalgebra R σ τ` (with diagonal bidegree grading), sending each
coordinate `X (i, j)` to `SegreSubalgebra.gen i j`. -/
noncomputable def segreGradedHom :
    homogeneousSubmodule (σ × τ) R →+*ᵍ segreGrading(R, σ, τ) where
  toRingHom :=
    ((segreHom R σ τ).codRestrict (segreSubalgebra R σ τ) fun f ↦ by
      rw [← range_segreHom]; exact ⟨f, rfl⟩).toRingHom
  map_mem {d f} hf := by
    rw [Subalgebra.mem_grading_iff, mem_weightedHomogeneousSubmodule]
    change IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) (segreHom R σ τ f) d
    rw [mem_homogeneousSubmodule] at hf
    rw [← f.support_sum_monomial_coeff, map_sum]
    refine IsWeightedHomogeneous.sum _ _ _ fun u hu ↦ ?_
    rw [segreHom_monomial]
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    rw [← degLeft_apply_eq_weight, degLeft_linearCombination_segreExponent,
      Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hu)

/-- Unfolding equation for the underlying ring homomorphism of `segreGradedHom`. -/
theorem segreGradedHom_def :
    (segreGradedHom R σ τ).toRingHom =
      ((segreHom R σ τ).codRestrict (segreSubalgebra R σ τ) fun f ↦ by
        rw [← range_segreHom]; exact ⟨f, rfl⟩).toRingHom := by
  rfl

variable {R σ τ} in
/-- Coercing `segreGradedHom R σ τ f` to `MvPolynomial (σ ⊕ τ) R` recovers `segreHom R σ τ f`. -/
@[simp, grind =]
theorem coe_segreGradedHom_apply (f : MvPolynomial (σ × τ) R) :
    (segreGradedHom R σ τ f : MvPolynomial (σ ⊕ τ) R) = segreHom R σ τ f := by
  rfl

variable {R σ τ} in
/-- `segreGradedHom` maps each variable `X p` to `SegreSubalgebra.gen p.1 p.2`. -/
@[simp, grind =]
theorem segreGradedHom_X (p : σ × τ) :
    segreGradedHom R σ τ (X p) = SegreSubalgebra.gen p.1 p.2 := by
  apply Subtype.ext
  rw [coe_segreGradedHom_apply, segreHom_X, SegreSubalgebra.coe_gen]

variable {R σ τ} in
/-- `segreGradedHom` preserves scalar constants `C r`. -/
@[simp, grind =]
theorem segreGradedHom_C (r : R) :
    segreGradedHom R σ τ (C r) = algebraMap R (segreSubalgebra R σ τ) r := by
  apply Subtype.ext
  rw [coe_segreGradedHom_apply, ← algebraMap_eq, AlgHom.commutes]
  rfl

/-- `segreGradedHom R σ τ` is surjective onto `MvPolynomial.segreSubalgebra R σ τ`. -/
theorem segreGradedHom_surjective : Function.Surjective (segreGradedHom R σ τ) := by
  rintro ⟨a, ha⟩
  rw [← range_segreHom] at ha
  obtain ⟨f, rfl⟩ := ha
  exact ⟨f, rfl⟩

/-- The kernel of `segreGradedHom R σ τ` as a ring homomorphism is the `2 × 2` determinantal ideal
`determinantalIdeal R σ τ (Fin 2)`. -/
theorem ker_segreGradedHom :
    RingHom.ker (segreGradedHom R σ τ).toRingHom = determinantalIdeal R σ τ (Fin 2) := by
  rw [← ker_segreHom_eq_determinantalIdeal]
  ext f
  simp only [RingHom.mem_ker, GradedRingHom.coe_toRingHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, ← Subtype.coe_inj, coe_segreGradedHom_apply, ZeroMemClass.coe_zero]

/-- The `2 × 2` generic determinantal ideal `determinantalIdeal R σ τ (Fin 2)` is homogeneous with
respect to the total-degree grading on `MvPolynomial (σ × τ) R`. -/
theorem isHomogeneous_determinantalIdeal_fin_two :
    (determinantalIdeal R σ τ (Fin 2)).IsHomogeneous (homogeneousSubmodule (σ × τ) R) := by
  rw [determinantalIdeal_eq_span_determinantalMinors]
  refine Ideal.homogeneous_span _ _ ?_
  intro f hf
  obtain ⟨row, col, rfl⟩ := mem_determinantalMinors.mp hf
  refine ⟨2, ?_⟩
  rw [mem_homogeneousSubmodule, Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX]
  exact ((isHomogeneous_X R _).mul (isHomogeneous_X R _)).sub
    ((isHomogeneous_X R _).mul (isHomogeneous_X R _))

/-- The `2 × 2` generic determinantal ideal bundled as a `HomogeneousIdeal` of
`MvPolynomial (σ × τ) R`. -/
@[expose]
noncomputable def segreDeterminantalHomogeneousIdeal :
    HomogeneousIdeal (homogeneousSubmodule (σ × τ) R) :=
  ⟨determinantalIdeal R σ τ (Fin 2), isHomogeneous_determinantalIdeal_fin_two R σ τ⟩

/-- The underlying ideal of `segreDeterminantalHomogeneousIdeal R σ τ` is
`determinantalIdeal R σ τ (Fin 2)`. -/
@[simp, grind =]
theorem toIdeal_segreDeterminantalHomogeneousIdeal :
    (segreDeterminantalHomogeneousIdeal R σ τ).toIdeal = determinantalIdeal R σ τ (Fin 2) := by
  rfl

/-- Unfolding equation for `segreDeterminantalHomogeneousIdeal`. -/
theorem segreDeterminantalHomogeneousIdeal_def :
    segreDeterminantalHomogeneousIdeal R σ τ =
      ⟨determinantalIdeal R σ τ (Fin 2), isHomogeneous_determinantalIdeal_fin_two R σ τ⟩ := by
  rfl

/-- Surjective graded quotient homomorphism from `MvPolynomial (σ × τ) R` onto its `2 × 2`
determinantal quotient `MvPolynomial (σ × τ) R ⧸ determinantalIdeal R σ τ (Fin 2)`. -/
noncomputable def segreDeterminantalQuotientGradedHom :
    homogeneousSubmodule (σ × τ) R →+*ᵍ
      (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading where
  toRingHom := Ideal.Quotient.mk (determinantalIdeal R σ τ (Fin 2))
  map_mem hf := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (determinantalIdeal R σ τ (Fin 2)) hf

/-- Unfolding equation for `segreDeterminantalQuotientGradedHom`. -/
theorem segreDeterminantalQuotientGradedHom_def :
    (segreDeterminantalQuotientGradedHom R σ τ).toRingHom =
      Ideal.Quotient.mk (determinantalIdeal R σ τ (Fin 2)) := by
  rfl

variable {R σ τ} in
/-- `segreDeterminantalQuotientGradedHom` sends `f` to its residue class modulo
`determinantalIdeal R σ τ (Fin 2)`. -/
@[simp, grind =]
theorem segreDeterminantalQuotientGradedHom_apply (f : MvPolynomial (σ × τ) R) :
    segreDeterminantalQuotientGradedHom R σ τ f =
      Ideal.Quotient.mk (determinantalIdeal R σ τ (Fin 2)) f := by
  rfl

/-- `segreDeterminantalQuotientGradedHom R σ τ` is surjective. -/
theorem segreDeterminantalQuotientGradedHom_surjective :
    Function.Surjective (segreDeterminantalQuotientGradedHom R σ τ) :=
  Ideal.Quotient.mk_surjective

/-- Graded ring homomorphism from the `2 × 2` determinantal quotient onto `segreSubalgebra R σ τ`
induced by `SegreSubalgebra.quotientDeterminantalIdealAlgEquiv`. -/
noncomputable def quotientDeterminantalToSegreGradedHom :
    (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading →+*ᵍ segreGrading(R, σ, τ) where
  toRingHom := (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).toRingHom
  map_mem {d x} hx := by
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have heq : SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ
        (Ideal.Quotient.mk (determinantalIdeal R σ τ (Fin 2)) f) = segreGradedHom R σ τ f := by
      apply Subtype.ext
      rw [SegreSubalgebra.coe_quotientDeterminantalIdealAlgEquiv_mk, coe_segreGradedHom_apply]
    change SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ
      (Ideal.Quotient.mk (determinantalIdeal R σ τ (Fin 2)) f) ∈ segreGrading(R, σ, τ) d
    rw [heq]
    exact (segreGradedHom R σ τ).map_mem hf

/-- Inverse graded ring homomorphism from `segreSubalgebra R σ τ` onto the `2 × 2` determinantal
quotient induced by `(SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm`. -/
noncomputable def segreToQuotientDeterminantalGradedHom :
    segreGrading(R, σ, τ) →+*ᵍ (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading where
  toRingHom := (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm.toRingHom
  map_mem {d a} ha := by
    let Q := MvPolynomial (σ × τ) R ⧸ (segreDeterminantalHomogeneousIdeal R σ τ).toIdeal
    set x : Q := (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm a
    have hx : x = (DirectSum.decompose
        (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading x d : Q) :=
      (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).injective <| by
        change quotientDeterminantalToSegreGradedHom R σ τ x =
          quotientDeterminantalToSegreGradedHom R σ τ _
        rw [(quotientDeterminantalToSegreGradedHom R σ τ).map_directSumDecompose]
        have hgx : quotientDeterminantalToSegreGradedHom R σ τ x = a :=
          (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).apply_symm_apply a
        rw [hgx, DirectSum.decompose_of_mem_same _ ha]
    change x ∈ _; rw [hx]; exact SetLike.coe_mem _

private lemma quotientDeterminantalGradedHom_rightInverse :
    Function.RightInverse (segreToQuotientDeterminantalGradedHom R σ τ)
      (quotientDeterminantalToSegreGradedHom R σ τ) :=
  (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).apply_symm_apply

private lemma quotientDeterminantalGradedHom_leftInverse :
    Function.LeftInverse (segreToQuotientDeterminantalGradedHom R σ τ)
      (quotientDeterminantalToSegreGradedHom R σ τ) :=
  (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm_apply_apply

/-- `segreGradedHom` factors through `segreDeterminantalQuotientGradedHom` followed by
`quotientDeterminantalToSegreGradedHom`. -/
theorem quotientDeterminantalToSegreGradedHom_comp :
    (quotientDeterminantalToSegreGradedHom R σ τ).comp
        (segreDeterminantalQuotientGradedHom R σ τ) = segreGradedHom R σ τ :=
  GradedRingHom.ext fun f ↦
    Subtype.ext (SegreSubalgebra.coe_quotientDeterminantalIdealAlgEquiv_mk f)

end Algebraic

section ProjClosedImmersion

variable (R σ τ : Type u) [CommRing R]

/-- The closed-immersion factor `Proj (S_{R, σ, τ}) ⟶ Proj R[W_{i, j}]` induced by the surjective
graded Segre homomorphism `segreGradedHom R σ τ`. -/
noncomputable def segreSubalgebraToProj :
    Proj segreGrading(R, σ, τ) ⟶ Proj (homogeneousSubmodule (σ × τ) R) :=
  Proj.map (segreGradedHom R σ τ)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective (segreGradedHom R σ τ)
      (segreGradedHom_surjective R σ τ))

/-- Unfolding equation for `segreSubalgebraToProj`. -/
theorem segreSubalgebraToProj_def :
    segreSubalgebraToProj R σ τ =
      Proj.map (segreGradedHom R σ τ)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective (segreGradedHom R σ τ)
          (segreGradedHom_surjective R σ τ)) := by
  rfl

/-- `segreSubalgebraToProj R σ τ` is a closed immersion of schemes. -/
instance isClosedImmersion_segreSubalgebraToProj :
    IsClosedImmersion (segreSubalgebraToProj R σ τ) :=
  Proj.isClosedImmersion_map (segreGradedHom R σ τ) _ (segreGradedHom_surjective R σ τ)

/-- `segreSubalgebraToProj R σ τ` commutes with the coefficient structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem segreSubalgebraToProj_toSpecCoeff :
    segreSubalgebraToProj R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ × τ) R) =
      Proj.toSpecCoeff segreGrading(R, σ, τ) := by
  refine Proj.map_toSpecCoeff _ (segreGradedHom R σ τ) _ fun r ↦ Subtype.ext (Subtype.ext ?_)
  change (segreGradedHom R σ τ (algebraMap R (homogeneousSubmodule (σ × τ) R 0) r :
      MvPolynomial (σ × τ) R) : MvPolynomial (σ ⊕ τ) R) =
    ((algebraMap R (segreGrading(R, σ, τ) 0) r : segreSubalgebra R σ τ) : MvPolynomial (σ ⊕ τ) R)
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap,
    coe_segreGradedHom_apply, AlgHom.commutes]
  rfl

/-- Preimage of a basic open `D₊(f)` under `segreSubalgebraToProj R σ τ` is
`D₊(segreGradedHom R σ τ f)`. -/
@[simp]
theorem segreSubalgebraToProj_preimage_basicOpen (f : MvPolynomial (σ × τ) R) :
    segreSubalgebraToProj R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (σ × τ) R) f =
      Proj.basicOpen segreGrading(R, σ, τ) (segreGradedHom R σ τ f) := by
  rw [segreSubalgebraToProj_def, Proj.map_preimage_basicOpen]

/-- Preimage of a coordinate basic open `D₊(X p)` under `segreSubalgebraToProj R σ τ` is
`D₊(SegreSubalgebra.gen p.1 p.2)`. -/
theorem segreSubalgebraToProj_preimage_basicOpen_X (p : σ × τ) :
    segreSubalgebraToProj R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (σ × τ) R) (X p) =
      Proj.basicOpen segreGrading(R, σ, τ) (SegreSubalgebra.gen p.1 p.2) := by
  rw [segreSubalgebraToProj_preimage_basicOpen, segreGradedHom_X]

/-- Canonical scheme isomorphism between `Proj (S_{R, σ, τ})` and the projective spectrum of the
`2 × 2` determinantal quotient `MvPolynomial (σ × τ) R ⧸ determinantalIdeal R σ τ (Fin 2)`. -/
noncomputable def segreProjIsoQuotientDeterminantal :
    Proj segreGrading(R, σ, τ) ≅
      Proj (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading :=
  Proj.mapIso (quotientDeterminantalToSegreGradedHom R σ τ)
    (segreToQuotientDeterminantalGradedHom R σ τ)
    (quotientDeterminantalGradedHom_rightInverse R σ τ)
    (quotientDeterminantalGradedHom_leftInverse R σ τ)

/-- `segreProjIsoQuotientDeterminantal` commutes with the closed immersions into
`Proj (MvPolynomial.homogeneousSubmodule (σ × τ) R)`. -/
@[reassoc (attr := simp)]
theorem segreProjIsoQuotientDeterminantal_hom_map :
    (segreProjIsoQuotientDeterminantal R σ τ).hom ≫
        Proj.map (segreDeterminantalQuotientGradedHom R σ τ)
          (HomogeneousIdeal.irrelevant_le_map_of_surjective _
            (segreDeterminantalQuotientGradedHom_surjective R σ τ)) =
      segreSubalgebraToProj R σ τ := by
  rw [segreProjIsoQuotientDeterminantal, Proj.mapIso_hom, ← Proj.map_comp,
    segreSubalgebraToProj_def]
  exact Proj.map_congr (quotientDeterminantalToSegreGradedHom_comp R σ τ) _ _

/-- Inverse compatibility of `segreProjIsoQuotientDeterminantal` over
`Proj (MvPolynomial.homogeneousSubmodule (σ × τ) R)`. -/
@[reassoc (attr := simp)]
theorem segreProjIsoQuotientDeterminantal_inv_segreSubalgebraToProj :
    (segreProjIsoQuotientDeterminantal R σ τ).inv ≫ segreSubalgebraToProj R σ τ =
      Proj.map (segreDeterminantalQuotientGradedHom R σ τ)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (segreDeterminantalQuotientGradedHom_surjective R σ τ)) := by
  rw [← segreProjIsoQuotientDeterminantal_hom_map, Iso.inv_hom_id_assoc]

/-- `segreProjIsoQuotientDeterminantal` commutes with the coefficient structure morphisms to
`Spec R`. -/
@[reassoc (attr := simp)]
theorem segreProjIsoQuotientDeterminantal_hom_toSpecCoeff :
    (segreProjIsoQuotientDeterminantal R σ τ).hom ≫
        Proj.toSpecCoeff (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading =
      Proj.toSpecCoeff segreGrading(R, σ, τ) := by
  rw [segreProjIsoQuotientDeterminantal, Proj.mapIso_hom]
  refine Proj.map_toSpecCoeff _ (quotientDeterminantalToSegreGradedHom R σ τ) _ fun r ↦
    Subtype.ext ?_
  have h1 := SetLike.GradeZero.coe_algebraMap
    (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading r
  have h2 := SetLike.GradeZero.coe_algebraMap segreGrading(R, σ, τ) r
  change quotientDeterminantalToSegreGradedHom R σ τ
      ((algebraMap R ((segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading 0) r :
        (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading 0) :
        MvPolynomial (σ × τ) R ⧸ (segreDeterminantalHomogeneousIdeal R σ τ).toIdeal) =
    ((algebraMap R (segreGrading(R, σ, τ) 0) r : segreGrading(R, σ, τ) 0) :
      segreSubalgebra R σ τ)
  rw [h1, h2]
  exact (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).commutes r

end ProjClosedImmersion

end GradedSegreHom

section SegreAffineCharts

/-- Each variable `X i` belongs to the degree-`1` homogeneous submodule of `MvPolynomial σ R`. -/
theorem mvX_mem_homogeneousSubmodule_one (R : Type*) [CommSemiring R] {σ : Type*} (i : σ) :
    X i ∈ homogeneousSubmodule σ R 1 :=
  (mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X R i)

section Dehomogenization

variable (R σ : Type*) [CommRing R] (i : σ)

private noncomputable def dehomogenizeVar :
    MvPolynomial σ R →ₐ[R] MvPolynomial {a : σ // a ≠ i} R :=
  aeval fun a ↦ by classical exact if h : a = i then 1 else X ⟨a, h⟩

private lemma dehomogenizeVar_X_self : dehomogenizeVar R σ i (X i) = 1 := by
  rw [dehomogenizeVar, aeval_X]
  simp

private lemma dehomogenizeVar_X_of_ne {a : σ} (ha : a ≠ i) :
    dehomogenizeVar R σ i (X a) = X ⟨a, ha⟩ := by
  rw [dehomogenizeVar, aeval_X]
  simp [ha]

private lemma isUnit_dehomogenizeVar_X_self :
    IsUnit ((dehomogenizeVar R σ i).toRingHom (X i)) := by
  change IsUnit (dehomogenizeVar R σ i (X i))
  rw [dehomogenizeVar_X_self]
  exact isUnit_one

private noncomputable def awayXToMvPolynomialAlgHom :
    Away (homogeneousSubmodule σ R) (X i) →ₐ[R] MvPolynomial {a : σ // a ≠ i} R where
  toRingHom := Away.lift (homogeneousSubmodule σ R) (dehomogenizeVar R σ i).toRingHom
    (isUnit_dehomogenizeVar_X_self R σ i)
  commutes' r := by
    refine (Away.lift_algebraMap _ _
      (algebraMap R (homogeneousSubmodule σ R 0) r)).trans ?_
    rw [SetLike.GradeZero.coe_algebraMap]
    exact (dehomogenizeVar R σ i).commutes r

private lemma awayXToMvPolynomialAlgHom_mk {k : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ homogeneousSubmodule σ R (k • 1)) :
    awayXToMvPolynomialAlgHom R σ i
        (Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) k P hP) =
      dehomogenizeVar R σ i P := by
  have hu : (isUnit_dehomogenizeVar_X_self R σ i).unit = 1 :=
    Units.ext (dehomogenizeVar_X_self R σ i)
  change Away.lift (homogeneousSubmodule σ R) (dehomogenizeVar R σ i).toRingHom
    (isUnit_dehomogenizeVar_X_self R σ i)
    (Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) k P hP) = _
  rw [Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]
  rfl

private noncomputable def awayXCoord (a : σ) : Away (homogeneousSubmodule σ R) (X i) :=
  Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) 1 (X a)
    (by simpa using mvX_mem_homogeneousSubmodule_one R a)

private lemma awayXCoord_self : awayXCoord R σ i i = 1 := by
  apply val_injective
  rw [awayXCoord, Away.val_mk, val_one, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp

private noncomputable def mvPolynomialToAwayXAlgHom :
    MvPolynomial {a : σ // a ≠ i} R →ₐ[R] Away (homogeneousSubmodule σ R) (X i) :=
  aeval fun a ↦ awayXCoord R σ i a.val

private lemma mvPolynomialToAwayX_comp_dehomogenizeVar :
    (mvPolynomialToAwayXAlgHom R σ i).comp (dehomogenizeVar R σ i) =
      aeval (awayXCoord R σ i) := by
  refine algHom_ext fun a ↦ ?_
  rw [AlgHom.comp_apply, aeval_X]
  by_cases ha : a = i
  · subst ha
    rw [dehomogenizeVar_X_self, map_one, awayXCoord_self]
  · rw [dehomogenizeVar_X_of_ne R σ i ha, mvPolynomialToAwayXAlgHom, aeval_X]

private lemma aeval_awayXCoord_eq_mk :
    ∀ {k : ℕ} {P : MvPolynomial σ R} (hP : P ∈ homogeneousSubmodule σ R k),
      aeval (awayXCoord R σ i) P =
        Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) k P
          (by simpa using hP) := by
  intro k P hP
  have hi := mvX_mem_homogeneousSubmodule_one R i
  have hPk : P ∈ (homogeneousSubmodule σ R 1) ^ k := by
    rwa [homogeneousSubmodule_one_pow]
  induction hPk using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have hCr : aeval (awayXCoord R σ i) (algebraMap R (MvPolynomial σ R) r) =
        algebraMap R (Away (homogeneousSubmodule σ R) (X i)) r := AlgHom.commutes _ r
    rw [hCr]
    apply val_injective
    rw [val_algebraMap, Away.val_mk,
      IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Localization.Away (X i)),
      ← Localization.mk_one_eq_algebraMap]
    exact congrArg₂ Localization.mk rfl (Subtype.ext (pow_zero _).symm)
  | add x y m hx hy ihx ihy =>
    have hx' : x ∈ homogeneousSubmodule σ R m := by rwa [← homogeneousSubmodule_one_pow]
    have hy' : y ∈ homogeneousSubmodule σ R m := by rwa [← homogeneousSubmodule_one_pow]
    rw [map_add, ihx hx', ihy hy']
    apply val_injective
    rw [val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk_self]
  | mem_mul c hc m x hx ih =>
    have hx' : x ∈ homogeneousSubmodule σ R m := by rwa [← homogeneousSubmodule_one_pow]
    have hc' : c ∈ homogeneousSubmodule σ R (1 • 1) := by simpa using hc
    have hc_eq : aeval (awayXCoord R σ i) c = Away.mk (homogeneousSubmodule σ R) hi 1 c hc' := by
      have hc_span : c ∈ Submodule.span R (Set.range (X : σ → MvPolynomial σ R)) := by
        rwa [← homogeneousSubmodule_one_eq_span_X]
      have hmem1 : ∀ {z : MvPolynomial σ R},
          z ∈ Submodule.span R (Set.range (X : σ → MvPolynomial σ R)) →
          z ∈ homogeneousSubmodule σ R (1 • 1) := by
        rw [← homogeneousSubmodule_one_eq_span_X, smul_eq_mul, mul_one]; exact id
      refine Submodule.span_induction (p := fun z hz ↦
        aeval (awayXCoord R σ i) z = Away.mk (homogeneousSubmodule σ R) hi 1 z (hmem1 hz))
        ?_ ?_ ?_ ?_ hc_span
      · rintro _ ⟨a, rfl⟩
        exact aeval_X (awayXCoord R σ i) a
      · rw [map_zero]
        apply val_injective
        rw [val_zero, Away.val_mk, Localization.mk_zero]
      · intro u v hu hv ihu ihv
        rw [map_add, ihu, ihv]
        apply val_injective
        rw [val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk_self]
      · intro r u hu ihu
        rw [map_smul, ihu]
        apply val_injective
        rw [val_smul, Away.val_mk, Away.val_mk, Localization.smul_mk]
    rw [map_mul, hc_eq, ih hx']
    apply val_injective
    rw [val_mul, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul]
    congr 1
    exact Subtype.ext (by simp [pow_succ'])

private lemma awayXToMvPolynomial_comp_mvPolynomialToAwayX :
    (awayXToMvPolynomialAlgHom R σ i).comp (mvPolynomialToAwayXAlgHom R σ i) = AlgHom.id R _ := by
  refine algHom_ext fun a ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, mvPolynomialToAwayXAlgHom, aeval_X, awayXCoord,
    awayXToMvPolynomialAlgHom_mk, dehomogenizeVar_X_of_ne R σ i a.property]

private lemma mvPolynomialToAwayX_comp_awayXToMvPolynomial :
    (mvPolynomialToAwayXAlgHom R σ i).comp (awayXToMvPolynomialAlgHom R σ i) = AlgHom.id R _ := by
  ext z
  obtain ⟨k, P, hP, rfl⟩ :=
    Away.mk_surjective (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) z
  have hPk : P ∈ homogeneousSubmodule σ R k := by simpa using hP
  rw [AlgHom.comp_apply, AlgHom.id_apply, awayXToMvPolynomialAlgHom_mk,
    ← AlgHom.comp_apply, mvPolynomialToAwayX_comp_dehomogenizeVar, aeval_awayXCoord_eq_mk R σ i hPk]

/-- General dehomogenization `R`-algebra isomorphism identifying the degree-zero homogeneous
localization `Away (homogeneousSubmodule σ R) (X i)` with the polynomial algebra
`MvPolynomial {a : σ // a ≠ i} R` in the remaining variables, with no finiteness or decidability
hypotheses on `σ`. -/
noncomputable def mvPolynomialAwayXAlgEquiv :
    Away (homogeneousSubmodule σ R) (X i) ≃ₐ[R] MvPolynomial {a : σ // a ≠ i} R :=
  AlgEquiv.ofAlgHom (awayXToMvPolynomialAlgHom R σ i) (mvPolynomialToAwayXAlgHom R σ i)
    (awayXToMvPolynomial_comp_mvPolynomialToAwayX R σ i)
    (mvPolynomialToAwayX_comp_awayXToMvPolynomial R σ i)

/-- Evaluation formula for `mvPolynomialAwayXAlgEquiv` on homogeneous fractions `P / X_i^k`. -/
theorem mvPolynomialAwayXAlgEquiv_mk {k : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ homogeneousSubmodule σ R (k • 1)) :
    mvPolynomialAwayXAlgEquiv R σ i
        (Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) k P hP) =
      aeval (fun a : σ ↦ by classical exact if h : a = i then 1 else X ⟨a, h⟩) P :=
  awayXToMvPolynomialAlgHom_mk R σ i hP

/-- For `a ≠ i`, `mvPolynomialAwayXAlgEquiv R σ i` sends `X a / X i` to `X ⟨a, ha⟩`. -/
@[simp, grind =]
theorem mvPolynomialAwayXAlgEquiv_X_of_ne {a : σ} (ha : a ≠ i) :
    mvPolynomialAwayXAlgEquiv R σ i
        (Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) 1 (X a)
          (by simpa using mvX_mem_homogeneousSubmodule_one R a)) =
      X ⟨a, ha⟩ := by
  change awayXToMvPolynomialAlgHom R σ i _ = _
  rw [awayXToMvPolynomialAlgHom_mk, dehomogenizeVar_X_of_ne R σ i ha]

/-- The inverse of `mvPolynomialAwayXAlgEquiv R σ i` sends `X a` to `X a.1 / X i`. -/
@[simp, grind =]
theorem mvPolynomialAwayXAlgEquiv_symm_X (a : {a : σ // a ≠ i}) :
    (mvPolynomialAwayXAlgEquiv R σ i).symm (X a) =
      Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) 1 (X a.val)
        (by simpa using mvX_mem_homogeneousSubmodule_one R a.val) := by
  change mvPolynomialToAwayXAlgHom R σ i (X a) = _
  rw [mvPolynomialToAwayXAlgHom, aeval_X, awayXCoord]

end Dehomogenization

section SegreChartEquiv

variable (R σ τ : Type*) [CommRing R] (i : σ) (j : τ)

private noncomputable def segreDehomogEval :
    MvPolynomial (σ ⊕ τ) R →ₐ[R] MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R :=
  aeval fun s ↦ by
    classical
    exact match s with
      | Sum.inl a => if h : a = i then 1 else X (Sum.inl ⟨a, h⟩)
      | Sum.inr b => if h : b = j then 1 else X (Sum.inr ⟨b, h⟩)

private lemma segreDehomogEval_X_inl_self :
    segreDehomogEval R σ τ i j (X (Sum.inl i)) = 1 := by
  rw [segreDehomogEval, aeval_X]
  simp

private lemma segreDehomogEval_X_inl_of_ne {a : σ} (ha : a ≠ i) :
    segreDehomogEval R σ τ i j (X (Sum.inl a)) = X (Sum.inl ⟨a, ha⟩) := by
  rw [segreDehomogEval, aeval_X]
  simp [ha]

private lemma segreDehomogEval_X_inr_self :
    segreDehomogEval R σ τ i j (X (Sum.inr j)) = 1 := by
  rw [segreDehomogEval, aeval_X]
  simp

private lemma segreDehomogEval_X_inr_of_ne {b : τ} (hb : b ≠ j) :
    segreDehomogEval R σ τ i j (X (Sum.inr b)) = X (Sum.inr ⟨b, hb⟩) := by
  rw [segreDehomogEval, aeval_X]
  simp [hb]

private lemma segreDehomogEval_comp_rename_inl :
    (segreDehomogEval R σ τ i j).comp (rename Sum.inl) =
      (rename Sum.inl).comp (dehomogenizeVar R σ i) := by
  refine algHom_ext fun a ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
  by_cases ha : a = i
  · subst ha
    rw [segreDehomogEval_X_inl_self, dehomogenizeVar_X_self, map_one]
  · rw [segreDehomogEval_X_inl_of_ne R σ τ i j ha, dehomogenizeVar_X_of_ne R σ i ha, rename_X]

private lemma segreDehomogEval_comp_rename_inr :
    (segreDehomogEval R σ τ i j).comp (rename Sum.inr) =
      (rename Sum.inr).comp (dehomogenizeVar R τ j) := by
  refine algHom_ext fun b ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
  by_cases hb : b = j
  · subst hb
    rw [segreDehomogEval_X_inr_self, dehomogenizeVar_X_self, map_one]
  · rw [segreDehomogEval_X_inr_of_ne R σ τ i j hb, dehomogenizeVar_X_of_ne R τ j hb, rename_X]

private noncomputable def polyAwayCoordToSumAlgHom :
    Away (homogeneousSubmodule (σ × τ) R) (X (i, j)) →ₐ[R]
      MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R :=
  let φ : MvPolynomial (σ × τ) R →ₐ[R] MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R :=
    (segreDehomogEval R σ τ i j).comp (segreHom R σ τ)
  have hu : IsUnit (φ.toRingHom (X (i, j))) := by
    change IsUnit (segreDehomogEval R σ τ i j (segreHom R σ τ (X (i, j))))
    rw [segreHom_X, segreGen_def, map_mul, segreDehomogEval_X_inl_self,
      segreDehomogEval_X_inr_self, mul_one]
    exact isUnit_one
  { toRingHom := Away.lift (homogeneousSubmodule (σ × τ) R) φ.toRingHom hu
    commutes' r := by
      refine (Away.lift_algebraMap _ _
        (algebraMap R (homogeneousSubmodule (σ × τ) R 0) r)).trans ?_
      rw [SetLike.GradeZero.coe_algebraMap]
      exact φ.commutes r }

private lemma polyAwayCoordToSumAlgHom_mk {k : ℕ} {F : MvPolynomial (σ × τ) R}
    (hF : F ∈ homogeneousSubmodule (σ × τ) R (k • 1)) :
    polyAwayCoordToSumAlgHom R σ τ i j
        (Away.mk (homogeneousSubmodule (σ × τ) R) (mvX_mem_homogeneousSubmodule_one R (i, j))
          k F hF) =
      segreDehomogEval R σ τ i j (segreHom R σ τ F) := by
  let φ : MvPolynomial (σ × τ) R →ₐ[R] MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R :=
    (segreDehomogEval R σ τ i j).comp (segreHom R σ τ)
  have h1 : φ.toRingHom (X (i, j)) = 1 := by
    change segreDehomogEval R σ τ i j (segreHom R σ τ (X (i, j))) = 1
    rw [segreHom_X, segreGen_def, map_mul, segreDehomogEval_X_inl_self,
      segreDehomogEval_X_inr_self, mul_one]
  have hu : IsUnit (φ.toRingHom (X (i, j))) := h1 ▸ isUnit_one
  have hu1 : hu.unit = 1 := Units.ext h1
  change Away.lift (homogeneousSubmodule (σ × τ) R) φ.toRingHom hu _ = _
  rw [Away.lift_mk, hu1, one_pow, inv_one, Units.val_one, mul_one]
  rfl

private noncomputable def segreSubalgebraDehomogAlgHom :
    segreSubalgebra R σ τ →ₐ[R] MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R :=
  (segreDehomogEval R σ τ i j).comp (segreSubalgebra R σ τ).val

private lemma segreSubalgebraDehomog_gen_self :
    segreSubalgebraDehomogAlgHom R σ τ i j (SegreSubalgebra.gen i j) = 1 := by
  change segreDehomogEval R σ τ i j (SegreSubalgebra.gen (R := R) i j : MvPolynomial (σ ⊕ τ) R) = 1
  rw [SegreSubalgebra.coe_gen, segreGen_def, map_mul, segreDehomogEval_X_inl_self,
    segreDehomogEval_X_inr_self, mul_one]

private lemma isUnit_segreSubalgebraDehomog_gen_self :
    IsUnit ((segreSubalgebraDehomogAlgHom R σ τ i j).toRingHom (SegreSubalgebra.gen i j)) := by
  change IsUnit (segreSubalgebraDehomogAlgHom R σ τ i j (SegreSubalgebra.gen i j))
  rw [segreSubalgebraDehomog_gen_self]
  exact isUnit_one

private noncomputable def segreAwayToSumRingHom :
    Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) →+*
      MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R :=
  Away.lift segreGrading(R, σ, τ)
    (segreSubalgebraDehomogAlgHom R σ τ i j).toRingHom
    (isUnit_segreSubalgebraDehomog_gen_self R σ τ i j)

private lemma segreAwayToSumRingHom_mk {k : ℕ} {Q : segreSubalgebra R σ τ}
    (hQ : Q ∈ segreGrading(R, σ, τ) (k • 1)) :
    segreAwayToSumRingHom R σ τ i j
        (Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) k Q hQ) =
      segreDehomogEval R σ τ i j Q.val := by
  have hu : (isUnit_segreSubalgebraDehomog_gen_self R σ τ i j).unit = 1 :=
    Units.ext (segreSubalgebraDehomog_gen_self R σ τ i j)
  rw [segreAwayToSumRingHom, Away.lift_mk, hu, one_pow, inv_one, Units.val_one, mul_one]
  rfl

private lemma segreAwayToSumRingHom_algebraMap (r : R) :
    segreAwayToSumRingHom R σ τ i j
        ((HomogeneousLocalization.algebra segreGrading(R, σ, τ)
          (Submonoid.powers (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j))).algebraMap r) =
      algebraMap R (MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R) r := by
  refine (Away.lift_algebraMap (𝒜 := segreGrading(R, σ, τ))
    (segreSubalgebraDehomogAlgHom R σ τ i j).toRingHom
    (isUnit_segreSubalgebraDehomog_gen_self R σ τ i j)
    (algebraMap R (segreGrading(R, σ, τ) 0) r)).trans ?_
  rw [SetLike.GradeZero.coe_algebraMap]
  exact (segreSubalgebraDehomogAlgHom R σ τ i j).commutes r

private noncomputable def polyAwayCoord (a : σ) (b : τ) :
    Away (homogeneousSubmodule (σ × τ) R) (X (i, j)) :=
  Away.mk (homogeneousSubmodule (σ × τ) R) (mvX_mem_homogeneousSubmodule_one R (i, j)) 1 (X (a, b))
    (by simpa using mvX_mem_homogeneousSubmodule_one R (a, b))

private noncomputable def sumToPolyAwayAlgHom :
    MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R →ₐ[R]
      Away (homogeneousSubmodule (σ × τ) R) (X (i, j)) :=
  aeval (Sum.elim (fun a ↦ polyAwayCoord R σ τ i j a.val j)
      (fun b ↦ polyAwayCoord R σ τ i j i b.val))

private noncomputable def polyToSegreAwayRingHom :
    Away (homogeneousSubmodule (σ × τ) R) (X (i, j)) →+*
      Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
  HomogeneousLocalization.map (segreGradedHom R σ τ) (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by rw [map_pow, segreGradedHom_X]⟩)

private lemma polyToSegreAwayRingHom_mk {k : ℕ} {F : MvPolynomial (σ × τ) R}
    (hF : F ∈ homogeneousSubmodule (σ × τ) R (k • 1)) :
    polyToSegreAwayRingHom R σ τ i j
        (Away.mk (homogeneousSubmodule (σ × τ) R) (mvX_mem_homogeneousSubmodule_one R (i, j))
          k F hF) =
      Away.mk segreGrading(R, σ, τ)
        (segreGen_mem_grading_one (R := R) (σ := σ) (τ := τ) i j) k
        (segreGradedHom R σ τ F) ((segreGradedHom R σ τ).map_mem hF) := by
  apply val_injective
  change (HomogeneousLocalization.map (segreGradedHom R σ τ) _
      (HomogeneousLocalization.mk _)).val = _
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
  refine congrArg₂ Localization.mk rfl (Subtype.ext ?_)
  change segreGradedHom R σ τ (X (i, j) ^ k) = SegreSubalgebra.gen i j ^ k
  rw [map_pow, segreGradedHom_X]

private noncomputable def sumToSegreAwayRingHom :
    MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R →+*
      Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
  (polyToSegreAwayRingHom R σ τ i j).comp (sumToPolyAwayAlgHom R σ τ i j).toRingHom

/-- Ratio `(X_a Y_b) / (X_i Y_j)` in the degree-zero homogeneous localization of
`segreSubalgebra R σ τ` away from `SegreSubalgebra.gen i j`. -/
noncomputable def segreGenOver (a : σ) (b : τ) :
    Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
  Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) 1 (SegreSubalgebra.gen a b)
    (by simpa using segreGen_mem_grading_one a b)

/-- Unfolding equation for `segreGenOver`. -/
theorem segreGenOver_def (a : σ) (b : τ) :
    segreGenOver R σ τ i j a b =
      Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) 1 (SegreSubalgebra.gen a b)
        (by simpa using segreGen_mem_grading_one a b) := by
  rfl

/-- At `(a, b) = (i, j)`, the Segre coordinate ratio `segreGenOver R σ τ i j i j` equals `1`. -/
@[simp]
theorem segreGenOver_self : segreGenOver R σ τ i j i j = 1 := by
  apply val_injective
  rw [segreGenOver, Away.val_mk, val_one, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp

private lemma segreGenOver_eq_mul (a : σ) (b : τ) :
    segreGenOver R σ τ i j a b = segreGenOver R σ τ i j a j * segreGenOver R σ τ i j i b := by
  apply val_injective
  rw [segreGenOver, segreGenOver, segreGenOver, val_mul, Away.val_mk, Away.val_mk, Away.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp only [Submonoid.coe_mul, pow_one]
  calc
    (SegreSubalgebra.gen (R := R) i j * SegreSubalgebra.gen i j) * SegreSubalgebra.gen a b
      = SegreSubalgebra.gen i j * (SegreSubalgebra.gen a b * SegreSubalgebra.gen i j) := by ring
    _ = SegreSubalgebra.gen i j * (SegreSubalgebra.gen a j * SegreSubalgebra.gen i b) := by
        rw [segreGen_mul_swap a i b j]

private lemma polyToSegreAwayRingHom_polyAwayCoord (a : σ) (b : τ) :
    polyToSegreAwayRingHom R σ τ i j (polyAwayCoord R σ τ i j a b) =
      segreGenOver R σ τ i j a b := by
  rw [polyAwayCoord, polyToSegreAwayRingHom_mk, segreGenOver]
  apply val_injective
  rw [Away.val_mk, Away.val_mk]
  exact congrArg₂ Localization.mk (segreGradedHom_X (a, b)) rfl

private lemma polyToSegreAwayRingHom_surjective :
    Function.Surjective (polyToSegreAwayRingHom R σ τ i j) := by
  intro z
  obtain ⟨k, b, hb, rfl⟩ :=
    Away.mk_surjective segreGrading(R, σ, τ)
      (segreGen_mem_grading_one (R := R) (σ := σ) (τ := τ) i j) z
  obtain ⟨F, hF⟩ := segreGradedHom_surjective R σ τ b
  let Fk : MvPolynomial (σ × τ) R :=
    (DirectSum.decompose (homogeneousSubmodule (σ × τ) R) F (k • 1) : _)
  have hFk : Fk ∈ homogeneousSubmodule (σ × τ) R (k • 1) := SetLike.coe_mem _
  refine ⟨Away.mk (homogeneousSubmodule (σ × τ) R)
    (mvX_mem_homogeneousSubmodule_one R (i, j)) k Fk hFk, ?_⟩
  rw [polyToSegreAwayRingHom_mk]
  apply val_injective
  rw [Away.val_mk, Away.val_mk]
  refine congrArg₂ Localization.mk ?_ rfl
  change segreGradedHom R σ τ
    (DirectSum.decompose (homogeneousSubmodule (σ × τ) R) F (k • 1)) = b
  rw [GradedRingHom.map_directSumDecompose, hF,
    DirectSum.decompose_of_mem_same segreGrading(R, σ, τ) hb]

private lemma segreAwayToSum_comp_polyToSegreAwayRingHom :
    (segreAwayToSumRingHom R σ τ i j).comp (polyToSegreAwayRingHom R σ τ i j) =
      (polyAwayCoordToSumAlgHom R σ τ i j).toRingHom := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨k, F, hF, rfl⟩ :=
    Away.mk_surjective (homogeneousSubmodule (σ × τ) R)
      (mvX_mem_homogeneousSubmodule_one R (i, j)) z
  rw [RingHom.comp_apply, polyToSegreAwayRingHom_mk, segreAwayToSumRingHom_mk]
  exact (polyAwayCoordToSumAlgHom_mk R σ τ i j hF).symm

private lemma segreAwayToSum_comp_sumToSegreAwayRingHom :
    (segreAwayToSumRingHom R σ τ i j).comp (sumToSegreAwayRingHom R σ τ i j) = RingHom.id _ := by
  have hcomp :
      (segreAwayToSumRingHom R σ τ i j).comp (sumToSegreAwayRingHom R σ τ i j) =
        ((polyAwayCoordToSumAlgHom R σ τ i j).comp (sumToPolyAwayAlgHom R σ τ i j)).toRingHom := by
    rw [sumToSegreAwayRingHom, ← RingHom.comp_assoc, segreAwayToSum_comp_polyToSegreAwayRingHom]
    rfl
  rw [hcomp]
  suffices h : (polyAwayCoordToSumAlgHom R σ τ i j).comp (sumToPolyAwayAlgHom R σ τ i j) =
      AlgHom.id R _ by
    exact congrArg AlgHom.toRingHom h
  refine algHom_ext ?_
  rintro (a | b)
  · rw [AlgHom.comp_apply, AlgHom.id_apply, sumToPolyAwayAlgHom, aeval_X, Sum.elim_inl,
      polyAwayCoord, polyAwayCoordToSumAlgHom_mk, segreHom_X, segreGen_def, map_mul,
      segreDehomogEval_X_inl_of_ne R σ τ i j a.property, segreDehomogEval_X_inr_self, mul_one]
  · rw [AlgHom.comp_apply, AlgHom.id_apply, sumToPolyAwayAlgHom, aeval_X, Sum.elim_inr,
      polyAwayCoord, polyAwayCoordToSumAlgHom_mk, segreHom_X, segreGen_def, map_mul,
      segreDehomogEval_X_inl_self, segreDehomogEval_X_inr_of_ne R σ τ i j b.property, one_mul]

private lemma polyToSegreAwayRingHom_sumToPoly_dehomog_X (p : σ × τ) :
    polyToSegreAwayRingHom R σ τ i j
        (sumToPolyAwayAlgHom R σ τ i j
          (segreDehomogEval R σ τ i j (segreHom R σ τ (X p)))) =
      polyToSegreAwayRingHom R σ τ i j (polyAwayCoord R σ τ i j p.1 p.2) := by
  rcases p with ⟨a, b⟩
  rw [segreHom_X, segreGen_def, map_mul, map_mul, map_mul, polyToSegreAwayRingHom_polyAwayCoord,
    segreGenOver_eq_mul]
  congr 1
  · by_cases ha : a = i
    · rw [ha, segreDehomogEval_X_inl_self, map_one, map_one, segreGenOver_self]
    · rw [segreDehomogEval_X_inl_of_ne R σ τ i j ha, sumToPolyAwayAlgHom, aeval_X, Sum.elim_inl,
        polyToSegreAwayRingHom_polyAwayCoord]
  · by_cases hb : b = j
    · rw [hb, segreDehomogEval_X_inr_self, map_one, map_one, segreGenOver_self]
    · rw [segreDehomogEval_X_inr_of_ne R σ τ i j hb, sumToPolyAwayAlgHom, aeval_X, Sum.elim_inr,
        polyToSegreAwayRingHom_polyAwayCoord]

private lemma sumToSegreAway_comp_polyAwayCoordToSumRingHom :
    (sumToSegreAwayRingHom R σ τ i j).comp (polyAwayCoordToSumAlgHom R σ τ i j).toRingHom =
      polyToSegreAwayRingHom R σ τ i j := by
  refine RingHom.ext fun w ↦ ?_
  obtain ⟨k, F, hF, rfl⟩ :=
    Away.mk_surjective (homogeneousSubmodule (σ × τ) R)
      (mvX_mem_homogeneousSubmodule_one R (i, j)) w
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    polyAwayCoordToSumAlgHom_mk, sumToSegreAwayRingHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hFk : F ∈ homogeneousSubmodule (σ × τ) R k := by simpa using hF
  have haeval : sumToPolyAwayAlgHom R σ τ i j (segreDehomogEval R σ τ i j (segreHom R σ τ F)) =
      aeval (fun p : σ × τ ↦
        sumToPolyAwayAlgHom R σ τ i j (segreDehomogEval R σ τ i j (segreGen p.1 p.2))) F := by
    have hc : ((sumToPolyAwayAlgHom R σ τ i j).comp
        ((segreDehomogEval R σ τ i j).comp (segreHom R σ τ))) =
        aeval (fun p : σ × τ ↦
          sumToPolyAwayAlgHom R σ τ i j (segreDehomogEval R σ τ i j (segreGen p.1 p.2))) := by
      refine algHom_ext fun p ↦ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, segreHom_X, aeval_X]
    exact AlgHom.congr_fun hc F
  rw [haeval]
  let g₁ : MvPolynomial (σ × τ) R →ₐ[R] Away (homogeneousSubmodule (σ × τ) R) (X (i, j)) :=
    aeval (fun p : σ × τ ↦
      sumToPolyAwayAlgHom R σ τ i j (segreDehomogEval R σ τ i j (segreGen p.1 p.2)))
  let g₂ : MvPolynomial (σ × τ) R →ₐ[R] Away (homogeneousSubmodule (σ × τ) R) (X (i, j)) :=
    aeval (fun p : σ × τ ↦ polyAwayCoord R σ τ i j p.1 p.2)
  have hmap : polyToSegreAwayRingHom R σ τ i j (g₁ F) =
      polyToSegreAwayRingHom R σ τ i j (g₂ F) := by
    have hc : (polyToSegreAwayRingHom R σ τ i j).comp g₁.toRingHom =
        (polyToSegreAwayRingHom R σ τ i j).comp g₂.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun p ↦ ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← algebraMap_eq, AlgHom.commutes]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, g₁, g₂,
          aeval_X, ← segreHom_X]
        exact polyToSegreAwayRingHom_sumToPoly_dehomog_X R σ τ i j p
    exact RingHom.congr_fun hc F
  change polyToSegreAwayRingHom R σ τ i j (g₁ F) = _
  rw [hmap]
  dsimp only [g₂]
  have hcoord : (fun p : σ × τ ↦ polyAwayCoord R σ τ i j p.1 p.2) =
      awayXCoord R (σ × τ) (i, j) := by
    ext ⟨a, b⟩
    rfl
  rw [hcoord, aeval_awayXCoord_eq_mk R (σ × τ) (i, j) hFk]

private lemma sumToSegreAway_comp_segreAwayToSumRingHom :
    (sumToSegreAwayRingHom R σ τ i j).comp (segreAwayToSumRingHom R σ τ i j) = RingHom.id _ := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨w, rfl⟩ := polyToSegreAwayRingHom_surjective R σ τ i j z
  rw [RingHom.comp_apply, ← RingHom.comp_apply (segreAwayToSumRingHom R σ τ i j),
    segreAwayToSum_comp_polyToSegreAwayRingHom,
    ← RingHom.comp_apply (sumToSegreAwayRingHom R σ τ i j),
    sumToSegreAway_comp_polyAwayCoordToSumRingHom, RingHom.id_apply]

private noncomputable def segreAwaySumAlgEquiv :
    Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) ≃ₐ[R]
      MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R :=
  AlgEquiv.ofCommutes
    { toFun := segreAwayToSumRingHom R σ τ i j
      invFun := sumToSegreAwayRingHom R σ τ i j
      left_inv z := RingHom.congr_fun (sumToSegreAway_comp_segreAwayToSumRingHom R σ τ i j) z
      right_inv p := RingHom.congr_fun (segreAwayToSum_comp_sumToSegreAwayRingHom R σ τ i j) p
      map_mul' := map_mul _
      map_add' := map_add _ }
    (segreAwayToSumRingHom_algebraMap R σ τ i j)

private lemma segreAwaySumAlgEquiv_apply
    (z : Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j)) :
    segreAwaySumAlgEquiv R σ τ i j z = segreAwayToSumRingHom R σ τ i j z :=
  rfl

end SegreChartEquiv

section SegreChartEquivMain

variable {R σ τ : Type*} [CommRing R]

/-- Every polynomial in `SegreSubalgebra.diagonalSubmodule R σ τ k` defines a degree-`(k • 1)`
element of `segreSubalgebra R σ τ` in the diagonal bidegree grading. -/
theorem segreDiagonal_mem_grading {k : ℕ} {p : MvPolynomial (σ ⊕ τ) R}
    (hp : p ∈ SegreSubalgebra.diagonalSubmodule R σ τ k) :
    (⟨p, SegreSubalgebra.diagonalSubmodule_le_segreSubalgebra k hp⟩ : segreSubalgebra R σ τ) ∈
      segreGrading(R, σ, τ) (k • 1) := by
  rw [smul_eq_mul, mul_one, Subalgebra.mem_grading_iff]
  exact ((SegreSubalgebra.diagonalSubmodule_eq_inf_weightedLeft k).le hp).2

/-- Balanced product
`(rename Sum.inl P * X (Sum.inl i) ^ l) * (rename Sum.inr Q * X (Sum.inr j) ^ k)`
belongs to `SegreSubalgebra.diagonalSubmodule R σ τ (k + l)` when `P` has total degree `k` and `Q`
has total degree `l`. -/
theorem segreBalancedMul_mem_diagonalSubmodule {k l : ℕ} {P : MvPolynomial σ R}
    {Q : MvPolynomial τ R} (i : σ) (j : τ)
    (hP : P ∈ homogeneousSubmodule σ R (k • 1)) (hQ : Q ∈ homogeneousSubmodule τ R (l • 1)) :
    (rename Sum.inl P * X (Sum.inl i) ^ l) * (rename Sum.inr Q * X (Sum.inr j) ^ k) ∈
      SegreSubalgebra.diagonalSubmodule R σ τ (k + l) := by
  have hPk : P.IsHomogeneous k := (mem_homogeneousSubmodule k P).mp (by simpa using hP)
  have hQl : Q.IsHomogeneous l := (mem_homogeneousSubmodule l Q).mp (by simpa using hQ)
  have hL_left : IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))
      (rename Sum.inl P * X (Sum.inl i) ^ l) (k + l) := by
    refine IsWeightedHomogeneous.mul ?_ ?_
    · rw [← P.support_sum_monomial_coeff, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun d hd ↦ ?_
      rw [rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [← degLeft_apply_eq_weight, degLeft_def, Finsupp.sum_mapDomain_index
        (fun v ↦ by cases v <;> rfl) (fun v _ _ ↦ by cases v <;> rfl)]
      have hd_deg : d.degree = k := by
        rw [Finsupp.degree_eq_weight_one]
        exact hPk (mem_support_iff.mp hd)
      simpa [Finsupp.degree_apply, Finsupp.sum] using hd_deg
    · simpa [← degLeft_apply_eq_weight] using
        (isWeightedHomogeneous_X R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) (Sum.inl i)).pow l
  have hL_right : IsWeightedHomogeneous (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ))
      (rename Sum.inl P * X (Sum.inl i) ^ l) 0 := by
    have h1 : IsWeightedHomogeneous (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) (rename Sum.inl P) 0 := by
      rw [← P.support_sum_monomial_coeff, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun d _ ↦ ?_
      rw [rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [← degRight_apply_eq_weight, degRight_def, Finsupp.sum_mapDomain_index
        (fun v ↦ by cases v <;> rfl) (fun v _ _ ↦ by cases v <;> rfl), Finsupp.sum]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    have h2 : IsWeightedHomogeneous (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ))
        (X (Sum.inl i) ^ l : MvPolynomial (σ ⊕ τ) R) 0 := by
      simpa using
        (isWeightedHomogeneous_X R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) (Sum.inl i)).pow l
    simpa using h1.mul h2
  have hR_left : IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))
      (rename Sum.inr Q * X (Sum.inr j) ^ k) 0 := by
    have h1 : IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) (rename Sum.inr Q) 0 := by
      rw [← Q.support_sum_monomial_coeff, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun d _ ↦ ?_
      rw [rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [← degLeft_apply_eq_weight, degLeft_def, Finsupp.sum_mapDomain_index
        (fun v ↦ by cases v <;> rfl) (fun v _ _ ↦ by cases v <;> rfl), Finsupp.sum]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    have h2 : IsWeightedHomogeneous (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))
        (X (Sum.inr j) ^ k : MvPolynomial (σ ⊕ τ) R) 0 := by
      simpa using
        (isWeightedHomogeneous_X R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) (Sum.inr j)).pow k
    simpa using h1.mul h2
  have hR_right : IsWeightedHomogeneous (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ))
      (rename Sum.inr Q * X (Sum.inr j) ^ k) (k + l) := by
    rw [add_comm]
    refine IsWeightedHomogeneous.mul ?_ ?_
    · rw [← Q.support_sum_monomial_coeff, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun d hd ↦ ?_
      rw [rename_monomial]
      refine isWeightedHomogeneous_monomial _ _ _ ?_
      rw [← degRight_apply_eq_weight, degRight_def, Finsupp.sum_mapDomain_index
        (fun v ↦ by cases v <;> rfl) (fun v _ _ ↦ by cases v <;> rfl)]
      have hd_deg : d.degree = l := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQl (mem_support_iff.mp hd)
      simpa [Finsupp.degree_apply, Finsupp.sum] using hd_deg
    · simpa using
        (isWeightedHomogeneous_X R (Sum.elim (0 : σ → ℕ) (1 : τ → ℕ)) (Sum.inr j)).pow k
  rw [SegreSubalgebra.diagonalSubmodule_eq_inf_weightedHomogeneousSubmodule]
  exact ⟨by simpa using hL_left.mul hR_left, by simpa using hL_right.mul hR_right⟩

variable (R σ τ) (i : σ) (j : τ)

/-- **Segre chart `R`-algebra isomorphism.** For any commutative ring `R`, arbitrary index types
`σ` and `τ`, and pair `(i, j) : σ × τ`, the tensor product of the degree-zero homogeneous
localizations away from `X i` and `X j` is canonically isomorphic as an `R`-algebra to the
degree-zero homogeneous localization of `segreSubalgebra R σ τ` away from `SegreSubalgebra.gen i j`.
-/
noncomputable def segreAwayAlgEquiv :
    (Away (homogeneousSubmodule σ R) (X i) ⊗[R] Away (homogeneousSubmodule τ R) (X j)) ≃ₐ[R]
      Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
  ((Algebra.TensorProduct.congr (mvPolynomialAwayXAlgEquiv R σ i)
      (mvPolynomialAwayXAlgEquiv R τ j)).trans
    (MvPolynomial.tensorEquivSum R {a : σ // a ≠ i} {b : τ // b ≠ j} R)).trans
    (segreAwaySumAlgEquiv R σ τ i j).symm

private lemma tensorEquivSum_tmul_eq {α β : Type*}
    (A : MvPolynomial α R) (B : MvPolynomial β R) :
    MvPolynomial.tensorEquivSum R α β R (A ⊗ₜ[R] B) =
      rename Sum.inl A * rename Sum.inr B := by
  have hinl : MvPolynomial.tensorEquivSum R α β R (A ⊗ₜ[R] 1) = rename Sum.inl A := by
    induction A using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, hp, hq]
    | mul_X p a hp =>
      have h : (p * X a) ⊗ₜ[R] (1 : MvPolynomial β R) = (p ⊗ₜ[R] 1) * (X a ⊗ₜ[R] 1) := by simp
      rw [h, map_mul, map_mul, hp, tensorEquivSum_X_tmul_one, rename_X]
  have hinr : MvPolynomial.tensorEquivSum R α β R (1 ⊗ₜ[R] B) = rename Sum.inr B := by
    induction B using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
    | mul_X p b hp =>
      have h : (1 : MvPolynomial α R) ⊗ₜ[R] (p * X b) = (1 ⊗ₜ[R] p) * (1 ⊗ₜ[R] X b) := by simp
      rw [h, map_mul, map_mul, hp, tensorEquivSum_one_tmul_X, rename_X]
  have hmul : A ⊗ₜ[R] B = (A ⊗ₜ[R] (1 : MvPolynomial β R)) * ((1 : MvPolynomial α R) ⊗ₜ[R] B) := by
    simp
  rw [hmul, map_mul, hinl, hinr]

/-- Balanced-fraction evaluation of `segreAwayAlgEquiv` on pure tensors
`(P / X_i^k) ⊗ₜ (Q / Y_j^l)`,
sending them to `((ι_L P * X_i^l) * (ι_R Q * Y_j^k)) / (X_i Y_j)^{k + l}`. -/
@[simp, grind =]
theorem segreAwayAlgEquiv_mk_tmul_mk {k l : ℕ} {P : MvPolynomial σ R} {Q : MvPolynomial τ R}
    (hP : P ∈ homogeneousSubmodule σ R (k • 1)) (hQ : Q ∈ homogeneousSubmodule τ R (l • 1)) :
    segreAwayAlgEquiv R σ τ i j
        (Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) k P hP ⊗ₜ[R]
          Away.mk (homogeneousSubmodule τ R) (mvX_mem_homogeneousSubmodule_one R j) l Q hQ) =
      Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) (k + l)
        ⟨(rename Sum.inl P * X (Sum.inl i) ^ l) * (rename Sum.inr Q * X (Sum.inr j) ^ k),
          SegreSubalgebra.diagonalSubmodule_le_segreSubalgebra (k + l)
            (segreBalancedMul_mem_diagonalSubmodule i j hP hQ)⟩
        (segreDiagonal_mem_grading (segreBalancedMul_mem_diagonalSubmodule i j hP hQ)) := by
  let rhs : Away segreGrading(R, σ, τ) (SegreSubalgebra.gen (R := R) (σ := σ) (τ := τ) i j) :=
    Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) (k + l)
      ⟨(rename Sum.inl P * X (Sum.inl i) ^ l) * (rename Sum.inr Q * X (Sum.inr j) ^ k),
        SegreSubalgebra.diagonalSubmodule_le_segreSubalgebra (k + l)
          (segreBalancedMul_mem_diagonalSubmodule i j hP hQ)⟩
      (segreDiagonal_mem_grading (segreBalancedMul_mem_diagonalSubmodule i j hP hQ))
  have heq :
      MvPolynomial.tensorEquivSum R {a : σ // a ≠ i} {b : τ // b ≠ j} R
        (dehomogenizeVar R σ i P ⊗ₜ[R] dehomogenizeVar R τ j Q) =
      segreAwayToSumRingHom R σ τ i j rhs := by
    rw [tensorEquivSum_tmul_eq, segreAwayToSumRingHom_mk]
    simp only [map_mul, map_pow, segreDehomogEval_X_inl_self, segreDehomogEval_X_inr_self, one_pow,
      mul_one]
    congr 1
    · exact (AlgHom.congr_fun (segreDehomogEval_comp_rename_inl R σ τ i j) P).symm
    · exact (AlgHom.congr_fun (segreDehomogEval_comp_rename_inr R σ τ i j) Q).symm
  have hmid :
      MvPolynomial.tensorEquivSum R {a : σ // a ≠ i} {b : τ // b ≠ j} R
        (mvPolynomialAwayXAlgEquiv R σ i
          (Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) k P hP) ⊗ₜ[R]
        mvPolynomialAwayXAlgEquiv R τ j
          (Away.mk (homogeneousSubmodule τ R) (mvX_mem_homogeneousSubmodule_one R j) l Q hQ)) =
      segreAwayToSumRingHom R σ τ i j rhs := by
    refine Eq.trans ?_ heq
    exact congrArg (MvPolynomial.tensorEquivSum R {a : σ // a ≠ i} {b : τ // b ≠ j} R)
      (congrArg₂ (· ⊗ₜ[R] ·) (awayXToMvPolynomialAlgHom_mk R σ i hP)
        (awayXToMvPolynomialAlgHom_mk R τ j hQ))
  change sumToSegreAwayRingHom R σ τ i j
    (MvPolynomial.tensorEquivSum R {a : σ // a ≠ i} {b : τ // b ≠ j} R
      (mvPolynomialAwayXAlgEquiv R σ i _ ⊗ₜ[R] mvPolynomialAwayXAlgEquiv R τ j _)) = rhs
  rw [hmid]
  exact RingHom.congr_fun (sumToSegreAway_comp_segreAwayToSumRingHom R σ τ i j) rhs

/-- `segreAwayAlgEquiv R σ τ i j` maps `(X a / X i) ⊗ₜ 1` to `(X_a Y_j) / (X_i Y_j)`. -/
@[simp, grind =]
theorem segreAwayAlgEquiv_X_tmul_one (a : σ) :
    segreAwayAlgEquiv R σ τ i j
        (Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) 1 (X a)
          (by simpa using mvX_mem_homogeneousSubmodule_one R a) ⊗ₜ[R] 1) =
      Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) 1 (SegreSubalgebra.gen a j)
        (by simpa using segreGen_mem_grading_one a j) := by
  have h1mem : (1 : MvPolynomial τ R) ∈ homogeneousSubmodule τ R (0 • 1) := by
    rw [zero_smul, mem_homogeneousSubmodule]
    exact isHomogeneous_one τ R
  have h1 : (1 : Away (homogeneousSubmodule τ R) (X j)) =
      Away.mk (homogeneousSubmodule τ R) (mvX_mem_homogeneousSubmodule_one R j) 0 1 h1mem := by
    apply val_injective
    rw [val_one, Away.val_mk, ← Localization.mk_one]
    exact congrArg₂ Localization.mk rfl (Subtype.ext (pow_zero _).symm)
  rw [h1, segreAwayAlgEquiv_mk_tmul_mk]
  apply val_injective
  rw [Away.val_mk, Away.val_mk]
  refine congrArg₂ Localization.mk (Subtype.ext ?_) (Subtype.ext (by simp))
  simp [SegreSubalgebra.coe_gen, segreGen_def]

/-- `segreAwayAlgEquiv R σ τ i j` maps `1 ⊗ₜ (Y b / Y j)` to `(X_i Y_b) / (X_i Y_j)`. -/
@[simp, grind =]
theorem segreAwayAlgEquiv_one_tmul_X (b : τ) :
    segreAwayAlgEquiv R σ τ i j
        (1 ⊗ₜ[R] Away.mk (homogeneousSubmodule τ R) (mvX_mem_homogeneousSubmodule_one R j) 1 (X b)
          (by simpa using mvX_mem_homogeneousSubmodule_one R b)) =
      Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) 1 (SegreSubalgebra.gen i b)
        (by simpa using segreGen_mem_grading_one i b) := by
  have h1mem : (1 : MvPolynomial σ R) ∈ homogeneousSubmodule σ R (0 • 1) := by
    rw [zero_smul, mem_homogeneousSubmodule]
    exact isHomogeneous_one σ R
  have h1 : (1 : Away (homogeneousSubmodule σ R) (X i)) =
      Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) 0 1 h1mem := by
    apply val_injective
    rw [val_one, Away.val_mk, ← Localization.mk_one]
    exact congrArg₂ Localization.mk rfl (Subtype.ext (pow_zero _).symm)
  rw [h1, segreAwayAlgEquiv_mk_tmul_mk]
  apply val_injective
  rw [Away.val_mk, Away.val_mk]
  refine congrArg₂ Localization.mk (Subtype.ext ?_) (Subtype.ext (by simp))
  simp [SegreSubalgebra.coe_gen, segreGen_def]

/-- The inverse of `segreAwayAlgEquiv R σ τ i j` maps `(X_a Y_b) / (X_i Y_j)` to
`(X a / X i) ⊗ₜ (Y b / Y j)`. -/
@[simp, grind =]
theorem segreAwayAlgEquiv_symm_gen (a : σ) (b : τ) :
    (segreAwayAlgEquiv R σ τ i j).symm
        (Away.mk segreGrading(R, σ, τ) (segreGen_mem_grading_one i j) 1 (SegreSubalgebra.gen a b)
          (by simpa using segreGen_mem_grading_one a b)) =
      Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) 1 (X a)
          (by simpa using mvX_mem_homogeneousSubmodule_one R a) ⊗ₜ[R]
        Away.mk (homogeneousSubmodule τ R) (mvX_mem_homogeneousSubmodule_one R j) 1 (X b)
          (by simpa using mvX_mem_homogeneousSubmodule_one R b) := by
  apply (segreAwayAlgEquiv R σ τ i j).injective
  let x := Away.mk (homogeneousSubmodule σ R) (mvX_mem_homogeneousSubmodule_one R i) 1 (X a)
    (by simpa using mvX_mem_homogeneousSubmodule_one R a)
  let y := Away.mk (homogeneousSubmodule τ R) (mvX_mem_homogeneousSubmodule_one R j) 1 (X b)
    (by simpa using mvX_mem_homogeneousSubmodule_one R b)
  have hmul : (x ⊗ₜ[R] y) = (x ⊗ₜ[R] (1 : Away (homogeneousSubmodule τ R) (X j))) *
      ((1 : Away (homogeneousSubmodule σ R) (X i)) ⊗ₜ[R] y) := by simp
  have hev : segreAwayAlgEquiv R σ τ i j (x ⊗ₜ[R] y) =
      segreAwayAlgEquiv R σ τ i j (x ⊗ₜ[R] 1) * segreAwayAlgEquiv R σ τ i j (1 ⊗ₜ[R] y) := by
    rw [hmul]
    exact (segreAwayAlgEquiv R σ τ i j).toRingEquiv.map_mul _ _
  rw [AlgEquiv.apply_symm_apply, hev, segreAwayAlgEquiv_X_tmul_one, segreAwayAlgEquiv_one_tmul_X]
  exact segreGenOver_eq_mul R σ τ i j a b

/-- `segreAwayAlgEquiv R σ τ i j` commutes with the base `R`-scalar maps into homogeneous
localizations. -/
theorem segreAwayAlgEquiv_algebraMap (r : R) :
    segreAwayAlgEquiv R σ τ i j
        (algebraMap R (Away (homogeneousSubmodule σ R) (X i) ⊗[R]
          Away (homogeneousSubmodule τ R) (X j)) r) =
      ((fromZeroRingHom segreGrading(R, σ, τ) _).comp
        (algebraMap R (segreGrading(R, σ, τ) 0))) r := by
  apply (segreAwaySumAlgEquiv R σ τ i j).injective
  have hrhs := segreAwayToSumRingHom_algebraMap R σ τ i j r
  have hlhs : segreAwaySumAlgEquiv R σ τ i j (segreAwayAlgEquiv R σ τ i j
      (algebraMap R _ r)) =
      algebraMap R (MvPolynomial ({a : σ // a ≠ i} ⊕ {b : τ // b ≠ j}) R) r := by
    rw [segreAwayAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AlgEquiv.apply_symm_apply, AlgEquiv.commutes, AlgEquiv.commutes]
  exact hlhs.trans hrhs.symm

end SegreChartEquivMain

end SegreAffineCharts

end AlgebraicGeometry
