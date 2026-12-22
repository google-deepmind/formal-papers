module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SegreProduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Coproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading

import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The Segre Closed Immersion and Projectivity of Scheme Fiber Products

Composing the global fiber-product isomorphism `segreProductIso` from
`PaperLib.AlgebraicGeometry.ProjectiveSpace.SegreProduct` with the closed immersion
`segreSubalgebraToProj` from `PaperLib.AlgebraicGeometry.ProjectiveSpace.SegreCharts`, this
module constructs the Segre closed immersion
`segreEmbedding R σ τ : ℙ(σ; R) ×_{Spec R} ℙ(τ; R) ↪ ℙ(σ × τ; R)` over `Spec R`, identifies its
set-theoretic image with the projective vanishing locus of the `2 × 2` determinantal ideal (and the
smooth quadric surface `V₊(W_{0, 0} W_{1, 1} - W_{0, 1} W_{1, 0})` in `ℙ³_R` for `Fin 2 × Fin 2`),
proves non-isomorphism for nontrivial `R`, `σ`, `τ` alongside degenerate isomorphism witnesses when
`σ` or `τ` is subsingleton/unique, and establishes stability of `Scheme.IsProjectiveOver R` under
fiber products over `Spec R`.

## Main declarations

- `AlgebraicGeometry.segreEmbedding`, `AlgebraicGeometry.isClosedImmersion_segreEmbedding`,
  `AlgebraicGeometry.segreEmbedding_toSpecCoeff`,
  `AlgebraicGeometry.segreEmbedding_preimage_basicOpen_X`:
  the Segre closed immersion over `Spec R` and its coordinate chart preimages.
- `AlgebraicGeometry.range_segreSubalgebraToProj`, `AlgebraicGeometry.range_segreEmbedding`,
  `AlgebraicGeometry.determinantalIdeal_fin_two_fin_two_eq_span`,
  `AlgebraicGeometry.range_segreEmbedding_fin_two`:
  determinantal vanishing-locus image and smooth quadric surface presentation for `ℙ¹_R × ℙ¹_R`.
- `AlgebraicGeometry.not_isIso_segreEmbedding`,
  `AlgebraicGeometry.isIso_segreEmbedding_of_subsingleton_left`,
  `AlgebraicGeometry.isIso_segreEmbedding_of_unique_left`,
  `AlgebraicGeometry.isIso_segreEmbedding_of_unique_right`:
  non-isomorphism witness for nontrivial factors and degenerate isomorphism witnesses.
- `AlgebraicGeometry.Scheme.instIsProjectiveOverPullback`,
  `AlgebraicGeometry.Scheme.isProjectiveOver_pullback`:
  stability of projectivity over an affine base `Spec R` under scheme fiber products.
-/

public section

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.SegreSubalgebra.gradedAlgebraLeft

local notation3 "segreGrading(" R ", " σ ", " τ ")" =>
  (MvPolynomial.segreSubalgebra R σ τ).grading
    (MvPolynomial.weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))

universe u

namespace AlgebraicGeometry

section SegreFiberProductIso

variable (R σ τ : Type u) [CommRing R]

/-- **The Segre closed immersion.** Composite `Spec R`-morphism
`ℙ(σ; R) ×_{Spec R} ℙ(τ; R) ⟶ ℙ(σ × τ; R)` given by `(segreProductIso R σ τ).hom` followed by
`segreSubalgebraToProj R σ τ`. -/
noncomputable def segreEmbedding :
    pullback (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⟶
      Proj (homogeneousSubmodule (σ × τ) R) :=
  (segreProductIso R σ τ).hom ≫ segreSubalgebraToProj R σ τ

/-- Unfolding equation for `segreEmbedding`. -/
theorem segreEmbedding_def :
    segreEmbedding R σ τ = (segreProductIso R σ τ).hom ≫ segreSubalgebraToProj R σ τ := by
  rfl

/-- **Closed immersion of the Segre map.** `segreEmbedding R σ τ` is a closed immersion of schemes.
-/
instance isClosedImmersion_segreEmbedding : IsClosedImmersion (segreEmbedding R σ τ) := by
  rw [segreEmbedding_def]
  infer_instance

/-- `segreEmbedding` commutes with the structure morphisms over `Spec R`. -/
@[reassoc (attr := simp)]
theorem segreEmbedding_toSpecCoeff :
    segreEmbedding R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ × τ) R) =
      pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
        (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ≫
        Proj.toSpecCoeff (homogeneousSubmodule σ R) := by
  rw [segreEmbedding_def, Category.assoc, segreSubalgebraToProj_toSpecCoeff,
    segreProductIso_hom_toSpecCoeff]

/-- Preimage of a coordinate basic open `D₊(X p)` under `segreEmbedding R σ τ` equals
`p₁⁻¹(D₊(X p.1)) ⊓ p₂⁻¹(D₊(Y p.2))`. -/
@[simp]
theorem segreEmbedding_preimage_basicOpen_X (p : σ × τ) :
    segreEmbedding R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (σ × τ) R) (X p) =
      pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule σ R) (X p.1) ⊓
        pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule σ R))
          (Proj.toSpecCoeff (homogeneousSubmodule τ R)) ⁻¹ᵁ
            Proj.basicOpen (homogeneousSubmodule τ R) (X p.2) := by
  rw [segreEmbedding_def, Scheme.Hom.comp_preimage, segreSubalgebraToProj_preimage_basicOpen_X,
    segreProductIso_hom_preimage_basicOpen]

/-- Set-theoretic image of `segreSubalgebraToProj R σ τ` is the projective vanishing locus of the
`2 × 2` determinantal ideal `determinantalIdeal R σ τ (Fin 2)`. -/
theorem range_segreSubalgebraToProj :
    Set.range (segreSubalgebraToProj R σ τ) =
      (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (σ × τ) R)
        (determinantalIdeal R σ τ (Fin 2) : Set (MvPolynomial (σ × τ) R)) :
        Set (Proj (homogeneousSubmodule (σ × τ) R))) := by
  rw [segreSubalgebraToProj_def]
  ext x
  let x' : ProjectiveSpectrum (homogeneousSubmodule (σ × τ) R) := x
  change x ∈ Set.range (Proj.map (segreGradedHom R σ τ) _) ↔
    (determinantalIdeal R σ τ (Fin 2) : Set (MvPolynomial (σ × τ) R)) ⊆ x'.asHomogeneousIdeal
  constructor
  · rintro ⟨y, rfl⟩ f hf
    have hker : f ∈ RingHom.ker (segreGradedHom R σ τ).toRingHom := by
      rwa [ker_segreGradedHom]
    have hzero : segreGradedHom R σ τ f = 0 := hker
    let y' : ProjectiveSpectrum segreGrading(R, σ, τ) := y
    change segreGradedHom R σ τ f ∈ y'.asHomogeneousIdeal
    rw [hzero]
    exact y'.asHomogeneousIdeal.zero_mem
  · intro hle
    have hker_le :
        RingHom.ker (segreGradedHom R σ τ).toRingHom ≤ x'.asHomogeneousIdeal.toIdeal := by
      rwa [ker_segreGradedHom]
    let J : Ideal (segreSubalgebra R σ τ) :=
      x'.asHomogeneousIdeal.toIdeal.map (segreGradedHom R σ τ).toRingHom
    have hsurj_ring : Function.Surjective (segreGradedHom R σ τ).toRingHom :=
      segreGradedHom_surjective R σ τ
    have hcomap : J.comap (segreGradedHom R σ τ).toRingHom = x'.asHomogeneousIdeal.toIdeal :=
      (Ideal.comap_map_of_surjective' (segreGradedHom R σ τ).toRingHom hsurj_ring
        x'.asHomogeneousIdeal.toIdeal).trans (sup_eq_left.mpr hker_le)
    have hJ_hom : J.IsHomogeneous segreGrading(R, σ, τ) := by
      intro d a ha
      obtain ⟨F, rfl⟩ := segreGradedHom_surjective R σ τ a
      have haF : F ∈ x'.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap, Ideal.mem_comap]
        exact ha
      have hFd : (DirectSum.decompose (homogeneousSubmodule (σ × τ) R) F d :
          MvPolynomial (σ × τ) R) ∈ x'.asHomogeneousIdeal.toIdeal :=
        x'.asHomogeneousIdeal.isHomogeneous d haF
      have hmap_decomp : (DirectSum.decompose segreGrading(R, σ, τ)
          (segreGradedHom R σ τ F) d : segreSubalgebra R σ τ) =
          segreGradedHom R σ τ (DirectSum.decompose (homogeneousSubmodule (σ × τ) R) F d) :=
        ((segreGradedHom R σ τ).map_directSumDecompose).symm
      rw [hmap_decomp]
      exact Ideal.mem_map_of_mem (segreGradedHom R σ τ).toRingHom hFd
    have hJ_prime : J.IsPrime := by
      refine ⟨fun htop ↦ x'.isPrime.ne_top ?_, fun {a b} hab ↦ ?_⟩
      · rw [← hcomap, htop, Ideal.comap_top]
      · obtain ⟨fa, rfl⟩ := segreGradedHom_surjective R σ τ a
        obtain ⟨fb, rfl⟩ := segreGradedHom_surjective R σ τ b
        have hfab : fa * fb ∈ x'.asHomogeneousIdeal.toIdeal := by
          rw [← hcomap, Ideal.mem_comap, map_mul]
          exact hab
        rcases x'.isPrime.mem_or_mem hfab with hfa | hfb
        · exact Or.inl (Ideal.mem_map_of_mem (segreGradedHom R σ τ).toRingHom hfa)
        · exact Or.inr (Ideal.mem_map_of_mem (segreGradedHom R σ τ).toRingHom hfb)
    have hJ_not_irrel : ¬ HomogeneousIdeal.irrelevant segreGrading(R, σ, τ) ≤ ⟨J, hJ_hom⟩ := by
      intro hirr
      apply x'.not_irrelevant_le
      refine (HomogeneousIdeal.irrelevant_le _).mpr fun d hd F hF ↦ ?_
      have hJF : segreGradedHom R σ τ F ∈ J :=
        hirr (HomogeneousIdeal.mem_irrelevant_of_mem _ hd ((segreGradedHom R σ τ).map_mem hF))
      have hF_ideal : F ∈ x'.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap, Ideal.mem_comap]
        exact hJF
      exact hF_ideal
    let y : Proj segreGrading(R, σ, τ) := ⟨⟨J, hJ_hom⟩, hJ_prime, hJ_not_irrel⟩
    refine ⟨y, ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective hcomap)⟩

/-- Set-theoretic image of the Segre closed immersion `segreEmbedding R σ τ` is the projective
vanishing locus `V₊(I₂(W))` of `determinantalIdeal R σ τ (Fin 2)`. -/
theorem range_segreEmbedding :
    Set.range (segreEmbedding R σ τ) =
      (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (σ × τ) R)
        (determinantalIdeal R σ τ (Fin 2) : Set (MvPolynomial (σ × τ) R)) :
        Set (Proj (homogeneousSubmodule (σ × τ) R))) := by
  have hsurj : Function.Surjective (segreProductIso R σ τ).hom :=
    (segreProductIso R σ τ).hom.homeomorph.surjective
  rw [segreEmbedding_def, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hsurj, Set.image_univ, range_segreSubalgebraToProj]

/-- **Quadric surface presentation for `Fin 2 × Fin 2`.** For `σ = Fin 2` and `τ = Fin 2`, the
`2 × 2` determinantal ideal is the principal ideal generated by
`X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)`. -/
theorem determinantalIdeal_fin_two_fin_two_eq_span (R' : Type*) [CommRing R'] :
    determinantalIdeal R' (Fin 2) (Fin 2) (Fin 2) =
      Ideal.span
        ({X ((0 : Fin 2), (0 : Fin 2)) * X (1, 1) - X (0, 1) * X (1, 0)} :
          Set (MvPolynomial (Fin 2 × Fin 2) R')) := by
  refine le_antisymm ?_ ?_
  · rw [determinantalIdeal_le_iff]
    intro row col
    rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX, Matrix.of_apply]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
      match x with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
    have haux : ∀ (r0 r1 c0 c1 : Fin 2),
        (X (r0, c0) * X (r1, c1) - X (r0, c1) * X (r1, c0) :
          MvPolynomial (Fin 2 × Fin 2) R') ∈
        Ideal.span ({X ((0 : Fin 2), (0 : Fin 2)) * X (1, 1) - X (0, 1) * X (1, 0)} : Set _) := by
      set q : MvPolynomial (Fin 2 × Fin 2) R' := X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)
      have hq : q ∈ Ideal.span ({q} : Set _) := Ideal.subset_span (Set.mem_singleton q)
      intro r0 r1 c0 c1
      rcases hfin2 r0 with rfl | rfl <;>
        rcases hfin2 r1 with rfl | rfl <;>
        rcases hfin2 c0 with rfl | rfl <;>
        rcases hfin2 c1 with rfl | rfl
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · exact hq
      · rw [show X ((0 : Fin 2), (1 : Fin 2)) * X (1, 0) - X (0, 0) * X (1, 1) = -q by
          dsimp [q]; ring]
        exact neg_mem hq
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [show X ((1 : Fin 2), (0 : Fin 2)) * X (0, 1) - X (1, 1) * X (0, 0) = -q by
          dsimp [q]; ring]
        exact neg_mem hq
      · rw [show X ((1 : Fin 2), (1 : Fin 2)) * X (0, 0) - X (1, 0) * X (0, 1) = q by
          dsimp [q]; ring]
        exact hq
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
    exact haux (row 0) (row 1) (col 0) (col 1)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact minor_binomial_mem_determinantalIdeal_fin_two 0 1 0 1

/-- **Quadric surface image of `ℙ¹_R ×_{Spec R} ℙ¹_R ↪ ℙ³_R`.** For `R : Type` and
`σ = τ = Fin 2`, the image of `segreEmbedding R (Fin 2) (Fin 2)` is the smooth quadric surface
`V₊(W_{0, 0} W_{1, 1} - W_{0, 1} W_{1, 0})`. -/
theorem range_segreEmbedding_fin_two (R' : Type) [CommRing R'] :
    Set.range (segreEmbedding R' (Fin 2) (Fin 2)) =
      (ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 2 × Fin 2) R')
        ({X ((0 : Fin 2), (0 : Fin 2)) * X (1, 1) - X (0, 1) * X (1, 0)} :
          Set (MvPolynomial (Fin 2 × Fin 2) R')) :
        Set (Proj (homogeneousSubmodule (Fin 2 × Fin 2) R'))) := by
  rw [range_segreEmbedding, determinantalIdeal_fin_two_fin_two_eq_span,
    ProjectiveSpectrum.zeroLocus_span]

/-- Universe-polymorphic `ULift.{u} (Fin 2)` form of `range_segreEmbedding_fin_two` for any
`R' : Type u`. -/
theorem range_segreEmbedding_ulift_fin_two (R' : Type u) [CommRing R'] :
    Set.range (segreEmbedding R' (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2))) =
      (ProjectiveSpectrum.zeroLocus
        (homogeneousSubmodule (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) R')
        ({X (ULift.up (0 : Fin 2), ULift.up (0 : Fin 2)) * X (ULift.up 1, ULift.up 1) -
            X (ULift.up 0, ULift.up 1) * X (ULift.up 1, ULift.up 0)} :
          Set (MvPolynomial (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) R')) :
        Set (Proj (homogeneousSubmodule (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) R'))) := by
  have hdet :
      determinantalIdeal R' (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) (Fin 2) =
        Ideal.span
          ({X (ULift.up (0 : Fin 2), ULift.up (0 : Fin 2)) * X (ULift.up 1, ULift.up 1) -
              X (ULift.up 0, ULift.up 1) * X (ULift.up 1, ULift.up 0)} :
            Set (MvPolynomial (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) R')) := by
    refine le_antisymm ?_ ?_
    · rw [determinantalIdeal_le_iff]
      intro row col
      rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX, Matrix.of_apply]
      have hfin2 : ∀ x : ULift.{u} (Fin 2), x = ULift.up 0 ∨ x = ULift.up 1 := fun ⟨x⟩ ↦ by
        match x with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr rfl
      set q : MvPolynomial (ULift.{u} (Fin 2) × ULift.{u} (Fin 2)) R' :=
        X (ULift.up 0, ULift.up 0) * X (ULift.up 1, ULift.up 1) -
          X (ULift.up 0, ULift.up 1) * X (ULift.up 1, ULift.up 0)
      have hq : q ∈ Ideal.span ({q} : Set _) := Ideal.subset_span (Set.mem_singleton q)
      rcases hfin2 (row 0) with hr0 | hr0 <;>
        rcases hfin2 (row 1) with hr1 | hr1 <;>
        rcases hfin2 (col 0) with hc0 | hc0 <;>
        rcases hfin2 (col 1) with hc1 | hc1 <;>
        rw [hr0, hr1, hc0, hc1]
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · exact hq
      · rw [show X (ULift.up (0 : Fin 2), ULift.up (1 : Fin 2)) * X (ULift.up 1, ULift.up 0) -
            X (ULift.up 0, ULift.up 0) * X (ULift.up 1, ULift.up 1) = -q by dsimp [q]; ring]
        exact neg_mem hq
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [show X (ULift.up (1 : Fin 2), ULift.up (0 : Fin 2)) * X (ULift.up 0, ULift.up 1) -
            X (ULift.up 1, ULift.up 1) * X (ULift.up 0, ULift.up 0) = -q by dsimp [q]; ring]
        exact neg_mem hq
      · rw [show X (ULift.up (1 : Fin 2), ULift.up (1 : Fin 2)) * X (ULift.up 0, ULift.up 0) -
            X (ULift.up 1, ULift.up 0) * X (ULift.up 0, ULift.up 1) = q by dsimp [q]; ring]
        exact hq
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [mul_comm, sub_self]; exact Ideal.zero_mem _
      · rw [sub_self]; exact Ideal.zero_mem _
    · rw [Ideal.span_singleton_le_iff_mem]
      exact minor_binomial_mem_determinantalIdeal_fin_two (ULift.up 0) (ULift.up 1)
        (ULift.up 0) (ULift.up 1)
  rw [range_segreEmbedding, hdet, ProjectiveSpectrum.zeroLocus_span]

/-- **Non-vacuity / non-isomorphism witness.** Whenever `R`, `σ`, and `τ` are nontrivial, the Segre
closed immersion `segreEmbedding R σ τ` is not an isomorphism of schemes (its image misses the
diagonal rank-`2` point `[W_{i₀, j₀} = 1, W_{i₁, j₁} = 1, others = 0]` over a residue field of `R`).
-/
theorem not_isIso_segreEmbedding [Nontrivial R] [Nontrivial σ] [Nontrivial τ] :
    ¬ IsIso (segreEmbedding R σ τ) := by
  intro hIso
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have : m.IsMaximal := hm
  let K := R ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne σ
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne τ
  classical
  let evFun : σ × τ → MvPolynomial PUnit.{u + 1} K := fun p ↦
    if p = (i₀, j₀) ∨ p = (i₁, j₁) then X PUnit.unit.{u + 1} else 0
  let evGraded : homogeneousSubmodule (σ × τ) R →+*ᵍ homogeneousSubmodule PUnit.{u + 1} K :=
    { toRingHom := eval₂Hom (C.comp (Ideal.Quotient.mk m)) evFun
      map_mem := fun {d F} hF ↦ by
        have hFd : F.IsHomogeneous d := (mem_homogeneousSubmodule d F).mp hF
        rw [← F.support_sum_monomial_coeff, map_sum]
        refine Submodule.sum_mem _ fun u hu ↦ ?_
        have hud : u.degree = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact hFd (mem_support_iff.mp hu)
        change eval₂Hom (C.comp (Ideal.Quotient.mk m)) evFun
          (monomial u (F.coeff u)) ∈ homogeneousSubmodule PUnit.{u + 1} K d
        rw [monomial_eq, map_mul, eval₂Hom_C, RingHom.comp_apply, Finsupp.prod, map_prod]
        by_cases hall : ∀ p ∈ u.support, p = (i₀, j₀) ∨ p = (i₁, j₁)
        · have hprod : (∏ p ∈ u.support, evFun p ^ u p) = X PUnit.unit.{u + 1} ^ d := by
            have h1 : (∏ p ∈ u.support, evFun p ^ u p) =
                ∏ p ∈ u.support, (X PUnit.unit.{u + 1} : MvPolynomial PUnit.{u + 1} K) ^ u p := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              have hp' : evFun p = X PUnit.unit.{u + 1} := by simp [evFun, hall p hp]
              rw [hp']
            rw [h1, Finset.prod_pow_eq_pow_sum, ← hud, Finsupp.degree_apply]
          simp only [map_pow, eval₂Hom_X']
          rw [hprod, mem_homogeneousSubmodule]
          simpa using (isHomogeneous_C PUnit.{u + 1} (Ideal.Quotient.mk m (F.coeff u))).mul
            (isHomogeneous_X_pow PUnit.unit.{u + 1} d)
        · push Not at hall
          obtain ⟨p, hp, hne⟩ := hall
          have hp0 : (eval₂Hom (C.comp (Ideal.Quotient.mk m)) evFun (X p)) ^ u p = 0 := by
            have hp' : evFun p = 0 := by simp [evFun, hne]
            rw [eval₂Hom_X', hp', zero_pow (Finsupp.mem_support_iff.mp hp)]
          simp only [map_pow]
          rw [Finset.prod_eq_zero hp hp0, mul_zero]
          exact zero_mem _ }
  let q_hom : HomogeneousIdeal (homogeneousSubmodule (σ × τ) R) :=
    (⊥ : HomogeneousIdeal (homogeneousSubmodule PUnit.{u + 1} K)).comap evGraded
  have hq_prime : q_hom.toIdeal.IsPrime := by
    change (RingHom.ker evGraded.toRingHom).IsPrime
    exact RingHom.ker_isPrime _
  have hX_ne_zero : (X PUnit.unit.{u + 1} : MvPolynomial PUnit.{u + 1} K) ≠ 0 :=
    X_ne_zero PUnit.unit.{u + 1}
  have hX00_notMem : (X (i₀, j₀) : MvPolynomial (σ × τ) R) ∉ q_hom := by
    change eval₂Hom (C.comp (Ideal.Quotient.mk m)) evFun (X (i₀, j₀)) ≠ 0
    have h00 : evFun (i₀, j₀) = X PUnit.unit.{u + 1} := by simp [evFun]
    rw [eval₂Hom_X', h00]
    exact hX_ne_zero
  have hq_not_irrel : ¬ HomogeneousIdeal.irrelevant (homogeneousSubmodule (σ × τ) R) ≤ q_hom := by
    intro hirr
    exact hX00_notMem (hirr (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      (mvX_mem_homogeneousSubmodule_one R (i₀, j₀))))
  let pt : Proj (homogeneousSubmodule (σ × τ) R) := ⟨q_hom, hq_prime, hq_not_irrel⟩
  have hpt_range : pt ∈ Set.range (segreEmbedding R σ τ) :=
    ⟨(inv (segreEmbedding R σ τ)) pt, by
      change (inv (segreEmbedding R σ τ) ≫ segreEmbedding R σ τ) pt = pt
      rw [IsIso.inv_hom_id]
      rfl⟩
  rw [range_segreEmbedding] at hpt_range
  change (determinantalIdeal R σ τ (Fin 2) : Set (MvPolynomial (σ × τ) R)) ⊆ q_hom at hpt_range
  have hmin_mem : X (i₀, j₀) * X (i₁, j₁) - X (i₀, j₁) * X (i₁, j₀) ∈ q_hom :=
    hpt_range (minor_binomial_mem_determinantalIdeal_fin_two i₀ i₁ j₀ j₁)
  have hmin_zero : eval₂Hom (C.comp (Ideal.Quotient.mk m)) evFun
      (X (i₀, j₀) * X (i₁, j₁) - X (i₀, j₁) * X (i₁, j₀)) = 0 := hmin_mem
  have h00 : evFun (i₀, j₀) = X PUnit.unit.{u + 1} := by simp [evFun]
  have h11 : evFun (i₁, j₁) = X PUnit.unit.{u + 1} := by simp [evFun]
  have h01 : evFun (i₀, j₁) = 0 := by
    simp [evFun, show (i₀, j₁) ≠ (i₀, j₀) from fun h ↦ hj (Prod.mk.inj h).2.symm,
      show (i₀, j₁) ≠ (i₁, j₁) from fun h ↦ hi (Prod.mk.inj h).1]
  have h10 : evFun (i₁, j₀) = 0 := by
    simp [evFun, show (i₁, j₀) ≠ (i₀, j₀) from fun h ↦ hi (Prod.mk.inj h).1.symm,
      show (i₁, j₀) ≠ (i₁, j₁) from fun h ↦ hj (Prod.mk.inj h).2]
  rw [map_sub, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X', eval₂Hom_X', eval₂Hom_X',
    h00, h11, h01, h10, zero_mul, sub_zero, ← sq] at hmin_zero
  exact pow_ne_zero 2 hX_ne_zero hmin_zero

private lemma isIso_segreSubalgebraToProj_of_det_eq_bot
    (hdet : determinantalIdeal R σ τ (Fin 2) = ⊥) :
    IsIso (segreSubalgebraToProj R σ τ) := by
  have hinj : Function.Injective (segreGradedHom R σ τ) := by
    change Function.Injective (segreGradedHom R σ τ).toRingHom
    rw [RingHom.injective_iff_ker_eq_bot, ker_segreGradedHom, hdet]
  have hbij : Function.Bijective (segreGradedHom R σ τ) := ⟨hinj, segreGradedHom_surjective R σ τ⟩
  let e := RingEquiv.ofBijective (segreGradedHom R σ τ) hbij
  let invGraded : segreGrading(R, σ, τ) →+*ᵍ homogeneousSubmodule (σ × τ) R :=
    { toRingHom := e.symm.toRingHom
      map_mem := fun {d a} ha ↦
        (Graded.map_mem_iff_of_injective (segreGradedHom R σ τ) hinj).mp (by
          change e (e.symm a) ∈ segreGrading(R, σ, τ) d
          rwa [e.apply_symm_apply]) }
  have hright : Function.RightInverse invGraded (segreGradedHom R σ τ) :=
    fun a ↦ e.apply_symm_apply a
  have hleft : Function.LeftInverse invGraded (segreGradedHom R σ τ) :=
    fun f ↦ e.symm_apply_apply f
  have hiso_sub : segreSubalgebraToProj R σ τ =
      (Proj.mapIso (segreGradedHom R σ τ) invGraded hright hleft).hom := by
    rw [segreSubalgebraToProj_def, Proj.mapIso_hom]
  rw [hiso_sub]
  infer_instance

/-- **Positive / degenerate witness (`[Subsingleton σ]`).** When `σ` has at most one element, the
`2 × 2` determinantal ideal vanishes, `segreGradedHom R σ τ` is bijective, and
`segreEmbedding R σ τ` is an isomorphism of schemes. -/
theorem isIso_segreEmbedding_of_subsingleton_left [Subsingleton σ] :
    IsIso (segreEmbedding R σ τ) := by
  have hdet : determinantalIdeal R σ τ (Fin 2) = ⊥ := by
    rw [eq_bot_iff, determinantalIdeal_le_iff]
    intro row col
    rw [Ideal.mem_bot, Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX, Matrix.of_apply]
    rw [Subsingleton.elim (row 0) (row 1), mul_comm (X (row 1, col 0)), sub_self]
  have : IsIso (segreSubalgebraToProj R σ τ) :=
    isIso_segreSubalgebraToProj_of_det_eq_bot R σ τ hdet
  rw [segreEmbedding_def]
  infer_instance

/-- **Positive witness (`[Unique σ]`).** When `σ` is a singleton type (`ℙ⁰_R`), the Segre embedding
`ℙ⁰_R ×_{Spec R} ℙ(τ; R) ⟶ ℙ(σ × τ; R)` is an isomorphism of schemes. -/
instance isIso_segreEmbedding_of_unique_left [Unique σ] :
    IsIso (segreEmbedding R σ τ) :=
  isIso_segreEmbedding_of_subsingleton_left R σ τ

/-- **Positive witness (`[Unique τ]`).** When `τ` is a singleton type (`ℙ⁰_R`), the Segre embedding
`ℙ(σ; R) ×_{Spec R} ℙ⁰_R ⟶ ℙ(σ × τ; R)` is an isomorphism of schemes. -/
instance isIso_segreEmbedding_of_unique_right [Unique τ] :
    IsIso (segreEmbedding R σ τ) := by
  have hdet : determinantalIdeal R σ τ (Fin 2) = ⊥ := by
    rw [eq_bot_iff, determinantalIdeal_le_iff]
    intro row col
    rw [Ideal.mem_bot, Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX, Matrix.of_apply]
    rw [Subsingleton.elim (col 0) (col 1), sub_self]
  have : IsIso (segreSubalgebraToProj R σ τ) :=
    isIso_segreSubalgebraToProj_of_det_eq_bot R σ τ hdet
  rw [segreEmbedding_def]
  infer_instance

end SegreFiberProductIso

namespace Scheme

section ProjectivePullback

private noncomputable def basisToMvPolynomialGradedHom {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {ι : Type u} (b : Module.Basis ι R M) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule ι R where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial b).toRingHom
  map_mem hx := (mem_homogeneousSubmodule _ _).mpr
    ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).mpr hx)

private noncomputable def mvPolynomialToBasisGradedHom {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {ι : Type u} (b : Module.Basis ι R M) :
    homogeneousSubmodule ι R →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingHom
  map_mem hx := (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).mp <| by
    change (SymmetricAlgebra.equivMvPolynomial b
      ((SymmetricAlgebra.equivMvPolynomial b).symm _)).IsHomogeneous _
    rw [AlgEquiv.apply_symm_apply]
    exact (mem_homogeneousSubmodule _ _).mp hx

private lemma basisGradedHom_rightInverse {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {ι : Type u} (b : Module.Basis ι R M) :
    Function.RightInverse (mvPolynomialToBasisGradedHom b) (basisToMvPolynomialGradedHom b) :=
  (SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply

private lemma basisGradedHom_leftInverse {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {ι : Type u} (b : Module.Basis ι R M) :
    Function.LeftInverse (mvPolynomialToBasisGradedHom b) (basisToMvPolynomialGradedHom b) :=
  (SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply

private noncomputable def projSymmetricAlgebraIsoMvPolynomial {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {ι : Type u} (b : Module.Basis ι R M) :
    Proj (homogeneousSubmodule ι R) ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
  Proj.mapIso (basisToMvPolynomialGradedHom b) (mvPolynomialToBasisGradedHom b)
    (basisGradedHom_rightInverse b) (basisGradedHom_leftInverse b)

private lemma projSymmetricAlgebraIsoMvPolynomial_inv_toSpecCoeff {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {ι : Type u} (b : Module.Basis ι R M) :
    (projSymmetricAlgebraIsoMvPolynomial b).inv ≫ Proj.toSpecCoeff (homogeneousSubmodule ι R) =
      TauCeti.SymmetricAlgebra.projToSpec R M := by
  rw [projSymmetricAlgebraIsoMvPolynomial, Proj.mapIso_inv,
    TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
  refine Proj.map_toSpecCoeff _ (mvPolynomialToBasisGradedHom b) _ fun r ↦ Subtype.ext ?_
  change (SymmetricAlgebra.equivMvPolynomial b).symm
      (algebraMap R (homogeneousSubmodule ι R 0) r : MvPolynomial ι R) =
    (algebraMap R (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M 0) r : SymmetricAlgebra R M)
  rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
  exact (SymmetricAlgebra.equivMvPolynomial b).symm.commutes r

private lemma projSymmetricAlgebraIsoMvPolynomial_hom_projToSpec {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {ι : Type u} (b : Module.Basis ι R M) :
    (projSymmetricAlgebraIsoMvPolynomial b).hom ≫ TauCeti.SymmetricAlgebra.projToSpec R M =
      Proj.toSpecCoeff (homogeneousSubmodule ι R) := by
  rw [← projSymmetricAlgebraIsoMvPolynomial_inv_toSpecCoeff b, Iso.hom_inv_id_assoc]

private lemma isClosedImmersion_pullback_map_right {X Y Y' S : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (g' : Y' ⟶ S) (i : Y ⟶ Y') [IsClosedImmersion i]
    (hi : i ≫ g' = g) :
    IsClosedImmersion (pullback.map f g f g' (𝟙 X) i (𝟙 S) (Category.comp_id f)
      (by rw [Category.comp_id, hi])) := by
  have heq : pullback.map f g f g' (𝟙 X) i (𝟙 S) (Category.comp_id f)
      (by rw [Category.comp_id, hi]) =
    (pullback.congrHom rfl hi.symm).hom ≫ (pullbackLeftPullbackSndIso f g' i).inv ≫
      pullback.fst (pullback.snd f g') i := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc, pullback.condition]
  rw [heq]
  infer_instance

private lemma isClosedImmersion_pullback_map {X Y X' Y' S : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (f' : X' ⟶ S) (g' : Y' ⟶ S)
    (iX : X ⟶ X') (iY : Y ⟶ Y') [IsClosedImmersion iX] [IsClosedImmersion iY]
    (hX : iX ≫ f' = f) (hY : iY ≫ g' = g) :
    IsClosedImmersion (pullback.map f g f' g' iX iY (𝟙 S)
      (by rw [Category.comp_id, hX]) (by rw [Category.comp_id, hY])) := by
  have hleft : IsClosedImmersion
      (pullback.map f g f' g iX (𝟙 Y) (𝟙 S) (by rw [Category.comp_id, hX])
        (Category.comp_id g)) := by
    have heq : pullback.map f g f' g iX (𝟙 Y) (𝟙 S) (by rw [Category.comp_id, hX])
        (Category.comp_id g) =
      (pullbackSymmetry f g).hom ≫
        pullback.map g f g f' (𝟙 Y) iX (𝟙 S) (Category.comp_id g)
          (by rw [Category.comp_id, hX]) ≫
        (pullbackSymmetry g f').hom := by
      apply pullback.hom_ext <;> simp
    have : IsClosedImmersion (pullback.map g f g f' (𝟙 Y) iX (𝟙 S) (Category.comp_id g)
        (by rw [Category.comp_id, hX])) :=
      isClosedImmersion_pullback_map_right g f f' iX hX
    rw [heq]
    infer_instance
  have hright : IsClosedImmersion
      (pullback.map f' g f' g' (𝟙 X') iY (𝟙 S) (Category.comp_id f')
        (by rw [Category.comp_id, hY])) :=
    isClosedImmersion_pullback_map_right f' g g' iY hY
  have hcomp : pullback.map f g f' g' iX iY (𝟙 S)
      (by rw [Category.comp_id, hX]) (by rw [Category.comp_id, hY]) =
    pullback.map f g f' g iX (𝟙 Y) (𝟙 S) (by rw [Category.comp_id, hX]) (Category.comp_id g) ≫
      pullback.map f' g f' g' (𝟙 X') iY (𝟙 S) (Category.comp_id f')
        (by rw [Category.comp_id, hY]) := by
    apply pullback.hom_ext <;> simp
  rw [hcomp]
  infer_instance

private lemma exists_closedImmersion_projMvPolynomial_of_isProjectiveOver
    (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ (n : ℕ) (f : X ⟶ Proj (homogeneousSubmodule (ULift.{u} (Fin (n + 1))) R)),
      IsClosedImmersion f ∧ f ≫ Proj.toSpecCoeff _ = (X ↘ Spec (.of R)) := by
  obtain ⟨M, _, _, _, f₀, hf₀Closed, hf₀Over⟩ :=
    IsProjectiveOver.exists_isClosedImmersion (R := R) (X := X)
  obtain ⟨n, g₀, hg₀⟩ := Module.Finite.exists_fin' R M
  let π₁ : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) := LinearMap.funLeft R R Fin.succ
  have hπ₁ : Function.Surjective π₁ := fun w ↦
    ⟨Fin.cases (0 : R) w, funext fun k ↦ by simp [π₁]⟩
  let eU : (ULift.{u} (Fin (n + 1)) → R) ≃ₗ[R] (Fin (n + 1) → R) :=
    LinearEquiv.funCongrLeft R R Equiv.ulift.symm
  let g : (ULift.{u} (Fin (n + 1)) → R) →ₗ[R] M := g₀.comp (π₁.comp eU.toLinearMap)
  have hg : Function.Surjective g := hg₀.comp (hπ₁.comp eU.surjective)
  let φ := SymmetricAlgebra.gradedMap R g
  have hφ_surj : Function.Surjective φ := fun x ↦ by
    obtain ⟨y, rfl⟩ := SymmetricAlgebra.map_surjective R g hg x
    exact ⟨y, SymmetricAlgebra.gradedMap_apply R g y⟩
  have hφ_irrel := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ_surj
  let jProj : Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (ULift.{u} (Fin (n + 1)) → R)) :=
    Proj.map φ hφ_irrel
  have : IsClosedImmersion jProj := Proj.isClosedImmersion_map φ hφ_irrel hφ_surj
  have hj_over : jProj ≫
      TauCeti.SymmetricAlgebra.projToSpec R (ULift.{u} (Fin (n + 1)) → R) =
      TauCeti.SymmetricAlgebra.projToSpec R M := by
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, TauCeti.SymmetricAlgebra.projToSpec_def,
      ← Proj.toSpecCoeff_def, ← Proj.toSpecCoeff_def]
    refine Proj.map_toSpecCoeff _ φ hφ_irrel fun r ↦ Subtype.ext ?_
    change φ (algebraMap R _ r) = algebraMap R _ r
    rw [SymmetricAlgebra.gradedMap_apply, AlgHom.commutes]
  let b := Pi.basisFun R (ULift.{u} (Fin (n + 1)))
  refine ⟨n, f₀ ≫ jProj ≫ (projSymmetricAlgebraIsoMvPolynomial b).inv, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, projSymmetricAlgebraIsoMvPolynomial_inv_toSpecCoeff,
    hj_over, ← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  exact hf₀Over.comp_over

/-- **Projectivity of fiber products of projective morphisms over an affine base.** If `X` and `Y`
are schemes over `Spec R` that are projective over `R`, then their fiber product
`pullback (X ↘ Spec R) (Y ↘ Spec R)` is projective over `R`. -/
instance instIsProjectiveOverPullback (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of R))] [Y.IsProjectiveOver R],
      (pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).IsProjectiveOver R := by
  intro Y _ _
  obtain ⟨m, iX, hiXClosed, hiXOver⟩ :=
    exists_closedImmersion_projMvPolynomial_of_isProjectiveOver R (X := X)
  obtain ⟨n, iY, hiYClosed, hiYOver⟩ :=
    exists_closedImmersion_projMvPolynomial_of_isProjectiveOver R (X := Y)
  let σ := ULift.{u} (Fin (m + 1))
  let τ := ULift.{u} (Fin (n + 1))
  let π₁ := Proj.toSpecCoeff (homogeneousSubmodule σ R)
  let π₂ := Proj.toSpecCoeff (homogeneousSubmodule τ R)
  let pMap : pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) ⟶ pullback π₁ π₂ :=
    pullback.map (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) π₁ π₂ iX iY (𝟙 _)
      (by rw [Category.comp_id, hiXOver]) (by rw [Category.comp_id, hiYOver])
  have : IsClosedImmersion pMap :=
    isClosedImmersion_pullback_map (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) π₁ π₂ iX iY
      hiXOver hiYOver
  let M_prod : Type u := σ × τ → R
  let b_prod : Module.Basis (σ × τ) R M_prod := Pi.basisFun R (σ × τ)
  let emb : pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M_prod) :=
    pMap ≫ segreEmbedding R σ τ ≫ (projSymmetricAlgebraIsoMvPolynomial b_prod).hom
  have : IsClosedImmersion emb := inferInstance
  have hemb_over : emb.IsOver (Spec (.of R)) := ⟨by
    change (pMap ≫ segreEmbedding R σ τ ≫ (projSymmetricAlgebraIsoMvPolynomial b_prod).hom) ≫
        TauCeti.SymmetricAlgebra.projToSpec R M_prod =
      pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) ≫ (Y ↘ Spec (.of R))
    have hpMap_fst : pMap ≫ pullback.fst π₁ π₂ = pullback.fst _ _ ≫ iX :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, projSymmetricAlgebraIsoMvPolynomial_hom_projToSpec,
      segreEmbedding_toSpecCoeff, ← Category.assoc pMap, hpMap_fst, Category.assoc, hiXOver,
      pullback.condition]⟩
  exact ⟨⟨M_prod, inferInstance, inferInstance, inferInstance, emb, inferInstance, hemb_over⟩⟩

/-- Explicit theorem form of `instIsProjectiveOverPullback`: the fiber product over `Spec R` of two
schemes projective over `R` is projective over `R`. -/
theorem isProjectiveOver_pullback (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (hX : X.IsProjectiveOver R) :
    ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of R))], Y.IsProjectiveOver R →
      (pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))).IsProjectiveOver R := by
  intro Y _ hY
  exact instIsProjectiveOverPullback R

end ProjectivePullback

end Scheme

end AlgebraicGeometry
