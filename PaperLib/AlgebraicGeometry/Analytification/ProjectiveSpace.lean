module

public import PaperLib.AlgebraicGeometry.Analytification.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Coproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading
public import TauCeti.Topology.ComplexProjectiveSpace.Charts

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Analytification of Projective Space and Polydisc Compactness

For a commutative ring `K` and `n : ℕ`, this module defines projective `n`-space
`projectiveSpace K n` as `Proj (K[Z₀, …, Zₙ] ⧸ ⊥)` over `Spec K`, constructs the `n + 1` standard
affine charts `projectiveSpaceBasicOpen K n i` (`D₊(Zᵢ)`) with dehomogenization isomorphisms onto
`Spec K[Y₀, …, Yₙ₋₁]`, and identifies `Proj (Sym_K M) ≅ projectiveSpace K n` over `Spec K` for any
`K`-module `M` equipped with a `(Fin (n + 1))`-indexed basis.

Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero inversion,
each standard chart analytification is canonically homeomorphic to `Fin n → K`, yielding open
topological embeddings `projectiveSpaceChartEmbedding K n i : (Fin n → K) →
(projectiveSpace K n).Analytification K` whose images cover the analytification of `ℙⁿ_K` and glue
along homogeneous coordinate ratios. For `K = ℂ` this induces the canonical homeomorphism
`(projectiveSpace ℂ n).Analytification ℂ ≃ₜ TauCeti.ComplexProjectiveSpace n`. Over any proper
nontrivially normed field `K`, `(projectiveSpace K n).Analytification K` is covered by the images
of the `n + 1` compact closed unit polydiscs in `Fin n → K`, proving compactness.

## Main declarations

- `AlgebraicGeometry.projectiveSpace`: projective `n`-space over `Spec K`.
- `AlgebraicGeometry.projSymmetricAlgebraIsoProjectiveSpace`: isomorphism
  `Proj (Sym_K M) ≅ projectiveSpace K n` over `Spec K` induced by a `Fin (n + 1)`-basis of `M`.
- `AlgebraicGeometry.projectiveSpaceBasicOpen`: the `i`-th standard affine open `D₊(Zᵢ)`.
- `AlgebraicGeometry.projectiveSpaceChartι`: open immersion of the `i`-th standard affine chart.
- `AlgebraicGeometry.projectiveSpaceChartIsoSpec`: dehomogenization isomorphism onto
  `Spec (MvPolynomial (Fin n) K)` over `Spec K`.
- `AlgebraicGeometry.projectiveSpaceChartAnalytificationHomeomorph`: homeomorphism from the `i`-th
  chart analytification onto `Fin n → K`.
- `AlgebraicGeometry.projectiveSpaceChartEmbedding`: the `i`-th standard chart embedding
  `(Fin n → K) → (projectiveSpace K n).Analytification K`.
- `AlgebraicGeometry.iUnion_range_projectiveSpaceChartEmbedding`: the `n + 1` chart images cover
  `(projectiveSpace K n).Analytification K` over a field `K`.
- `AlgebraicGeometry.projectiveSpaceChartEmbedding_eq_iff`: homogeneous-ratio overlap criterion for
  equality of chart points over a field `K`.
- `AlgebraicGeometry.complexProjectiveSpaceAnalytificationHomeomorph`: canonical homeomorphism
  `(projectiveSpace ℂ n).Analytification ℂ ≃ₜ TauCeti.ComplexProjectiveSpace n`.
- `AlgebraicGeometry.projectiveSpace_covered_by_unitPolydiscs`: unit polydisc cover of
  `(projectiveSpace K n).Analytification K` over a nontrivially normed field `K`.
- `AlgebraicGeometry.instCompactSpaceProjectiveSpaceAnalytification`: compactness of
  `(projectiveSpace K n).Analytification K` over a proper nontrivially normed field `K`.
- `AlgebraicGeometry.subsingleton_analytification_projectiveSpace_zero_complex`:
  witness that `(projectiveSpace ℂ 0).Analytification ℂ` is a subsingleton.
- `AlgebraicGeometry.nontrivial_analytification_projectiveLine_complex`:
  witness that `(projectiveSpace ℂ 1).Analytification ℂ` is nontrivial.
- `AlgebraicGeometry.compactSpace_analytification_projectiveLine_complex`:
  witness that `(projectiveSpace ℂ 1).Analytification ℂ` is compact.
- `AlgebraicGeometry.t2Space_analytification_projectiveLine_complex`:
  witness that `(projectiveSpace ℂ 1).Analytification ℂ` is Hausdorff.
- `AlgebraicGeometry.pathConnectedSpace_analytification_projectiveLine_complex`:
  witness that `(projectiveSpace ℂ 1).Analytification ℂ` is path-connected.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace Topology HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

universe u

namespace AlgebraicGeometry

section MvPolynomialSpec

private noncomputable def specMvPolynomialEquiv (K : Type u) [CommRing K] (n : ℕ) :
    (Spec (.of (MvPolynomial (Fin n) K))).Analytification K ≃ (Fin n → K) where
  toFun p j := Spec.analytificationEquivAlgHom p (MvPolynomial.X j)
  invFun v := Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v)
  left_inv p := Spec.analytificationEquivAlgHom.injective <| by
    rw [Equiv.apply_symm_apply]
    exact MvPolynomial.algHom_ext fun j ↦ MvPolynomial.aeval_X _ j
  right_inv v := funext fun j ↦ by
    change Spec.analytificationEquivAlgHom
      (Spec.analytificationEquivAlgHom.symm (MvPolynomial.aeval v)) (MvPolynomial.X j) = v j
    rw [Equiv.apply_symm_apply, MvPolynomial.aeval_X]

private noncomputable def specMvPolynomialHomeomorph (K : Type u) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n : ℕ) :
    (Spec (.of (MvPolynomial (Fin n) K))).Analytification K ≃ₜ (Fin n → K) where
  toEquiv := specMvPolynomialEquiv K n
  continuous_toFun := by
    change Continuous fun (p : (Spec (.of (MvPolynomial (Fin n) K))).Analytification K) j ↦
      Spec.analytificationEquivAlgHom p (MvPolynomial.X j)
    exact continuous_pi fun j ↦ (continuous_apply (MvPolynomial.X j)).comp
      (Spec.isEmbedding_analytificationEquivAlgHom
        (K := K) (A := MvPolynomial (Fin n) K)).continuous
  continuous_invFun := by
    change Continuous fun v : Fin n → K ↦ (specMvPolynomialEquiv K n).symm v
    rw [(Spec.isEmbedding_analytificationEquivAlgHom
      (K := K) (A := MvPolynomial (Fin n) K)).continuous_iff, continuous_pi_iff]
    have hcomp :
        ((fun p a ↦ Spec.analytificationEquivAlgHom p a) ∘
          fun v : Fin n → K ↦ (specMvPolynomialEquiv K n).symm v) =
          fun v a ↦ MvPolynomial.aeval v a := by
      ext v a
      exact DFunLike.congr_fun
        (Spec.analytificationEquivAlgHom.apply_symm_apply (MvPolynomial.aeval v)) a
    intro P
    rw [hcomp]
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hp.mul (continuous_apply j)

end MvPolynomialSpec

section ProjectiveSpaceScheme

/-- Projective `n`-space `ℙⁿ_K = Proj K[Z₀, …, Zₙ]` over a commutative ring `K`, modelled via
`HomogeneousIdeal.quotientGrading` on `(⊥ : HomogeneousIdeal _)`. -/
noncomputable def projectiveSpace (K : Type u) [CommRing K] (n : ℕ) : Scheme.{u} :=
  Proj (botHomIdeal K n).quotientGrading

/-- Definitional unfolding of `projectiveSpace K n` as the projective spectrum of the
`⊥`-quotient grading on `K[Z₀, …, Zₙ]` for a commutative ring `K`. -/
theorem projectiveSpace_def (K : Type u) [CommRing K] (n : ℕ) :
    projectiveSpace K n = Proj (botHomIdeal K n).quotientGrading := rfl

/-- Projective `n`-space `projectiveSpace K n` is a scheme over `Spec K` via `Proj.toSpecCoeff`. -/
noncomputable instance instOverProjectiveSpace (K : Type u) [CommRing K] (n : ℕ) :
    Scheme.Over (projectiveSpace K n) (Spec (.of K)) :=
  inferInstanceAs (Scheme.Over (Proj (botHomIdeal K n).quotientGrading) (Spec (.of K)))

/-- The structure morphism `projectiveSpace K n ↘ Spec (.of K)` is `Proj.toSpecCoeff` of the
`⊥`-quotient grading. -/
theorem over_projectiveSpace (K : Type u) [CommRing K] (n : ℕ) :
    (projectiveSpace K n ↘ Spec (.of K)) = Proj.toSpecCoeff (botHomIdeal K n).quotientGrading :=
  rfl

/-- Projective `n`-space `projectiveSpace K n` is proper over `Spec K`. -/
instance instIsProperProjectiveSpaceOver (K : Type u) [CommRing K] (n : ℕ) :
    IsProper (projectiveSpace K n ↘ Spec (.of K)) :=
  inferInstanceAs (IsProper (Proj (botHomIdeal K n).quotientGrading ↘ Spec (.of K)))

/-- Canonical algebra equivalence from `MvPolynomial ⧸ ⊥` to `SymmetricAlgebra`. -/
noncomputable def quotientBotSymmetricAlgEquiv {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    (MvPolynomial (Fin (n + 1)) K ⧸ (⊥ : Ideal (MvPolynomial (Fin (n + 1)) K))) ≃ₐ[K]
      SymmetricAlgebra K M :=
  (AlgEquiv.quotientBot K (MvPolynomial (Fin (n + 1)) K)).trans
    (SymmetricAlgebra.equivMvPolynomial b).symm

/-- Canonical graded algebra homomorphism from `MvPolynomial ⧸ ⊥` to `SymmetricAlgebra`. -/
noncomputable def quotientBotToSymmetricGradedHom {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    (botHomIdeal K n).quotientGrading →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule K M where
  toRingHom := (quotientBotSymmetricAlgEquiv b).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    refine (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K M b d _).mp ?_
    change (SymmetricAlgebra.equivMvPolynomial b
      (quotientBotSymmetricAlgEquiv b (Ideal.Quotient.mk ⊥ p))).IsHomogeneous d
    simp [quotientBotSymmetricAlgEquiv, (MvPolynomial.mem_homogeneousSubmodule d p).mp hp]

/-- Canonical graded algebra homomorphism from `SymmetricAlgebra` to `MvPolynomial ⧸ ⊥`. -/
noncomputable def symmetricToQuotientBotGradedHom {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule K M →+*ᵍ (botHomIdeal K n).quotientGrading where
  toRingHom := (quotientBotSymmetricAlgEquiv b).symm.toRingHom
  map_mem {d x} hx := by
    have hmem : SymmetricAlgebra.equivMvPolynomial b x ∈
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d :=
      (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K M b d x).mpr hx)
    simpa [quotientBotSymmetricAlgEquiv] using
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ ⊥ hmem

/-- Right inverse identity for `quotientBotToSymmetricGradedHom`. -/
theorem quotientBotGradedHom_rightInverse {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    Function.RightInverse (symmetricToQuotientBotGradedHom b)
      (quotientBotToSymmetricGradedHom b) :=
  (quotientBotSymmetricAlgEquiv b).apply_symm_apply

/-- Left inverse identity for `quotientBotToSymmetricGradedHom`. -/
theorem quotientBotGradedHom_leftInverse {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    Function.LeftInverse (symmetricToQuotientBotGradedHom b)
      (quotientBotToSymmetricGradedHom b) :=
  (quotientBotSymmetricAlgEquiv b).symm_apply_apply

/-- A `Fin (n + 1)`-indexed `K`-basis of a module `M` identifies `Proj (Sym_K M)` with
`projectiveSpace K n` as schemes over `Spec K`. -/
noncomputable def projSymmetricAlgebraIsoProjectiveSpace {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M) ≅ projectiveSpace K n :=
  Proj.mapIso (quotientBotToSymmetricGradedHom b) (symmetricToQuotientBotGradedHom b)
    (quotientBotGradedHom_rightInverse b) (quotientBotGradedHom_leftInverse b)

/-- The forward morphism of `projSymmetricAlgebraIsoProjectiveSpace` is a morphism over `Spec K`. -/
instance instIsOverProjSymmetricAlgebraIsoProjectiveSpaceHom {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    Scheme.Hom.IsOver (projSymmetricAlgebraIsoProjectiveSpace b).hom (Spec (.of K)) where
  comp_over := by
    let I := botHomIdeal K n
    change (Proj.mapIso (quotientBotToSymmetricGradedHom b) (symmetricToQuotientBotGradedHom b)
      (quotientBotGradedHom_rightInverse b) (quotientBotGradedHom_leftInverse b)).hom ≫
      Proj.toSpecCoeff I.quotientGrading = TauCeti.SymmetricAlgebra.projToSpec K M
    rw [← Proj.toSpecCoeff_homogeneousSubmodule, Proj.mapIso_hom]
    refine Proj.map_toSpecCoeff I.quotientGrading (quotientBotToSymmetricGradedHom b)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (quotientBotGradedHom_rightInverse b).surjective) fun r ↦ Subtype.ext ?_
    change quotientBotSymmetricAlgEquiv b (algebraMap K _ r) = algebraMap K _ r
    exact (quotientBotSymmetricAlgEquiv b).commutes r

/-- The inverse morphism of `projSymmetricAlgebraIsoProjectiveSpace` is a morphism over `Spec K`. -/
instance instIsOverProjSymmetricAlgebraIsoProjectiveSpaceInv {K M : Type u} [CommRing K]
    [AddCommMonoid M] [Module K M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) K M) :
    Scheme.Hom.IsOver (projSymmetricAlgebraIsoProjectiveSpace b).inv (Spec (.of K)) where
  comp_over := by
    rw [Iso.inv_comp_eq,
      ← comp_over (projSymmetricAlgebraIsoProjectiveSpace b).hom (Spec (.of K))]

/-- Projective `n`-space `projectiveSpace K n` is projective over `K` in the sense of
`Scheme.IsProjectiveOver`. -/
instance instIsProjectiveOverProjectiveSpace (K : Type u) [CommRing K] (n : ℕ) :
    Scheme.IsProjectiveOver K (X := projectiveSpace K n) :=
  Scheme.IsProjectiveOver.of_isClosedImmersion K
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin (n + 1)))).inv

end ProjectiveSpaceScheme

section StandardCharts

/-- Canonical algebra equivalence on the `i`-th standard chart of projective space. -/
noncomputable def chartAwayEquivMvPolynomial (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) :
    Away (botHomIdeal K n).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i)) ≃ₐ[K]
      MvPolynomial (Fin n) K :=
  ((botHomIdeal K n).awayEquivDehomogenize i).trans
    ((Ideal.quotientEquivAlgOfEq K
      (show (botHomIdeal K n).toIdeal.map
          (RingHomClass.toRingHom (TauCeti.dehomogenize (R := K) i)) = ⊥ from
        Ideal.map_bot)).trans
      (AlgEquiv.quotientBot K (MvPolynomial (Fin n) K)))

/-- Evaluation of `chartAwayEquivMvPolynomial` on `Away.mk`. -/
theorem chartAwayEquivMvPolynomial_mk (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1))
    {m : ℕ} {p : MvPolynomial (Fin (n + 1)) K}
    (hp : Ideal.Quotient.mk (botHomIdeal K n).toIdeal p ∈
      (botHomIdeal K n).quotientGrading (m • 1)) :
    chartAwayEquivMvPolynomial K n i
        (Away.mk _ ((botHomIdeal K n).mk_X_mem_quotientGrading i) m _ hp) =
      TauCeti.dehomogenize i p := by
  simp only [chartAwayEquivMvPolynomial, AlgEquiv.trans_apply,
    HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize i p)

/-- The `i`-th standard affine open `D₊(Zᵢ)` of `projectiveSpace K n`. -/
noncomputable def projectiveSpaceBasicOpen (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) : (projectiveSpace K n).Opens :=
  Proj.basicOpen (botHomIdeal K n).quotientGrading
    (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i))

/-- Definitional unfolding of `projectiveSpaceBasicOpen K n i` as the basic open `Proj.basicOpen`
at the `i`-th homogeneous coordinate generator. -/
theorem projectiveSpaceBasicOpen_def (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    projectiveSpaceBasicOpen K n i =
      Proj.basicOpen (botHomIdeal K n).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i)) := rfl

/-- The `n + 1` standard affine opens `D₊(Zᵢ)` cover `projectiveSpace K n`. -/
theorem iSup_projectiveSpaceBasicOpen (K : Type u) [CommRing K] (n : ℕ) :
    ⨆ i : Fin (n + 1), projectiveSpaceBasicOpen K n i = ⊤ :=
  (botHomIdeal K n).iSup_basicOpen_eq_top

/-- The canonical open immersion of the `i`-th standard affine chart `D₊(Zᵢ)` into
`projectiveSpace K n`. -/
noncomputable def projectiveSpaceChartι (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceBasicOpen K n i : Scheme.{u}) ⟶ projectiveSpace K n :=
  (projectiveSpaceBasicOpen K n i).ι

/-- Definitional unfolding of `projectiveSpaceChartι K n i` as the open immersion
`(projectiveSpaceBasicOpen K n i).ι`. -/
theorem projectiveSpaceChartι_def (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    projectiveSpaceChartι K n i = (projectiveSpaceBasicOpen K n i).ι := rfl

/-- Each standard chart inclusion `projectiveSpaceChartι K n i` is an open immersion. -/
instance instIsOpenImmersionProjectiveSpaceChartι (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) : IsOpenImmersion (projectiveSpaceChartι K n i) :=
  inferInstanceAs (IsOpenImmersion (projectiveSpaceBasicOpen K n i).ι)

/-- Each standard chart inclusion `projectiveSpaceChartι K n i` is a morphism over `Spec K`. -/
instance instIsOverProjectiveSpaceChartι (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    Scheme.Hom.IsOver (projectiveSpaceChartι K n i) (Spec (.of K)) :=
  inferInstanceAs (Scheme.Hom.IsOver (projectiveSpaceBasicOpen K n i).ι (Spec (.of K)))

/-- The open range of `projectiveSpaceChartι K n i` is the `i`-th standard affine open
`projectiveSpaceBasicOpen K n i`. -/
@[simp, grind =]
theorem opensRange_projectiveSpaceChartι (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceChartι K n i).opensRange = projectiveSpaceBasicOpen K n i :=
  (projectiveSpaceBasicOpen K n i).opensRange_ι

/-- Dehomogenization isomorphism identifying the `i`-th standard affine chart `D₊(Zᵢ)` of
`projectiveSpace K n` with `Spec (MvPolynomial (Fin n) K)`. -/
noncomputable def projectiveSpaceChartIsoSpec (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) :
    (projectiveSpaceBasicOpen K n i : Scheme.{u}) ≅ Spec (.of (MvPolynomial (Fin n) K)) :=
  let I := botHomIdeal K n
  Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
    (I.mk_X_mem_quotientGrading i) Nat.one_pos ≪≫
    { hom := Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K n i).symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K n i).toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hcomp :
            (chartAwayEquivMvPolynomial K n i).symm.toRingHom.comp
              (chartAwayEquivMvPolynomial K n i).toRingHom = RingHom.id _ :=
          RingHom.ext fun x ↦ (chartAwayEquivMvPolynomial K n i).symm_apply_apply x
        rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have hcomp :
            (chartAwayEquivMvPolynomial K n i).toRingHom.comp
              (chartAwayEquivMvPolynomial K n i).symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x ↦ (chartAwayEquivMvPolynomial K n i).apply_symm_apply x
        rw [hcomp, CommRingCat.ofHom_id, Spec.map_id] }

/-- The inverse of `projectiveSpaceChartIsoSpec` is a morphism over `Spec K`. -/
instance instIsOverProjectiveSpaceChartIsoSpecInv (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) :
    Scheme.Hom.IsOver (projectiveSpaceChartIsoSpec K n i).inv (Spec (.of K)) where
  comp_over := by
    let I := botHomIdeal K n
    change (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K n i).toRingHom) ≫
      (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv) ≫
      ((Proj.basicOpen I.quotientGrading _).ι ≫ Proj.toSpecCoeff I.quotientGrading) = _
    rw [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecCoeff,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, specOverSpec_over]
    exact congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext (chartAwayEquivMvPolynomial K n i).commutes))

/-- The forward morphism of `projectiveSpaceChartIsoSpec` is a morphism over `Spec K`. -/
instance instIsOverProjectiveSpaceChartIsoSpecHom (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) :
    Scheme.Hom.IsOver (projectiveSpaceChartIsoSpec K n i).hom (Spec (.of K)) where
  comp_over := by
    rw [← Iso.eq_inv_comp, comp_over (projectiveSpaceChartIsoSpec K n i).inv (Spec (.of K))]

/-- Over any commutative ring `K`, the `K`-points of the `i`-th standard affine chart `D₊(Zᵢ)` of
`projectiveSpace K n` are canonically in bijection with `Fin n → K`. -/
@[no_expose]
noncomputable def projectiveSpaceChartAnalytificationEquiv (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) :
    (projectiveSpaceBasicOpen K n i : Scheme.{u}).Analytification K ≃ (Fin n → K) where
  toFun q := specMvPolynomialEquiv K n
    ((projectiveSpaceChartIsoSpec K n i).hom.analytificationMap q)
  invFun w := (projectiveSpaceChartIsoSpec K n i).inv.analytificationMap
    ((specMvPolynomialEquiv K n).symm w)
  left_inv q := by simp
  right_inv w := by simp

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytification of the `i`-th standard affine chart `D₊(Zᵢ)` is canonically
homeomorphic to `Fin n → K`. -/
@[no_expose]
noncomputable def projectiveSpaceChartAnalytificationHomeomorph (K : Type u) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n : ℕ)
    (i : Fin (n + 1)) :
    (projectiveSpaceBasicOpen K n i : Scheme.{u}).Analytification K ≃ₜ (Fin n → K) :=
  (Scheme.Iso.analytificationHomeomorph (projectiveSpaceChartIsoSpec K n i)).trans
    (specMvPolynomialHomeomorph K n)

/-- Evaluating `projectiveSpaceChartAnalytificationHomeomorph K n i` agrees with the underlying
bijection `projectiveSpaceChartAnalytificationEquiv K n i`. -/
@[simp, grind =]
theorem projectiveSpaceChartAnalytificationHomeomorph_apply {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : ℕ}
    {i : Fin (n + 1)} (q : (projectiveSpaceBasicOpen K n i : Scheme.{u}).Analytification K) :
    projectiveSpaceChartAnalytificationHomeomorph K n i q =
      projectiveSpaceChartAnalytificationEquiv K n i q := by
  rw [projectiveSpaceChartAnalytificationHomeomorph, projectiveSpaceChartAnalytificationEquiv]
  rfl

/-- Evaluating `(projectiveSpaceChartAnalytificationHomeomorph K n i).symm` agrees with the
inverse bijection `(projectiveSpaceChartAnalytificationEquiv K n i).symm`. -/
@[simp, grind =]
theorem projectiveSpaceChartAnalytificationHomeomorph_symm_apply {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : ℕ}
    {i : Fin (n + 1)} (w : Fin n → K) :
    (projectiveSpaceChartAnalytificationHomeomorph K n i).symm w =
      (projectiveSpaceChartAnalytificationEquiv K n i).symm w := by
  rw [projectiveSpaceChartAnalytificationHomeomorph, projectiveSpaceChartAnalytificationEquiv]
  rfl

/-- The `i`-th standard affine chart map sending `w : Fin n → K` to the `K`-point
`[w₀ : … : 1 : … : wₙ₋₁]` (`1` in position `i`) of `(projectiveSpace K n).Analytification K`. -/
noncomputable def projectiveSpaceChartEmbedding (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) (w : Fin n → K) : (projectiveSpace K n).Analytification K :=
  (projectiveSpaceChartι K n i).analytificationMap
    ((projectiveSpaceChartAnalytificationEquiv K n i).symm w)

/-- Definitional unfolding of `projectiveSpaceChartEmbedding K n i w` as the image of
`(projectiveSpaceChartAnalytificationEquiv K n i).symm w` under
`(projectiveSpaceChartι K n i).analytificationMap`. -/
theorem projectiveSpaceChartEmbedding_def (K : Type u) [CommRing K] (n : ℕ) (i : Fin (n + 1))
    (w : Fin n → K) :
    projectiveSpaceChartEmbedding K n i w =
      (projectiveSpaceChartι K n i).analytificationMap
        ((projectiveSpaceChartAnalytificationEquiv K n i).symm w) := rfl

/-- Composing `projectiveSpaceChartEmbedding K n i` with
`projectiveSpaceChartAnalytificationEquiv K n i` recovers
`(projectiveSpaceChartι K n i).analytificationMap`. -/
@[simp, grind =]
theorem projectiveSpaceChartEmbedding_chartAnalytificationEquiv {K : Type u} [CommRing K]
    {n : ℕ} {i : Fin (n + 1)}
    (q : (projectiveSpaceBasicOpen K n i : Scheme.{u}).Analytification K) :
    projectiveSpaceChartEmbedding K n i (projectiveSpaceChartAnalytificationEquiv K n i q) =
      (projectiveSpaceChartι K n i).analytificationMap q := by
  rw [projectiveSpaceChartEmbedding_def, Equiv.symm_apply_apply]

/-- Each standard chart map `projectiveSpaceChartEmbedding K n i` is injective. -/
theorem projectiveSpaceChartEmbedding_injective (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) : Function.Injective (projectiveSpaceChartEmbedding K n i) :=
  (projectiveSpaceChartι K n i).analytificationMap_injective.comp
    (projectiveSpaceChartAnalytificationEquiv K n i).symm.injective

/-- For any commutative ring `K` and `n : ℕ`, `(projectiveSpace K n).Analytification K` is
nonempty. -/
instance instNonemptyProjectiveSpaceAnalytification {K : Type u} [CommRing K] {n : ℕ} :
    Nonempty ((projectiveSpace K n).Analytification K) :=
  ⟨projectiveSpaceChartEmbedding K n 0 0⟩

/-- Over any nontrivial commutative ring `K`, `(projectiveSpace K (n + 1)).Analytification K` is
nontrivial. -/
instance instNontrivialProjectiveSpaceSuccAnalytification {K : Type u} [CommRing K]
    [Nontrivial K] {n : ℕ} : Nontrivial ((projectiveSpace K (n + 1)).Analytification K) :=
  (projectiveSpaceChartEmbedding_injective K (n + 1) 0).nontrivial

/-- Evaluation ring homomorphism on the graded quotient at a homogeneous point. -/
noncomputable def quotientEvalRingHom (K : Type u) [CommRing K] (n : ℕ)
    (z : Fin (n + 1) → K) :
    (MvPolynomial (Fin (n + 1)) K ⧸ (botHomIdeal K n).toIdeal) →+* K :=
  (MvPolynomial.aeval z).toRingHom.comp
    (RingEquiv.quotientBot (MvPolynomial (Fin (n + 1)) K)).toRingHom

/-- Action of `quotientEvalRingHom` on a polynomial class. -/
theorem quotientEvalRingHom_mk (K : Type u) [CommRing K] (n : ℕ) (z : Fin (n + 1) → K)
    (p : MvPolynomial (Fin (n + 1)) K) :
    quotientEvalRingHom K n z (Ideal.Quotient.mk (botHomIdeal K n).toIdeal p) =
      MvPolynomial.aeval z p := by
  change MvPolynomial.aeval z (RingEquiv.quotientBot _ (Ideal.Quotient.mk ⊥ p)) = _
  rw [RingEquiv.quotientBot_mk]

/-- Evaluating `X_i` at `insertNth i 1 w` yields a unit in the graded quotient. -/
theorem isUnit_quotientEvalRingHom_self (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) (w : Fin n → K) :
    IsUnit (quotientEvalRingHom K n (Fin.insertNth (α := fun _ ↦ K) i 1 w)
      (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i))) := by
  rw [quotientEvalRingHom_mk, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
  exact isUnit_one

/-- Underlying scheme morphism of `projectiveSpaceChartEmbedding K n i w`. -/
theorem projectiveSpaceChartEmbedding_hom (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) (w : Fin n → K) :
    (projectiveSpaceChartEmbedding K n i w).hom =
      Spec.map (CommRingCat.ofHom
        (Away.lift (botHomIdeal K n).quotientGrading
          (quotientEvalRingHom K n (Fin.insertNth (α := fun _ ↦ K) i 1 w))
          (isUnit_quotientEvalRingHom_self K n i w))) ≫
        Proj.awayι (botHomIdeal K n).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal K n).toIdeal (MvPolynomial.X i))
          ((botHomIdeal K n).mk_X_mem_quotientGrading i) Nat.one_pos := by
  let I := botHomIdeal K n
  rw [projectiveSpaceChartEmbedding_def, Scheme.Hom.analytificationMap_hom,
    projectiveSpaceChartAnalytificationEquiv]
  change ((projectiveSpaceChartIsoSpec K n i).inv.analytificationMap
    ((specMvPolynomialEquiv K n).symm w)).hom ≫ (Proj.basicOpen I.quotientGrading _).ι = _
  rw [Scheme.Hom.analytificationMap_hom, specMvPolynomialEquiv]
  change (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval w).toRingHom) ≫
    (Spec.map (CommRingCat.ofHom (chartAwayEquivMvPolynomial K n i).toRingHom) ≫
      (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading i) Nat.one_pos).inv)) ≫
    (Proj.basicOpen I.quotientGrading _).ι = _
  rw [Category.assoc, Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext z
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective _ (I.mk_X_mem_quotientGrading i) z
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  have hu : (isUnit_quotientEvalRingHom_self K n i w).unit = 1 :=
    Units.ext (by
      rw [IsUnit.unit_spec, quotientEvalRingHom_mk, MvPolynomial.aeval_X,
        Fin.insertNth_apply_same, Units.val_one])
  change MvPolynomial.aeval w (chartAwayEquivMvPolynomial K n i _) = Away.lift _ _ _ _
  rw [chartAwayEquivMvPolynomial_mk, TauCeti.aeval_dehomogenize, Away.lift_mk,
    quotientEvalRingHom_mk, hu, one_pow, inv_one, Units.val_one, mul_one]

/-- Over a field `K`, the image of `projectiveSpaceChartEmbedding K n i` consists of the
`K`-points whose underlying Zariski point lies in `projectiveSpaceBasicOpen K n i`. -/
theorem range_projectiveSpaceChartEmbedding {K : Type u} [Field K] (n : ℕ) (i : Fin (n + 1)) :
    Set.range (projectiveSpaceChartEmbedding K n i) =
      { p | p.toScheme ∈ projectiveSpaceBasicOpen K n i } := by
  have hcomp :
      projectiveSpaceChartEmbedding K n i =
        (projectiveSpaceChartι K n i).analytificationMap ∘
          (projectiveSpaceChartAnalytificationEquiv K n i).symm :=
    funext (projectiveSpaceChartEmbedding_def K n i)
  rw [hcomp, Set.range_comp,
    Set.range_eq_univ.mpr (projectiveSpaceChartAnalytificationEquiv K n i).symm.surjective,
    Set.image_univ, (projectiveSpaceChartι K n i).range_analytificationMap_of_isOpenImmersion,
    opensRange_projectiveSpaceChartι]

/-- Over any field `K`, the images of the `n + 1` standard affine chart maps cover
`(projectiveSpace K n).Analytification K`. -/
theorem iUnion_range_projectiveSpaceChartEmbedding (K : Type u) [Field K] (n : ℕ) :
    (⋃ i : Fin (n + 1), Set.range (projectiveSpaceChartEmbedding K n i)) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, range_projectiveSpaceChartEmbedding,
    Set.mem_ofPred_eq]
  have hmem : p.toScheme ∈ (⊤ : (projectiveSpace K n).Opens) := trivial
  rwa [← iSup_projectiveSpaceBasicOpen K n, Opens.mem_iSup] at hmem

/-- Over a field `K`, the chart point `projectiveSpaceChartEmbedding K n i w` belongs to the image
of the `k`-th chart if and only if its `k`-th inserted coordinate is nonzero. -/
theorem projectiveSpaceChartEmbedding_mem_range_iff {K : Type u} [Field K] {n : ℕ}
    (i k : Fin (n + 1)) (w : Fin n → K) :
    projectiveSpaceChartEmbedding K n i w ∈ Set.range (projectiveSpaceChartEmbedding K n k) ↔
      Fin.insertNth (α := fun _ ↦ K) i 1 w k ≠ 0 := by
  let I := botHomIdeal K n
  rw [range_projectiveSpaceChartEmbedding, Set.mem_ofPred_eq,
    ← Scheme.Analytification.preimage_eq_top_iff_toScheme_mem]
  have hhom := projectiveSpaceChartEmbedding_hom K n i w
  let fProj : Spec (.of K) ⟶ Proj I.quotientGrading :=
    Spec.map (CommRingCat.ofHom
      (Away.lift I.quotientGrading (quotientEvalRingHom K n (Fin.insertNth (α := fun _ ↦ K) i 1 w))
        (isUnit_quotientEvalRingHom_self K n i w))) ≫
      Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
        (I.mk_X_mem_quotientGrading i) Nat.one_pos
  have hf :
      (projectiveSpaceChartEmbedding K n i w).hom ⁻¹ᵁ projectiveSpaceBasicOpen K n k =
        fProj ⁻¹ᵁ Proj.basicOpen I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)) := by
    rw [hhom]
    rfl
  rw [hf]
  dsimp only [fProj]
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (I.mk_X_mem_quotientGrading i) Nat.one_pos
      (I.mk_X_mem_quotientGrading k) Nat.one_pos, SpecMap_preimage_basicOpen]
  let φ := Away.lift I.quotientGrading
    (quotientEvalRingHom K n (Fin.insertNth (α := fun _ ↦ K) i 1 w))
    (isUnit_quotientEvalRingHom_self K n i w)
  have hval :
      φ (Away.isLocalizationElem (I.mk_X_mem_quotientGrading i) (I.mk_X_mem_quotientGrading k)) =
        Fin.insertNth (α := fun _ ↦ K) i 1 w k := by
    have hu : (isUnit_quotientEvalRingHom_self K n i w).unit = 1 :=
      Units.ext (by
        rw [IsUnit.unit_spec, quotientEvalRingHom_mk, MvPolynomial.aeval_X,
          Fin.insertNth_apply_same, Units.val_one])
    change Away.lift I.quotientGrading _ _
      (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) 1
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k) ^ 1) _) = _
    rw [Away.lift_mk, pow_one, quotientEvalRingHom_mk, MvPolynomial.aeval_X, hu, one_pow,
      inv_one, Units.val_one, mul_one]
  change (PrimeSpectrum.basicOpen (φ _) : Opens (PrimeSpectrum K)) = ⊤ ↔ _
  rw [hval, ← top_le_iff]
  refine ⟨fun h ↦ ?_, fun h q _ ↦ ?_⟩
  · have hmem : IsLocalRing.closedPoint K ∈
        PrimeSpectrum.basicOpen (Fin.insertNth (α := fun _ ↦ K) i 1 w k) := h trivial
    rw [PrimeSpectrum.mem_basicOpen] at hmem
    exact isUnit_iff_ne_zero.mp (IsLocalRing.notMem_maximalIdeal.mp hmem)
  · rw [PrimeSpectrum.mem_basicOpen]
    exact fun h0 ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 h.isUnit)

/-- Over a field `K`, two chart points `projectiveSpaceChartEmbedding K n i w` and
`projectiveSpaceChartEmbedding K n k u` are equal if and only if their homogeneous coordinate
tuples `Fin.insertNth i 1 w` and `Fin.insertNth k 1 u` differ by a nonzero scalar in `K`. -/
theorem projectiveSpaceChartEmbedding_eq_iff {K : Type u} [Field K] {n : ℕ}
    {i k : Fin (n + 1)} {w u : Fin n → K} :
    projectiveSpaceChartEmbedding K n i w = projectiveSpaceChartEmbedding K n k u ↔
      ∃ c : K, c ≠ 0 ∧
        Fin.insertNth (α := fun _ ↦ K) i 1 w = c • Fin.insertNth (α := fun _ ↦ K) k 1 u := by
  let I := botHomIdeal K n
  let z_i : Fin (n + 1) → K := Fin.insertNth (α := fun _ ↦ K) i 1 w
  let z_k : Fin (n + 1) → K := Fin.insertNth (α := fun _ ↦ K) k 1 u
  constructor
  · intro h
    have hki : z_k i ≠ 0 := (projectiveSpaceChartEmbedding_mem_range_iff k i u).mp ⟨w, h⟩
    have hu_ki : IsUnit (quotientEvalRingHom K n z_k
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) := by
      rw [quotientEvalRingHom_mk, MvPolynomial.aeval_X]
      exact isUnit_iff_ne_zero.mpr hki
    have hhom := congrArg Scheme.Analytification.hom h
    rw [projectiveSpaceChartEmbedding_hom, projectiveSpaceChartEmbedding_hom,
      Proj.SpecMap_awayLift_awayι_eq (quotientEvalRingHom K n z_k)
        (I.mk_X_mem_quotientGrading k) Nat.one_pos (I.mk_X_mem_quotientGrading i) Nat.one_pos
        (isUnit_quotientEvalRingHom_self K n k u) hu_ki] at hhom
    obtain ⟨c, hc⟩ :=
      (Proj.SpecMap_awayLift_awayι_eq_iff (quotientEvalRingHom K n z_k)
        (quotientEvalRingHom K n z_i) (I.mk_X_mem_quotientGrading i)
        hu_ki (isUnit_quotientEvalRingHom_self K n i w)).mp hhom.symm
    refine ⟨c, c.ne_zero, funext fun r ↦ ?_⟩
    have hr := hc 1 (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X r))
      (I.mk_X_mem_quotientGrading r)
    rw [quotientEvalRingHom_mk K n z_i, quotientEvalRingHom_mk K n z_k,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, pow_one] at hr
    simpa only [Pi.smul_apply, smul_eq_mul, z_i, z_k] using hr
  · rintro ⟨c, hc0, hrel⟩
    have hrel' : z_i = c • z_k := hrel
    have hki : z_k i ≠ 0 := by
      intro h0
      have h1 := congrFun hrel' i
      simp [z_i, h0] at h1
    have hu_ki : IsUnit (quotientEvalRingHom K n z_k
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) := by
      rw [quotientEvalRingHom_mk, MvPolynomial.aeval_X]
      exact isUnit_iff_ne_zero.mpr hki
    ext1
    rw [projectiveSpaceChartEmbedding_hom, projectiveSpaceChartEmbedding_hom,
      Proj.SpecMap_awayLift_awayι_eq (quotientEvalRingHom K n z_k)
        (I.mk_X_mem_quotientGrading k) Nat.one_pos (I.mk_X_mem_quotientGrading i) Nat.one_pos
        (isUnit_quotientEvalRingHom_self K n k u) hu_ki]
    symm
    refine (Proj.SpecMap_awayLift_awayι_eq_iff (quotientEvalRingHom K n z_k)
      (quotientEvalRingHom K n z_i) (I.mk_X_mem_quotientGrading i)
      hu_ki (isUnit_quotientEvalRingHom_self K n i w)).mpr ⟨Units.mk0 c hc0, fun m a ha ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    have hhom := (MvPolynomial.mem_homogeneousSubmodule m p).mp hp
    rw [quotientEvalRingHom_mk K n z_i, quotientEvalRingHom_mk K n z_k, hrel', hhom.aeval_smul,
      smul_eq_mul]
    simp

/-- Homogeneous-ratio transition formula between the `i`-th and `k`-th standard affine charts of
`(projectiveSpace K n).Analytification K` over a field `K`. -/
theorem projectiveSpaceChartEmbedding_transition {K : Type u} [Field K] {n : ℕ}
    {i k : Fin (n + 1)} {w : Fin n → K}
    (hk : Fin.insertNth (α := fun _ ↦ K) i 1 w k ≠ 0) :
    projectiveSpaceChartEmbedding K n k
        (fun j ↦ Fin.insertNth (α := fun _ ↦ K) i 1 w (k.succAbove j) /
          Fin.insertNth (α := fun _ ↦ K) i 1 w k) =
      projectiveSpaceChartEmbedding K n i w := by
  refine projectiveSpaceChartEmbedding_eq_iff.mpr
    ⟨(Fin.insertNth (α := fun _ ↦ K) i 1 w k)⁻¹, inv_ne_zero hk, funext fun r ↦ ?_⟩
  refine Fin.succAboveCases k ?_ (fun j ↦ ?_) r
  · simp [inv_mul_cancel₀ hk]
  · simp [inv_mul_eq_div]

/-- Over any field `K`, `(projectiveSpace K 0).Analytification K` has a unique point. -/
noncomputable instance instUniqueProjectiveSpaceZeroAnalytification {K : Type u} [Field K] :
    Unique ((projectiveSpace K 0).Analytification K) where
  default := projectiveSpaceChartEmbedding K 0 0 Fin.elim0
  uniq p := by
    have hmem : p ∈ ⋃ i : Fin 1, Set.range (projectiveSpaceChartEmbedding K 0 i) := by
      rw [iUnion_range_projectiveSpaceChartEmbedding]
      exact Set.mem_univ p
    obtain ⟨i, ⟨w, rfl⟩⟩ := Set.mem_iUnion.mp hmem
    rw [Subsingleton.elim i 0, Subsingleton.elim w Fin.elim0]

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, each standard chart map `projectiveSpaceChartEmbedding K n i` is an open topological
embedding `(Fin n → K) → (projectiveSpace K n).Analytification K`. -/
theorem isOpenEmbedding_projectiveSpaceChartEmbedding (K : Type u) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n : ℕ)
    (i : Fin (n + 1)) :
    Topology.IsOpenEmbedding (projectiveSpaceChartEmbedding K n i) := by
  have heq :
      projectiveSpaceChartEmbedding K n i =
        (projectiveSpaceChartι K n i).analytificationMap ∘
          (projectiveSpaceChartAnalytificationHomeomorph K n i).symm := by
    ext w
    rw [Function.comp_apply, projectiveSpaceChartAnalytificationHomeomorph_symm_apply,
      projectiveSpaceChartEmbedding_def]
  rw [heq]
  exact (projectiveSpaceChartι K n i).isOpenEmbedding_analytificationMap.comp
    (projectiveSpaceChartAnalytificationHomeomorph K n i).symm.isOpenEmbedding

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, each standard chart map `projectiveSpaceChartEmbedding K n i` is continuous. -/
@[continuity, fun_prop]
theorem continuous_projectiveSpaceChartEmbedding (K : Type u) [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n : ℕ)
    (i : Fin (n + 1)) : Continuous (projectiveSpaceChartEmbedding K n i) :=
  (isOpenEmbedding_projectiveSpaceChartEmbedding K n i).continuous

end StandardCharts

section ComplexProjectiveSpace

private theorem affineParam_eq_iff {n : ℕ} {i k : Fin (n + 1)} {w u : Fin n → ℂ} :
    TauCeti.ComplexProjectiveSpace.affineParam i w =
        TauCeti.ComplexProjectiveSpace.affineParam k u ↔
      ∃ c : ℂ, c ≠ 0 ∧
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 w = c • Fin.insertNth (α := fun _ ↦ ℂ) k 1 u := by
  constructor
  · intro h
    have hi_mem :
        TauCeti.ComplexProjectiveSpace.affineParam i w ∈
          TauCeti.ComplexProjectiveSpace.affineOpen k := h.symm ▸ by simp
    have hc : Fin.insertNth (α := fun _ ↦ ℂ) i 1 w k ≠ 0 := by simpa using hi_mem
    refine ⟨Fin.insertNth (α := fun _ ↦ ℂ) i 1 w k, hc, funext fun r ↦ ?_⟩
    refine Fin.succAboveCases k ?_ (fun j ↦ ?_) r
    · simp
    · have hj := congrArg (fun p ↦ TauCeti.ComplexProjectiveSpace.affineChart k p j) h
      simp only [TauCeti.ComplexProjectiveSpace.affineChart_apply,
        TauCeti.ComplexProjectiveSpace.ratio_affineParam, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, div_one] at hj
      simpa only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, ← hj] using
        (mul_div_cancel₀ _ hc).symm
  · rintro ⟨c, hc0, hrel⟩
    have hi_mem :
        TauCeti.ComplexProjectiveSpace.affineParam i w ∈
          TauCeti.ComplexProjectiveSpace.affineOpen k := by
      rw [TauCeti.ComplexProjectiveSpace.affineParam_mem_affineOpen_iff, hrel]
      simp [hc0]
    have hchart :
        (fun j ↦ TauCeti.ComplexProjectiveSpace.ratio k (k.succAbove j)
          (TauCeti.ComplexProjectiveSpace.affineParam i w)) = u := by
      ext j
      rw [TauCeti.ComplexProjectiveSpace.ratio_affineParam, hrel]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same, mul_one]
      exact mul_div_cancel_left₀ (u j) hc0
    rw [← TauCeti.ComplexProjectiveSpace.affineParam_ratio k hi_mem, hchart]

private noncomputable def toComplexProjectiveSpace (n : ℕ)
    (p : (projectiveSpace ℂ n).Analytification ℂ) : TauCeti.ComplexProjectiveSpace n := by
  classical
  have hex : ∃ i : Fin (n + 1), p ∈ Set.range (projectiveSpaceChartEmbedding ℂ n i) := by
    have hmem : p ∈ ⋃ i : Fin (n + 1), Set.range (projectiveSpaceChartEmbedding ℂ n i) := by
      rw [iUnion_range_projectiveSpaceChartEmbedding]
      exact Set.mem_univ p
    exact Set.mem_iUnion.mp hmem
  exact TauCeti.ComplexProjectiveSpace.affineParam hex.choose hex.choose_spec.choose

private theorem toComplexProjectiveSpace_chart (n : ℕ) (i : Fin (n + 1)) (w : Fin n → ℂ) :
    toComplexProjectiveSpace n (projectiveSpaceChartEmbedding ℂ n i w) =
      TauCeti.ComplexProjectiveSpace.affineParam i w := by
  classical
  set p := projectiveSpaceChartEmbedding ℂ n i w
  have hex : ∃ k : Fin (n + 1), p ∈ Set.range (projectiveSpaceChartEmbedding ℂ n k) := ⟨i, w, rfl⟩
  exact affineParam_eq_iff.mpr (projectiveSpaceChartEmbedding_eq_iff.mp hex.choose_spec.choose_spec)

private noncomputable def ofComplexProjectiveSpace (n : ℕ)
    (q : TauCeti.ComplexProjectiveSpace n) : (projectiveSpace ℂ n).Analytification ℂ := by
  classical
  let k := (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q).choose
  exact projectiveSpaceChartEmbedding ℂ n k (TauCeti.ComplexProjectiveSpace.affineChart k q)

private theorem ofComplexProjectiveSpace_eq_of_mem_affineOpen (n : ℕ)
    {q : TauCeti.ComplexProjectiveSpace n} {i : Fin (n + 1)}
    (hq : q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    ofComplexProjectiveSpace n q =
      projectiveSpaceChartEmbedding ℂ n i (TauCeti.ComplexProjectiveSpace.affineChart i q) := by
  classical
  set k := (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q).choose
  have hk : q ∈ TauCeti.ComplexProjectiveSpace.affineOpen k :=
    (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q).choose_spec
  have hck :
      TauCeti.ComplexProjectiveSpace.affineParam k
        (TauCeti.ComplexProjectiveSpace.affineChart k q) = q := by
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply k q)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio k hk
  have hci :
      TauCeti.ComplexProjectiveSpace.affineParam i
        (TauCeti.ComplexProjectiveSpace.affineChart i q) = q := by
    rw [funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i q)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio i hq
  exact projectiveSpaceChartEmbedding_eq_iff.mpr (affineParam_eq_iff.mp (hck.trans hci.symm))

private theorem ofComplexProjectiveSpace_affineParam (n : ℕ) (i : Fin (n + 1)) (w : Fin n → ℂ) :
    ofComplexProjectiveSpace n (TauCeti.ComplexProjectiveSpace.affineParam i w) =
      projectiveSpaceChartEmbedding ℂ n i w := by
  rw [ofComplexProjectiveSpace_eq_of_mem_affineOpen n (i := i) (by simp)]
  congr 1
  ext j
  simp

/-- Canonical homeomorphism between the complex analytification
`(projectiveSpace ℂ n).Analytification ℂ` of algebraic projective `n`-space over `ℂ` and the
sphere-quotient topological model `TauCeti.ComplexProjectiveSpace n`. -/
@[no_expose]
noncomputable def complexProjectiveSpaceAnalytificationHomeomorph (n : ℕ) :
    (projectiveSpace ℂ n).Analytification ℂ ≃ₜ TauCeti.ComplexProjectiveSpace n where
  toFun := toComplexProjectiveSpace n
  invFun := ofComplexProjectiveSpace n
  left_inv p := by
    have hmem : p ∈ ⋃ i : Fin (n + 1), Set.range (projectiveSpaceChartEmbedding ℂ n i) := by
      rw [iUnion_range_projectiveSpaceChartEmbedding]
      exact Set.mem_univ p
    obtain ⟨i, w, rfl⟩ := Set.mem_iUnion.mp hmem
    rw [toComplexProjectiveSpace_chart, ofComplexProjectiveSpace_affineParam]
  right_inv q := by
    obtain ⟨i, hq⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q
    rw [ofComplexProjectiveSpace_eq_of_mem_affineOpen n hq, toComplexProjectiveSpace_chart,
      funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i q)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio i hq
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    have hmem : p ∈ ⋃ i : Fin (n + 1), Set.range (projectiveSpaceChartEmbedding ℂ n i) := by
      rw [iUnion_range_projectiveSpaceChartEmbedding]
      exact Set.mem_univ p
    obtain ⟨i, hp⟩ := Set.mem_iUnion.mp hmem
    let e := isOpenEmbedding_projectiveSpaceChartEmbedding ℂ n i
    let φ : Set.range (projectiveSpaceChartEmbedding ℂ n i) → TauCeti.ComplexProjectiveSpace n :=
      fun x ↦ TauCeti.ComplexProjectiveSpace.affineParam i (e.toIsEmbedding.toHomeomorph.symm x)
    have hφ : Continuous φ :=
      (TauCeti.ComplexProjectiveSpace.continuous_affineParam i).comp
        e.toIsEmbedding.toHomeomorph.symm.continuous
    have hcongr :
        ContinuousOn (toComplexProjectiveSpace n)
          (Set.range (projectiveSpaceChartEmbedding ℂ n i)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hφ.congr fun x ↦ ?_
      have hx : projectiveSpaceChartEmbedding ℂ n i (e.toIsEmbedding.toHomeomorph.symm x) = x.val :=
        congrArg Subtype.val (e.toIsEmbedding.toHomeomorph.apply_symm_apply x)
      change φ x = toComplexProjectiveSpace n x.val
      exact ((congrArg (toComplexProjectiveSpace n) hx).symm.trans
        (toComplexProjectiveSpace_chart n i _)).symm
    exact hcongr.continuousAt (e.isOpen_range.mem_nhds hp)
  continuous_invFun := by
    refine continuous_iff_continuousAt.mpr fun q ↦ ?_
    obtain ⟨i, hq⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q
    have hcont :
        ContinuousOn
          (fun x ↦ projectiveSpaceChartEmbedding ℂ n i
            (TauCeti.ComplexProjectiveSpace.affineChart i x))
          (TauCeti.ComplexProjectiveSpace.affineOpen i) :=
      (continuous_projectiveSpaceChartEmbedding ℂ n i).comp_continuousOn
        (TauCeti.ComplexProjectiveSpace.affineChart_source i ▸
          (TauCeti.ComplexProjectiveSpace.affineChart i).continuousOn)
    have hcongr :
        ContinuousOn (ofComplexProjectiveSpace n)
          (TauCeti.ComplexProjectiveSpace.affineOpen i) :=
      hcont.congr fun x hx ↦ ofComplexProjectiveSpace_eq_of_mem_affineOpen n hx
    exact hcongr.continuousAt ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i).mem_nhds hq)

/-- The canonical homeomorphism `complexProjectiveSpaceAnalytificationHomeomorph n` sends the
`i`-th standard affine chart point `projectiveSpaceChartEmbedding ℂ n i w` to
`TauCeti.ComplexProjectiveSpace.affineParam i w`. -/
@[simp, grind =]
theorem complexProjectiveSpaceAnalytificationHomeomorph_chart (n : ℕ) (i : Fin (n + 1))
    (w : Fin n → ℂ) :
    complexProjectiveSpaceAnalytificationHomeomorph n (projectiveSpaceChartEmbedding ℂ n i w) =
      TauCeti.ComplexProjectiveSpace.affineParam i w :=
  toComplexProjectiveSpace_chart n i w

/-- The inverse of `complexProjectiveSpaceAnalytificationHomeomorph n` sends
`TauCeti.ComplexProjectiveSpace.affineParam i w` to `projectiveSpaceChartEmbedding ℂ n i w`. -/
@[simp, grind =]
theorem complexProjectiveSpaceAnalytificationHomeomorph_symm_affineParam (n : ℕ) (i : Fin (n + 1))
    (w : Fin n → ℂ) :
    (complexProjectiveSpaceAnalytificationHomeomorph n).symm
        (TauCeti.ComplexProjectiveSpace.affineParam i w) =
      projectiveSpaceChartEmbedding ℂ n i w :=
  ofComplexProjectiveSpace_affineParam n i w

/-- Under `complexProjectiveSpaceAnalytificationHomeomorph n`, the image of the `i`-th standard
affine chart range is `TauCeti.ComplexProjectiveSpace.affineOpen i`. -/
@[simp]
theorem image_complexProjectiveSpaceAnalytificationHomeomorph_range_chart (n : ℕ)
    (i : Fin (n + 1)) :
    complexProjectiveSpaceAnalytificationHomeomorph n ''
        Set.range (projectiveSpaceChartEmbedding ℂ n i) =
      TauCeti.ComplexProjectiveSpace.affineOpen i := by
  ext q
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    simp
  · intro hq
    refine ⟨projectiveSpaceChartEmbedding ℂ n i
      (TauCeti.ComplexProjectiveSpace.affineChart i q), ⟨_, rfl⟩, ?_⟩
    rw [complexProjectiveSpaceAnalytificationHomeomorph_chart,
      funext (TauCeti.ComplexProjectiveSpace.affineChart_apply i q)]
    exact TauCeti.ComplexProjectiveSpace.affineParam_ratio i hq

/-- Complex projective `n`-space `(projectiveSpace ℂ n).Analytification ℂ` is compact. -/
theorem compactSpace_complexProjectiveSpaceAnalytification (n : ℕ) :
    CompactSpace ((projectiveSpace ℂ n).Analytification ℂ) :=
  (complexProjectiveSpaceAnalytificationHomeomorph n).symm.compactSpace

/-- Complex projective `n`-space `(projectiveSpace ℂ n).Analytification ℂ` is Hausdorff. -/
instance instT2SpaceComplexProjectiveSpaceAnalytification (n : ℕ) :
    T2Space ((projectiveSpace ℂ n).Analytification ℂ) :=
  (complexProjectiveSpaceAnalytificationHomeomorph n).symm.t2Space

/-- Complex projective `n`-space `(projectiveSpace ℂ n).Analytification ℂ` is path-connected. -/
instance instPathConnectedSpaceComplexProjectiveSpaceAnalytification (n : ℕ) :
    PathConnectedSpace ((projectiveSpace ℂ n).Analytification ℂ) :=
  (complexProjectiveSpaceAnalytificationHomeomorph n).symm.surjective.pathConnectedSpace
    (complexProjectiveSpaceAnalytificationHomeomorph n).symm.continuous

end ComplexProjectiveSpace

section PolydiscCompactness

/-- Over any nontrivially normed field `K`, `(projectiveSpace K n).Analytification K` is covered by
the images of the `n + 1` closed unit polydiscs `Metric.closedBall (0 : Fin n → K) 1` under the
standard affine chart embeddings. -/
theorem projectiveSpace_covered_by_unitPolydiscs (K : Type u) [NontriviallyNormedField K]
    (n : ℕ) :
    (⋃ i : Fin (n + 1), projectiveSpaceChartEmbedding K n i '' Metric.closedBall 0 1) =
      Set.univ := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hmem : p ∈ ⋃ k : Fin (n + 1), Set.range (projectiveSpaceChartEmbedding K n k) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]
    exact Set.mem_univ p
  obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.mp hmem
  let z : Fin (n + 1) → K := Fin.insertNth (α := fun _ ↦ K) k 1 w
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun r ↦ ‖z r‖) Finset.univ_nonempty
  have hzk : ‖z k‖ = 1 := by simp [z]
  have hzi_pos : 0 < ‖z i‖ := zero_lt_one.trans_le (hzk ▸ hmax k (Finset.mem_univ k))
  have hzi_ne : z i ≠ 0 := norm_pos_iff.mp hzi_pos
  refine ⟨i, fun r ↦ z (i.succAbove r) / z i, ?_, projectiveSpaceChartEmbedding_transition hzi_ne⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro r
  rw [norm_div, div_le_one hzi_pos]
  exact hmax (i.succAbove r) (Finset.mem_univ _)

/-- Over a proper nontrivially normed field `K`, the analytification
`(projectiveSpace K n).Analytification K` of projective `n`-space is compact. -/
instance instCompactSpaceProjectiveSpaceAnalytification {K : Type u}
    [NontriviallyNormedField K] [ProperSpace K] (n : ℕ) :
    CompactSpace ((projectiveSpace K n).Analytification K) where
  isCompact_univ := by
    rw [← projectiveSpace_covered_by_unitPolydiscs K n]
    exact isCompact_iUnion fun i ↦
      (isCompact_closedBall (0 : Fin n → K) 1).image
        (continuous_projectiveSpaceChartEmbedding K n i)

end PolydiscCompactness

section Witnesses

/-- Witness: the complex analytification `(projectiveSpace ℂ 0).Analytification ℂ` of `ℙ⁰_ℂ` is a
subsingleton. -/
theorem subsingleton_analytification_projectiveSpace_zero_complex :
    Subsingleton ((projectiveSpace ℂ 0).Analytification ℂ) := inferInstance

/-- Witness: the complex analytification `(projectiveSpace ℂ 1).Analytification ℂ` of `ℙ¹_ℂ` is
nontrivial. -/
theorem nontrivial_analytification_projectiveLine_complex :
    Nontrivial ((projectiveSpace ℂ 1).Analytification ℂ) := inferInstance

/-- Witness: the complex analytification `(projectiveSpace ℂ 1).Analytification ℂ` of `ℙ¹_ℂ` is
compact. -/
theorem compactSpace_analytification_projectiveLine_complex :
    CompactSpace ((projectiveSpace ℂ 1).Analytification ℂ) := inferInstance

/-- Witness: the complex analytification `(projectiveSpace ℂ 1).Analytification ℂ` of `ℙ¹_ℂ` is
Hausdorff. -/
theorem t2Space_analytification_projectiveLine_complex :
    T2Space ((projectiveSpace ℂ 1).Analytification ℂ) := inferInstance

/-- Witness: the complex analytification `(projectiveSpace ℂ 1).Analytification ℂ` of `ℙ¹_ℂ` is
path-connected. -/
theorem pathConnectedSpace_analytification_projectiveLine_complex :
    PathConnectedSpace ((projectiveSpace ℂ 1).Analytification ℂ) := inferInstance

end Witnesses

end AlgebraicGeometry

end
