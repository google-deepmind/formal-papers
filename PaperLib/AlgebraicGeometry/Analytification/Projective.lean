module

public import PaperLib.AlgebraicGeometry.Analytification.Morphism
public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Compactness and Hausdorffness of Analytifications of Projective Schemes

Over a proper nontrivially normed field `K` (such as `ℂ`, `ℝ`, or a nonarchimedean local field),
this module proves that the analytification `X.Analytification K` of any projective `K`-scheme `X`
(`Scheme.IsProjectiveOver K (X := X)`) is compact and Hausdorff (`T₂`).

For any finitely generated `K`-module `M`, choosing a finite `K`-basis when `M` is nontrivial
identifies `Proj (Sym_K M) ≅ projectiveSpace K n` over `Spec K` and transfers polydisc compactness
from `(projectiveSpace K n).Analytification K`, while when `M` is subsingleton `Proj (Sym_K M)` and
its analytification are empty and hence compact. Every projective `K`-scheme `X` admits a closed
immersion over `Spec K` into `Proj (Sym_K M)` for a finite `K`-module `M`, inducing a closed
topological embedding `X.Analytification K → (Proj (Sym_K M)).Analytification K` and hence
compactness, while properness of `X ↘ Spec K` implies separatedness and `T₂`. For every homogeneous
ideal `I` of `MvPolynomial (Fin (n + 1)) K`, we construct the canonical closed immersion
`projQuotientGradingι I : Proj I.quotientGrading ⟶ projectiveSpace K n` over `Spec K` and deduce
`Scheme.IsProjectiveOver K`, compactness, and Hausdorffness of
`(Proj I.quotientGrading).Analytification K`.

## Main declarations

- `AlgebraicGeometry.Scheme.Analytification.instIsEmptyOfIsEmpty`: emptiness of
  `X.Analytification K` for an empty `K`-scheme `X` over a nontrivial commutative ring `K`.
- `AlgebraicGeometry.instIsEmptyProjSymmetricAlgebraOfSubsingleton`: emptiness of `Proj (Sym_R M)`
  for a subsingleton `R`-module `M`.
- `AlgebraicGeometry.instCompactSpaceProjSymmetricAlgebraAnalytification`: compactness of
  `(Proj (Sym_K M)).Analytification K` for a finite `K`-module `M` over a proper nontrivially
  normed field `K`.
- `AlgebraicGeometry.Scheme.Analytification.instCompactSpaceOfIsProjectiveOver`: compactness of
  `X.Analytification K` for any projective `K`-scheme `X` over a proper nontrivially normed
  field `K`.
- `AlgebraicGeometry.Scheme.Analytification.t2Space_of_isProjectiveOver`: Hausdorffness of
  `X.Analytification K` for any projective `K`-scheme `X` over a `T₁` topological field `K` with
  continuous ring operations and continuous nonzero inversion.
- `AlgebraicGeometry.Scheme.Analytification.compactSpace_and_t2Space_of_isProjectiveOver`: combined
  compactness and Hausdorffness of `X.Analytification K` for projective `K`-schemes over proper
  nontrivially normed fields.
- `AlgebraicGeometry.projQuotientGradingι`: canonical closed immersion
  `Proj I.quotientGrading ⟶ projectiveSpace K n` over `Spec K`.
- `AlgebraicGeometry.instIsClosedImmersionProjQuotientGradingι`: `projQuotientGradingι I` is a
  closed immersion.
- `AlgebraicGeometry.instIsOverProjQuotientGradingι`: `projQuotientGradingι I` is a morphism over
  `Spec K`.
- `AlgebraicGeometry.projQuotientGradingι_preimage_projectiveSpaceBasicOpen`: preimage of the `i`-th
  standard affine open `projectiveSpaceBasicOpen K n i` along `projQuotientGradingι I`.
- `AlgebraicGeometry.instIsProjectiveOverProjQuotientGrading`: projectivity of
  `Proj I.quotientGrading` over any commutative ring `K`.
- `AlgebraicGeometry.isClosedEmbedding_analytificationMap_projQuotientGradingι`: closed topological
  embedding induced by `projQuotientGradingι I` on analytifications.
- `AlgebraicGeometry.instCompactSpaceProjQuotientGradingAnalytification`: compactness of
  `(Proj I.quotientGrading).Analytification K` over a proper nontrivially normed field `K`.
- `AlgebraicGeometry.t2Space_projQuotientGradingAnalytification`: Hausdorffness of
  `(Proj I.quotientGrading).Analytification K` over a `T₁` topological field `K` with continuous
  ring operations and continuous nonzero inversion.
- `AlgebraicGeometry.projectiveSpaceChartEmbedding_mem_range_projQuotientGradingι`: affine chart
  characterization of the analytic image of `projQuotientGradingι I` as the common vanishing locus
  of `I`.
- `AlgebraicGeometry.projConicIdeal`: homogeneous ideal `(Z₁ Z₀ - Z₂²)` of the standard plane conic
  in `ℙ²_K`.
- `AlgebraicGeometry.nontrivial_analytification_conic_complex`,
  `AlgebraicGeometry.compactSpace_and_t2Space_analytification_conic_complex`,
  `AlgebraicGeometry.not_isProjectiveOver_affineLine_complex`: complex conic compactness/Hausdorff
  witnesses and non-projectivity of the complex affine line.
- `AlgebraicGeometry.nontrivial_analytification_conic_real`,
  `AlgebraicGeometry.compactSpace_and_t2Space_analytification_conic_real`,
  `AlgebraicGeometry.not_isProjectiveOver_affineLine_real`: real conic compactness/Hausdorff
  witnesses and non-projectivity of the real affine line.
- `AlgebraicGeometry.nontrivial_analytification_projSymmetricAlgebra_real`,
  `AlgebraicGeometry.compactSpace_and_t2Space_projSymmetricAlgebra_real`,
  `AlgebraicGeometry.isEmpty_analytification_projSymmetricAlgebra_punit_complex`: real and empty
  complex `Proj (Sym_K M)` witnesses.

## References

* Philip Engel, Salim Tayou, *On the non-abelian Hodge locus I*, arXiv:2305.00943 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

/-! ### Empty schemes and symmetric algebras of subsingleton modules -/

/-- Over a nontrivial commutative ring `K`, the analytification `X.Analytification K` of an empty
scheme `X` over `Spec K` is empty. -/
instance Scheme.Analytification.instIsEmptyOfIsEmpty {K : Type u} [CommRing K] [Nontrivial K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsEmpty X] :
    IsEmpty (X.Analytification K) :=
  ⟨fun p ↦ Nonempty.elim inferInstance fun q ↦ IsEmpty.elim ‹IsEmpty X› (p.hom q)⟩

/-- For a subsingleton module `M` over a commutative ring `R`, the projective spectrum
`Proj (Sym_R M)` is empty. -/
instance instIsEmptyProjSymmetricAlgebraOfSubsingleton {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] [Subsingleton M] :
    IsEmpty (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) := by
  refine ⟨fun x ↦ ?_⟩
  have hspan : Submodule.span R (Set.range (Empty.elim : Empty → M)) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun m ↦ Subsingleton.elim m 0 ▸ zero_mem _
  have htop := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M Empty.elim hspan
  rw [iSup_of_empty] at htop
  have hx : x ∈ (⊤ : (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)).Opens) := trivial
  rw [← htop] at hx
  exact hx

/-! ### Compactness of `Proj (Sym_K M)` over proper normed fields -/

/-- Over a proper nontrivially normed field `K`, the analytification of `Proj (Sym_K M)` for any
finitely generated `K`-module `M` is compact. -/
instance instCompactSpaceProjSymmetricAlgebraAnalytification {K M : Type u}
    [NontriviallyNormedField K] [ProperSpace K] [AddCommMonoid M] [Module K M]
    [Module.Finite K M] :
    CompactSpace
      ((Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K M)).Analytification K) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let b₀ := Module.Basis.ofVectorSpace K M
  let ι := Module.Basis.ofVectorSpaceIndex K M
  have : Finite ι := Module.Finite.finite_basis b₀
  let : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have : Subsingleton M := b₀.repr.toEquiv.subsingleton
    infer_instance
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    let b : Module.Basis (Fin (n + 1)) K M := b₀.reindex (Fintype.equivFinOfCardEq hn)
    exact (Scheme.Iso.analytificationHomeomorph
      (projSymmetricAlgebraIsoProjectiveSpace b)).symm.compactSpace

/-! ### Compactness and Hausdorffness of arbitrary projective `K`-schemes -/

namespace Scheme.Analytification

/-- Over a proper nontrivially normed field `K`, the analytification `X.Analytification K` of any
projective scheme `X` over `Spec K` is compact. -/
instance instCompactSpaceOfIsProjectiveOver {K : Type u} [NontriviallyNormedField K]
    [ProperSpace K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.IsProjectiveOver K (X := X)] :
    CompactSpace (X.Analytification K) := by
  obtain ⟨M, hAdd, hMod, hFin, i, hClosed, hOver⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion (R := K) (X := X)
  exact (i.isClosedEmbedding_analytificationMap (K := K)).compactSpace

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytification `X.Analytification K` of any projective scheme `X` over `Spec K` is
Hausdorff (`T₂`). -/
theorem t2Space_of_isProjectiveOver {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.IsProjectiveOver K (X := X)] :
    T2Space (X.Analytification K) :=
  inferInstance

/-- Over a proper nontrivially normed field `K`, the analytification `X.Analytification K` of any
projective scheme `X` over `Spec K` is both compact and Hausdorff (`T₂`). -/
theorem compactSpace_and_t2Space_of_isProjectiveOver {K : Type u} [NontriviallyNormedField K]
    [ProperSpace K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.IsProjectiveOver K (X := X)] :
    CompactSpace (X.Analytification K) ∧ T2Space (X.Analytification K) :=
  ⟨inferInstance, inferInstance⟩

end Scheme.Analytification

/-! ### Projectivity, compactness, and Hausdorffness of `Proj (K[Z₀, …, Zₙ] ⧸ I)` -/

section ProjQuotientGrading

section CommRing

variable {K : Type u} [CommRing K] {n : ℕ}
  (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

private noncomputable def quotientBotToQuotientGradedHom :
    (⊥ : HomogeneousIdeal
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)).quotientGrading →+*ᵍ
      I.quotientGrading where
  toRingHom := Ideal.quotientMap I.toIdeal (RingHom.id _) bot_le
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    simpa only [Ideal.quotientMap_mk, RingHom.id_apply] using
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hp

private theorem quotientBotToQuotientGradedHom_mk (p : MvPolynomial (Fin (n + 1)) K) :
    quotientBotToQuotientGradedHom I
        (Ideal.Quotient.mk
          (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)).toIdeal p) =
      Ideal.Quotient.mk I.toIdeal p :=
  Ideal.quotientMap_mk (H := bot_le)

private theorem quotientBotToQuotientGradedHom_surjective :
    Function.Surjective (quotientBotToQuotientGradedHom I) := fun y ↦ by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ p, quotientBotToQuotientGradedHom_mk I p⟩

/-- Canonical closed immersion `Proj I.quotientGrading ⟶ projectiveSpace K n` over `Spec K` cut out
by a homogeneous ideal `I` of `MvPolynomial (Fin (n + 1)) K`. -/
noncomputable def projQuotientGradingι :
    Proj I.quotientGrading ⟶ projectiveSpace K n :=
  Proj.map (quotientBotToQuotientGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (quotientBotToQuotientGradedHom_surjective I))

/-- For every homogeneous ideal `I`, `projQuotientGradingι I` is a closed immersion into
`projectiveSpace K n`. -/
instance instIsClosedImmersionProjQuotientGradingι :
    IsClosedImmersion (projQuotientGradingι I) :=
  Proj.isClosedImmersion_map (quotientBotToQuotientGradedHom I) _
    (quotientBotToQuotientGradedHom_surjective I)

/-- For every homogeneous ideal `I`, `projQuotientGradingι I` is a morphism over `Spec K`. -/
instance instIsOverProjQuotientGradingι :
    Scheme.Hom.IsOver (projQuotientGradingι I) (Spec (.of K)) where
  comp_over := by
    rw [projQuotientGradingι, over_projectiveSpace, I.over_proj_quotientGrading]
    refine Proj.map_toSpecCoeff _ (quotientBotToQuotientGradedHom I) _ fun r ↦ Subtype.ext ?_
    exact quotientBotToQuotientGradedHom_mk I (MvPolynomial.C r)

/-- Pulling back the `i`-th standard affine open `projectiveSpaceBasicOpen K n i` along
`projQuotientGradingι I` yields the basic open `D₊(Zᵢ mod I)` on `Proj I.quotientGrading`. -/
@[simp, grind =]
theorem projQuotientGradingι_preimage_projectiveSpaceBasicOpen (i : Fin (n + 1)) :
    projQuotientGradingι I ⁻¹ᵁ projectiveSpaceBasicOpen K n i =
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) := by
  change Proj.map (quotientBotToQuotientGradedHom I) _ ⁻¹ᵁ
      Proj.basicOpen _ (Ideal.Quotient.mk _ (MvPolynomial.X i)) = _
  rw [Proj.map_preimage_basicOpen, quotientBotToQuotientGradedHom_mk]

/-- For every homogeneous ideal `I` of `MvPolynomial (Fin (n + 1)) K`, the closed subscheme
`Proj I.quotientGrading` is projective over `K`. -/
instance instIsProjectiveOverProjQuotientGrading :
    Scheme.IsProjectiveOver K (X := Proj I.quotientGrading) :=
  Scheme.IsProjectiveOver.of_isClosedImmersion K (projQuotientGradingι I)

end CommRing

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, `projQuotientGradingι I` induces a closed topological embedding on analytifications. -/
theorem isClosedEmbedding_analytificationMap_projQuotientGradingι {K : Type u} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    Topology.IsClosedEmbedding ((projQuotientGradingι I).analytificationMap (K := K)) :=
  (projQuotientGradingι I).isClosedEmbedding_analytificationMap

/-- Over a proper nontrivially normed field `K`, `(Proj I.quotientGrading).Analytification K` is
compact for every homogeneous ideal `I` of `MvPolynomial (Fin (n + 1)) K`. -/
instance instCompactSpaceProjQuotientGradingAnalytification {K : Type u}
    [NontriviallyNormedField K] [ProperSpace K] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    CompactSpace ((Proj I.quotientGrading).Analytification K) :=
  Scheme.Analytification.instCompactSpaceOfIsProjectiveOver

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, `(Proj I.quotientGrading).Analytification K` is Hausdorff (`T₂`) for every homogeneous
ideal `I` of `MvPolynomial (Fin (n + 1)) K`. -/
theorem t2Space_projQuotientGradingAnalytification {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) :
    T2Space ((Proj I.quotientGrading).Analytification K) :=
  inferInstance

private noncomputable def projQuotientChartPoint {K : Type u} [CommRing K] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) (i : Fin (n + 1))
    (w : Fin n → K)
    (hw : ∀ p ∈ I.toIdeal, MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ K) i 1 w) p = 0) :
    (Proj I.quotientGrading).Analytification K := by
  have hker : I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := K) i)) ≤
      RingHom.ker (MvPolynomial.aeval w).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change MvPolynomial.aeval w (TauCeti.dehomogenize i p) = 0
    rw [TauCeti.aeval_dehomogenize]
    exact hw p hp
  let φ : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) →ₐ[K] K :=
    (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval w) fun q hq ↦ RingHom.mem_ker.mp (hker hq)).comp
      (I.awayEquivDehomogenize i).toAlgHom
  let j := Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
    (I.mk_X_mem_quotientGrading i) Nat.one_pos
  have : Scheme.Hom.IsOver j (Spec (.of K)) := ⟨by
    change j ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.awayι_toSpecCoeff, specOverSpec_over]⟩
  exact j.analytificationMap (Spec.analytificationEquivAlgHom.symm φ)

private theorem projQuotientChartPoint_eq_iff {K : Type u} [CommRing K] {n : ℕ}
    {I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)} {i : Fin (n + 1)}
    {w₁ w₂ : Fin n → K}
    {hw₁ : ∀ p ∈ I.toIdeal, MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ K) i 1 w₁) p = 0}
    {hw₂ : ∀ p ∈ I.toIdeal, MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ K) i 1 w₂) p = 0} :
    projQuotientChartPoint I i w₁ hw₁ = projQuotientChartPoint I i w₂ hw₂ ↔ w₁ = w₂ := by
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ by subst h; rfl⟩
  let j := Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
    (I.mk_X_mem_quotientGrading i) Nat.one_pos
  have : Scheme.Hom.IsOver j (Spec (.of K)) := ⟨by
    change j ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.awayι_toSpecCoeff, specOverSpec_over]⟩
  have hspec := j.analytificationMap_injective h
  have halg := congrArg (fun p ↦ Spec.analytificationEquivAlgHom p
    ((I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (MvPolynomial.X r)))) hspec
  simp only [Equiv.apply_symm_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply] at halg
  change MvPolynomial.aeval w₁ (MvPolynomial.X r) = MvPolynomial.aeval w₂ (MvPolynomial.X r) at halg
  simpa only [MvPolynomial.aeval_X] using halg

/-- A standard affine chart point `projectiveSpaceChartEmbedding K n i w` lies in the image of
`(projQuotientGradingι I).analytificationMap` if and only if every polynomial in `I` vanishes at
`Fin.insertNth i 1 w`. -/
theorem projectiveSpaceChartEmbedding_mem_range_projQuotientGradingι
    {K : Type u} [Field K] {n : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
    (i : Fin (n + 1)) (w : Fin n → K) :
    projectiveSpaceChartEmbedding K n i w ∈
        Set.range ((projQuotientGradingι I).analytificationMap (K := K)) ↔
      ∀ p ∈ I.toIdeal, MvPolynomial.aeval (Fin.insertNth (α := fun _ ↦ K) i 1 w) p = 0 := by
  let B := (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))
  let jI : Spec (.of (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)))) ⟶
      Proj I.quotientGrading :=
    Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))
      (I.mk_X_mem_quotientGrading i) Nat.one_pos
  have : IsOpenImmersion jI := inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ _ _))
  have : Scheme.Hom.IsOver jI (Spec (.of K)) := ⟨by
    change Proj.awayι _ _ _ _ ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.awayι_toSpecCoeff, specOverSpec_over]⟩
  let jB : Spec (.of (Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)))) ⟶
      projectiveSpace K n :=
    Proj.awayι B.quotientGrading (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i))
      (B.mk_X_mem_quotientGrading i) Nat.one_pos
  have : Mono jB := inferInstanceAs (Mono (Proj.awayι _ _ _ _))
  let awayMap : Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)) →+*
      Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) :=
    Away.map (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i))
  have hsq : jI ≫ projQuotientGradingι I = Spec.map (CommRingCat.ofHom awayMap) ≫ jB := by
    change Proj.awayι _ _ _ _ ≫ Proj.map (quotientBotToQuotientGradedHom I) _ = _
    exact Proj.awayι_comp_map (quotientBotToQuotientGradedHom I) _ Nat.one_pos
      (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)) (B.mk_X_mem_quotientGrading i)
  let z : Fin (n + 1) → K := Fin.insertNth (α := fun _ ↦ K) i 1 w
  let evB : Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)) →+* K :=
    Away.lift B.quotientGrading (quotientEvalRingHom K n z)
      (isUnit_quotientEvalRingHom_self K n i w)
  have hu1 : (isUnit_quotientEvalRingHom_self K n i w).unit = 1 :=
    Units.ext (by
      rw [IsUnit.unit_spec, quotientEvalRingHom_mk, MvPolynomial.aeval_X,
        Fin.insertNth_apply_same, Units.val_one])
  constructor
  · rintro ⟨q, hq⟩ p hp
    have hqOpen : q.toScheme ∈ Proj.basicOpen I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) := by
      rw [← projQuotientGradingι_preimage_projectiveSpaceBasicOpen (K := K) I i]
      have hmem : (projQuotientGradingι I).analytificationMap q ∈
          Set.range (projectiveSpaceChartEmbedding K n i) := ⟨w, hq.symm⟩
      rw [range_projectiveSpaceChartEmbedding] at hmem
      exact hmem
    have hqRange : q ∈ Set.range (jI.analytificationMap (K := K)) := by
      rw [jI.range_analytificationMap_of_isOpenImmersion]
      have hop : jI.opensRange =
          Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) := by
        change (Proj.awayι _ _ _ _).opensRange = _
        rw [Proj.opensRange_awayι]
      rwa [hop]
    obtain ⟨q₀, rfl⟩ := hqRange
    let ψ : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) →ₐ[K] K :=
      Spec.analytificationEquivAlgHom q₀
    have hhom : Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp awayMap)) ≫ jB =
        Spec.map (CommRingCat.ofHom evB) ≫ jB := by
      have h1 : Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp awayMap)) ≫ jB =
          ((projQuotientGradingι I).analytificationMap (jI.analytificationMap q₀)).hom := by
        rw [Scheme.Hom.analytificationMap_hom, Scheme.Hom.analytificationMap_hom, Category.assoc,
          hsq, ← Category.assoc, CommRingCat.ofHom_comp, Spec.map_comp]
        congr 1
        rw [← Spec.analytificationEquivAlgHom_symm_hom (φ := ψ), Equiv.symm_apply_apply]
      rw [h1, hq, projectiveSpaceChartEmbedding_hom]
      rfl
    have hspec : Spec.map (CommRingCat.ofHom (ψ.toRingHom.comp awayMap)) =
        Spec.map (CommRingCat.ofHom evB) := (cancel_mono jB).mp hhom
    have hring : ψ.toRingHom.comp awayMap = evB :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
    have hhom_vanish : ∀ (d : ℕ) (r : MvPolynomial (Fin (n + 1)) K),
        r ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d → r ∈ I.toIdeal →
        MvPolynomial.aeval z r = 0 := by
      intro d r hrd hrI
      have hrB : Ideal.Quotient.mk B.toIdeal r ∈ B.quotientGrading (d • 1) := by
        simpa only [smul_eq_mul, mul_one] using
          TauCeti.GradedAlgebra.mk_mem_quotientPiece _ B.toIdeal hrd
      let a : Away B.quotientGrading (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)) :=
        Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading i) d
          (Ideal.Quotient.mk B.toIdeal r) hrB
      have h0 : awayMap a = 0 := by
        change Away.map (quotientBotToQuotientGradedHom I) _ (Away.mk _ _ _ _ _) = 0
        rw [Away.map_mk]
        have hr0 : (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal r) = 0 := by
          rw [quotientBotToQuotientGradedHom_mk]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hrI
        ext
        simp only [Away.val_mk, hr0, Localization.mk_zero, HomogeneousLocalization.val_zero]
      have hev : evB a = MvPolynomial.aeval z r := by
        change Away.lift B.quotientGrading (quotientEvalRingHom K n z)
          (isUnit_quotientEvalRingHom_self K n i w) (Away.mk _ _ _ _ _) = _
        rw [Away.lift_mk, quotientEvalRingHom_mk, hu1, one_pow, inv_one, Units.val_one, mul_one]
      have hval := RingHom.congr_fun hring a
      rw [RingHom.comp_apply, h0, map_zero, hev] at hval
      exact hval.symm
    classical
    rw [← DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) p,
      map_sum]
    exact Finset.sum_eq_zero fun d _ ↦
      hhom_vanish d _ ((DirectSum.decompose _ p) d).property (I.is_homogeneous' d hp)
  · intro hI
    refine ⟨projQuotientChartPoint I i w hI, ?_⟩
    ext1
    change (projQuotientChartPoint I i w hI).hom ≫ projQuotientGradingι I =
      (projectiveSpaceChartEmbedding K n i w).hom
    rw [projQuotientChartPoint, Scheme.Hom.analytificationMap_hom, Category.assoc, hsq,
      ← Category.assoc, Spec.analytificationEquivAlgHom_symm_hom, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, projectiveSpaceChartEmbedding_hom]
    congr 2
    apply CommRingCat.hom_ext
    ext x
    obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective _ (B.mk_X_mem_quotientGrading i) x
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hb
    have hIdeh : ∀ a ∈ Ideal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := K) i))
        I.toIdeal, MvPolynomial.aeval w a = 0 := fun a ha ↦
      RingHom.mem_ker.mp ((Ideal.map_le_iff_le_comap.mpr fun p hp ↦ by
        change MvPolynomial.aeval w (TauCeti.dehomogenize i p) = 0
        rw [TauCeti.aeval_dehomogenize]
        exact hI p hp) ha)
    change Ideal.Quotient.liftₐ _ (MvPolynomial.aeval w) hIdeh
        (I.awayEquivDehomogenize i (awayMap (Away.mk _ _ _ _ _))) = evB (Away.mk _ _ _ _ _)
    have hmap : awayMap (Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading i) m
        (Ideal.Quotient.mk B.toIdeal p) hb) =
        Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) m
          (Ideal.Quotient.mk I.toIdeal p)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hp) := by
      have hp1 : (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal p) =
          Ideal.Quotient.mk I.toIdeal p := quotientBotToQuotientGradedHom_mk I p
      have hX1 :
          (quotientBotToQuotientGradedHom I) (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X i)) =
          Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i) :=
        quotientBotToQuotientGradedHom_mk I (MvPolynomial.X i)
      change Away.map (quotientBotToQuotientGradedHom I) _ (Away.mk _ _ _ _ _) = _
      rw [Away.map_mk]
      ext
      change Localization.mk _ _ = Localization.mk _ _
      simp only [hp1, hX1]
    rw [hmap, HomogeneousIdeal.awayEquivDehomogenize_mk]
    have hlift : Ideal.Quotient.liftₐ
        (Ideal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := K) i)) I.toIdeal)
        (MvPolynomial.aeval w) hIdeh
        (Ideal.Quotient.mk
          (Ideal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := K) i)) I.toIdeal)
          (TauCeti.dehomogenize i p)) = MvPolynomial.aeval z p := by
      have hc := AlgHom.congr_fun
        (Ideal.Quotient.liftₐ_comp
          (Ideal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := K) i)) I.toIdeal)
          (MvPolynomial.aeval w) hIdeh) (TauCeti.dehomogenize i p)
      exact hc.trans (TauCeti.aeval_dehomogenize i p w)
    rw [hlift]
    change MvPolynomial.aeval z p = Away.lift B.quotientGrading (quotientEvalRingHom K n z)
      (isUnit_quotientEvalRingHom_self K n i w) (Away.mk _ _ _ _ _)
    rw [Away.lift_mk, quotientEvalRingHom_mk, hu1, one_pow, inv_one, Units.val_one, mul_one]

end ProjQuotientGrading

/-! ### Domain-authentic witnesses -/

section Witnesses

/-- The homogeneous ideal `(Z₁ Z₀ - Z₂²)` of `MvPolynomial (Fin 3) K` cutting out the standard
plane conic in `ℙ²_K`. -/
noncomputable def projConicIdeal (K : Type u) [CommRing K] :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) K) :=
  ⟨Ideal.span {MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 2 ^ 2},
    Ideal.homogeneous_span _ _ fun p hp ↦ by
      rw [Set.mem_singleton_iff.mp hp]
      refine ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr ?_⟩
      have h10 : (MvPolynomial.X 1 * MvPolynomial.X 0 : MvPolynomial (Fin 3) K).IsHomogeneous 2 :=
        (MvPolynomial.isHomogeneous_X K 1).mul (MvPolynomial.isHomogeneous_X K 0)
      have h22 : (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 3) K).IsHomogeneous 2 := by
        simpa only [sq] using
          (MvPolynomial.isHomogeneous_X K 2).mul (MvPolynomial.isHomogeneous_X K 2)
      exact h10.sub h22⟩

/-- Definitional characterization of the underlying ideal of `projConicIdeal K` as the principal
ideal generated by `Z₁ Z₀ - Z₂²`. -/
theorem projConicIdeal_def (K : Type u) [CommRing K] :
    (projConicIdeal K).toIdeal =
      Ideal.span {MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 2 ^ 2} := by
  rfl

private theorem conic_point_mem {K : Type u} [CommRing K] (c : K) :
    ∀ p ∈ (projConicIdeal K).toIdeal,
      MvPolynomial.aeval
        (Fin.insertNth (α := fun _ ↦ K) (0 : Fin 3) 1 (fun j : Fin 2 ↦ if j = 0 then c ^ 2 else c))
        p = 0 := by
  intro p hp
  rw [projConicIdeal_def] at hp
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  let w : Fin 2 → K := fun j ↦ if j = 0 then c ^ 2 else c
  let z : Fin 3 → K := Fin.insertNth (α := fun _ ↦ K) 0 1 w
  have hz0 : z 0 = 1 := Fin.insertNth_apply_same (α := fun _ ↦ K) 0 1 w
  have hz1 : z 1 = c ^ 2 := Fin.insertNth_apply_succAbove (α := fun _ ↦ K) 0 1 w 0
  have hz2 : z 2 = c := Fin.insertNth_apply_succAbove (α := fun _ ↦ K) 0 1 w 1
  change MvPolynomial.aeval z ((MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 2 ^ 2) * q) = 0
  rw [map_mul, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, hz0, hz1, hz2, mul_one, sub_self, zero_mul]

private theorem nontrivial_analytification_conic_of_nontrivial (K : Type u) [CommRing K]
    [Nontrivial K] :
    Nontrivial ((Proj (projConicIdeal K).quotientGrading).Analytification K) := by
  refine ⟨projQuotientChartPoint (projConicIdeal K) 0 _ (conic_point_mem (0 : K)),
    projQuotientChartPoint (projConicIdeal K) 0 _ (conic_point_mem (1 : K)), fun h ↦ ?_⟩
  have hw := congrFun (projQuotientChartPoint_eq_iff.mp h) 1
  dsimp at hw
  exact zero_ne_one hw

/-- Witness: the complex analytification of the projective plane conic
`Proj (projConicIdeal ℂ).quotientGrading` is nontrivial. -/
theorem nontrivial_analytification_conic_complex :
    Nontrivial ((Proj (projConicIdeal ℂ).quotientGrading).Analytification ℂ) :=
  nontrivial_analytification_conic_of_nontrivial ℂ

/-- Witness: the complex analytification of the projective plane conic
`Proj (projConicIdeal ℂ).quotientGrading` is compact and Hausdorff (`T₂`). -/
theorem compactSpace_and_t2Space_analytification_conic_complex :
    CompactSpace ((Proj (projConicIdeal ℂ).quotientGrading).Analytification ℂ) ∧
      T2Space ((Proj (projConicIdeal ℂ).quotientGrading).Analytification ℂ) :=
  Scheme.Analytification.compactSpace_and_t2Space_of_isProjectiveOver

/-- Witness: the complex affine line `𝔸¹_ℂ` is not projective over `ℂ`. -/
theorem not_isProjectiveOver_affineLine_complex :
    ¬ Scheme.IsProjectiveOver ℂ (X := 𝔸(Fin 1; Spec (.of ℂ))) := fun h ↦
  let _ := h
  AffineSpace.not_compactSpace_analytification
    (Scheme.Analytification.instCompactSpaceOfIsProjectiveOver
      (K := ℂ) (X := 𝔸(Fin 1; Spec (.of ℂ))))

/-- Witness: the real analytification of the projective plane conic
`Proj (projConicIdeal ℝ).quotientGrading` is nontrivial. -/
theorem nontrivial_analytification_conic_real :
    Nontrivial ((Proj (projConicIdeal ℝ).quotientGrading).Analytification ℝ) :=
  nontrivial_analytification_conic_of_nontrivial ℝ

/-- Witness: the real analytification of the projective plane conic
`Proj (projConicIdeal ℝ).quotientGrading` is compact and Hausdorff (`T₂`). -/
theorem compactSpace_and_t2Space_analytification_conic_real :
    CompactSpace ((Proj (projConicIdeal ℝ).quotientGrading).Analytification ℝ) ∧
      T2Space ((Proj (projConicIdeal ℝ).quotientGrading).Analytification ℝ) :=
  Scheme.Analytification.compactSpace_and_t2Space_of_isProjectiveOver

/-- Witness: the real affine line `𝔸¹_ℝ` is not projective over `ℝ`. -/
theorem not_isProjectiveOver_affineLine_real :
    ¬ Scheme.IsProjectiveOver ℝ (X := 𝔸(Fin 1; Spec (.of ℝ))) := fun h ↦
  let _ := h
  AffineSpace.not_compactSpace_analytification
    (Scheme.Analytification.instCompactSpaceOfIsProjectiveOver
      (K := ℝ) (X := 𝔸(Fin 1; Spec (.of ℝ))))

/-- Witness: the real analytification of `Proj (Sym_ℝ (Fin 2 → ℝ))` is nontrivial. -/
theorem nontrivial_analytification_projSymmetricAlgebra_real :
    Nontrivial
      ((Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ (Fin 2 → ℝ))).Analytification ℝ) :=
  (Scheme.Iso.analytificationHomeomorph
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℝ (Fin 2)))).symm.injective.nontrivial

/-- Witness: the real analytification of `Proj (Sym_ℝ (Fin 2 → ℝ))` is compact and
Hausdorff (`T₂`). -/
theorem compactSpace_and_t2Space_projSymmetricAlgebra_real :
    CompactSpace
      ((Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ (Fin 2 → ℝ))).Analytification ℝ) ∧
    T2Space
      ((Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℝ (Fin 2 → ℝ))).Analytification ℝ) :=
  Scheme.Analytification.compactSpace_and_t2Space_of_isProjectiveOver

/-- Witness: the complex analytification of `Proj (Sym_ℂ PUnit)` is empty. -/
theorem isEmpty_analytification_projSymmetricAlgebra_punit_complex :
    IsEmpty ((Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ PUnit)).Analytification ℂ) :=
  inferInstance

end Witnesses

end AlgebraicGeometry

end
