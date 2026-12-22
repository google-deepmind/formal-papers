module

public import PaperLib.AlgebraicGeometry.Compactification.Permanence
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Coproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading
public import TauCeti.AlgebraicGeometry.PuncturedAffineSpace

import TauCeti.AlgebraicGeometry.Compactification.BaseIso
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Quasi-Affine Finite-Type Open Embeddings and Projective Nagata Compactification

Over any affine base scheme `S`, every morphism `f : X ⟶ S` locally of finite type from a
quasi-affine scheme `X` embeds via a quasi-compact open immersion `X ↪ Spec A` into the spectrum of
a finitely generated `Γ(S, ⊤)`-subalgebra `A ≤ Γ(X, ⊤)` (bypassing Hilbert's fourteenth problem for
`Γ(X, ⊤)`) and therefore admits a schematically dense compactification whose ambient scheme is
projective over `Γ(S, ⊤)`. In particular, every finite-dimensional punctured affine space
`𝔸^ι_{R₀} \ {0} ⟶ Spec R₀` is compactifiable.

## Main declarations

* `TauCeti.DenseCompactification.isProjectiveOver_projectiveClosure`,
  `TauCeti.DenseCompactification.isProjectiveOver_ofImmersion`
* `AlgebraicGeometry.exists_isOpenImmersion_isAffine_of_isQuasiAffine`
* `AlgebraicGeometry.exists_isProjectiveOver_denseCompactification_of_isImmersion`
* `AlgebraicGeometry.exists_isProjectiveOver_denseCompactification_of_isQuasiAffine`
* `AlgebraicGeometry.IsCompactifiable.of_isQuasiAffine`
* `AlgebraicGeometry.instIsCompactifiablePuncturedAffineSpace`
* `AlgebraicGeometry.isCompactifiable_puncturedPlane_rat`
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace

universe u v

/-! ### Quasi-affine finite-type open embedding and projective Nagata compactification -/

namespace TauCeti.DenseCompactification

section Projective

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The projective closure `Proj (R[X₀, …, Xₙ] ⧸ Jʰ)` of `Spec (R[Y₀, …, Yₙ₋₁] ⧸ J)` is a
projective scheme over `R`. -/
instance isProjectiveOver_projectiveClosure {R : Type u} [CommRing R] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) R)) :
    (Proj ((J.homogenization 0).quotientGrading)).IsProjectiveOver R := by
  let I := J.homogenization 0
  let M := Fin (n + 1) → R
  let g : Fin (n + 1) → I.quotientGrading 1 := fun k ↦
    ⟨Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k), I.mk_X_mem_quotientGrading k⟩
  let φ : M →ₗ[R] I.quotientGrading 1 := Fintype.linearCombination R g
  have hadj : Algebra.adjoin R
      (Set.range fun m : M ↦ (φ m : MvPolynomial (Fin (n + 1)) R ⧸ I.toIdeal)) = ⊤ := by
    rw [eq_top_iff]; rintro x -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C r =>
      change Ideal.Quotient.mkₐ R I.toIdeal (algebraMap R _ r) ∈ _
      rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p k hp =>
      rw [map_mul]; refine mul_mem hp (Algebra.subset_adjoin ?_)
      classical
      refine ⟨Pi.single (M := fun _ : Fin (n + 1) ↦ R) k 1, ?_⟩
      dsimp only [φ]
      rw [Fintype.linearCombination_apply,
        Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim), Pi.single_eq_same, one_smul]
  have hsurj := SymmetricAlgebra.gradedLift_surjective R I.quotientGrading hadj
  let emb : Proj I.quotientGrading ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
    Proj.map (SymmetricAlgebra.gradedLift R I.quotientGrading φ)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
  have : IsClosedImmersion emb := Proj.isClosedImmersion_map _ _ hsurj
  have hover : emb ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) ↘ Spec (.of R)) =
      (Proj I.quotientGrading ↘ Spec (.of R)) := by
    simpa only [emb, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, HomogeneousIdeal.over_proj_quotientGrading,
      Proj.toSpecCoeff_def] using
      Proj.map_toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
        (SymmetricAlgebra.gradedLift R I.quotientGrading φ)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
        (SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap R I.quotientGrading φ)
  have : emb.IsOver (Spec (.of R)) := ⟨hover⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R emb

/-- For any quasi-compact immersion `i : W ⟶ P` into a scheme `P` projective over `R₀` with
`i ≫ (P ↘ Spec R₀) = h`, the scheme-theoretic closure `DenseCompactification.ofImmersion` has
ambient scheme projective over `R₀`. -/
theorem isProjectiveOver_ofImmersion {R₀ : Type u} [CommRing R₀] {W P : Scheme.{u}}
    [P.Over (Spec (.of R₀))] [P.IsProjectiveOver R₀] {h : W ⟶ Spec (.of R₀)}
    (i : W ⟶ P) [IsImmersion i] [QuasiCompact i] (w : i ≫ (P ↘ Spec (.of R₀)) = h) :
    let D := ofImmersion i (P ↘ Spec (.of R₀)) w
    let : D.obj.Xbar.Over (Spec (.of R₀)) := ⟨D.obj.p⟩
    D.obj.Xbar.IsProjectiveOver R₀ := by
  intro D o
  let : i.image.Over (Spec (.of R₀)) := o
  have : i.imageι.IsOver (Spec (.of R₀)) := ⟨rfl⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R₀ i.imageι

end Projective

end TauCeti.DenseCompactification

namespace AlgebraicGeometry

private theorem isLocalization_away_subalgebra {R B S : Type u} [CommRing R] [CommRing B]
    [CommRing S] [Algebra R B] [Algebra R S] [Algebra B S] [IsScalarTower R B S]
    {A : Subalgebra R B} {b : B} (hbA : b ∈ A) [IsLocalization.Away b S]
    {s : Finset S} (hs : Algebra.adjoin R (s : Set S) = ⊤)
    (hnum : ∀ g ∈ s, (IsLocalization.Away.sec b g).1 ∈ A) :
    let : Algebra A S := ((algebraMap B S).comp A.val.toRingHom).toAlgebra
    IsLocalization.Away (⟨b, hbA⟩ : A) S := by
  let φ : A →+* S := (algebraMap B S).comp A.val.toRingHom
  let : Algebra A S := φ.toAlgebra
  let bA : A := ⟨b, hbA⟩
  refine { map_units := ?_, surj := fun z ↦ ?_, exists_of_eq := fun {x y} hxy ↦ ?_ }
  · rintro ⟨_, n, rfl⟩; change IsUnit (φ (bA ^ n)); rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) b).pow n
  · suffices ∃ (a : A) (n : ℕ), z * φ (bA ^ n) = φ a by
      obtain ⟨a, n, hn⟩ := this; exact ⟨(a, ⟨bA ^ n, n, rfl⟩), hn⟩
    have htower (r : R) : algebraMap R S r = φ (algebraMap R A r) :=
      IsScalarTower.algebraMap_apply R B S r
    have hz : z ∈ (⊤ : Subalgebra R S) := Algebra.mem_top
    rw [← hs] at hz
    induction hz using Algebra.adjoin_induction with
    | mem g hg =>
      refine ⟨⟨(IsLocalization.Away.sec b g).1, hnum g hg⟩, (IsLocalization.Away.sec b g).2, ?_⟩
      simpa [φ, bA] using IsLocalization.Away.sec_spec b g
    | algebraMap r => exact ⟨algebraMap R A r, 0, by simp [htower r]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a₁, n₁, h₁⟩ := hx; obtain ⟨a₂, n₂, h₂⟩ := hy
      refine ⟨a₁ * bA ^ n₂ + a₂ * bA ^ n₁, n₁ + n₂, ?_⟩
      calc (x + y) * φ (bA ^ (n₁ + n₂))
          = x * φ (bA ^ n₁) * φ (bA ^ n₂) + y * φ (bA ^ n₂) * φ (bA ^ n₁) := by
            rw [pow_add, map_mul]; ring
        _ = φ (a₁ * bA ^ n₂ + a₂ * bA ^ n₁) := by rw [h₁, h₂, map_add, map_mul, map_mul]
    | mul x y _ _ hx hy =>
      obtain ⟨a₁, n₁, h₁⟩ := hx; obtain ⟨a₂, n₂, h₂⟩ := hy
      refine ⟨a₁ * a₂, n₁ + n₂, ?_⟩
      calc (x * y) * φ (bA ^ (n₁ + n₂))
          = (x * φ (bA ^ n₁)) * (y * φ (bA ^ n₂)) := by rw [pow_add, map_mul]; ring
        _ = φ (a₁ * a₂) := by rw [h₁, h₂, map_mul]
  · have hxy' : algebraMap B S x.val = algebraMap B S y.val := hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers b) S).mp hxy'
    exact ⟨⟨bA ^ k, k, rfl⟩, Subtype.ext hk⟩

/-- Over an affine base `S`, every morphism `f : X ⟶ S` locally of finite type from a quasi-affine
scheme `X` factors through a quasi-compact open immersion `ι : X ⟶ Spec A` into the spectrum of a
finitely generated `Γ(S, ⊤)`-subalgebra `A ≤ Γ(X, ⊤)`. -/
theorem exists_isOpenImmersion_isAffine_of_isQuasiAffine {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine S] [X.IsQuasiAffine] [LocallyOfFiniteType f] :
    let : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
    ∃ (A : Subalgebra Γ(S, ⊤) Γ(X, ⊤)) (_ : Algebra.FiniteType Γ(S, ⊤) A)
      (ι : X ⟶ Spec (.of A)),
      IsOpenImmersion ι ∧ QuasiCompact ι ∧
        LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A)) ≫ S.isoSpec.inv) ∧
        ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A)) ≫ S.isoSpec.inv = f := by
  classical
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  let Idx := { r : Γ(X, ⊤) // IsAffineOpen (X.basicOpen r) }
  have hcov : (⋃ i : Idx, (X.basicOpen i.val : Set X)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hxr, -⟩ :=
      (Scheme.IsQuasiAffine.isBasis_basicOpen X).exists_subset_of_mem_open
        (Set.mem_univ x) isOpen_univ
    exact ⟨⟨r, hr⟩, hxr⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun i : Idx ↦ (X.basicOpen i.val : Set X))
    (fun i ↦ (X.basicOpen i.val).isOpen) hcov.ge
  have hloc (i : Idx) :
      let : Algebra Γ(X, ⊤) Γ(X, X.basicOpen i.val) :=
        (X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
      IsLocalization.Away i.val Γ(X, X.basicOpen i.val) :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ i.val
  have hft (i : Idx) :
      let : Algebra Γ(S, ⊤) Γ(X, X.basicOpen i.val) :=
        (f.appLE ⊤ (X.basicOpen i.val) (by simp)).hom.toAlgebra
      ∃ s : Finset Γ(X, X.basicOpen i.val),
        Algebra.adjoin Γ(S, ⊤) (s : Set Γ(X, X.basicOpen i.val)) = ⊤ := by
    let : Algebra Γ(S, ⊤) Γ(X, X.basicOpen i.val) :=
      (f.appLE ⊤ (X.basicOpen i.val) (by simp)).hom.toAlgebra
    have : Algebra.FiniteType Γ(S, ⊤) Γ(X, X.basicOpen i.val) :=
      f.finiteType_appLE (isAffineOpen_top S) i.property (by simp)
    exact Algebra.FiniteType.out
  choose s hs using hft
  let numOf (i : Idx) (g : Γ(X, X.basicOpen i.val)) : Γ(X, ⊤) :=
    let : Algebra Γ(X, ⊤) Γ(X, X.basicOpen i.val) :=
      (X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    have := hloc i; (IsLocalization.Away.sec i.val g).1
  let G : Finset Γ(X, ⊤) := F.image Subtype.val ∪ F.biUnion fun i ↦ (s i).image (numOf i)
  let A : Subalgebra Γ(S, ⊤) Γ(X, ⊤) := Algebra.adjoin Γ(S, ⊤) (G : Set Γ(X, ⊤))
  have hA_ft : Algebra.FiniteType Γ(S, ⊤) A := Algebra.FiniteType.adjoin_of_finite G.finite_toSet
  let ι : X ⟶ Spec (.of A) := X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom A.val.toRingHom)
  have hι_fac : ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A)) ≫ S.isoSpec.inv = f := by
    have hcomp : CommRingCat.ofHom (algebraMap Γ(S, ⊤) A) ≫
        CommRingCat.ofHom A.val.toRingHom = f.appTop := by ext; rfl
    dsimp only [ι]
    rw [Category.assoc, ← Spec.map_comp_assoc, hcomp, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality, Category.assoc, ← Scheme.isoSpec_hom, Iso.hom_inv_id,
      Category.comp_id]
  have hSpec_ft :
      LocallyOfFiniteType
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A)) ≫ S.isoSpec.inv) := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) A))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr hA_ft
    infer_instance
  have hι_open : IsOpenImmersion ι := by
    refine IsZariskiLocalAtTarget.of_forall_source_exists_preimage _ fun x ↦ ?_
    obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    have hbA : i.val ∈ A :=
      Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiF))
    let bA : A := ⟨i.val, hbA⟩
    let U : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen bA
    have hpre : ι ⁻¹ᵁ U = X.basicOpen i.val := by
      ext y; exact SetLike.ext_iff.mp (X.toSpecΓ_preimage_basicOpen i.val) y
    refine ⟨U, (SetLike.ext_iff.mp hpre x).mpr hxi, ?_⟩
    let resB : Γ(X, ⊤) ⟶ Γ(X, X.basicOpen i.val) := X.presheaf.map (homOfLE le_top).op
    let : Algebra Γ(X, ⊤) Γ(X, X.basicOpen i.val) := resB.hom.toAlgebra
    let : Algebra Γ(S, ⊤) Γ(X, X.basicOpen i.val) :=
      (f.appLE ⊤ (X.basicOpen i.val) (by simp)).hom.toAlgebra
    have : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(X, X.basicOpen i.val) :=
      IsScalarTower.of_algebraMap_eq fun r ↦ by
        have happ : f.appLE ⊤ (X.basicOpen i.val) (by simp) = f.appTop ≫ resB := by
          simp [Scheme.Hom.appLE, resB]
        exact congr($happ r)
    have := hloc i
    let : Algebra A Γ(X, X.basicOpen i.val) := (resB.hom.comp A.val.toRingHom).toAlgebra
    have : IsLocalization.Away bA Γ(X, X.basicOpen i.val) :=
      isLocalization_away_subalgebra hbA (hs i) fun g hg ↦
        Algebra.subset_adjoin (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hiF, Finset.mem_image_of_mem _ hg⟩))
    have hcomp_open : IsOpenImmersion ((X.basicOpen i.val).ι ≫ ι) := by
      dsimp only [ι]
      rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, ← Spec.map_comp]
      exact MorphismProperty.comp_mem _ i.property.isoSpec.hom _ inferInstance
        (IsOpenImmersion.of_isLocalization bA)
    have hiso : (ι ⁻¹ᵁ U).ι ≫ ι = (X.isoOfEq hpre).hom ≫ (X.basicOpen i.val).ι ≫ ι := by simp
    rw [hiso]; infer_instance
  exact ⟨A, hA_ft, ι, hι_open, inferInstance, hSpec_ft, hι_fac⟩

/-- Any morphism `h : W ⟶ Spec R₀` factoring through a quasi-compact immersion `i : W ⟶ P` into a
scheme `P` projective over `R₀` admits a schematically dense compactification whose ambient scheme
is projective over `R₀`. -/
theorem exists_isProjectiveOver_denseCompactification_of_isImmersion {R₀ : Type u} [CommRing R₀]
    {W P : Scheme.{u}} [P.Over (Spec (.of R₀))] [P.IsProjectiveOver R₀]
    {h : W ⟶ Spec (.of R₀)} (i : W ⟶ P) [IsImmersion i] [QuasiCompact i]
    (w : i ≫ (P ↘ Spec (.of R₀)) = h) :
    ∃ D : TauCeti.DenseCompactification h,
      let : D.obj.Xbar.Over (Spec (.of R₀)) := ⟨D.obj.p⟩
      D.obj.Xbar.IsProjectiveOver R₀ :=
  ⟨TauCeti.DenseCompactification.ofImmersion i (P ↘ Spec (.of R₀)) w,
    TauCeti.DenseCompactification.isProjectiveOver_ofImmersion i w⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over any affine base `S`, every morphism `f : X ⟶ S` locally of finite type from a quasi-affine
scheme `X` admits a schematically dense compactification `D` whose ambient scheme (viewed over
`Spec Γ(S, ⊤)` via `D.obj.p ≫ S.toSpecΓ`) is projective over `Γ(S, ⊤)`. -/
theorem exists_isProjectiveOver_denseCompactification_of_isQuasiAffine {X S : Scheme.{u}}
    (f : X ⟶ S) [IsAffine S] [X.IsQuasiAffine] [LocallyOfFiniteType f] :
    ∃ D : TauCeti.DenseCompactification f,
      let : D.obj.Xbar.Over (Spec (.of Γ(S, ⊤))) := ⟨D.obj.p ≫ S.toSpecΓ⟩
      D.obj.Xbar.IsProjectiveOver Γ(S, ⊤) := by
  let : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  obtain ⟨A, hA_ft, ι, hι_open, hι_qc, -, hι_fac⟩ :=
    exists_isOpenImmersion_isAffine_of_isQuasiAffine f
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hA_ft
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let J := RingHom.ker (RingHomClass.toRingHom π)
  let C := TauCeti.DenseCompactification.projectiveClosure J
  let j₀ : X ⟶ Proj ((J.homogenization 0).quotientGrading) :=
    ι ≫ Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ C.obj.j
  have hj₀_fac : j₀ ≫ (Proj ((J.homogenization 0).quotientGrading) ↘ Spec (.of Γ(S, ⊤))) =
      f ≫ S.isoSpec.hom := by
    have hC : C.obj.j ≫ C.obj.p =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤)
          (MvPolynomial (Fin n) Γ(S, ⊤) ⧸ J))) := C.obj.obj.ι_π
    have he : CommRingCat.ofHom (algebraMap Γ(S, ⊤) _) ≫ e.toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (algebraMap Γ(S, ⊤) A) := by ext1; exact e.toAlgHom.comp_algebraMap
    dsimp only [j₀]
    rw [← TauCeti.DenseCompactification.projectiveClosure_p J, Category.assoc, Category.assoc, hC,
      ← Spec.map_comp, he, ← cancel_mono S.isoSpec.inv, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, hι_fac]
  obtain ⟨D₀, hD₀⟩ := exists_isProjectiveOver_denseCompactification_of_isImmersion j₀ hj₀_fac
  let D : TauCeti.DenseCompactification f :=
    (TauCeti.DenseCompactification.baseIsoEquivalence f S.isoSpec).inverse.obj D₀
  refine ⟨D, ?_⟩
  have hp : D.obj.p ≫ S.toSpecΓ = D₀.obj.p := by
    change (D₀.obj.p ≫ S.isoSpec.inv) ≫ S.toSpecΓ = D₀.obj.p
    rw [← Scheme.isoSpec_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change @Scheme.IsProjectiveOver Γ(S, ⊤) _ D₀.obj.Xbar ⟨D.obj.p ≫ S.toSpecΓ⟩
  rw [hp]; exact hD₀

/-- Every morphism locally of finite type from a quasi-affine scheme to an affine scheme is
compactifiable. -/
instance (priority := low) IsCompactifiable.of_isQuasiAffine {X S : Scheme.{u}} (f : X ⟶ S)
    [X.IsQuasiAffine] [IsAffine S] [LocallyOfFiniteType f] : IsCompactifiable f := by
  obtain ⟨D, -⟩ := exists_isProjectiveOver_denseCompactification_of_isQuasiAffine f
  exact ⟨⟨D.obj⟩⟩

/-- Over any commutative ring `R₀` and finite index type `ι`, punctured affine space
`𝔸^ι_{R₀} \ {0} ⟶ Spec R₀` is compactifiable. -/
instance instIsCompactifiablePuncturedAffineSpace {R₀ : Type (max u v)} [CommRing R₀]
    {ι : Type v} [Finite ι] : IsCompactifiable (TauCeti.puncturedAffineSpace R₀ ι).hom := by
  let Uopen (k : ι) : (Spec (.of (MvPolynomial ι R₀))).Opens :=
    PrimeSpectrum.basicOpen (MvPolynomial.X k : MvPolynomial ι R₀)
  have hU_eq : TauCeti.puncturedAffineSpaceOpens R₀ ι = ⨆ k : ι, Uopen k := by
    ext x; simp only [SetLike.mem_coe, Opens.coe_iSup, Set.mem_iUnion]
    rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]
    constructor
    · intro hx; by_contra! hk
      refine hx ((PrimeSpectrum.mem_zeroLocus _ _).mpr <| Set.forall_mem_range.mpr fun k ↦ ?_)
      exact Classical.not_not.mp ((PrimeSpectrum.mem_basicOpen _ _).not.mp (hk k))
    · rintro ⟨k, hxk⟩ hzero
      exact (PrimeSpectrum.mem_basicOpen _ _).mp hxk
        ((PrimeSpectrum.mem_zeroLocus _ _).mp hzero ⟨k, rfl⟩)
  have hcomp : IsCompact
      (TauCeti.puncturedAffineSpaceOpens R₀ ι : Set (Spec (.of (MvPolynomial ι R₀)))) := by
    rw [hU_eq, Opens.coe_iSup]
    exact isCompact_iUnion fun k ↦ PrimeSpectrum.isCompact_basicOpen (MvPolynomial.X k)
  have : CompactSpace (TauCeti.puncturedAffineSpaceOpens R₀ ι) :=
    isCompact_iff_compactSpace.mp hcomp
  have : QuasiCompact (TauCeti.puncturedAffineSpaceOpens R₀ ι).ι := inferInstance
  let g : Spec (.of (MvPolynomial ι R₀)) ⟶ Spec (.of R₀) :=
    Spec.map (CommRingCat.ofHom (algebraMap R₀ (MvPolynomial ι R₀)))
  have : LocallyOfFiniteType g := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  change IsCompactifiable ((TauCeti.puncturedAffineSpaceOpens R₀ ι).ι ≫ g)
  exact IsCompactifiable.of_isImmersion_comp (TauCeti.puncturedAffineSpaceOpens R₀ ι).ι g

/-! ### Non-vacuity witness on punctured affine space -/

section Witnesses

/-- Non-vacuity witness on the punctured affine plane $\mathbb{A}^2_{\mathbb{Q}} \setminus \{0\}$:
its underlying scheme is nontrivial and its structure morphism to $\mathrm{Spec}\,\mathbb{Q}$ is
compactifiable. -/
theorem isCompactifiable_puncturedPlane_rat :
    Nontrivial (TauCeti.puncturedAffineSpace ℚ (Fin 2)).left ∧
      IsCompactifiable (TauCeti.puncturedAffineSpace ℚ (Fin 2)).hom := by
  let q₀ : Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    PrimeSpectrum.comap (MvPolynomial.aeval ![1, (0 : ℚ)]).toRingHom ⟨⊥, inferInstance⟩
  let q₁ : Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    PrimeSpectrum.comap (MvPolynomial.aeval ![0, (1 : ℚ)]).toRingHom ⟨⊥, inferInstance⟩
  have hq₀ : q₀ ∈ TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2) := by
    rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]; intro h
    have h0 : MvPolynomial.X 0 ∈ (q₀ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)).asIdeal :=
      (PrimeSpectrum.mem_zeroLocus _ _).mp h ⟨0, rfl⟩
    change MvPolynomial.aeval ![1, (0 : ℚ)] (MvPolynomial.X 0) ∈ (⊥ : Ideal ℚ) at h0; simp at h0
  have hq₁ : q₁ ∈ TauCeti.puncturedAffineSpaceOpens ℚ (Fin 2) := by
    rw [TauCeti.mem_puncturedAffineSpaceOpens_iff]; intro h
    have h1 : MvPolynomial.X 1 ∈ (q₁ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)).asIdeal :=
      (PrimeSpectrum.mem_zeroLocus _ _).mp h ⟨1, rfl⟩
    change MvPolynomial.aeval ![0, (1 : ℚ)] (MvPolynomial.X 1) ∈ (⊥ : Ideal ℚ) at h1; simp at h1
  refine ⟨⟨⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩, fun h ↦ ?_⟩, inferInstance⟩
  have heq : (q₀ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) =
      (q₁ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) := congrArg Subtype.val h
  have hX1 : MvPolynomial.X 1 ∈ (q₀ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)).asIdeal := by
    change MvPolynomial.aeval ![1, (0 : ℚ)] (MvPolynomial.X 1) ∈ (⊥ : Ideal ℚ); simp
  rw [heq] at hX1
  change MvPolynomial.aeval ![0, (1 : ℚ)] (MvPolynomial.X 1) ∈ (⊥ : Ideal ℚ) at hX1; simp at hX1

end Witnesses

end AlgebraicGeometry

end
