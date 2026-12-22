module

public import PaperLib.AlgebraicGeometry.Grassmannian.ClosedSubscheme.Surjective
public import TauCeti.AlgebraicGeometry.Grassmannian.RankLocus

import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality
import PaperLib.AlgebraicGeometry.IdealSheaf.SubschemeLattice
import TauCeti.RingTheory.FittingIdeal.Content

/-!
# Submodule-Vanishing Loci, Quotient Closed Immersions, and Pullback Intersections

Let `R` be a commutative ring, let `M` and `M'` be `R`-modules (with no finiteness, freeness, or
projectivity hypotheses on `M` or `M'`), and let `k : ℕ`. For a submodule `K : Submodule R M`,
this module constructs the submodule-vanishing ideal
`submoduleVanishingIdeal N K := N.rankLocus K 0` and its glued quasi-coherent ideal sheaf
`schemeSubmoduleVanishingLocus k K` on `scheme R M k`, cutting out the points
`N ∈ G(k, A ⊗[R] M; A)` satisfying `K.baseChange A ≤ N.toSubmodule`
(equivalently `∀ m ∈ K, 1 ⊗ₜ m ∈ N.toSubmodule`).

It proves:
- lattice and emptiness properties: `⊥ ↦ ⊥`, monotonicity, `K₁ ⊔ K₂ ↦ ⊔`, and `⊤ ↦ ⊤` (empty
  subscheme) for `1 ≤ k`;
- along any surjection `f : M →ₗ[R] M'`, `comapSurjectiveEquiv` and `schemeSurjectiveSubschemeIso`
  identify `scheme R M' k` with `(schemeSubmoduleVanishingLocus k (LinearMap.ker f)).subscheme`,
  yielding `IsClosedImmersion (schemeSurjectiveHom k f hf)`, `ker_schemeSurjectiveHom`,
  `quotientSubschemeIso k K`, and the Cartesian pullback square `isPullback_quotient_sup` for
  `M ⧸ (K₁ ⊔ K₂)`;
- concrete `[Nontrivial]` witnesses over `ℤ` for vanishing and non-vanishing points and non-empty
  closed subschemes.

## Main declarations

* `Module.Grassmannian.submoduleVanishingIdeal`,
  `Module.Grassmannian.schemeSubmoduleVanishingLocus`,
  `Module.Grassmannian.schemeSubmoduleVanishingLocusHomEquiv`:
  submodule-vanishing determinantal ideal, quasi-coherent ideal sheaf, and affine point equivalence.
* `Module.Grassmannian.comapSurjectiveEquiv`,
  `Module.Grassmannian.schemeSurjectiveSubschemeIso`,
  `Module.Grassmannian.isClosedImmersion_schemeSurjectiveHom`,
  `Module.Grassmannian.ker_schemeSurjectiveHom`,
  `Module.Grassmannian.quotientSubschemeIso`,
  `Module.Grassmannian.isPullback_quotient_sup`:
  point and scheme isomorphisms onto `V_Gr(k, ker f)`, closed-immersion instance, quotient
  identification, and Cartesian fiber-product square for `M ⧸ (K₁ ⊔ K₂)`.
* `Module.Grassmannian.exists_submoduleVanishingIdeal_eq_bot_and_ne_bot_int`,
  `Module.Grassmannian.nonempty_subscheme_schemeSubmoduleVanishingLocus_span_single_int`:
  concrete `ℤ`-witnesses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module Scheme.IdealSheafData

namespace Module.Grassmannian

/-! ### Auxiliary chart cover and closed-subscheme gluing helpers -/

section Aux

universe u

private theorem le_ker_of_chart_cover {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {k : ℕ} {Y : Scheme.{u}} (φ : scheme R M k ⟶ Y) (I : Y.IdealSheafData)
    (h : ∀ x : Fin k → M, I ≤ (chartι R x ≫ φ).ker) : I ≤ φ.ker := by
  let 𝒰 : (scheme R M k).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective
  rw [← Scheme.IdealSheafData.map_bot, le_map_iff_comap_le, le_bot_iff]
  refine ext_of_comap_openCover 𝒰 fun x ↦ ?_
  let x₀ : Fin k → M := x
  rw [← comap_comp, comap_bot, ← le_bot_iff, ← le_map_iff_comap_le, Scheme.IdealSheafData.map_bot]
  exact h x₀

private theorem exists_affine_lift {X Z : Scheme.{u}} (e : X ⟶ Z)
    (hex : ∀ {C : CommRingCat.{u}} (h : Spec C ⟶ Z), ∃ g : Spec C ⟶ X, g ≫ e = h)
    {W : Scheme.{u}} [IsAffine W] (h : W ⟶ Z) : ∃ g : W ⟶ X, g ≫ e = h := by
  obtain ⟨g₀, hg₀⟩ := hex (W.isoSpec.inv ≫ h)
  exact ⟨W.isoSpec.hom ≫ g₀, by rw [Category.assoc, hg₀, Iso.hom_inv_id_assoc]⟩

private theorem inj_affine_lift {X Z : Scheme.{u}} (e : X ⟶ Z)
    (hinj : ∀ {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ X), g₁ ≫ e = g₂ ≫ e → g₁ = g₂)
    {W : Scheme.{u}} [IsAffine W] (g₁ g₂ : W ⟶ X) : g₁ ≫ e = g₂ ≫ e ↔ g₁ = g₂ :=
  ⟨fun h ↦ (cancel_epi W.isoSpec.inv).1 (hinj _ _ (by simp only [Category.assoc, h])),
    fun h ↦ h ▸ rfl⟩

private noncomputable def glueAffineInv {X Z : Scheme.{u}} (e : X ⟶ Z)
    (hex : ∀ {C : CommRingCat.{u}} (h : Spec C ⟶ Z), ∃ g : Spec C ⟶ X, g ≫ e = h)
    (hinj : ∀ {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ X), g₁ ≫ e = g₂ ≫ e → g₁ = g₂) : Z ⟶ X :=
  Z.affineCover.glueMorphisms
    (fun i ↦ (exists_affine_lift e hex (Z.affineCover.f i)).choose) fun i j ↦ by
      refine (pullback (Z.affineCover.f i) (Z.affineCover.f j)).affineCover.hom_ext _ _ fun l ↦ ?_
      rw [← inj_affine_lift e hinj, Category.assoc, Category.assoc,
        (exists_affine_lift e hex (Z.affineCover.f i)).choose_spec, Category.assoc, Category.assoc,
        (exists_affine_lift e hex (Z.affineCover.f j)).choose_spec, pullback.condition]

private theorem glueAffineInv_comp {X Z : Scheme.{u}} (e : X ⟶ Z)
    (hex : ∀ {C : CommRingCat.{u}} (h : Spec C ⟶ Z), ∃ g : Spec C ⟶ X, g ≫ e = h)
    (hinj : ∀ {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ X), g₁ ≫ e = g₂ ≫ e → g₁ = g₂) :
    glueAffineInv e hex hinj ≫ e = 𝟙 Z := by
  refine Z.affineCover.hom_ext _ _ fun i ↦ ?_
  rw [Category.comp_id, ← Category.assoc, glueAffineInv, Z.affineCover.ι_glueMorphisms,
    (exists_affine_lift e hex (Z.affineCover.f i)).choose_spec]

private theorem comp_glueAffineInv {X Z : Scheme.{u}} (e : X ⟶ Z) (𝒰 : X.OpenCover)
    (hex : ∀ {C : CommRingCat.{u}} (h : Spec C ⟶ Z), ∃ g : Spec C ⟶ X, g ≫ e = h)
    (hinj : ∀ {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ X), g₁ ≫ e = g₂ ≫ e → g₁ = g₂) :
    e ≫ glueAffineInv e hex hinj = 𝟙 X := by
  refine 𝒰.hom_ext _ _ fun a ↦ ?_
  let c := 𝒰.f a ≫ e
  refine Scheme.Cover.hom_ext (Z.affineCover.pullback₁ c) _ _ fun i ↦ ?_
  refine ((Z.affineCover.pullback₁ c).X i).affineCover.hom_ext _ _ fun l ↦ ?_
  rw [← inj_affine_lift e hinj, Category.comp_id]
  simp only [Category.assoc]
  congr 3
  rw [glueAffineInv_comp e hex hinj, Category.comp_id]

private noncomputable def isoSubschemeOfSpecLift {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    {f : X ⟶ Y} (hIf : I ≤ f.ker) (𝒰 : X.OpenCover)
    (hexists : ∀ {C : CommRingCat.{u}} (h : Spec C ⟶ I.subscheme),
      ∃ g : Spec C ⟶ X, g ≫ f = h ≫ I.subschemeι)
    (hinj : ∀ {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ X), g₁ ≫ f = g₂ ≫ f → g₁ = g₂) :
    X ≅ I.subscheme :=
  let e : X ⟶ I.subscheme := IsClosedImmersion.lift I.subschemeι f (I.ker_subschemeι.trans_le hIf)
  have he : e ≫ I.subschemeι = f := IsClosedImmersion.lift_fac _ _ _
  have hex : ∀ {C : CommRingCat.{u}} (h : Spec C ⟶ I.subscheme), ∃ g : Spec C ⟶ X, g ≫ e = h :=
    fun h ↦ (hexists h).imp fun _ hg ↦ (cancel_mono I.subschemeι).1 (by rwa [Category.assoc, he])
  have hinj' : ∀ {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ X), g₁ ≫ e = g₂ ≫ e → g₁ = g₂ :=
    fun g₁ g₂ h ↦ hinj g₁ g₂ (by
      simpa only [Category.assoc, he] using congrArg (· ≫ I.subschemeι) h)
  { hom := e
    inv := glueAffineInv e hex hinj'
    hom_inv_id := comp_glueAffineInv e 𝒰 hex hinj'
    inv_hom_id := glueAffineInv_comp e hex hinj' }

private theorem isoSubschemeOfSpecLift_hom_subschemeι {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    {f : X ⟶ Y} (hIf : I ≤ f.ker) (𝒰 : X.OpenCover)
    (hexists : ∀ {C : CommRingCat.{u}} (h : Spec C ⟶ I.subscheme),
      ∃ g : Spec C ⟶ X, g ≫ f = h ≫ I.subschemeι)
    (hinj : ∀ {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ X), g₁ ≫ f = g₂ ≫ f → g₁ = g₂) :
    (isoSubschemeOfSpecLift hIf 𝒰 hexists hinj).hom ≫ I.subschemeι = f :=
  IsClosedImmersion.lift_fac _ _ _

end Aux

/-! ### 1. Pointwise submodule-vanishing ideals and surjective bijection -/

section SubmoduleVanishingPoints

universe u v₁ v₂ w

variable {R : Type u} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M]
  {M' : Type v₂} [AddCommGroup M'] [Module R M'] {k : ℕ}
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- For a Grassmannian point `N ∈ G(k, A ⊗[R] M; A)` and a submodule `K : Submodule R M`, the
submodule-vanishing ideal `submoduleVanishingIdeal N K : Ideal A` is the rank-`0` determinantal
locus `N.rankLocus K 0` (the `1 × 1` minors / Ohm--Rush content ideal of the image of
`K.baseChange A` in `(A ⊗[R] M) ⧸ N.toSubmodule`). -/
noncomputable def submoduleVanishingIdeal (N : G(k, A ⊗[R] M; A)) (K : Submodule R M) : Ideal A :=
  N.rankLocus K 0

/-- Definitional identification of `submoduleVanishingIdeal N K` as `N.rankLocus K 0`. -/
theorem submoduleVanishingIdeal_def (N : G(k, A ⊗[R] M; A)) (K : Submodule R M) :
    submoduleVanishingIdeal N K = N.rankLocus K 0 :=
  (rfl)

/-- `submoduleVanishingIdeal` commutes with base change along `g : A →ₐ[R] B`. -/
@[simp, grind =]
theorem submoduleVanishingIdeal_map (g : A →ₐ[R] B) (N : G(k, A ⊗[R] M; A)) (K : Submodule R M) :
    submoduleVanishingIdeal (map g N) K = Ideal.map g (submoduleVanishingIdeal N K) :=
  rankLocus_map g N K 0

/-- `submoduleVanishingIdeal N K` vanishes if and only if `K.baseChange A ≤ N.toSubmodule`. -/
theorem submoduleVanishingIdeal_eq_bot_iff (N : G(k, A ⊗[R] M; A)) (K : Submodule R M) :
    submoduleVanishingIdeal N K = ⊥ ↔ K.baseChange A ≤ N.toSubmodule := by
  rw [submoduleVanishingIdeal_def, rankLocus_def, zero_add, ← le_bot_iff,
    Submodule.minorsIdeal_one_le_iff_le_smul_top, Submodule.bot_smul,
    Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]

private theorem baseChange_le_toSubmodule_iff (N : G(k, A ⊗[R] M; A)) (K : Submodule R M) :
    K.baseChange A ≤ N.toSubmodule ↔ ∀ m ∈ K, (1 : A) ⊗ₜ[R] m ∈ N.toSubmodule := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  refine ⟨fun h m hm ↦ h ⟨m, hm, rfl⟩, ?_⟩
  rintro h _ ⟨m, hm, rfl⟩
  exact h m hm

/-- `submoduleVanishingIdeal N K` vanishes if and only if `(1 : A) ⊗ₜ[R] m ∈ N.toSubmodule` for
every `m ∈ K`. -/
theorem submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem (N : G(k, A ⊗[R] M; A))
    (K : Submodule R M) :
    submoduleVanishingIdeal N K = ⊥ ↔ ∀ m ∈ K, (1 : A) ⊗ₜ[R] m ∈ N.toSubmodule :=
  (submoduleVanishingIdeal_eq_bot_iff N K).trans (baseChange_le_toSubmodule_iff N K)

/-- Three-way equivalence characterizing vanishing of `submoduleVanishingIdeal N K`:
(1) `submoduleVanishingIdeal N K = ⊥`, (2) `K.baseChange A ≤ N.toSubmodule`, and
(3) `∀ m ∈ K, (1 : A) ⊗ₜ[R] m ∈ N.toSubmodule`. -/
theorem submoduleVanishingIdeal_tfae (N : G(k, A ⊗[R] M; A)) (K : Submodule R M) :
    [submoduleVanishingIdeal N K = ⊥,
      K.baseChange A ≤ N.toSubmodule,
      ∀ m ∈ K, (1 : A) ⊗ₜ[R] m ∈ N.toSubmodule].TFAE := by
  tfae_have 1 ↔ 2 := submoduleVanishingIdeal_eq_bot_iff N K
  tfae_have 2 ↔ 3 := baseChange_le_toSubmodule_iff N K
  tfae_finish

/-- At the zero submodule `⊥`, `submoduleVanishingIdeal N ⊥` equals `⊥`. -/
@[simp]
theorem submoduleVanishingIdeal_bot (N : G(k, A ⊗[R] M; A)) :
    submoduleVanishingIdeal N (⊥ : Submodule R M) = ⊥ := by
  rw [submoduleVanishingIdeal_eq_bot_iff, Submodule.baseChange_bot]; exact bot_le

/-- Monotonicity of `submoduleVanishingIdeal N` with respect to submodule inclusion. -/
theorem submoduleVanishingIdeal_mono (N : G(k, A ⊗[R] M; A)) {K₁ K₂ : Submodule R M}
    (h : K₁ ≤ K₂) :
    submoduleVanishingIdeal N K₁ ≤ submoduleVanishingIdeal N K₂ :=
  rankLocus_mono N h 0

/-- Additivity (`⊔`-preservation) of `submoduleVanishingIdeal N` on sums of submodules. -/
theorem submoduleVanishingIdeal_sup (N : G(k, A ⊗[R] M; A)) (K₁ K₂ : Submodule R M) :
    submoduleVanishingIdeal N (K₁ ⊔ K₂) =
      submoduleVanishingIdeal N K₁ ⊔ submoduleVanishingIdeal N K₂ := by
  rw [submoduleVanishingIdeal_def, submoduleVanishingIdeal_def, submoduleVanishingIdeal_def,
    rankLocus_def, rankLocus_def, rankLocus_def, zero_add]
  have hbc : (K₁ ⊔ K₂).baseChange A = K₁.baseChange A ⊔ K₂.baseChange A := by
    refine le_antisymm ?_ (sup_le (Submodule.baseChange_mono A le_sup_left)
      (Submodule.baseChange_mono A le_sup_right))
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.1 hm
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.tmul_mem_baseChange_of_mem 1 hm₁)
      (Submodule.tmul_mem_baseChange_of_mem 1 hm₂)
  rw [hbc, Submodule.map_sup]
  refine le_antisymm (Submodule.minorsIdeal_one_le_iff.2 fun φ x hx ↦ ?_)
    (sup_le (Submodule.minorsIdeal_mono le_sup_left 1) (Submodule.minorsIdeal_mono le_sup_right 1))
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact Ideal.add_mem _ (Submodule.mem_sup_left (φ.apply_mem_minorsIdeal_one hx₁))
    (Submodule.mem_sup_right (φ.apply_mem_minorsIdeal_one hx₂))

/-- When `1 ≤ k`, `submoduleVanishingIdeal N ⊤` equals the unit ideal `⊤`. -/
theorem submoduleVanishingIdeal_top_of_one_le (hk : 1 ≤ k) (N : G(k, A ⊗[R] M; A)) :
    submoduleVanishingIdeal N ⊤ = ⊤ := by
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  have : p.IsPrime := hp.isPrime
  let K := p.ResidueField
  let f : A →ₐ[R] K := IsScalarTower.toAlgHom R A K
  have hmap : submoduleVanishingIdeal (map f N) ⊤ = ⊥ := by
    rw [submoduleVanishingIdeal_map, Ideal.map_eq_bot_iff_le_ker]
    exact hle.trans (by
      change p ≤ RingHom.ker (algebraMap A K)
      rw [Ideal.ker_algebraMap_residueField])
  rw [submoduleVanishingIdeal_eq_bot_iff, Submodule.baseChange_top, top_le_iff,
    ← Submodule.Quotient.subsingleton_iff,
    ← Module.rankAtStalk_eq_zero_iff_subsingleton (R := K)] at hmap
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  have h0 : Module.rankAtStalk ((K ⊗[R] M) ⧸ (map f N).toSubmodule) q = 0 := congrFun hmap q
  rw [(map f N).rankAtStalk_eq q] at h0
  omega

/-- By right exactness of `A ⊗[R] -`, for any surjective `R`-linear map `f : M →ₗ[R] M'`, the
kernel of `f.baseChange A` equals `(LinearMap.ker f).baseChange A`. -/
theorem ker_baseChange_of_surjective (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    LinearMap.ker (f.baseChange A) = (LinearMap.ker f).baseChange A :=
  LinearMap.exact_iff.1 (lTensor_exact A f.exact_subtype_ker_map hf)

private noncomputable def quotMapOfLeKer (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N : Submodule A (A ⊗[R] M)) (hker : LinearMap.ker (f.baseChange A) ≤ N) :
    A ⊗[R] M' →ₗ[A] (A ⊗[R] M) ⧸ N :=
  Submodule.liftQ (LinearMap.ker (f.baseChange A)) N.mkQ (hker.trans (Submodule.ker_mkQ _).ge) ∘ₗ
    ((f.baseChange A).quotKerEquivOfSurjective
      (LinearMap.baseChange_surjective A hf)).symm.toLinearMap

private theorem quotMapOfLeKer_comp (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N : Submodule A (A ⊗[R] M)) (hker : LinearMap.ker (f.baseChange A) ≤ N) :
    quotMapOfLeKer f hf N hker ∘ₗ f.baseChange A = N.mkQ := by
  apply LinearMap.ext; intro x
  have hsymm : ((f.baseChange A).quotKerEquivOfSurjective
      (LinearMap.baseChange_surjective A hf)).symm (f.baseChange A x) =
      Submodule.Quotient.mk x := by
    apply ((f.baseChange A).quotKerEquivOfSurjective
      (LinearMap.baseChange_surjective A hf)).injective
    simp
  simp [quotMapOfLeKer, hsymm]

private theorem quotMapOfLeKer_surjective (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N : Submodule A (A ⊗[R] M)) (hker : LinearMap.ker (f.baseChange A) ≤ N) :
    Function.Surjective (quotMapOfLeKer f hf N hker) := fun y ↦ by
  obtain ⟨x, rfl⟩ := N.mkQ_surjective y
  exact ⟨f.baseChange A x, DFunLike.congr_fun (quotMapOfLeKer_comp f hf N hker) x⟩

private noncomputable def mapSurjectiveOfVanishing (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N : G(k, A ⊗[R] M; A)) (hN : submoduleVanishingIdeal N (LinearMap.ker f) = ⊥) :
    G(k, A ⊗[R] M'; A) :=
  let hker : LinearMap.ker (f.baseChange A) ≤ N.toSubmodule :=
    (ker_baseChange_of_surjective f hf).trans_le ((submoduleVanishingIdeal_eq_bot_iff N _).1 hN)
  ofSurjective (quotMapOfLeKer f hf N.toSubmodule hker)
    (quotMapOfLeKer_surjective f hf N.toSubmodule hker) N.rankAtStalk_eq

private theorem toSubmodule_mapSurjectiveOfVanishing (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N : G(k, A ⊗[R] M; A)) (hN : submoduleVanishingIdeal N (LinearMap.ker f) = ⊥) :
    (mapSurjectiveOfVanishing f hf N hN).toSubmodule = N.toSubmodule.map (f.baseChange A) := by
  have hker : LinearMap.ker (f.baseChange A) ≤ N.toSubmodule :=
    (ker_baseChange_of_surjective f hf).trans_le ((submoduleVanishingIdeal_eq_bot_iff N _).1 hN)
  rw [mapSurjectiveOfVanishing, toSubmodule_ofSurjective]
  ext y
  obtain ⟨x, rfl⟩ := LinearMap.baseChange_surjective A hf y
  have hqx : quotMapOfLeKer f hf N.toSubmodule hker (f.baseChange A x) = N.toSubmodule.mkQ x :=
    DFunLike.congr_fun (quotMapOfLeKer_comp f hf N.toSubmodule hker) x
  rw [LinearMap.mem_ker, hqx, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_map]
  refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
  rintro ⟨x', hx', hxx'⟩
  have hdiff : x - x' ∈ LinearMap.ker (f.baseChange A) := by
    rw [LinearMap.mem_ker, map_sub, hxx', sub_self]
  have hsum := N.toSubmodule.add_mem hx' (hker hdiff)
  rwa [add_sub_cancel] at hsum

/-- Natural bijection between Grassmannian points `G(k, A ⊗[R] M'; A)` of a surjective image `M'`
and Grassmannian points `N ∈ G(k, A ⊗[R] M; A)` on which `submoduleVanishingIdeal N (ker f) = ⊥`. -/
noncomputable def comapSurjectiveEquiv (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    G(k, A ⊗[R] M'; A) ≃
      {N : G(k, A ⊗[R] M; A) // submoduleVanishingIdeal N (LinearMap.ker f) = ⊥} where
  toFun N' := ⟨comapSurjective f hf N', by
    rw [submoduleVanishingIdeal_eq_bot_iff, ← ker_baseChange_of_surjective f hf,
      toSubmodule_comapSurjective]
    intro x hx
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
    exact N'.toSubmodule.zero_mem⟩
  invFun N := mapSurjectiveOfVanishing f hf N.val N.property
  left_inv N' := by
    ext1
    rw [toSubmodule_mapSurjectiveOfVanishing, toSubmodule_comapSurjective,
      Submodule.map_comap_eq_self]
    rw [LinearMap.range_eq_top.2 (LinearMap.baseChange_surjective A hf)]
    exact le_top
  right_inv N := by
    ext1; ext1
    rw [toSubmodule_comapSurjective, toSubmodule_mapSurjectiveOfVanishing,
      Submodule.comap_map_eq, sup_eq_left, ker_baseChange_of_surjective f hf,
      ← submoduleVanishingIdeal_eq_bot_iff]
    exact N.property

/-- The underlying Grassmannian point of `comapSurjectiveEquiv f hf N'` is
`comapSurjective f hf N'`. -/
@[simp]
theorem coe_comapSurjectiveEquiv_apply (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N' : G(k, A ⊗[R] M'; A)) :
    (comapSurjectiveEquiv f hf N').val = comapSurjective f hf N' :=
  (rfl)

/-- The underlying submodule of `(comapSurjectiveEquiv f hf).symm N` is the image of
`N.1.toSubmodule` under `f.baseChange A`. -/
@[simp]
theorem toSubmodule_comapSurjectiveEquiv_symm_apply (f : M →ₗ[R] M') (hf : Function.Surjective f)
    (N : {N : G(k, A ⊗[R] M; A) // submoduleVanishingIdeal N (LinearMap.ker f) = ⊥}) :
    ((comapSurjectiveEquiv f hf).symm N).toSubmodule = N.val.toSubmodule.map (f.baseChange A) :=
  toSubmodule_mapSurjectiveOfVanishing f hf N.val N.property

end SubmoduleVanishingPoints

/-! ### 2. Submodule-vanishing closed subschemes, quotient isomorphisms, and intersections -/

section SubmoduleVanishingScheme

universe u

variable {R M M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {k : ℕ}

variable (k) in
/-- The quasi-coherent ideal sheaf `ℐ_{k, K}` on `scheme R M k` cutting out the closed subscheme
`V_Gr(k, K)` of points `N` whose tautological submodule contains `K.baseChange A`. -/
noncomputable def schemeSubmoduleVanishingLocus (K : Submodule R M) :
    (scheme R M k).IdealSheafData :=
  schemeIdealLocus (R := R) (M := M) (k := k) (fun N ↦ submoduleVanishingIdeal N K)
    fun g N ↦ submoduleVanishingIdeal_map g N K

/-- Definitional expansion of `schemeSubmoduleVanishingLocus` via `schemeIdealLocus`. -/
theorem schemeSubmoduleVanishingLocus_def (K : Submodule R M) :
    schemeSubmoduleVanishingLocus k K =
      schemeIdealLocus (R := R) (M := M) (k := k) (fun N ↦ submoduleVanishingIdeal N K)
        (fun g N ↦ submoduleVanishingIdeal_map g N K) :=
  (rfl)

private theorem comap_chartι_schemeSubmoduleVanishingLocus (K : Submodule R M) (x : Fin k → M) :
    (schemeSubmoduleVanishingLocus k K).comap (chartι R x) =
      ofIdealTop ((submoduleVanishingIdeal
        (chartHomEquiv R x (ChartAlgebra R x) (AlgHom.id R _)).val K).map
        (Scheme.ΓSpecIso (.of (ChartAlgebra R x))).inv.hom) := by
  rw [schemeSubmoduleVanishingLocus_def, ← toSchemeHom_chartHomEquiv_id,
    comap_toSchemeHom_schemeIdealLocus]

/-- Universal property of `schemeSubmoduleVanishingLocus`: the classifying morphism `toSchemeHom N`
factors through `(schemeSubmoduleVanishingLocus k K).subscheme` if and only if
`submoduleVanishingIdeal N K = ⊥`. -/
theorem schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff (K : Submodule R M)
    {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    schemeSubmoduleVanishingLocus k K ≤ (toSchemeHom N).ker ↔
      submoduleVanishingIdeal N K = ⊥ :=
  schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := M) (k := k)
    (fun N ↦ submoduleVanishingIdeal N K) (fun g N ↦ submoduleVanishingIdeal_map g N K) N

/-- Scheme-level three-way equivalence (`List.TFAE`) characterizing factorization of `toSchemeHom N`
through `(schemeSubmoduleVanishingLocus k K).subscheme`. -/
theorem schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_tfae (K : Submodule R M)
    {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] M; A)) :
    [schemeSubmoduleVanishingLocus k K ≤ (toSchemeHom N).ker,
      K.baseChange A ≤ N.toSubmodule,
      ∀ m ∈ K, (1 : A) ⊗ₜ[R] m ∈ N.toSubmodule].TFAE := by
  tfae_have 1 ↔ 2 := (schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff K N).trans
    (submoduleVanishingIdeal_eq_bot_iff N K)
  tfae_have 2 ↔ 3 := baseChange_le_toSubmodule_iff N K
  tfae_finish

variable (k) in
/-- The closed subscheme `(schemeSubmoduleVanishingLocus k K).subscheme` represents on affine
`R`-schemes the subfunctor of points `N ∈ G(k, A ⊗[R] M; A)` satisfying
`K.baseChange A ≤ N.toSubmodule`. -/
noncomputable def schemeSubmoduleVanishingLocusHomEquiv (K : Submodule R M) (A : Type u)
    [CommRing A] [Algebra R A] :
    {N : G(k, A ⊗[R] M; A) // K.baseChange A ≤ N.toSubmodule} ≃
      {h : Spec (.of A) ⟶ (schemeSubmoduleVanishingLocus k K).subscheme //
        h ≫ (schemeSubmoduleVanishingLocus k K).subschemeι ≫ toSpec R M k =
          Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  (Equiv.subtypeEquivRight fun N ↦ (submoduleVanishingIdeal_eq_bot_iff N K).symm).trans
    (schemeIdealLocusHomEquiv (R := R) (M := M) (k := k)
      (fun N ↦ submoduleVanishingIdeal N K) (fun g N ↦ submoduleVanishingIdeal_map g N K) A)

/-- Composing the morphism attached to `N` by `schemeSubmoduleVanishingLocusHomEquiv` with
`subschemeι` recovers `toSchemeHom N.1`. -/
@[reassoc (attr := simp)]
theorem schemeSubmoduleVanishingLocusHomEquiv_apply_comp_subschemeι (K : Submodule R M)
    {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : G(k, A ⊗[R] M; A) // K.baseChange A ≤ N.toSubmodule}) :
    (schemeSubmoduleVanishingLocusHomEquiv k K A N).val ≫
        (schemeSubmoduleVanishingLocus k K).subschemeι =
      toSchemeHom N.val :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := M) (k := k)
    (fun N ↦ submoduleVanishingIdeal N K) (fun g N ↦ submoduleVanishingIdeal_map g N K) _

/-- The classifying morphism of the point extracted by
`(schemeSubmoduleVanishingLocusHomEquiv k K A).symm h` equals `h.1 ≫ subschemeι`. -/
@[simp]
theorem toSchemeHom_schemeSubmoduleVanishingLocusHomEquiv_symm_apply (K : Submodule R M)
    {A : Type u} [CommRing A] [Algebra R A]
    (h : {h : Spec (.of A) ⟶ (schemeSubmoduleVanishingLocus k K).subscheme //
      h ≫ (schemeSubmoduleVanishingLocus k K).subschemeι ≫ toSpec R M k =
        Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((schemeSubmoduleVanishingLocusHomEquiv k K A).symm h).val =
      h.val ≫ (schemeSubmoduleVanishingLocus k K).subschemeι :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := M) (k := k)
    (fun N ↦ submoduleVanishingIdeal N K) (fun g N ↦ submoduleVanishingIdeal_map g N K) h

/-- At `K = ⊥`, the submodule-vanishing ideal sheaf is `⊥`. -/
@[simp]
theorem schemeSubmoduleVanishingLocus_bot :
    schemeSubmoduleVanishingLocus k (⊥ : Submodule R M) = ⊥ := by
  refine ext_of_comap_openCover
    (Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective) fun x ↦ ?_
  let x₀ : Fin k → M := x
  change (schemeSubmoduleVanishingLocus k ⊥).comap (chartι R x₀) =
    (⊥ : (scheme R M k).IdealSheafData).comap (chartι R x₀)
  rw [comap_chartι_schemeSubmoduleVanishingLocus, submoduleVanishingIdeal_bot, Ideal.map_bot,
    comap_bot, ofIdealTop_eq_bot_iff]

/-- Monotonicity of `schemeSubmoduleVanishingLocus k` with respect to submodule inclusion
`K₁ ≤ K₂`. -/
theorem schemeSubmoduleVanishingLocus_mono {K₁ K₂ : Submodule R M} (h : K₁ ≤ K₂) :
    schemeSubmoduleVanishingLocus k K₁ ≤ schemeSubmoduleVanishingLocus k K₂ := by
  rw [← sup_eq_right]
  refine ext_of_comap_openCover
    (Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective) fun x ↦ ?_
  let x₀ : Fin k → M := x
  change (schemeSubmoduleVanishingLocus k K₁ ⊔ schemeSubmoduleVanishingLocus k K₂).comap
      (chartι R x₀) =
    (schemeSubmoduleVanishingLocus k K₂).comap (chartι R x₀)
  rw [comap_sup, comap_chartι_schemeSubmoduleVanishingLocus,
    comap_chartι_schemeSubmoduleVanishingLocus, ← equivOfIsAffine_symm_apply,
    ← equivOfIsAffine_symm_apply, ← map_sup, ← Ideal.map_sup,
    sup_eq_right.2 (submoduleVanishingIdeal_mono _ h)]

/-- Additivity (`⊔`-preservation) of `schemeSubmoduleVanishingLocus k` on sums of submodules:
`ℐ_{k, K₁ ⊔ K₂} = ℐ_{k, K₁} ⊔ ℐ_{k, K₂}`. -/
@[simp]
theorem schemeSubmoduleVanishingLocus_sup (K₁ K₂ : Submodule R M) :
    schemeSubmoduleVanishingLocus k (K₁ ⊔ K₂) =
      schemeSubmoduleVanishingLocus k K₁ ⊔ schemeSubmoduleVanishingLocus k K₂ := by
  refine ext_of_comap_openCover
    (Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective) fun x ↦ ?_
  let x₀ : Fin k → M := x
  change (schemeSubmoduleVanishingLocus k (K₁ ⊔ K₂)).comap (chartι R x₀) =
    (schemeSubmoduleVanishingLocus k K₁ ⊔ schemeSubmoduleVanishingLocus k K₂).comap (chartι R x₀)
  rw [comap_sup, comap_chartι_schemeSubmoduleVanishingLocus,
    comap_chartι_schemeSubmoduleVanishingLocus, comap_chartι_schemeSubmoduleVanishingLocus,
    ← equivOfIsAffine_symm_apply, ← equivOfIsAffine_symm_apply, ← equivOfIsAffine_symm_apply,
    ← map_sup, submoduleVanishingIdeal_sup, Ideal.map_sup]

/-- When `1 ≤ k`, the submodule-vanishing ideal sheaf at `⊤ : Submodule R M` is the unit ideal
sheaf `⊤`. -/
theorem schemeSubmoduleVanishingLocus_top_of_one_le (hk : 1 ≤ k) :
    schemeSubmoduleVanishingLocus k (⊤ : Submodule R M) = ⊤ := by
  refine ext_of_comap_openCover
    (Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective) fun x ↦ ?_
  let x₀ : Fin k → M := x
  change (schemeSubmoduleVanishingLocus k ⊤).comap (chartι R x₀) =
    (⊤ : (scheme R M k).IdealSheafData).comap (chartι R x₀)
  rw [comap_chartι_schemeSubmoduleVanishingLocus, submoduleVanishingIdeal_top_of_one_le hk,
    Ideal.map_top, comap_top, ← equivOfIsAffine_symm_apply]
  exact map_top equivOfIsAffine.symm

/-- When `1 ≤ k`, the closed subscheme cut out by `⊤ : Submodule R M` in `scheme R M k` is empty. -/
theorem isEmpty_subscheme_schemeSubmoduleVanishingLocus_top (hk : 1 ≤ k) :
    IsEmpty (schemeSubmoduleVanishingLocus k (⊤ : Submodule R M)).subscheme :=
  (isEmpty_subscheme_iff _).2 (schemeSubmoduleVanishingLocus_top_of_one_le hk)

private theorem exists_spec_comp_schemeSurjectiveHom (f : M →ₗ[R] M')
    (hf : Function.Surjective f) {C : CommRingCat.{u}}
    (h : Spec C ⟶ (schemeSubmoduleVanishingLocus k (LinearMap.ker f)).subscheme) :
    ∃ g : Spec C ⟶ scheme R M' k, g ≫ schemeSurjectiveHom k f hf =
      h ≫ (schemeSubmoduleVanishingLocus k (LinearMap.ker f)).subschemeι := by
  let Z := schemeSubmoduleVanishingLocus k (LinearMap.ker f)
  let φR : CommRingCat.of R ⟶ C := Spec.preimage (h ≫ Z.subschemeι ≫ toSpec R M k)
  let : Algebra R C := φR.hom.toAlgebra
  have hR : (h ≫ Z.subschemeι) ≫ toSpec R M k = Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    rw [Category.assoc]; change _ = Spec.map (CommRingCat.ofHom φR.hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨N, hN⟩ := exists_toSchemeHom_eq (h ≫ Z.subschemeι) hR
  have hvan : submoduleVanishingIdeal N (LinearMap.ker f) = ⊥ := by
    rw [← schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff, hN]
    exact Z.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp h Z.subschemeι)
  let N' : G(k, C ⊗[R] M'; C) := (comapSurjectiveEquiv f hf).symm ⟨N, hvan⟩
  refine ⟨toSchemeHom N', ?_⟩
  rw [toSchemeHom_schemeSurjectiveHom]
  have hN' : comapSurjective f hf N' = N :=
    congrArg Subtype.val ((comapSurjectiveEquiv f hf).apply_symm_apply ⟨N, hvan⟩)
  rw [hN', hN]

private theorem spec_comp_schemeSurjectiveHom_injective (f : M →ₗ[R] M')
    (hf : Function.Surjective f) {C : CommRingCat.{u}} (g₁ g₂ : Spec C ⟶ scheme R M' k)
    (hhom : g₁ ≫ schemeSurjectiveHom k f hf = g₂ ≫ schemeSurjectiveHom k f hf) : g₁ = g₂ := by
  have hspec : g₁ ≫ toSpec R M' k = g₂ ≫ toSpec R M' k := by
    rw [← schemeSurjectiveHom_toSpec f hf, ← Category.assoc, hhom, Category.assoc]
  let φR : CommRingCat.of R ⟶ C := Spec.preimage (g₁ ≫ toSpec R M' k)
  let : Algebra R C := φR.hom.toAlgebra
  have hg1 : g₁ ≫ toSpec R M' k = Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
    change _ = Spec.map (CommRingCat.ofHom φR.hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨N₁, hN₁⟩ := exists_toSchemeHom_eq g₁ hg1
  obtain ⟨N₂, hN₂⟩ := exists_toSchemeHom_eq g₂ (hspec.symm.trans hg1)
  have hN : N₁ = N₂ := comapSurjective_injective f hf <| toSchemeHom_injective <| by
    rw [← toSchemeHom_schemeSurjectiveHom, ← toSchemeHom_schemeSurjectiveHom, hN₁, hN₂, hhom]
  rw [← hN₁, ← hN₂, hN]

variable (k) in
/-- For any surjective `R`-linear map `f : M →ₗ[R] M'`, `schemeSurjectiveHom k f hf` factors through
a canonical scheme isomorphism
`scheme R M' k ≅ (schemeSubmoduleVanishingLocus k (LinearMap.ker f)).subscheme`. -/
noncomputable def schemeSurjectiveSubschemeIso (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    scheme R M' k ≅ (schemeSubmoduleVanishingLocus k (LinearMap.ker f)).subscheme :=
  isoSubschemeOfSpecLift
    (le_ker_of_chart_cover (schemeSurjectiveHom k f hf) _ fun x' ↦ by
      rw [← toSchemeHom_chartHomEquiv_id, toSchemeHom_schemeSurjectiveHom,
        schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff]
      exact (comapSurjectiveEquiv f hf _).property)
    (Scheme.Cover.mkOfCovers (Fin k → M') _ (chartι R) chartι_jointly_surjective)
    (exists_spec_comp_schemeSurjectiveHom f hf)
    (spec_comp_schemeSurjectiveHom_injective f hf)

/-- Composing `(schemeSurjectiveSubschemeIso k f hf).hom` with the closed immersion `subschemeι`
recovers `schemeSurjectiveHom k f hf`. -/
@[reassoc (attr := simp)]
theorem schemeSurjectiveSubschemeIso_hom_subschemeι (f : M →ₗ[R] M')
    (hf : Function.Surjective f) :
    (schemeSurjectiveSubschemeIso k f hf).hom ≫
        (schemeSubmoduleVanishingLocus k (LinearMap.ker f)).subschemeι =
      schemeSurjectiveHom k f hf :=
  isoSubschemeOfSpecLift_hom_subschemeι _ _ _ _

/-- Composing `(schemeSurjectiveSubschemeIso k f hf).inv` with `schemeSurjectiveHom k f hf`
recovers the closed immersion `subschemeι`. -/
@[reassoc (attr := simp)]
theorem schemeSurjectiveSubschemeIso_inv_schemeSurjectiveHom (f : M →ₗ[R] M')
    (hf : Function.Surjective f) :
    (schemeSurjectiveSubschemeIso k f hf).inv ≫ schemeSurjectiveHom k f hf =
      (schemeSubmoduleVanishingLocus k (LinearMap.ker f)).subschemeι := by
  rw [← schemeSurjectiveSubschemeIso_hom_subschemeι f hf, Iso.inv_hom_id_assoc]

/-- The contravariant Grassmannian morphism `schemeSurjectiveHom k f hf` induced by a surjective
`R`-linear map `f : M →ₗ[R] M'` is a closed immersion. -/
instance isClosedImmersion_schemeSurjectiveHom (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    IsClosedImmersion (schemeSurjectiveHom k f hf) := by
  rw [← schemeSurjectiveSubschemeIso_hom_subschemeι f hf]
  infer_instance

/-- The kernel ideal sheaf of the closed immersion `schemeSurjectiveHom k f hf` equals
`schemeSubmoduleVanishingLocus k (LinearMap.ker f)`. -/
@[simp]
theorem ker_schemeSurjectiveHom (f : M →ₗ[R] M') (hf : Function.Surjective f) :
    (schemeSurjectiveHom k f hf).ker = schemeSubmoduleVanishingLocus k (LinearMap.ker f) := by
  rw [← schemeSurjectiveSubschemeIso_hom_subschemeι f hf, Scheme.Hom.ker_comp_of_isIso,
    ker_subschemeι]

variable (k) in
/-- Canonical scheme isomorphism identifying the Grassmannian of a quotient module `M ⧸ K` with the
closed subscheme `(schemeSubmoduleVanishingLocus k K).subscheme` inside `scheme R M k`. -/
noncomputable def quotientSubschemeIso (K : Submodule R M) :
    scheme R (M ⧸ K) k ≅ (schemeSubmoduleVanishingLocus k K).subscheme :=
  schemeSurjectiveSubschemeIso k K.mkQ K.mkQ_surjective ≪≫ eqToIso (by rw [Submodule.ker_mkQ])

private theorem eqToHom_subschemeι {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ J.subschemeι = I.subschemeι := by
  cases h; simp

/-- Composing `(quotientSubschemeIso k K).hom` with `subschemeι` gives the closed immersion
`schemeSurjectiveHom k K.mkQ K.mkQ_surjective`. -/
@[reassoc (attr := simp)]
theorem quotientSubschemeIso_hom_subschemeι (K : Submodule R M) :
    (quotientSubschemeIso k K).hom ≫ (schemeSubmoduleVanishingLocus k K).subschemeι =
      schemeSurjectiveHom k K.mkQ K.mkQ_surjective := by
  rw [quotientSubschemeIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  have hsub := eqToHom_subschemeι (congrArg (schemeSubmoduleVanishingLocus k) (Submodule.ker_mkQ K))
  exact (congrArg (_ ≫ ·) hsub).trans (schemeSurjectiveSubschemeIso_hom_subschemeι _ _)

/-- Composing `(quotientSubschemeIso k K).inv` with `schemeSurjectiveHom k K.mkQ K.mkQ_surjective`
recovers the closed immersion `(schemeSubmoduleVanishingLocus k K).subschemeι`. -/
@[reassoc (attr := simp)]
theorem quotientSubschemeIso_inv_schemeSurjectiveHom (K : Submodule R M) :
    (quotientSubschemeIso k K).inv ≫ schemeSurjectiveHom k K.mkQ K.mkQ_surjective =
      (schemeSubmoduleVanishingLocus k K).subschemeι := by
  rw [← quotientSubschemeIso_hom_subschemeι K, Iso.inv_hom_id_assoc]

/-- For any two submodules `K₁ K₂ : Submodule R M`, the natural commutative square of Grassmannian
closed immersions from `scheme R (M ⧸ (K₁ ⊔ K₂)) k` into `scheme R (M ⧸ K₁) k` and
`scheme R (M ⧸ K₂) k` over `scheme R M k` is a Cartesian pullback square in `Scheme`. -/
theorem isPullback_quotient_sup (K₁ K₂ : Submodule R M) :
    IsPullback
      (schemeSurjectiveHom k (Submodule.factor (le_sup_left : K₁ ≤ K₁ ⊔ K₂))
        (Submodule.factor_surjective le_sup_left))
      (schemeSurjectiveHom k (Submodule.factor (le_sup_right : K₂ ≤ K₁ ⊔ K₂))
        (Submodule.factor_surjective le_sup_right))
      (schemeSurjectiveHom k K₁.mkQ K₁.mkQ_surjective)
      (schemeSurjectiveHom k K₂.mkQ K₂.mkQ_surjective) := by
  let I₁ := schemeSubmoduleVanishingLocus k K₁
  let I₂ := schemeSubmoduleVanishingLocus k K₂
  let e₀ : (I₁ ⊔ I₂).subscheme ≅ scheme R (M ⧸ (K₁ ⊔ K₂)) k :=
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme
      (schemeSubmoduleVanishingLocus_sup K₁ K₂).symm)).trans
      (quotientSubschemeIso k (K₁ ⊔ K₂)).symm
  have he₀ : e₀.hom ≫ schemeSurjectiveHom k (K₁ ⊔ K₂).mkQ (K₁ ⊔ K₂).mkQ_surjective =
      (I₁ ⊔ I₂).subschemeι := by
    rw [Iso.trans_hom, eqToIso.hom, Category.assoc, Iso.symm_hom,
      quotientSubschemeIso_inv_schemeSurjectiveHom, eqToHom_subschemeι]
    exact (schemeSubmoduleVanishingLocus_sup K₁ K₂).symm
  refine (isPullback_inclusion_sup I₁ I₂).of_iso e₀ (quotientSubschemeIso k K₁).symm
    (quotientSubschemeIso k K₂).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono (schemeSurjectiveHom k K₁.mkQ K₁.mkQ_surjective), Category.assoc,
      Category.assoc, Iso.symm_hom, quotientSubschemeIso_inv_schemeSurjectiveHom,
      inclusion_subschemeι, ← schemeSurjectiveHom_comp]
    have hlhs : schemeSurjectiveHom k (Submodule.factor (le_sup_left : K₁ ≤ K₁ ⊔ K₂) ∘ₗ K₁.mkQ)
        ((Submodule.factor_surjective le_sup_left).comp K₁.mkQ_surjective) =
        schemeSurjectiveHom k (K₁ ⊔ K₂).mkQ (K₁ ⊔ K₂).mkQ_surjective := by
      congr 1
    rw [hlhs, he₀]
  · rw [← cancel_mono (schemeSurjectiveHom k K₂.mkQ K₂.mkQ_surjective), Category.assoc,
      Category.assoc, Iso.symm_hom, quotientSubschemeIso_inv_schemeSurjectiveHom,
      inclusion_subschemeι, ← schemeSurjectiveHom_comp]
    have hrhs : schemeSurjectiveHom k (Submodule.factor (le_sup_right : K₂ ≤ K₁ ⊔ K₂) ∘ₗ K₂.mkQ)
        ((Submodule.factor_surjective le_sup_right).comp K₂.mkQ_surjective) =
        schemeSurjectiveHom k (K₁ ⊔ K₂).mkQ (K₁ ⊔ K₂).mkQ_surjective := by
      congr 1
    rw [hrhs, he₀]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
      quotientSubschemeIso_inv_schemeSurjectiveHom]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom,
      quotientSubschemeIso_inv_schemeSurjectiveHom]

end SubmoduleVanishingScheme

/-! ### 3. Concrete `[Nontrivial]` submodule-vanishing witnesses over `ℤ` -/

section IntWitnesses

private def projInt (i : Fin 2) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj i

private noncomputable def pointOfChartInt (i : Fin 2) :=
  ((chartBaseChangeEquiv ℤ ℤ (fun _ : Fin 1 ↦ (Pi.single i 1 : Fin 2 → ℤ))).symm
    ⟨projInt i, fun j ↦ by fin_cases j; ext l; fin_cases l; simp [projInt]⟩).val

private theorem toSubmodule_pointOfChartInt (i : Fin 2) :
    (pointOfChartInt i).toSubmodule = LinearMap.ker ((projInt i).liftBaseChange ℤ) :=
  toSubmodule_chartBaseChangeEquiv_symm_apply _ _

/-- Over `ℤ`, the rank-`1` Grassmannian of `Fin 2 → ℤ` contains both a `ℤ`-point at which the
submodule-vanishing ideal of `ℤ ∙ e₀` is `⊥` and a `ℤ`-point at which it is nonzero. -/
theorem exists_submoduleVanishingIdeal_eq_bot_and_ne_bot_int :
    ∃ N₀ N₁,
      submoduleVanishingIdeal (R := ℤ) (M := Fin 2 → ℤ) (A := ℤ) (k := 1) N₀
          (Submodule.span ℤ {(Pi.single 0 1 : Fin 2 → ℤ)}) = ⊥ ∧
        submoduleVanishingIdeal (R := ℤ) (M := Fin 2 → ℤ) (A := ℤ) (k := 1) N₁
          (Submodule.span ℤ {(Pi.single 0 1 : Fin 2 → ℤ)}) ≠ ⊥ := by
  refine ⟨pointOfChartInt 1, pointOfChartInt 0, ?_, ?_⟩
  · rw [submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
    intro m hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [toSubmodule_pointOfChartInt, LinearMap.mem_ker, tmul_smul, map_smul,
      LinearMap.liftBaseChange_tmul]
    have h0 : projInt 1 (Pi.single 0 1) = 0 := by ext j; fin_cases j; simp [projInt]
    rw [h0, smul_zero, smul_zero]
  · rw [ne_eq, submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
    intro h
    have hmem := h (Pi.single 0 1) (Submodule.mem_span_singleton_self _)
    rw [toSubmodule_pointOfChartInt, LinearMap.mem_ker, LinearMap.liftBaseChange_tmul] at hmem
    have h00 := congrFun hmem 0
    simp [projInt] at h00

/-- Over `ℤ`, the closed subscheme of `scheme ℤ (Fin 2 → ℤ) 1` cut out by `ℤ ∙ e₀` is nonempty. -/
theorem nonempty_subscheme_schemeSubmoduleVanishingLocus_span_single_int :
    Nonempty
      (schemeSubmoduleVanishingLocus 1
        (Submodule.span ℤ {(Pi.single 0 1 : Fin 2 → ℤ)})).subscheme := by
  rw [nonempty_subscheme_iff]
  intro htop
  have hle : schemeSubmoduleVanishingLocus 1
      (Submodule.span ℤ {(Pi.single 0 1 : Fin 2 → ℤ)}) ≤
      (toSchemeHom (pointOfChartInt 1)).ker := by
    rw [schemeSubmoduleVanishingLocus_le_ker_toSchemeHom_iff,
      submoduleVanishingIdeal_eq_bot_iff_forall_tmul_mem]
    intro m hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [toSubmodule_pointOfChartInt, LinearMap.mem_ker, tmul_smul, map_smul,
      LinearMap.liftBaseChange_tmul]
    have h0 : projInt 1 (Pi.single 0 1) = 0 := by ext j; fin_cases j; simp [projInt]
    rw [h0, smul_zero, smul_zero]
  rw [htop, top_le_iff, Scheme.Hom.ker_eq_top_iff_isEmpty] at hle
  obtain ⟨p⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  exact hle.false p

end IntWitnesses

end Module.Grassmannian
