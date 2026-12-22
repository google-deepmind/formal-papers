module

public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.Chart
public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.Family
public import PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection.LinearMap

import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Universal Property of $\mathrm{Proj}(\mathrm{Sym}_R M)$

Over a commutative ring $R$ and an arbitrary $R$-module $M$ (with no freeness or finite-generation
hypothesis), Grothendieck's projective spectrum $\mathbb{P}(M) = \mathrm{Proj}(\mathrm{Sym}_R M)$
classifies pairs $(\mathcal{L}, v)$ consisting of an invertible $\mathcal{O}_X$-module $\mathcal{L}$
on an $R$-scheme $X$ and a basepoint-free $R$-linear map $v: M \to \Gamma(X, \mathcal{L})$ up to
unique intertwining isomorphism ( (a)–(b)).

Building on `PaperLib.AlgebraicGeometry.LineBundle.GeneratingSection`, this module establishes:

1. **Glued morphism to $\mathrm{Proj}(\mathrm{Sym}_R M)$ and twisting pullback isomorphism**:
   `InvertibleSheaf.toProjSym` glues the local chart morphisms on $(X_{v(m)})_{m \in M}$ to a
   `Spec R`-morphism $\Phi_{\mathcal{L}, v}: X \to \mathrm{Proj}(\mathrm{Sym}_R M)$ satisfying
   $\Phi_{\mathcal{L}, v}^{-1}(D_+(\iota(m))) = X_{v(m)}$ and explicit chart coordinate maps,
   equipped with `InvertibleSheaf.pullbackTwistingIsoOfToProjSym`
   ($\Phi_{\mathcal{L}, v}^* \mathcal{O}(1) \cong \mathcal{L}$) sending
   $\Phi_{\mathcal{L}, v}^*(\alpha_M(m))$ to $v(m)$.
2. **Bijection for $\mathrm{Proj}(\mathrm{Sym}_R M)$**: `projSymOverEquivGeneratingLinearClass`
   establishes the canonical equivalence between `Spec R`-morphisms
   $X \to \mathrm{Proj}(\mathrm{Sym}_R M)$ and `GeneratingLinearClass R M X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toProjSym`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.toProjSym_projToSpec`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.toProjSym_preimage_basicOpen_ι`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.resLE_toProjSym_comp_basicOpenIsoSpec`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTwistingIsoOfToProjSym`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTwistingIsoOfToProjSym_hom_app_top`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.toProjSym_pullback_symUniversalPair`, and
  `TauCeti.AlgebraicGeometry.projSymOverEquivGeneratingLinearClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry HomogeneousLocalization

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Universal property of `Proj (Sym_R M)` ( (a)–(b)) -/

section UniversalProperty

variable (R M : Type u) [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

omit R in
private theorem transport_ι_comp {X Y : Scheme.{u}} {U₁ U₂ : X.Opens} (e : U₁ = U₂)
    (f : X ⟶ Y) {A : CommRingCat.{u}} (j : Spec A ⟶ Y) (α₁ : A ⟶ Γ(X, U₁)) (α₂ : A ⟶ Γ(X, U₂))
    (h2 : U₂.ι ≫ f = U₂.toSpecΓ ≫ Spec.map α₂ ≫ j)
    (hα : α₂ ≫ X.presheaf.map (eqToHom e).op = α₁) :
    U₁.ι ≫ f = U₁.toSpecΓ ≫ Spec.map α₁ ≫ j := by
  rw [← X.homOfLE_ι e.le, Category.assoc, h2, ← Category.assoc,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map U₁ U₂ e.le, Category.assoc, ← Spec.map_comp_assoc,
    show homOfLE e.le = eqToHom e from Subsingleton.elim _ _, hα]

private theorem chartGen_eq_toTwisting (m : M) (W : (Proj 𝒜).Opens)
    (hW : W ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)) :
    Proj.twistingSheaf.chartGenerator 1 (SymmetricAlgebra.ι R M m)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) W hW =
      Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) W
        ⟨SymmetricAlgebra.ι R M m, TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m⟩ :=
  Proj.twistingSheaf.ext fun (x : W) ↦ by
    rw [Proj.twistingSheaf.chartGenerator_apply, Proj.toTwistingSheaf_apply_apply]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))

private theorem chartEquiv_symm_other (m₁ m₂ : M) (W : (Proj 𝒜).Opens)
    (h₁ : W ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m₁))
    (h₂ : W ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m₂)) :
    (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₁) W h₁).symm
      (Proj.twistingSheaf.chartGenerator 1 _
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₂) W h₂) =
      (Proj 𝒜).presheaf.map (homOfLE h₁).op
        (Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m₁)
          (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₁) 1
            (SymmetricAlgebra.ι R M m₂) (by simp))) := by
  let hm₁ := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₁
  let hm₂ := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₂
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ hm₁ W h₁).injective
  rw [LinearEquiv.apply_symm_apply, chartGen_eq_toTwisting R M m₂ W h₂,
    ← Proj.res_toTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1) (homOfLE h₁) ⟨_, hm₂⟩,
    Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 ⟨_, hm₂⟩ hm₁,
    ← Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
  exact Proj.twistingSheaf.res_chartSectionsLinearEquiv ((1 : ℕ) : ℤ) _ hm₁ _ le_rfl (homOfLE h₁) _

variable {M} {X : Scheme.{u}}

private theorem app_map_eq_map_appLE (f : X ⟶ Proj 𝒜) {D W : (Proj 𝒜).Opens} {U : X.Opens}
    (h₁ : W ≤ D) (hpre : f ⁻¹ᵁ D = U) (r : Γ(Proj 𝒜, D)) :
    f.app W ((Proj 𝒜).presheaf.map (homOfLE h₁).op r) =
      X.presheaf.map (homOfLE (hpre ▸ Scheme.Hom.preimage_mono f h₁ : f ⁻¹ᵁ W ≤ U)).op
        (f.appLE D U hpre.symm.le r) := by
  have hL : f.appLE W (f ⁻¹ᵁ W) le_rfl ((Proj 𝒜).presheaf.map (homOfLE h₁).op r) =
      f.appLE D (f ⁻¹ᵁ W) (Scheme.Hom.preimage_mono f h₁) r := by
    simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom
      (Scheme.Hom.map_appLE f (le_rfl : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ W) (homOfLE h₁).op) r
  have hR : X.presheaf.map (homOfLE (hpre ▸ Scheme.Hom.preimage_mono f h₁ : f ⁻¹ᵁ W ≤ U)).op
      (f.appLE D U hpre.symm.le r) = f.appLE D (f ⁻¹ᵁ W) (Scheme.Hom.preimage_mono f h₁) r := by
    simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map f hpre.symm.le (homOfLE (hpre ▸ Scheme.Hom.preimage_mono f h₁)).op) r
  exact (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE f) _).trans (hL.trans hR.symm)

variable [Scheme.Over X (Spec (.of R))]

namespace InvertibleSheaf

private theorem toProjSym_glue_condition (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v)
    (m₁ m₂ : (X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
      (IsOpenCover.mk hv)).I₀) :
    Limits.pullback.fst ((X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
        (IsOpenCover.mk hv)).f m₁)
      ((X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
        (IsOpenCover.mk hv)).f m₂) ≫ chartMorphism R L v m₁ =
    Limits.pullback.snd ((X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
        (IsOpenCover.mk hv)).f m₁)
      ((X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
        (IsOpenCover.mk hv)).f m₂) ≫ chartMorphism R L v m₂ := by
  let a₁ : M := m₁; let a₂ : M := m₂
  let P := isPullback_opens_inf (L.obj.nonvanishingLocus (v a₁)) (L.obj.nonvanishingLocus (v a₂))
  refine (cancel_epi P.isoPullback.hom).mp ?_
  change P.isoPullback.hom ≫ Limits.pullback.fst _ _ ≫ chartMorphism R L v a₁ =
    P.isoPullback.hom ≫ Limits.pullback.snd _ _ ≫ chartMorphism R L v a₂
  rw [P.isoPullback_hom_fst_assoc, P.isoPullback_hom_snd_assoc]
  exact homOfLE_chartMorphism_eq L v a₁ a₂

/-- Gluing the chart morphisms `chartMorphism R L v m` on $(X_{v(m)})_{m \in M}$ yields the
canonical `Spec R`-morphism $\Phi_{\mathcal{L}, v}: X \to \mathrm{Proj}(\mathrm{Sym}_R M)$
( (a)). -/
@[no_expose]
def toProjSym (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) : X ⟶ Proj 𝒜 :=
  (X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
    (IsOpenCover.mk hv)).glueMorphisms (fun m ↦ chartMorphism R L v m)
    (toProjSym_glue_condition R L v hv)

variable {R}

/-- Restricting `L.toProjSym R v hv` to the nonvanishing locus $X_{v(m)}$ recovers the chart
morphism `chartMorphism R L v m`. -/
@[simp, reassoc]
theorem ι_toProjSym (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) (m : M) :
    (L.obj.nonvanishingLocus (v m)).ι ≫ L.toProjSym R v hv = chartMorphism R L v m :=
  (X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
    (IsOpenCover.mk hv)).ι_glueMorphisms (fun m ↦ chartMorphism R L v m)
    (toProjSym_glue_condition R L v hv) m

/-- Uniqueness of `L.toProjSym R v hv`: any morphism $f : X \to \mathrm{Proj}(\mathrm{Sym}_R M)$
restricting to `chartMorphism R L v m` on every $X_{v(m)}$ equals `L.toProjSym R v hv`. -/
theorem eq_toProjSym_of_forall_ι {L : InvertibleSheaf X} {v : M →ₗ[R] Γ(L.obj, ⊤)}
    (hv : L.IsGeneratingLinearMap R v) {f : X ⟶ Proj 𝒜}
    (hf : ∀ m : M, (L.obj.nonvanishingLocus (v m)).ι ≫ f = chartMorphism R L v m) :
    f = L.toProjSym R v hv :=
  (X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
    (IsOpenCover.mk hv)).hom_ext _ _ fun m ↦ (hf m).trans (L.ι_toProjSym v hv m).symm

/-- `toProjSym R L v hv` commutes with the structural morphisms to `Spec R`. -/
@[simp, reassoc]
theorem toProjSym_projToSpec (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) :
    L.toProjSym R v hv ≫ TauCeti.SymmetricAlgebra.projToSpec R M = X ↘ Spec (.of R) :=
  (X.openCoverOfIsOpenCover (fun m ↦ L.obj.nonvanishingLocus (v m))
    (IsOpenCover.mk hv)).hom_ext _ _ fun m ↦ by
    let m₀ : M := m
    change (L.obj.nonvanishingLocus (v m₀)).ι ≫ _ = (L.obj.nonvanishingLocus (v m₀)).ι ≫ _
    rw [ι_toProjSym_assoc, chartMorphism_projToSpec]

/-- `toProjSym R L v hv` is a `Spec R`-morphism. -/
instance instIsOverToProjSym (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) : (L.toProjSym R v hv).IsOver (Spec (.of R)) where
  comp_over := L.toProjSym_projToSpec v hv

/-- Preimage of $D_+(\iota(m))$ under `toProjSym R L v hv` is $X_{v(m)}$. -/
@[simp, grind =]
theorem toProjSym_preimage_basicOpen_ι (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) (m : M) :
    L.toProjSym R v hv ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m) =
      L.obj.nonvanishingLocus (v m) := by
  ext x; obtain ⟨m₀, hxm₀⟩ := (isGeneratingLinearMap_iff_forall L v).mp hv x
  have h1 := congrArg (fun g : (L.obj.nonvanishingLocus (v m₀)).toScheme ⟶ Proj 𝒜 ↦
      (⟨x, hxm₀⟩ : L.obj.nonvanishingLocus (v m₀)) ∈
        g ⁻¹ᵁ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)) (L.ι_toProjSym v hv m₀)
  rw [chartMorphism_preimage_basicOpen_ι] at h1; exact iff_of_eq h1

/-- Explicit affine chart restriction of `toProjSym` on $X_{v(m)}$. -/
theorem resLE_toProjSym_comp_basicOpenIsoSpec (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) (m : M) :
    (L.toProjSym R v hv).resLE (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m))
        (L.obj.nonvanishingLocus (v m)) (L.toProjSym_preimage_basicOpen_ι v hv m).ge ≫
      (Proj.basicOpenIsoSpec 𝒜 (SymmetricAlgebra.ι R M m)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) Nat.one_pos).hom =
      (L.obj.nonvanishingLocus (v m)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (chartAwayHom R L v m)) := by
  let hm := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m
  rw [← cancel_mono ((Proj.basicOpenIsoSpec 𝒜 (SymmetricAlgebra.ι R M m) hm Nat.one_pos).inv ≫
      (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)).ι),
    Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι, ι_toProjSym, chartMorphism_def,
    Proj.basicOpenIsoSpec_inv_ι, Category.assoc]

/-- On the basic open $D_+(\iota(m))$, the pullback of sections along `L.toProjSym R v hv`
composed with `Proj.awayToSection` agrees with `chartAwayHom R L v m`. -/
theorem awayToSection_comp_toProjSym_appLE (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) (m : M) :
    (Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m) ≫
        (L.toProjSym R v hv).appLE (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m))
          (L.obj.nonvanishingLocus (v m)) (L.toProjSym_preimage_basicOpen_ι v hv m).ge).hom =
      chartAwayHom R L v m := by
  let U := L.obj.nonvanishingLocus (v m)
  have h1 := congrArg (fun g ↦ (Scheme.ΓSpecIso (.of (Away 𝒜 _))).inv ≫ g.appTop ≫ U.topIso.hom)
    (L.resLE_toProjSym_comp_basicOpenIsoSpec v hv m)
  have hres_top : ((L.toProjSym R v hv).resLE (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)) U
      (L.toProjSym_preimage_basicOpen_ι v hv m).ge).appTop =
      (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)).topIso.hom ≫
        (L.toProjSym R v hv).appLE (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)) U
          (L.toProjSym_preimage_basicOpen_ι v hv m).ge ≫ U.topIso.inv :=
    Scheme.Hom.resLE_app_top _ _
  dsimp only [U] at h1 hres_top
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom,
    show (Proj.basicOpenToSpec 𝒜 _).appTop = _ from Proj.basicOpenToSpec_app_top 𝒜 _,
    hres_top, Scheme.Opens.toSpecΓ_appTop] at h1
  simp only [Category.assoc, Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] at h1
  exact congrArg CommRingCat.Hom.hom h1

/-- Equivalent generating pairs induce the exact same morphism to
$\mathrm{Proj}(\mathrm{Sym}_R M)$. -/
theorem toProjSym_eq_of_iso {L₁ L₂ : InvertibleSheaf X} {v₁ : M →ₗ[R] Γ(L₁.obj, ⊤)}
    {v₂ : M →ₗ[R] Γ(L₂.obj, ⊤)} (hv₁ : L₁.IsGeneratingLinearMap R v₁)
    (hv₂ : L₂.IsGeneratingLinearMap R v₂) (φ : L₁ ≅ L₂)
    (hφ : ∀ m : M, φ.hom.hom.app ⊤ (v₁ m) = v₂ m) :
    L₁.toProjSym R v₁ hv₁ = L₂.toProjSym R v₂ hv₂ := by
  symm; refine eq_toProjSym_of_forall_ι hv₁ fun m ↦ ?_
  have hopen : L₁.obj.nonvanishingLocus (v₁ m) = L₂.obj.nonvanishingLocus (v₂ m) := by
    rw [← hφ m]; exact (nonvanishingLocus_iso_hom_app φ (v₁ m)).symm
  refine transport_ι_comp hopen (L₂.toProjSym R v₂ hv₂)
    (Proj.awayι 𝒜 (SymmetricAlgebra.ι R M m) _ Nat.one_pos)
    (CommRingCat.ofHom (chartAwayHom R L₁ v₁ m)) (CommRingCat.ofHom (chartAwayHom R L₂ v₂ m))
    ((L₂.ι_toProjSym v₂ hv₂ m).trans (chartMorphism_def L₂ v₂ m)) (CommRingCat.hom_ext ?_)
  refine away_sym_ringHom_ext R _ _ (fun r ↦ ?_) fun m' ↦ ?_
  · change X.presheaf.map (eqToHom hopen).op (chartAwayHom R L₂ v₂ m _) = chartAwayHom R L₁ v₁ m _
    rw [chartAwayHom_algebraMap, chartAwayHom_algebraMap]
    exact (ConcreteCategory.congr_hom
      ((X.baseRingToStructurePresheaf R).naturality (eqToHom hopen).op) r).symm
  · change X.presheaf.map (eqToHom hopen).op (chartAwayHom R L₂ v₂ m _) = chartAwayHom R L₁ v₁ m _
    rw [chartAwayHom_mk_ι, chartAwayHom_mk_ι]
    have hstep : ∀ (s₂ : Γ(L₂.obj, ⊤)) (_ : s₂ = φ.hom.hom.app ⊤ (v₁ m))
        (hle : L₁.obj.nonvanishingLocus (v₁ m) ≤ L₂.obj.nonvanishingLocus s₂),
        X.presheaf.map (homOfLE hle).op (L₂.sectionRatio (fun x ↦ x) s₂ (v₂ m')) =
          L₁.sectionRatio (fun x ↦ x) (v₁ m) (v₁ m') := by
      rintro _ rfl hle
      have h := sectionRatio_hom_app φ (v₁ m) (v₁ m') le_rfl
      rw [show homOfLE (le_rfl : L₁.obj.nonvanishingLocus (v₁ m) ≤ _) = 𝟙 _ from rfl,
        op_id, X.presheaf.map_id, ConcreteCategory.id_apply, hφ m'] at h
      exact h
    rw [show eqToHom hopen = homOfLE hopen.le from Subsingleton.elim _ _]
    exact hstep (v₂ m) (hφ m).symm hopen.le

private def pushLocVal (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (f : X ⟶ Proj 𝒜)
    (m : M) (V : (Proj 𝒜).Opens) (hV : V ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m))
    (s : Γ(Proj.twistingSheaf 𝒜 1, V)) : Γ(L.obj, f ⁻¹ᵁ V) :=
  f.app V ((Proj.twistingSheaf.chartSectionsLinearEquiv 1 _
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) V hV).symm s) •
    L.obj.presheaf.map (f ⁻¹ᵁ V).leTop.op (v m)

private theorem pushLocVal_smul (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (f : X ⟶ Proj 𝒜)
    (m : M) (V : (Proj 𝒜).Opens) (hV : V ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m))
    (b : Γ(Proj 𝒜, V)) (s : Γ(Proj.twistingSheaf 𝒜 1, V)) :
    pushLocVal L v f m V hV (b • s) = f.app V b • pushLocVal L v f m V hV s := by
  dsimp only [pushLocVal]; rw [LinearEquiv.map_smul, smul_eq_mul, map_mul, mul_smul]

private theorem pushLocVal_res (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤)) (f : X ⟶ Proj 𝒜)
    (m : M) {V W : (Proj 𝒜).Opens} (i : W ⟶ V)
    (hV : V ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)) (s : Γ(Proj.twistingSheaf 𝒜 1, V)) :
    L.obj.presheaf.map ((Opens.map f.base).map i).op (pushLocVal L v f m V hV s) =
      pushLocVal L v f m W (i.le.trans hV) ((Proj.twistingSheaf 𝒜 1).presheaf.map i.op s) := by
  let hm := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m
  dsimp only [pushLocVal]
  rw [L.obj.map_smul, ← L.obj.presheaf.map_comp_apply, ← op_comp,
    Subsingleton.elim (((Opens.map f.base).map i) ≫ (f ⁻¹ᵁ V).leTop) (f ⁻¹ᵁ W).leTop]
  congr 1
  refine (ConcreteCategory.congr_hom (f.naturality i.op) _).symm.trans (congrArg (f.app W) ?_)
  apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ hm W (i.le.trans hV)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (Proj.twistingSheaf.res_chartSectionsLinearEquiv 1 _ hm V hV i _).symm.trans
    (congrArg ((Proj.twistingSheaf 𝒜 1).presheaf.map i.op) (LinearEquiv.apply_symm_apply _ s))

private theorem pushLocVal_eq_of_toProjSym (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) (m₁ m₂ : M) (W : (Proj 𝒜).Opens)
    (h₁ : W ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m₁))
    (h₂ : W ≤ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m₂)) (s : Γ(Proj.twistingSheaf 𝒜 1, W)) :
    pushLocVal L v (L.toProjSym R v hv) m₁ W h₁ s =
      pushLocVal L v (L.toProjSym R v hv) m₂ W h₂ s := by
  let f := L.toProjSym R v hv
  let hm₁ := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₁
  let hm₂ := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m₂
  set a := (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ hm₂ W h₂).symm s
  have hs : s = a • Proj.twistingSheaf.chartGenerator 1 _ hm₂ W h₂ := by
    simpa only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply] using
      ((Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ hm₂ W h₂).apply_symm_apply s).symm
  rw [hs, pushLocVal_smul, pushLocVal_smul]; congr 1
  have hg₂ : (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ hm₂ W h₂).symm
      (Proj.twistingSheaf.chartGenerator 1 _ hm₂ W h₂) = 1 :=
    (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ hm₂ W h₂).injective <| by
      rw [LinearEquiv.apply_symm_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]
  dsimp only [pushLocVal]
  rw [hg₂, map_one, one_smul, chartEquiv_symm_other R M m₁ m₂ W h₁ h₂]
  have hpre := L.toProjSym_preimage_basicOpen_ι v hv m₁
  rw [app_map_eq_map_appLE R f h₁ hpre]
  have ha := RingHom.congr_fun (L.awayToSection_comp_toProjSym_appLE v hv m₁)
    (Away.mk 𝒜 hm₁ 1 (SymmetricAlgebra.ι R M m₂) (by simp))
  have hchart : f.appLE (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m₁))
        (L.obj.nonvanishingLocus (v m₁)) hpre.symm.le
        (Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m₁)
          (Away.mk 𝒜 hm₁ 1 (SymmetricAlgebra.ι R M m₂) (by simp))) •
      L.obj.presheaf.map (L.obj.nonvanishingLocus (v m₁)).leTop.op (v m₁) =
      L.obj.presheaf.map (L.obj.nonvanishingLocus (v m₁)).leTop.op (v m₂) := by
    change ((Proj.awayToSection 𝒜 _ ≫ f.appLE _ _ _).hom _) • _ = _
    rw [ha, chartAwayHom_mk_ι]
    simpa only [sectionOnNonvanishing_def] using sectionRatio_smul L (fun x ↦ x) (v m₁) (v m₂)
  have hsub : f ⁻¹ᵁ W ≤ L.obj.nonvanishingLocus (v m₁) := hpre ▸ Scheme.Hom.preimage_mono f h₁
  have hc := congrArg (L.obj.presheaf.map (homOfLE hsub).op) hchart
  rwa [L.obj.map_smul, ← L.obj.presheaf.map_comp_apply, ← L.obj.presheaf.map_comp_apply,
    ← op_comp, Subsingleton.elim (homOfLE hsub ≫ (L.obj.nonvanishingLocus (v m₁)).leTop)
      (f ⁻¹ᵁ W).leTop] at hc

private theorem pushforward_gluing (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
    ∃! t : Γ(L.obj, L.toProjSym R v hv ⁻¹ᵁ U), ∀ m : M,
      L.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono (L.toProjSym R v hv)
          (inf_le_left : U ⊓ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m) ≤ U))).op t =
        pushLocVal L v (L.toProjSym R v hv) m
          (U ⊓ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)) inf_le_right
          ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_left).op s) := by
  let f := L.toProjSym R v hv; let D (m : M) := Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)
  have hcover : ⨆ m : M, D m = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)
  have hUcov : f ⁻¹ᵁ U ≤ ⨆ m : M, f ⁻¹ᵁ (U ⊓ D m) := by
    have h1 : U = ⨆ m : M, U ⊓ D m := by rw [← inf_iSup_eq, hcover, inf_top_eq]
    conv_lhs => rw [h1]; rw [Scheme.Hom.preimage_iSup]
  refine TopCat.Sheaf.existsUnique_gluing' (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf
    AddCommGrpCat X) (fun m ↦ f ⁻¹ᵁ (U ⊓ D m)) (f ⁻¹ᵁ U)
    (fun _ ↦ homOfLE (Scheme.Hom.preimage_mono f inf_le_left)) hUcov
    (fun m ↦ pushLocVal L v f m (U ⊓ D m) inf_le_right
      ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_left).op s)) fun m₁ m₂ ↦ ?_
  change L.obj.presheaf.map ((Opens.map f.base).map (Opens.infLELeft (U ⊓ D m₁) (U ⊓ D m₂))).op _ =
    L.obj.presheaf.map ((Opens.map f.base).map (Opens.infLERight (U ⊓ D m₁) (U ⊓ D m₂))).op _
  rw [pushLocVal_res, pushLocVal_res, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ← op_comp, ← op_comp, Subsingleton.elim (Opens.infLELeft (U ⊓ D m₁) (U ⊓ D m₂) ≫
      homOfLE inf_le_left) (Opens.infLERight (U ⊓ D m₁) (U ⊓ D m₂) ≫ homOfLE inf_le_left)]
  exact pushLocVal_eq_of_toProjSym L v hv m₁ m₂ _ _ _ _

private theorem exists_pushforward_hom (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) :
    ∃ η : Proj.twistingSheaf 𝒜 1 ⟶ (Scheme.Modules.pushforward (L.toProjSym R v hv)).obj L.obj,
      ∀ (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) (m : M),
        L.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono (L.toProjSym R v hv)
          (inf_le_left : U ⊓ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m) ≤ U))).op (η.app U s) =
        pushLocVal L v (L.toProjSym R v hv) m
          (U ⊓ Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)) inf_le_right
          ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_left).op s) := by
  let f := L.toProjSym R v hv; let D (m : M) := Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)
  let hglue := pushforward_gluing L v hv
  let ηFun (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) := (hglue U s).choose
  have hηSpec (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) (m : M) :=
    (hglue U s).choose_spec.1 m
  have hadd (U : (Proj 𝒜).Opens) (s₁ s₂ : Γ(Proj.twistingSheaf 𝒜 1, U)) :
      ηFun U (s₁ + s₂) = ηFun U s₁ + ηFun U s₂ :=
    ((hglue U (s₁ + s₂)).choose_spec.2 (ηFun U s₁ + ηFun U s₂) fun m ↦ by
      rw [map_add, hηSpec U s₁ m, hηSpec U s₂ m, map_add]
      dsimp only [pushLocVal]; rw [map_add, map_add, add_smul]).symm
  have hsmul (U : (Proj 𝒜).Opens) (r : Γ(Proj 𝒜, U)) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
      ηFun U (r • s) = f.app U r • ηFun U s :=
    ((hglue U (r • s)).choose_spec.2 (f.app U r • ηFun U s) fun m ↦ by
      rw [L.obj.map_smul, hηSpec, (Proj.twistingSheaf 𝒜 1).map_smul, pushLocVal_smul]
      exact congrArg (· • _)
        (ConcreteCategory.congr_hom (f.naturality (homOfLE inf_le_left).op) r).symm).symm
  have hnat {U V : (Proj 𝒜).Opens} (i : V ⟶ U) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
      ηFun V ((Proj.twistingSheaf 𝒜 1).presheaf.map i.op s) =
        L.obj.presheaf.map ((Opens.map f.base).map i).op (ηFun U s) :=
    ((hglue V ((Proj.twistingSheaf 𝒜 1).presheaf.map i.op s)).choose_spec.2 _ fun m ↦ by
      rw [← L.obj.presheaf.map_comp_apply, ← op_comp, Subsingleton.elim
        (homOfLE (Scheme.Hom.preimage_mono f inf_le_left) ≫ (Opens.map f.base).map i)
        ((Opens.map f.base).map (homOfLE (inf_le_inf_right (D m) i.le)) ≫
          homOfLE (Scheme.Hom.preimage_mono f inf_le_left)),
        op_comp, L.obj.presheaf.map_comp_apply, hηSpec, pushLocVal_res]
      refine congrArg (pushLocVal L v f m (V ⊓ D m) inf_le_right) ?_
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        Subsingleton.elim (homOfLE inf_le_left ≫ i)
          (homOfLE (inf_le_inf_right (D m) i.le) ≫ homOfLE inf_le_left)]).symm
  exact ⟨{ val :=
    { app := fun U ↦ ModuleCat.ofHom
        (X := ((Proj.twistingSheaf 𝒜 1).val.obj U : Type u))
        (Y := (((Scheme.Modules.pushforward f).obj L.obj).val.obj U : Type u))
        (R := ((Proj 𝒜).ringCatSheaf.obj.obj U : Type u))
        { toFun := ηFun U.unop
          map_add' := hadd U.unop
          map_smul' := fun r s ↦ by
            rw [RingHom.id_apply]
            exact (hsmul U.unop r s).trans
              (TauCeti.AlgebraicGeometry.pushforward_obj_smul f L.obj r (ηFun U.unop s)).symm }
      naturality := fun i ↦ by ext s; exact hnat i.unop s } }, hηSpec⟩

private theorem exists_pullback_iso_of_toProjSym (L : InvertibleSheaf X)
    (v : M →ₗ[R] Γ(L.obj, ⊤)) (hv : L.IsGeneratingLinearMap R v) :
    ∃ e : (InvertibleSheaf.pullback (L.toProjSym R v hv)).obj (symTwistingOne R M) ≅ L,
      ∀ m : M, e.hom.hom.app ⊤
        ((L.toProjSym R v hv).pullbackSectionsLE (symTwistingOne R M).obj ⊤ ⊤
          (L.toProjSym R v hv).preimage_top.ge (symUniversalLinearMap R M m)) = v m := by
  let f := L.toProjSym R v hv; let D (m : M) := Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)
  let hm (m : M) := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m
  obtain ⟨η, hη⟩ := exists_pushforward_hom L v hv
  have hηEq {U : (Proj 𝒜).Opens} {s : Γ(Proj.twistingSheaf 𝒜 1, U)} {t : Γ(L.obj, f ⁻¹ᵁ U)}
      (ht : ∀ m : M, L.obj.presheaf.map (homOfLE (Scheme.Hom.preimage_mono f
          (inf_le_left : U ⊓ D m ≤ U))).op t = pushLocVal L v f m (U ⊓ D m) inf_le_right
            ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_left).op s)) : t = η.app U s :=
    (pushforward_gluing L v hv U s).unique ht (hη U s)
  have hgen (m : M) : η.app (D m) (Proj.twistingSheaf.chartGenerator 1 _ (hm m) (D m) le_rfl) =
      L.obj.presheaf.map (f ⁻¹ᵁ D m).leTop.op (v m) := by
    symm; refine hηEq fun m' ↦ ?_
    rw [← L.obj.presheaf.map_comp_apply, ← op_comp,
      ← pushLocVal_eq_of_toProjSym L v hv m m' (D m ⊓ D m') inf_le_left inf_le_right,
      Proj.twistingSheaf.res_chartGenerator]
    dsimp only [pushLocVal]
    have hg : (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ (hm m) (D m ⊓ D m') inf_le_left).symm
        (Proj.twistingSheaf.chartGenerator 1 _ (hm m) (D m ⊓ D m') inf_le_left) = 1 :=
      (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ (hm m) (D m ⊓ D m') inf_le_left).injective <|
        by rw [LinearEquiv.apply_symm_apply, Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
            one_smul]
    rw [hg, map_one, one_smul, Subsingleton.elim (_ ≫ _) (f ⁻¹ᵁ (D m ⊓ D m')).leTop]
  let uSec (m : M) : Γ(Proj.twistingSheaf 𝒜 1, ⊤) :=
    Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤ ⟨SymmetricAlgebra.ι R M m, hm m⟩
  have htop (m : M) : η.app ⊤ (uSec m) = L.obj.presheaf.map (f ⁻¹ᵁ ⊤).leTop.op (v m) := by
    symm; refine hηEq fun m₀ ↦ ?_
    rw [← L.obj.presheaf.map_comp_apply, ← op_comp,
      Subsingleton.elim (_ ≫ _) (f ⁻¹ᵁ (⊤ ⊓ D m₀)).leTop]
    dsimp only [pushLocVal]
    have hcoord : (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ (hm m₀) (⊤ ⊓ D m₀)
          inf_le_right).symm ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_left).op
          (uSec m)) = (Proj 𝒜).presheaf.map (homOfLE inf_le_right).op
          (Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m₀)
            (Away.mk 𝒜 (hm m₀) 1 (SymmetricAlgebra.ι R M m) (by simp))) := by
      apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 _ (hm m₀) (⊤ ⊓ D m₀)
        inf_le_right).injective
      have hsmul : Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) (D m₀)
          ⟨SymmetricAlgebra.ι R M m, hm m⟩ =
          Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m₀)
            (Away.mk 𝒜 (hm m₀) 1 (SymmetricAlgebra.ι R M m) (by simp)) •
          Proj.twistingSheaf.chartGenerator 1 _ (hm m₀) (D m₀) le_rfl :=
        Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
          ⟨SymmetricAlgebra.ι R M m, hm m⟩ (hm m₀)
      rw [LinearEquiv.apply_symm_apply, ← Proj.twistingSheaf.res_chartSectionsLinearEquiv 1 _
        (hm m₀) (D m₀) le_rfl (homOfLE inf_le_right),
        Proj.twistingSheaf.chartSectionsLinearEquiv_apply, ← hsmul,
        Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf]
    have hpre := L.toProjSym_preimage_basicOpen_ι v hv m₀
    rw [hcoord, app_map_eq_map_appLE R f inf_le_right hpre]
    have ha := RingHom.congr_fun (L.awayToSection_comp_toProjSym_appLE v hv m₀)
      (Away.mk 𝒜 (hm m₀) 1 (SymmetricAlgebra.ι R M m) (by simp))
    have hchart : f.appLE (D m₀) (L.obj.nonvanishingLocus (v m₀)) hpre.symm.le
          (Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m₀)
            (Away.mk 𝒜 (hm m₀) 1 (SymmetricAlgebra.ι R M m) (by simp))) •
        L.obj.presheaf.map (L.obj.nonvanishingLocus (v m₀)).leTop.op (v m₀) =
        L.obj.presheaf.map (L.obj.nonvanishingLocus (v m₀)).leTop.op (v m) := by
      change ((Proj.awayToSection 𝒜 _ ≫ f.appLE _ _ _).hom _) • _ = _
      rw [ha, chartAwayHom_mk_ι]
      simpa only [sectionOnNonvanishing_def] using sectionRatio_smul L (fun x ↦ x) (v m₀) (v m)
    have hsub : f ⁻¹ᵁ (⊤ ⊓ D m₀) ≤ L.obj.nonvanishingLocus (v m₀) :=
      hpre ▸ Scheme.Hom.preimage_mono f inf_le_right
    have hc := congrArg (L.obj.presheaf.map (homOfLE hsub).op) hchart
    rw [L.obj.map_smul, ← L.obj.presheaf.map_comp_apply, ← L.obj.presheaf.map_comp_apply,
      ← op_comp, Subsingleton.elim (homOfLE hsub ≫ (L.obj.nonvanishingLocus (v m₀)).leTop)
        (f ⁻¹ᵁ (⊤ ⊓ D m₀)).leTop] at hc
    exact hc.symm
  let ψ : (Scheme.Modules.pullback f).obj (Proj.twistingSheaf 𝒜 1) ⟶ L.obj :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm η
  have hunit : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app _ ≫
      (Scheme.Modules.pushforward f).map ψ = η :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ ψ).symm.trans
      (Equiv.apply_symm_apply _ η)
  have hψ_pull (U : (Proj 𝒜).Opens) (s : Γ(Proj.twistingSheaf 𝒜 1, U)) :
      ψ.app (f ⁻¹ᵁ U) (f.pullbackSections (Proj.twistingSheaf 𝒜 1) U s) = η.app U s := by
    have hs := congr(Scheme.Modules.Hom.app $hunit U s)
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app] at hs
    rwa [Scheme.Hom.pullbackSections_apply]
  have hiso : IsIso ψ := Scheme.Modules.isIso_of_forall_exists_bijective_smul ψ fun x ↦ by
    obtain ⟨m, hxm⟩ := (isGeneratingLinearMap_iff_forall L v).mp hv x
    have hpre := L.toProjSym_preimage_basicOpen_ι v hv m
    refine ⟨f ⁻¹ᵁ D m, hpre.symm ▸ hxm, f.pullbackSections (Proj.twistingSheaf 𝒜 1) (D m)
      (Proj.twistingSheaf.chartGenerator 1 _ (hm m) (D m) le_rfl), ?_⟩
    rw [hψ_pull, hgen m]
    exact (Scheme.Modules.le_nonvanishingLocus_iff _ (𝟙 (f ⁻¹ᵁ D m))).mp
      (by rw [Scheme.Modules.nonvanishingLocus_map, hpre]; exact le_inf le_rfl le_rfl)
  have hψ_top (m : M) : ψ.app ⊤
      (f.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ f.preimage_top.ge (uSec m)) = v m := by
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have hnat := ψ.mapPresheaf.naturality_apply (homOfLE f.preimage_top.ge).op
      (f.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ (uSec m))
    simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
    rw [hnat, hψ_pull, htop m, ← L.obj.presheaf.map_comp_apply, ← op_comp,
      Subsingleton.elim (homOfLE f.preimage_top.ge ≫ (f ⁻¹ᵁ ⊤).leTop) (𝟙 ⊤), op_id,
      L.obj.presheaf.map_id, ConcreteCategory.id_apply]
  have hT : (symTwistingOne R M).obj = Proj.twistingSheaf 𝒜 1 := symTwistingOne_obj R M
  let ψIso : (Scheme.Modules.pullback f).obj (Proj.twistingSheaf 𝒜 1) ≅ L.obj :=
    @asIso _ _ _ _ ψ hiso
  refine ⟨ObjectProperty.isoMk _ (eqToIso (congrArg (Scheme.Modules.pullback f).obj hT) ≪≫ ψIso),
    fun m ↦ ?_⟩
  change ((eqToIso (congrArg (Scheme.Modules.pullback f).obj hT)).hom ≫ ψIso.hom).app ⊤
    (f.pullbackSectionsLE (symTwistingOne R M).obj ⊤ ⊤ f.preimage_top.ge
      (symUniversalLinearMap R M m)) = v m
  have happ : HEq (symUniversalLinearMap R M m) (uSec m) :=
    heq_of_eq (symUniversalLinearMap_apply R M m)
  dsimp only [ψIso]; rw [asIso_hom]; clear ψIso; revert happ
  generalize (symTwistingOne R M).obj = T, symUniversalLinearMap R M m = um at hT ⊢
  cases hT; intro happ; cases eq_of_heq happ
  simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using hψ_top m

variable (R) in
/-- Canonical isomorphism $\eta_{\mathcal{L}, v}: \Phi_{\mathcal{L}, v}^* \mathcal{O}(1) \cong
\mathcal{L}$ sending $\Phi_{\mathcal{L}, v}^*(\alpha_M(m))$ to $v(m)$
( (a)). -/
@[no_expose]
def pullbackTwistingIsoOfToProjSym (L : InvertibleSheaf X) (v : M →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) :
    (InvertibleSheaf.pullback (L.toProjSym R v hv)).obj (symTwistingOne R M) ≅ L :=
  (exists_pullback_iso_of_toProjSym L v hv).choose

/-- On global sections, `L.pullbackTwistingIsoOfToProjSym R v hv` sends the pullback of the
universal section `symUniversalLinearMap R M m` to `v m`. -/
@[simp]
theorem pullbackTwistingIsoOfToProjSym_hom_app_top (L : InvertibleSheaf X)
    (v : M →ₗ[R] Γ(L.obj, ⊤)) (hv : L.IsGeneratingLinearMap R v) (m : M) :
    (L.pullbackTwistingIsoOfToProjSym R v hv).hom.hom.app ⊤
        ((L.toProjSym R v hv).pullbackSectionsLE (symTwistingOne R M).obj ⊤ ⊤
          (L.toProjSym R v hv).preimage_top.ge (symUniversalLinearMap R M m)) = v m :=
  (exists_pullback_iso_of_toProjSym L v hv).choose_spec m

omit [Scheme.Over X (Spec (.of R))] in
private theorem pullbackSectionsLE_chart_smul {L₀ : (Proj 𝒜).Modules} (f : X ⟶ Proj 𝒜)
    (s₁ s₂ : Γ(L₀, ⊤)) {D : (Proj 𝒜).Opens} {r : Γ(Proj 𝒜, D)}
    (hr : r • L₀.presheaf.map D.leTop.op s₁ = L₀.presheaf.map D.leTop.op s₂)
    {U : X.Opens} (hopen : U = f ⁻¹ᵁ D) :
    (X.presheaf.map (eqToHom hopen).op (f.appLE D (f ⁻¹ᵁ D) le_rfl r)) •
      (((Scheme.Modules.pullback f).obj L₀).presheaf.map U.leTop.op
        (f.pullbackSectionsLE L₀ ⊤ ⊤ f.preimage_top.ge s₁)) =
      (((Scheme.Modules.pullback f).obj L₀).presheaf.map U.leTop.op
        (f.pullbackSectionsLE L₀ ⊤ ⊤ f.preimage_top.ge s₂)) := by
  let N := (Scheme.Modules.pullback f).obj L₀
  have hres (u : Γ(L₀, ⊤)) : N.presheaf.map U.leTop.op
      (f.pullbackSectionsLE L₀ ⊤ ⊤ f.preimage_top.ge u) = N.presheaf.map (eqToHom hopen).op
        (f.pullbackSections L₀ D (L₀.presheaf.map D.leTop.op u)) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, ← Functor.map_comp_apply, ← op_comp,
      ← Scheme.Hom.pullbackSections_restrict, ← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (_ ≫ _) (_ ≫ _)]
  rw [hres s₁, hres s₂,
    (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE f) r).symm, ← N.map_smul]
  exact congrArg (N.presheaf.map (eqToHom hopen).op) (by rw [← map_smulₛₗ, hr])

private theorem awayToSection_mk_smul_toTwistingSheaf (m m' : M) :
    Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m)
        (Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m) 1
          (SymmetricAlgebra.ι R M m') (by simp)) •
      (Proj.twistingSheaf 𝒜 1).presheaf.map
        (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)).leTop.op
        (Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
          ⟨SymmetricAlgebra.ι R M m,
            TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m⟩) =
    (Proj.twistingSheaf 𝒜 1).presheaf.map
      (Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)).leTop.op
      (Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) ⊤
        ⟨SymmetricAlgebra.ι R M m',
          TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m'⟩) := by
  let hm := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m
  let hm' := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m'
  let D := Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)
  have hgen_eq : Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = 1) D ⟨_, hm'⟩ =
      Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m)
        (Away.mk 𝒜 hm 1 (SymmetricAlgebra.ι R M m') (by simp)) •
      Proj.twistingSheaf.chartGenerator 1 _ hm D le_rfl :=
    Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 ⟨_, hm'⟩ hm
  rw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf, hgen_eq,
    chartGen_eq_toTwisting R M m D le_rfl]

/-- Applying `toProjSym` to the pullback of $(\mathcal{O}(1), \alpha_M)$ along any `Spec R`-morphism
$f: X \to \mathrm{Proj}(\mathrm{Sym}_R M)$ recovers $f$
( (b)). -/
theorem toProjSym_pullback_symUniversalPair (f : X ⟶ Proj 𝒜) [Scheme.Hom.IsOver f (Spec (.of R))] :
    (((symUniversalPair R M).pullback f).lineBundle).toProjSym R
      ((symUniversalPair R M).pullback f).linearMap
      ((symUniversalPair R M).pullback f).isGeneratingLinearMap = f := by
  symm; let P := (symUniversalPair R M).pullback f
  refine eq_toProjSym_of_forall_ι P.isGeneratingLinearMap fun m ↦ ?_
  let D := Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R M m)
  let hm := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M m
  have hopen : P.lineBundle.obj.nonvanishingLocus (P.linearMap m) = f ⁻¹ᵁ D := by
    change (((symUniversalPair R M).pullback f).lineBundle).obj.nonvanishingLocus
      (((symUniversalPair R M).pullback f).linearMap m) = _
    rw [GeneratingLinearPair.pullback_linearMap_apply]
    change ((Scheme.Modules.pullback f).obj (symUniversalPair R M).lineBundle.obj).nonvanishingLocus
      (f.pullbackSectionsLE (symUniversalPair R M).lineBundle.obj ⊤ ⊤ f.preimage_top.ge
        ((symUniversalPair R M).linearMap m)) = _
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
    exact congrArg (f ⁻¹ᵁ ·) (nonvanishingLocus_symUniversalLinearMap R M m)
  have hiso : D.toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 (SymmetricAlgebra.ι R M m)) =
      (Proj.basicOpenIsoSpec 𝒜 (SymmetricAlgebra.ι R M m) hm Nat.one_pos).hom := by
    dsimp only [D]; apply AlgebraicGeometry.ext_to_Spec
    change (Scheme.ΓSpecIso (.of (Away 𝒜 _))).inv ≫
        ((Proj.basicOpen 𝒜 _).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 _)).appTop =
      (Scheme.ΓSpecIso (.of (Away 𝒜 _))).inv ≫
        (Proj.basicOpenIsoSpec 𝒜 _ hm Nat.one_pos).hom.appTop
    rw [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom,
      show (Proj.basicOpenToSpec 𝒜 _).appTop = _ from Proj.basicOpenToSpec_app_top 𝒜 _,
      Scheme.Opens.toSpecΓ_appTop]
    simp only [Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
  have hD : D.ι = D.toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 _) ≫
      Proj.awayι 𝒜 _ hm Nat.one_pos := by
    rw [← Category.assoc, hiso, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have hf_chart : (f ⁻¹ᵁ D).ι ≫ f = (f ⁻¹ᵁ D).toSpecΓ ≫
      Spec.map (Proj.awayToSection 𝒜 _ ≫ f.appLE D (f ⁻¹ᵁ D) le_rfl) ≫
        Proj.awayι 𝒜 _ hm Nat.one_pos := by
    rw [← Scheme.Hom.resLE_comp_ι f le_rfl, hD, ← Category.assoc, ← Category.assoc,
      ← Scheme.Opens.toSpecΓ_SpecMap_appLE f D (f ⁻¹ᵁ D) le_rfl,
      Category.assoc, Category.assoc, ← Spec.map_comp_assoc]
  refine transport_ι_comp hopen f (Proj.awayι 𝒜 _ hm Nat.one_pos)
    (CommRingCat.ofHom (chartAwayHom R P.lineBundle P.linearMap m))
    (Proj.awayToSection 𝒜 _ ≫ f.appLE D (f ⁻¹ᵁ D) le_rfl) hf_chart (CommRingCat.hom_ext ?_)
  refine away_sym_ringHom_ext R _ _ (fun r ↦ ?_) fun m' ↦ ?_
  · change X.presheaf.map (eqToHom hopen).op
      (f.appLE D (f ⁻¹ᵁ D) le_rfl (Proj.awayToSection 𝒜 _
        (fromZeroRingHom 𝒜 _ (algebraMap R (𝒜 0) r)))) =
      chartAwayHom R P.lineBundle P.linearMap m _
    have hz := ConcreteCategory.congr_hom (Proj.toSpecZero_appLE_basicOpen 𝒜 hm Nat.one_pos)
      ((Scheme.ΓSpecIso (.of (𝒜 0))).inv (algebraMap R (𝒜 0) r))
    simp only [CommRingCat.comp_apply, Iso.inv_hom_id_apply] at hz
    change (Proj.toSpecZero 𝒜).appLE ⊤ D
      ((le_top : D ≤ ⊤).trans_eq (Proj.toSpecZero 𝒜).preimage_top.symm)
      ((Scheme.ΓSpecIso (.of (𝒜 0))).inv (algebraMap R (𝒜 0) r)) =
      Proj.awayToSection 𝒜 _ (fromZeroRingHom 𝒜 _ (algebraMap R (𝒜 0) r)) at hz
    have hcomp1 := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE f (Proj.toSpecZero 𝒜) ⊤ D (f ⁻¹ᵁ D)
        ((le_top : D ≤ ⊤).trans_eq (Proj.toSpecZero 𝒜).preimage_top.symm)
        (le_rfl : f ⁻¹ᵁ D ≤ f ⁻¹ᵁ D))
      ((Scheme.ΓSpecIso (.of (𝒜 0))).inv (algebraMap R (𝒜 0) r))
    simp only [CommRingCat.comp_apply, hz] at hcomp1
    let gSpec := Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))
    have hcomp2 := ConcreteCategory.congr_hom
      (Scheme.Hom.comp_appLE (f ≫ Proj.toSpecZero 𝒜) gSpec ⊤ (f ⁻¹ᵁ D)
        ((le_top : f ⁻¹ᵁ D ≤ ⊤).trans_eq ((f ≫ Proj.toSpecZero 𝒜) ≫ gSpec).preimage_top.symm))
      ((Scheme.ΓSpecIso (.of R)).inv r)
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (𝒜 0)))) r
    change (Scheme.ΓSpecIso (.of (𝒜 0))).inv (algebraMap R (𝒜 0) r) =
      gSpec.app ⊤ ((Scheme.ΓSpecIso (.of R)).inv r) at hnat
    simp only [CommRingCat.comp_apply, ← hnat] at hcomp2
    have hover : (f ≫ Proj.toSpecZero 𝒜) ≫ gSpec = X ↘ Spec (.of R) := by
      rw [Category.assoc, ← TauCeti.SymmetricAlgebra.projToSpec_def]
      exact comp_over f (Spec (.of R))
    have h1 : f.appLE D (f ⁻¹ᵁ D) le_rfl (Proj.awayToSection 𝒜 _
        (fromZeroRingHom 𝒜 _ (algebraMap R (𝒜 0) r))) =
        (X ↘ Spec (.of R)).appLE ⊤ (f ⁻¹ᵁ D)
          ((le_top : f ⁻¹ᵁ D ≤ ⊤).trans_eq (X ↘ Spec (.of R)).preimage_top.symm)
          ((Scheme.ΓSpecIso (.of R)).inv r) := by
      have hc := hcomp1.trans hcomp2.symm; revert hc; rw [hover]; exact id
    rw [h1, chartAwayHom_algebraMap, Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_map (X ↘ Spec (.of R))
        ((le_top : f ⁻¹ᵁ D ≤ ⊤).trans_eq (X ↘ Spec (.of R)).preimage_top.symm) (eqToHom hopen).op)
      ((Scheme.ΓSpecIso (.of R)).inv r)
  · change X.presheaf.map (eqToHom hopen).op
        (f.appLE D (f ⁻¹ᵁ D) le_rfl (Proj.awayToSection 𝒜 _ _)) =
      chartAwayHom R P.lineBundle P.linearMap m _
    rw [chartAwayHom_mk_ι]
    refine (eq_sectionRatio_iff P.lineBundle (fun x ↦ x) (P.linearMap m) (P.linearMap m') _).mpr ?_
    rw [sectionOnNonvanishing_def, sectionOnNonvanishing_def]
    exact pullbackSectionsLE_chart_smul f _ _ (awayToSection_mk_smul_toTwistingSheaf m m') hopen

end InvertibleSheaf

variable (M X) in
/-- Universal property of $\mathrm{Proj}(\mathrm{Sym}_R M)$
( (b)): `Spec R`-morphisms
$X \to \mathrm{Proj}(\mathrm{Sym}_R M)$ correspond bijectively to equivalence classes of
basepoint-free linear pairs $(\mathcal{L}, v)$ on $X$. -/
def projSymOverEquivGeneratingLinearClass :
    {f : X ⟶ Proj 𝒜 // f ≫ TauCeti.SymmetricAlgebra.projToSpec R M = X ↘ Spec (.of R)} ≃
      GeneratingLinearClass R M X where
  toFun f :=
    let _ : f.val.IsOver (Spec (.of R)) := ⟨f.property⟩
    GeneratingLinearClass.mk ((symUniversalPair R M).pullback f.val)
  invFun := Quotient.lift
    (fun P : GeneratingLinearPair R M X ↦
      ⟨P.lineBundle.toProjSym R P.linearMap P.isGeneratingLinearMap,
        P.lineBundle.toProjSym_projToSpec P.linearMap P.isGeneratingLinearMap⟩)
    fun P₁ P₂ ⟨φ, hφ⟩ ↦ Subtype.ext
      (InvertibleSheaf.toProjSym_eq_of_iso P₁.isGeneratingLinearMap P₂.isGeneratingLinearMap φ hφ)
  left_inv f := by
    let _ : f.val.IsOver (Spec (.of R)) := ⟨f.property⟩
    exact Subtype.ext (InvertibleSheaf.toProjSym_pullback_symUniversalPair f.val)
  right_inv := Quotient.ind fun P ↦ GeneratingLinearClass.mk_eq_mk_iff.mpr
    ⟨P.lineBundle.pullbackTwistingIsoOfToProjSym R P.linearMap P.isGeneratingLinearMap,
      P.lineBundle.pullbackTwistingIsoOfToProjSym_hom_app_top P.linearMap P.isGeneratingLinearMap⟩

/-- The forward map of `projSymOverEquivGeneratingLinearClass` pulls back `symUniversalPair R M`
along the given `Spec R`-morphism $f : X \to \mathrm{Proj}(\mathrm{Sym}_R M)$. -/
@[simp]
theorem projSymOverEquivGeneratingLinearClass_apply
    (f : {f : X ⟶ Proj 𝒜 // f ≫ TauCeti.SymmetricAlgebra.projToSpec R M = X ↘ Spec (.of R)}) :
    projSymOverEquivGeneratingLinearClass R M X f =
      (let _ : f.val.IsOver (Spec (.of R)) := ⟨f.property⟩
       GeneratingLinearClass.mk ((symUniversalPair R M).pullback f.val)) := rfl

/-- The underlying scheme morphism of `(projSymOverEquivGeneratingLinearClass R M X).symm`
applied to the class of a generating linear pair `P` is `toProjSym` of `P`. -/
@[simp]
theorem projSymOverEquivGeneratingLinearClass_symm_mk (P : GeneratingLinearPair R M X) :
    ((projSymOverEquivGeneratingLinearClass R M X).symm (GeneratingLinearClass.mk P)).val =
      P.lineBundle.toProjSym R P.linearMap P.isGeneratingLinearMap := rfl

end UniversalProperty

end TauCeti.AlgebraicGeometry

end
