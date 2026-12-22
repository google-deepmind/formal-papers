module

public import PaperLib.AlgebraicGeometry.Stability.QuiverKing
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Subrepresentation Quotients, Kernel and Image Subrepresentations, and Isomorphism Theorems

This module develops quotient representations `M / N`, canonical quotient projections
`π_N : M ⟶ M / N`, preimage, kernel, and image subrepresentations, short exactness of subobject
quotients, universal quotient descent, vertexwise dimension additivity, and the correspondence,
first, second, and third isomorphism theorems in `TauCeti.QuiverRep k Q` over a field `k`.

## Main declarations

* `TauCeti.QuiverRep.isIso_of_bijective`, `TauCeti.QuiverRep.isIso_iff_bijective`: vertexwise
  bijectivity characterization of isomorphisms of quiver representations.
* `TauCeti.QuiverSubrep.quotientPrefunctor`, `TauCeti.QuiverSubrep.quotientRep`,
  `TauCeti.QuiverSubrep.mkQ`, `TauCeti.QuiverSubrep.descQ`: quotient representations, canonical
  epimorphisms, and universal quotient descent.
* `TauCeti.QuiverSubrep.comap`, `TauCeti.QuiverSubrep.gc_map_comap`,
  `TauCeti.QuiverRep.kerSubrep`, `TauCeti.QuiverRep.imSubrep`: preimage, kernel, and image
  subrepresentations with pushforward–preimage Galois connection.
* `TauCeti.QuiverSubrep.shortExact_quotient`, `TauCeti.QuiverSubrep.isFinDim_toQuiverRep`,
  `TauCeti.QuiverSubrep.isFinDim_quotientRep`, `TauCeti.QuiverSubrep.dimVector_eq_add_quotientRep`:
  short exactness of `0 ⟶ N ⟶ M ⟶ M / N ⟶ 0` and finite-dimensional dimension additivity.
* `TauCeti.QuiverRep.mono_iff_kerSubrep_eq_bot`, `TauCeti.QuiverRep.epi_iff_imSubrep_eq_top`,
  `TauCeti.QuiverRep.quotientKerIsoIm`, `TauCeti.QuiverSubrep.quotientOrderIso`,
  `TauCeti.QuiverSubrep.inclusionOfLE`, `TauCeti.QuiverSubrep.secondIso`,
  `TauCeti.QuiverSubrep.thirdIso`: mono/epi characterizations and the isomorphism theorems.

## References

* Alessio Cipriani, Martina Lanini, *Wall And Chamber Structure For A Special Biserial Algebra
  Coming From Perverse Sheaves on $\mathbb{P}^n$*, arXiv:2308.00991 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace TauCeti
open CategoryTheory CategoryTheory.Limits

/-! ### 1. Vertexwise Bijectivity Criterion for Isomorphisms -/

namespace QuiverRep
section BijectiveIso
universe u v w t
variable {k : Type u} [Ring k] {Q : Type v} [Quiver.{w} Q]
/-- A morphism `f : M ⟶ N` of quiver representations over a ring `k` is an isomorphism if every
vertex linear map `(f.app ((Paths.of Q).obj a)).hom` is bijective. -/
theorem isIso_of_bijective {M N : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ N)
    (h : ∀ a : Q, Function.Bijective (f.app ((Paths.of Q).obj a)).hom) : IsIso f :=
  (NatTrans.isIso_iff_isIso_app f).mpr fun a ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (h a)

/-- Vertexwise bijectivity characterization of isomorphisms in `TauCeti.QuiverRep k Q`. -/
theorem isIso_iff_bijective {M N : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ N) :
    IsIso f ↔ ∀ a : Q, Function.Bijective (f.app ((Paths.of Q).obj a)).hom :=
  ⟨fun _ a ↦ (ConcreteCategory.isIso_iff_bijective (f.app ((Paths.of Q).obj a))).mp inferInstance,
    isIso_of_bijective f⟩
end BijectiveIso
end QuiverRep

/-! ### 2. Quotient Representations, Preimages, Kernels, Images, and Isomorphism Theorems -/

section QuotientsAndIsomorphismTheorems
universe u v w t
variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]

namespace QuiverSubrep
section QuotientRep
variable {M : QuiverRep.{u, v, w, t} k Q}
/-- Vertex-and-arrow prefunctor placing `M.obj a ⧸ N.toSubmodule a` at each vertex `a` and
descending `(M.map e.toPath).hom` along each arrow `e`. -/
@[expose] def quotientPrefunctor (N : QuiverSubrep M) : Q ⥤q ModuleCat.{t, u} k where
  obj a := ModuleCat.of k (M.obj a ⧸ N.toSubmodule a)
  map {a b} e := ModuleCat.ofHom (Submodule.mapQ (N.toSubmodule a) (N.toSubmodule b)
    (M.map e.toPath).hom fun _ hx ↦ N.map_mem e.toPath hx)

/-- Quotient representation `M / N`, placing `M.obj a ⧸ N.toSubmodule a` at each vertex `a` and
the induced quotient linear map along each arrow. -/
@[expose] def quotientRep (N : QuiverSubrep M) : QuiverRep.{u, v, w, t} k Q :=
  Paths.lift N.quotientPrefunctor

/-- Definitional unfolding of `N.quotientRep`. -/
theorem quotientRep_def (N : QuiverSubrep M) :
    N.quotientRep = Paths.lift N.quotientPrefunctor := (rfl)

/-- Vertex space of `N.quotientRep` at vertex `a : Q`. -/
@[simp] theorem quotientRep_obj (N : QuiverSubrep M) (a : Q) :
    N.quotientRep.obj ((Paths.of Q).obj a) = ModuleCat.of k (M.obj a ⧸ N.toSubmodule a) := rfl

/-- Action of `N.quotientRep` on a single arrow `e : a ⟶ b`. -/
@[simp] theorem quotientRep_map_toPath (N : QuiverSubrep M) {a b : Q} (e : a ⟶ b) :
    N.quotientRep.map e.toPath = ModuleCat.ofHom
      (Submodule.mapQ (N.toSubmodule a) (N.toSubmodule b)
        (M.map e.toPath).hom fun _ hx ↦ N.map_mem e.toPath hx) :=
  Paths.lift_toPath N.quotientPrefunctor e

/-- Canonical quotient morphism `π_N : M ⟶ N.quotientRep` given vertexwise by `Submodule.mkQ`. -/
def mkQ (N : QuiverSubrep M) : M ⟶ N.quotientRep :=
  let app : ∀ a : Q, M.obj a ⟶ N.quotientRep.obj a := fun a ↦ ModuleCat.ofHom (N.toSubmodule a).mkQ
  { app := app
    naturality := fun {a b} p ↦ Paths.induction_fixed_source
      (P := fun {b} p ↦ M.map p ≫ app b = app a ≫ N.quotientRep.map p) (by simp)
      (fun {c d} q e ih ↦ by
        have he : M.map ((Paths.of Q).map e) ≫ app d =
            app c ≫ N.quotientRep.map ((Paths.of Q).map e) := by
          have hq : N.quotientRep.map ((Paths.of Q).map e) = ModuleCat.ofHom
              (Submodule.mapQ (N.toSubmodule c) (N.toSubmodule d)
                (M.map e.toPath).hom fun _ hx ↦ N.map_mem e.toPath hx) :=
            N.quotientRep_map_toPath e
          erw [hq]; rfl
        simp only [Functor.map_comp, Category.assoc]
        erw [he, ← Category.assoc, ih, Category.assoc])
      p }

/-- Definitional unfolding of `N.mkQ.app`. -/
theorem mkQ_def (N : QuiverSubrep M) :
    N.mkQ.app = fun a : Paths Q ↦ ModuleCat.ofHom (N.toSubmodule a).mkQ := (rfl)

/-- Component of `N.mkQ` at vertex `a : Q`. -/
@[simp] theorem mkQ_app (N : QuiverSubrep M) (a : Q) :
    N.mkQ.app ((Paths.of Q).obj a) = ModuleCat.ofHom (N.toSubmodule a).mkQ := (rfl)

/-- Evaluation of `N.mkQ` at vertex `a : Q` sends `x` to its coset `Submodule.Quotient.mk x`. -/
theorem mkQ_app_apply (N : QuiverSubrep M) (a : Q) (x : M.obj ((Paths.of Q).obj a)) :
    (N.mkQ.app ((Paths.of Q).obj a)).hom x = Submodule.Quotient.mk x := (rfl)

/-- The canonical projection `N.mkQ : M ⟶ N.quotientRep` is an epimorphism. -/
instance epi_mkQ (N : QuiverSubrep M) : Epi N.mkQ :=
  have : ∀ a : Paths Q, Epi (N.mkQ.app a) := fun a ↦
    (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective (N.toSubmodule a))
  NatTrans.epi_of_epi_app N.mkQ

/-- The composite `N.ι ≫ N.mkQ` vanishes. -/
@[reassoc (attr := simp)] theorem ι_comp_mkQ (N : QuiverSubrep M) : N.ι ≫ N.mkQ = 0 := by
  refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hι : (N.ι.app ((Paths.of Q).obj a)).hom x = x.val := N.ι_app_apply a x
  exact (congrArg (N.toSubmodule a).mkQ hι).trans
    ((Submodule.Quotient.mk_eq_zero (N.toSubmodule a)).mpr x.property)

/-- For every subrepresentation `N` of `M`, `0 ⟶ N ⟶ M ⟶ M / N ⟶ 0` is short exact. -/
theorem shortExact_quotient (N : QuiverSubrep M) :
    (ShortComplex.mk N.ι N.mkQ N.ι_comp_mkQ).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun a ↦ ?_
  have hex : (ShortComplex.mk (N.ι.app a) (N.mkQ.app a)
      (by simp [← NatTrans.comp_app, N.ι_comp_mkQ])).Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; change Q at a
    refine Submodule.ext fun y ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hι : (N.ι.app a).hom z = z.val := N.ι_app_apply a z
      exact (SetLike.ext_iff.mp (N.toSubmodule a).ker_mkQ.symm y).mp (hz ▸ hι.symm ▸ z.property)
    · have hy' := (SetLike.ext_iff.mp (N.toSubmodule a).ker_mkQ y).mp hy
      have hι : (N.ι.app a).hom ⟨y, hy'⟩ = y := N.ι_app_apply a ⟨y, hy'⟩
      exact ⟨⟨y, hy'⟩, hι⟩
  exact ShortComplex.ShortExact.mk' hex
    (inferInstanceAs (Mono (N.ι.app a))) (inferInstanceAs (Epi (N.mkQ.app a)))

/-- Subrepresentations of pointwise finite-dimensional representations are finite-dimensional. -/
theorem isFinDim_toQuiverRep (hM : IsFinDim k Q M) (N : QuiverSubrep M) :
    IsFinDim k Q N.toQuiverRep := hM.of_mono N.ι

/-- Quotients of pointwise finite-dimensional representations are finite-dimensional. -/
theorem isFinDim_quotientRep (hM : IsFinDim k Q M) (N : QuiverSubrep M) :
    IsFinDim k Q N.quotientRep := hM.of_epi N.mkQ

/-- Vertexwise dimension additivity `dim M_v = dim N_v + dim (M / N)_v` when `M_v` is
finite-dimensional over `k`. -/
theorem dimVector_eq_add_quotientRep (N : QuiverSubrep M) (v : Q)
    [hv : FiniteDimensional k (M.obj ((Paths.of Q).obj v))] :
    dimVector M v = dimVector N.toQuiverRep v + dimVector N.quotientRep v := by
  let : FiniteDimensional k (M.obj v) := hv
  rw [dimVector_apply, dimVector_apply, dimVector_apply, Paths.of_obj, add_comm]
  exact ((N.toSubmodule v).finrank_quotient_add_finrank).symm

/-- Order-preserving preimage of subrepresentations along a morphism `f : M ⟶ M'`. -/
def comap {M' : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ M') : QuiverSubrep M' →o QuiverSubrep M where
  toFun N' :=
    { toSubmodule a := (N'.toSubmodule a).comap (f.app a).hom
      map_mem {a b} p {x} hx := by
        change (f.app b).hom ((M.map p).hom x) ∈ N'.toSubmodule b
        have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality p)) x
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hnat
        have hmem : M'.map p ((f.app a).hom x) ∈ N'.toSubmodule b := N'.map_mem p hx
        exact hnat.trans rfl ▸ hmem }
  monotone' _ _ h a := Submodule.comap_mono (h a)

/-- Definitional unfolding of `(comap f N').toSubmodule`. -/
theorem comap_def {M' : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ M') (N' : QuiverSubrep M') :
    (comap f N').toSubmodule = fun a ↦ (N'.toSubmodule a).comap (f.app a).hom := (rfl)

/-- Vertex submodule of `comap f N'` at vertex `a : Q`. -/
@[simp, grind =] theorem toSubmodule_comap {M' : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ M')
    (N' : QuiverSubrep M') (a : Q) :
    (comap f N').toSubmodule a = (N'.toSubmodule a).comap (f.app a).hom := (rfl)

/-- Preimage along the identity morphism fixes every subrepresentation. -/
@[simp] theorem comap_id (N : QuiverSubrep M) : comap (𝟙 M) N = N :=
  ext fun a ↦ Submodule.comap_id (N.toSubmodule a)

/-- Preimage of subrepresentations is contravariant with respect to composition of morphisms. -/
theorem comap_comp {M' M'' : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ M') (g : M' ⟶ M'')
    (N'' : QuiverSubrep M'') : comap (f ≫ g) N'' = comap f (comap g N'') := ext fun _ ↦ rfl

/-- Pushforward `map f` and preimage `comap f` form a Galois connection on subrepresentations. -/
theorem gc_map_comap {M' : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ M') :
    GaloisConnection (map f) (comap f) := fun _ _ ↦
  ⟨fun h a ↦ Submodule.map_le_iff_le_comap.mp (h a),
    fun h a ↦ Submodule.map_le_iff_le_comap.mpr (h a)⟩
end QuotientRep
end QuiverSubrep

namespace QuiverRep
section KerImAndFirstIso
variable {M M' : QuiverRep.{u, v, w, t} k Q}
/-- The kernel subrepresentation `ker(f) = f⁻¹(⊥)` of `f : M ⟶ M'`. -/
def kerSubrep (f : M ⟶ M') : QuiverSubrep M := QuiverSubrep.comap f ⊥

/-- Definitional unfolding of `kerSubrep f`. -/
theorem kerSubrep_def (f : M ⟶ M') : kerSubrep f = QuiverSubrep.comap f ⊥ := (rfl)

/-- Vertex submodule of `kerSubrep f` at vertex `a : Q`. -/
@[simp, grind =] theorem toSubmodule_kerSubrep (f : M ⟶ M') (a : Q) :
    (kerSubrep f).toSubmodule a = LinearMap.ker (f.app a).hom := Submodule.comap_bot (f.app a).hom

/-- The image subrepresentation `im(f) = f(⊤)` of `f : M ⟶ M'`. -/
def imSubrep (f : M ⟶ M') : QuiverSubrep M' := QuiverSubrep.map f ⊤

/-- Definitional unfolding of `imSubrep f`. -/
theorem imSubrep_def (f : M ⟶ M') : imSubrep f = QuiverSubrep.map f ⊤ := (rfl)

/-- Vertex submodule of `imSubrep f` at vertex `a : Q`. -/
@[simp, grind =] theorem toSubmodule_imSubrep (f : M ⟶ M') (a : Q) :
    (imSubrep f).toSubmodule a = LinearMap.range (f.app a).hom := Submodule.map_top (f.app a).hom

/-- A subrepresentation `N` lies in `kerSubrep f` if and only if `N.ι ≫ f = 0`. -/
theorem le_kerSubrep_iff_comp_eq_zero (N : QuiverSubrep M) (f : M ⟶ M') :
    N ≤ kerSubrep f ↔ N.ι ≫ f = 0 := by
  refine ⟨fun h ↦ NatTrans.ext (funext fun a ↦ ?_), fun h a x hx ↦ ?_⟩
  · change Q at a; refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    let x' : N.toSubmodule a := x
    have hι : (N.ι.app a).hom x' = x'.val := N.ι_app_apply a x'
    have hker : x'.val ∈ LinearMap.ker (f.app a).hom := by
      rw [← toSubmodule_kerSubrep]; exact h a x'.property
    exact (congrArg (f.app a).hom hι).trans hker
  · rw [toSubmodule_kerSubrep, LinearMap.mem_ker]
    have hι : (N.ι.app a).hom ⟨x, hx⟩ = x := N.ι_app_apply a ⟨x, hx⟩
    exact (congrArg (f.app a).hom hι).symm.trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congr_app h a)) (⟨x, hx⟩ : N.toSubmodule a))

/-- A morphism `f : M ⟶ M'` is a monomorphism if and only if `kerSubrep f = ⊥`. -/
@[simp, grind =] theorem mono_iff_kerSubrep_eq_bot (f : M ⟶ M') : Mono f ↔ kerSubrep f = ⊥ := by
  refine ⟨fun _ ↦ QuiverSubrep.ext fun a ↦ ?_, fun h ↦ ?_⟩
  · rw [toSubmodule_kerSubrep, QuiverSubrep.toSubmodule_bot, LinearMap.ker_eq_bot]
    exact (ModuleCat.mono_iff_injective (f.app ((Paths.of Q).obj a))).mp inferInstance
  · have : ∀ a : Paths Q, Mono (f.app a) := fun a ↦ by
      change Q at a; refine (ModuleCat.mono_iff_injective _).mpr ?_
      rw [← LinearMap.ker_eq_bot, ← toSubmodule_kerSubrep, h, QuiverSubrep.toSubmodule_bot]
    exact NatTrans.mono_of_mono_app f

/-- A morphism `f : M ⟶ M'` is an epimorphism if and only if `imSubrep f = ⊤`. -/
@[simp, grind =] theorem epi_iff_imSubrep_eq_top (f : M ⟶ M') : Epi f ↔ imSubrep f = ⊤ := by
  refine ⟨fun _ ↦ QuiverSubrep.ext fun a ↦ ?_, fun h ↦ ?_⟩
  · rw [toSubmodule_imSubrep, QuiverSubrep.toSubmodule_top, LinearMap.range_eq_top]
    exact (ModuleCat.epi_iff_surjective (f.app ((Paths.of Q).obj a))).mp inferInstance
  · have : ∀ a : Paths Q, Epi (f.app a) := fun a ↦ by
      change Q at a; refine (ModuleCat.epi_iff_surjective _).mpr ?_
      rw [← LinearMap.range_eq_top, ← toSubmodule_imSubrep, h, QuiverSubrep.toSubmodule_top]
    exact NatTrans.epi_of_epi_app f

private noncomputable def quotientKerEquivImVertex (f : M ⟶ M') (a : Q) :
    (M.obj a ⧸ (kerSubrep f).toSubmodule a) ≃ₗ[k] (imSubrep f).toSubmodule a :=
  (Submodule.quotEquivOfEq _ _ (toSubmodule_kerSubrep f a)).trans
    ((f.app a).hom.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (toSubmodule_imSubrep f a).symm))

/-- **First Isomorphism Theorem**: canonical isomorphism `M / ker(f) ≅ im(f)` for `f : M ⟶ M'`. -/
noncomputable def quotientKerIsoIm (f : M ⟶ M') :
    (kerSubrep f).quotientRep ≅ (imSubrep f).toQuiverRep :=
  NatIso.ofComponents (fun a ↦ (quotientKerEquivImVertex f a).toModuleIso) fun {a b} p ↦ by
    change Q at a b
    refine ModuleCat.hom_ext (((kerSubrep f).toSubmodule a).quot_hom_ext _ _
      fun x ↦ Subtype.ext ?_)
    have hq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((kerSubrep f).mkQ.naturality p)) x
    have hf := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality p)) x
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hq hf
    have him : (((imSubrep f).toQuiverRep.map p).hom ⟨(f.app a).hom x, ⟨x, trivial, rfl⟩⟩).val =
        (M'.map p).hom ((f.app a).hom x) :=
      (imSubrep f).coe_toQuiverRep_map_apply p ⟨(f.app a).hom x, ⟨x, trivial, rfl⟩⟩
    exact (congrArg (fun z ↦ ((quotientKerEquivImVertex f b) z).val) hq.symm).trans
      (hf.trans him.symm)

/-- Canonical factorization `π_{ker f} ≫ (quotientKerIsoIm f).hom ≫ ι_{im f} = f`. -/
@[reassoc (attr := simp)] theorem mkQ_quotientKerIsoIm_hom_ι (f : M ⟶ M') :
    (kerSubrep f).mkQ ≫ (quotientKerIsoIm f).hom ≫ (imSubrep f).ι = f := by
  refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have hι : ((imSubrep f).ι.app a).hom ((quotientKerEquivImVertex f a) (Submodule.Quotient.mk x)) =
      (f.app a).hom x :=
    (imSubrep f).ι_app_apply a ((quotientKerEquivImVertex f a) (Submodule.Quotient.mk x))
  exact hι

/-- Vertex linear map of `(quotientKerIsoIm f).hom` at vertex `a`. -/
theorem quotientKerIsoIm_hom_app (f : M ⟶ M') (a : Q) :
    (quotientKerIsoIm f).hom.app ((Paths.of Q).obj a) = ModuleCat.ofHom
      ((Submodule.quotEquivOfEq _ _ (toSubmodule_kerSubrep f a)).trans
        ((f.app a).hom.quotKerEquivRange.trans
          (LinearEquiv.ofEq _ _ (toSubmodule_imSubrep f a).symm))).toLinearMap := (rfl)

/-- Vertex linear map of `(quotientKerIsoIm f).inv` at vertex `a`. -/
theorem quotientKerIsoIm_inv_app (f : M ⟶ M') (a : Q) :
    (quotientKerIsoIm f).inv.app ((Paths.of Q).obj a) = ModuleCat.ofHom
      ((Submodule.quotEquivOfEq _ _ (toSubmodule_kerSubrep f a)).trans
        ((f.app a).hom.quotKerEquivRange.trans
          (LinearEquiv.ofEq _ _ (toSubmodule_imSubrep f a).symm))).symm.toLinearMap := (rfl)

/-- Vertexwise action of `(quotientKerIsoIm f).hom` on a coset `[x]`. -/
theorem quotientKerIsoIm_hom_app_apply (f : M ⟶ M') (a : Q)
    (x : M.obj ((Paths.of Q).obj a)) :
    ((quotientKerIsoIm f).hom.app ((Paths.of Q).obj a)).hom (Submodule.Quotient.mk x) =
      ⟨(f.app ((Paths.of Q).obj a)).hom x,
        (toSubmodule_imSubrep f a).ge (LinearMap.mem_range_self _ x)⟩ := (rfl)

/-- Vertexwise action of `(quotientKerIsoIm f).inv` on an image element `f_a(x)`. -/
theorem quotientKerIsoIm_inv_app_apply (f : M ⟶ M') (a : Q)
    (x : M.obj ((Paths.of Q).obj a)) :
    ((quotientKerIsoIm f).inv.app ((Paths.of Q).obj a)).hom
        ⟨(f.app ((Paths.of Q).obj a)).hom x,
          (toSubmodule_imSubrep f a).ge (LinearMap.mem_range_self _ x)⟩ =
      Submodule.Quotient.mk x :=
  (quotientKerEquivImVertex f a).symm_apply_apply (Submodule.Quotient.mk x)
end KerImAndFirstIso
end QuiverRep

namespace QuiverSubrep
section UniversalAndIsomorphismTheorems
variable {M M' : QuiverRep.{u, v, w, t} k Q}
/-- The kernel subrepresentation of `N.mkQ` is `N`. -/
@[simp, grind =] theorem kerSubrep_mkQ (N : QuiverSubrep M) : QuiverRep.kerSubrep N.mkQ = N :=
  ext fun a ↦ (QuiverRep.toSubmodule_kerSubrep N.mkQ a).trans (N.toSubmodule a).ker_mkQ

/-- Universal descent morphism `M / N ⟶ M'` induced by `f : M ⟶ M'` when `N ≤ kerSubrep f`. -/
def descQ (N : QuiverSubrep M) (f : M ⟶ M') (h : N ≤ QuiverRep.kerSubrep f) :
    N.quotientRep ⟶ M' :=
  let hker : ∀ a : Q, N.toSubmodule a ≤ LinearMap.ker (f.app a).hom :=
    fun a ↦ (h a).trans_eq (QuiverRep.toSubmodule_kerSubrep f a)
  { app a := ModuleCat.ofHom ((N.toSubmodule a).liftQ (f.app a).hom (hker a))
    naturality {a b} p := by
      change Q at a b; refine ModuleCat.hom_ext ((N.toSubmodule a).quot_hom_ext _ _ fun x ↦ ?_)
      have hq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (N.mkQ.naturality p)) x
      have hf := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality p)) x
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hq hf
      exact (congrArg ((N.toSubmodule b).liftQ (f.app b).hom (hker b)) hq.symm).trans hf }

/-- Definitional unfolding of `(N.descQ f h).app`. -/
theorem descQ_def (N : QuiverSubrep M) (f : M ⟶ M') (h : N ≤ QuiverRep.kerSubrep f) :
    (N.descQ f h).app = fun a : Paths Q ↦ ModuleCat.ofHom
      ((N.toSubmodule a).liftQ (f.app a).hom
        ((h a).trans_eq (QuiverRep.toSubmodule_kerSubrep f a))) := (rfl)

/-- Component of `N.descQ f h` at vertex `a : Q`. -/
@[simp] theorem descQ_app (N : QuiverSubrep M) (f : M ⟶ M') (h : N ≤ QuiverRep.kerSubrep f)
    (a : Q) : (N.descQ f h).app ((Paths.of Q).obj a) = ModuleCat.ofHom
      ((N.toSubmodule a).liftQ (f.app a).hom
        ((h a).trans_eq (QuiverRep.toSubmodule_kerSubrep f a))) := (rfl)

/-- Universal factorization `N.mkQ ≫ N.descQ f h = f`. -/
@[reassoc (attr := simp)] theorem mkQ_comp_descQ (N : QuiverSubrep M) (f : M ⟶ M')
    (h : N ≤ QuiverRep.kerSubrep f) : N.mkQ ≫ N.descQ f h = f := by
  refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Uniqueness of the universal quotient factorization through `N.mkQ`. -/
theorem descQ_unique {N : QuiverSubrep M} {f : M ⟶ M'} (h : N ≤ QuiverRep.kerSubrep f)
    {g : N.quotientRep ⟶ M'} (hg : N.mkQ ≫ g = f) : g = N.descQ f h :=
  (cancel_epi N.mkQ).mp (hg.trans (N.mkQ_comp_descQ f h).symm)
end UniversalAndIsomorphismTheorems
end QuiverSubrep

namespace QuiverRep
section FirstIsoDescent
variable {M M' : QuiverRep.{u, v, w, t} k Q}
/-- The forward First Isomorphism Theorem morphism followed by `(imSubrep f).ι` equals the
universal descent `(kerSubrep f).descQ f le_rfl`. -/
@[reassoc] theorem quotientKerIsoIm_hom_comp_ι (f : M ⟶ M') :
    (quotientKerIsoIm f).hom ≫ (imSubrep f).ι = (kerSubrep f).descQ f le_rfl :=
  QuiverSubrep.descQ_unique le_rfl (mkQ_quotientKerIsoIm_hom_ι f)

/-- Composing `(quotientKerIsoIm f).inv` with the universal descent `(kerSubrep f).descQ f le_rfl`
recovers the image inclusion `(imSubrep f).ι`. -/
@[reassoc (attr := simp)] theorem quotientKerIsoIm_inv_comp_descQ (f : M ⟶ M') :
    (quotientKerIsoIm f).inv ≫ (kerSubrep f).descQ f le_rfl = (imSubrep f).ι := by
  rw [← quotientKerIsoIm_hom_comp_ι, Iso.inv_hom_id_assoc]
end FirstIsoDescent
end QuiverRep

namespace QuiverSubrep
section UniversalAndIsomorphismTheorems
variable {M : QuiverRep.{u, v, w, t} k Q}
/-- Preimage of pushforward along `N.mkQ` recovers any subrepresentation `K` containing `N`. -/
@[simp] theorem comap_mkQ_map_mkQ_of_le {N K : QuiverSubrep M} (h : N ≤ K) :
    comap N.mkQ (map N.mkQ K) = K := ext fun a ↦ by
  change ((K.toSubmodule a).map (N.toSubmodule a).mkQ).comap (N.toSubmodule a).mkQ = K.toSubmodule a
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_of_le_left (h a)]

/-- Pushforward of preimage along `N.mkQ` recovers every subrepresentation of `M / N`. -/
@[simp] theorem map_mkQ_comap_mkQ (N : QuiverSubrep M) (L : QuiverSubrep N.quotientRep) :
    map N.mkQ (comap N.mkQ L) = L :=
  ext fun a ↦ Submodule.map_comap_eq_of_surjective
    (Submodule.mkQ_surjective (N.toSubmodule a)) (L.toSubmodule a)

/-- **Correspondence Theorem**: order isomorphism
`{K : QuiverSubrep M // N ≤ K} ≃o QuiverSubrep (M / N)`. -/
def quotientOrderIso (N : QuiverSubrep M) :
    {K : QuiverSubrep M // N ≤ K} ≃o QuiverSubrep N.quotientRep where
  toFun K := map N.mkQ K.val
  invFun L := ⟨comap N.mkQ L, (kerSubrep_mkQ N).symm.le.trans ((comap N.mkQ).monotone bot_le)⟩
  left_inv K := Subtype.ext (comap_mkQ_map_mkQ_of_le K.property)
  right_inv L := map_mkQ_comap_mkQ N L
  map_rel_iff' {K₁ K₂} := ⟨fun h ↦ by
      have hc : comap N.mkQ (map N.mkQ K₁.val) ≤ comap N.mkQ (map N.mkQ K₂.val) :=
        (comap N.mkQ).monotone h
      rwa [comap_mkQ_map_mkQ_of_le K₁.property, comap_mkQ_map_mkQ_of_le K₂.property] at hc,
    fun h ↦ (map N.mkQ).monotone h⟩

/-- Forward evaluation of `N.quotientOrderIso` pushes subrepresentations forward along `N.mkQ`. -/
@[simp] theorem quotientOrderIso_apply (N : QuiverSubrep M) (K : {K : QuiverSubrep M // N ≤ K}) :
    N.quotientOrderIso K = map N.mkQ K.val := (rfl)

/-- Underlying subrepresentation of `N.quotientOrderIso.symm L` is `comap N.mkQ L`. -/
@[simp] theorem coe_quotientOrderIso_symm_apply (N : QuiverSubrep M)
    (L : QuiverSubrep N.quotientRep) :
    ((N.quotientOrderIso.symm L : {K : QuiverSubrep M // N ≤ K}) : QuiverSubrep M) =
      comap N.mkQ L := (rfl)

/-- Canonical inclusion morphism `N₁.toQuiverRep ⟶ N₂.toQuiverRep` for `N₁ ≤ N₂`. -/
def inclusionOfLE {N₁ N₂ : QuiverSubrep M} (h : N₁ ≤ N₂) : N₁.toQuiverRep ⟶ N₂.toQuiverRep where
  app a := ModuleCat.ofHom (Submodule.inclusion (h a))
  naturality {a b} p := by
    change Q at a b; refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
    have h₁ : ((N₁.toQuiverRep.map p).hom x).val = (M.map p).hom x.val :=
      N₁.coe_toQuiverRep_map_apply p x
    have h₂ : ((N₂.toQuiverRep.map p).hom ⟨x.val, h a x.property⟩).val = (M.map p).hom x.val :=
      N₂.coe_toQuiverRep_map_apply p ⟨x.val, h a x.property⟩
    exact h₁.trans h₂.symm

/-- Vertexwise action of `inclusionOfLE h` on an element `x` of `N₁.toSubmodule a`. -/
@[simp] theorem inclusionOfLE_app_apply {N₁ N₂ : QuiverSubrep M} (h : N₁ ≤ N₂) (a : Q)
    (x : N₁.toSubmodule a) :
    ((inclusionOfLE h).app ((Paths.of Q).obj a)).hom x = ⟨x.val, h a x.property⟩ := (rfl)

/-- Compatibility of `inclusionOfLE h` with the canonical inclusions into `M`. -/
@[reassoc (attr := simp)] theorem inclusionOfLE_comp_ι {N₁ N₂ : QuiverSubrep M} (h : N₁ ≤ N₂) :
    inclusionOfLE h ≫ N₂.ι = N₁.ι := by
  refine NatTrans.ext (funext fun a ↦ ?_); change Q at a
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  have h₂ : (N₂.ι.app a).hom ⟨x.val, h a x.property⟩ = x.val :=
      N₂.ι_app_apply a ⟨x.val, h a x.property⟩
  have h₁ : (N₁.ι.app a).hom x = x.val := N₁.ι_app_apply a x
  exact h₂.trans h₁.symm

/-- The canonical inclusion `inclusionOfLE h` is a monomorphism. -/
instance mono_inclusionOfLE {N₁ N₂ : QuiverSubrep M} (h : N₁ ≤ N₂) : Mono (inclusionOfLE h) :=
  mono_of_mono_fac (inclusionOfLE_comp_ι h)

private theorem kerSubrep_inclusionOfLE_comp_mkQ (N₁ N₂ : QuiverSubrep M) :
    QuiverRep.kerSubrep (inclusionOfLE (le_sup_left : N₁ ≤ N₁ ⊔ N₂) ≫
      (comap (N₁ ⊔ N₂).ι N₂).mkQ) = comap N₁.ι (N₁ ⊓ N₂) :=
  ext fun a ↦ Submodule.ext fun x ↦ by
    let j := inclusionOfLE (le_sup_left : N₁ ≤ N₁ ⊔ N₂)
    let K₂ := comap (N₁ ⊔ N₂).ι N₂
    have hj : ((N₁ ⊔ N₂).ι.app a).hom ((j.app a).hom x) = (N₁.ι.app a).hom x :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congr_app (inclusionOfLE_comp_ι (le_sup_left : N₁ ≤ N₁ ⊔ N₂)) a)) x
    have hmem1 : (N₁.ι.app a).hom x ∈ N₁.toSubmodule a := by
      have hι : (N₁.ι.app a).hom x = x.val := N₁.ι_app_apply a x; exact hι ▸ x.property
    have hgk : x ∈ (QuiverRep.kerSubrep (j ≫ K₂.mkQ)).toSubmodule a ↔
        (j.app a).hom x ∈ K₂.toSubmodule a :=
      (SetLike.ext_iff.mp (QuiverRep.toSubmodule_kerSubrep (j ≫ K₂.mkQ) a) x).trans
        (Submodule.Quotient.mk_eq_zero (K₂.toSubmodule a))
    exact ⟨fun hx ↦ ⟨hmem1, hj ▸ hgk.mp hx⟩, fun hx ↦ hgk.mpr (by
      change ((N₁ ⊔ N₂).ι.app a).hom ((j.app a).hom x) ∈ N₂.toSubmodule a; rw [hj]; exact hx.2)⟩

/-- **Second Isomorphism Theorem**: canonical isomorphism
`N₁ / ι_{N₁}⁻¹(N₁ ⊓ N₂) ≅ (N₁ ⊔ N₂) / ι_{N₁ ⊔ N₂}⁻¹(N₂)`. -/
noncomputable def secondIso (N₁ N₂ : QuiverSubrep M) :
    (comap N₁.ι (N₁ ⊓ N₂)).quotientRep ≅ (comap (N₁ ⊔ N₂).ι N₂).quotientRep := by
  let j : N₁.toQuiverRep ⟶ (N₁ ⊔ N₂).toQuiverRep := inclusionOfLE le_sup_left
  let K₁ : QuiverSubrep N₁.toQuiverRep := comap N₁.ι (N₁ ⊓ N₂)
  let K₂ : QuiverSubrep (N₁ ⊔ N₂).toQuiverRep := comap (N₁ ⊔ N₂).ι N₂
  let g : N₁.toQuiverRep ⟶ K₂.quotientRep := j ≫ K₂.mkQ
  have hker : QuiverRep.kerSubrep g = K₁ := kerSubrep_inclusionOfLE_comp_mkQ N₁ N₂
  let u : K₁.quotientRep ⟶ K₂.quotientRep := K₁.descQ g hker.symm.le
  have : IsIso u := QuiverRep.isIso_of_bijective u fun a ↦ by
    refine ⟨fun q₁ q₂ ↦ ?_, fun q ↦ ?_⟩
    · refine Submodule.Quotient.induction_on (K₁.toSubmodule a) q₁ fun x₁ ↦
        Submodule.Quotient.induction_on (K₁.toSubmodule a) q₂ fun x₂ hq' ↦ ?_
      let x₁' : N₁.toSubmodule a := x₁; let x₂' : N₁.toSubmodule a := x₂
      have hg0 : (g.app ((Paths.of Q).obj a)).hom (x₁' - x₂') = 0 :=
        (map_sub (g.app ((Paths.of Q).obj a)).hom x₁' x₂').trans (sub_eq_zero.mpr hq')
      have hmem : x₁' - x₂' ∈ K₁.toSubmodule a :=
        hker ▸ (SetLike.ext_iff.mp (QuiverRep.toSubmodule_kerSubrep g a) (x₁' - x₂')).mpr hg0
      exact (Submodule.Quotient.eq (K₁.toSubmodule a)).mpr hmem
    · refine Submodule.Quotient.induction_on (K₂.toSubmodule a) q fun z ↦ ?_
      let z' : (N₁ ⊔ N₂).toSubmodule a := z
      obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp z'.property
      let x₁ : N₁.toSubmodule a := ⟨y₁, hy₁⟩
      refine ⟨Submodule.Quotient.mk x₁, (Submodule.Quotient.eq (K₂.toSubmodule a)).mpr ?_⟩
      let jx₁ : (N₁ ⊔ N₂).toSubmodule a := (j.app ((Paths.of Q).obj a)).hom x₁
      change ((N₁ ⊔ N₂).ι.app a).hom (jx₁ - z') ∈ N₂.toSubmodule a
      have hjx : jx₁.val = y₁ := rfl
      have hjsub : ((N₁ ⊔ N₂).ι.app a).hom (jx₁ - z') = y₁ - z'.val := by
        have hι : ((N₁ ⊔ N₂).ι.app a).hom (jx₁ - z') = (jx₁ - z').val :=
          (N₁ ⊔ N₂).ι_app_apply a (jx₁ - z')
        rw [hι, Submodule.coe_sub, hjx]
      rw [hjsub, ← hy, sub_add_cancel_left]; exact neg_mem hy₂
  exact asIso u

/-- Compatibility of `(secondIso N₁ N₂).hom` with the quotient projections. -/
@[reassoc (attr := simp)] theorem mkQ_secondIso_hom (N₁ N₂ : QuiverSubrep M) :
    (comap N₁.ι (N₁ ⊓ N₂)).mkQ ≫ (secondIso N₁ N₂).hom =
      inclusionOfLE le_sup_left ≫ (comap (N₁ ⊔ N₂).ι N₂).mkQ :=
  mkQ_comp_descQ (comap N₁.ι (N₁ ⊓ N₂))
    (inclusionOfLE le_sup_left ≫ (comap (N₁ ⊔ N₂).ι N₂).mkQ)
    (kerSubrep_inclusionOfLE_comp_mkQ N₁ N₂).symm.le

/-- Compatibility of `(secondIso N₁ N₂).inv` with the inclusion and quotient projections. -/
@[reassoc (attr := simp)] theorem inclusionOfLE_mkQ_secondIso_inv (N₁ N₂ : QuiverSubrep M) :
    inclusionOfLE le_sup_left ≫ (comap (N₁ ⊔ N₂).ι N₂).mkQ ≫ (secondIso N₁ N₂).inv =
      (comap N₁.ι (N₁ ⊓ N₂)).mkQ := by
  rw [← Category.assoc, ← mkQ_secondIso_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Vertexwise action of `(secondIso N₁ N₂).hom` on a coset `[x]` with `x ∈ N₁`. -/
theorem secondIso_hom_app_mk (N₁ N₂ : QuiverSubrep M) (a : Q)
    (x : N₁.toSubmodule a) :
    ((secondIso N₁ N₂).hom.app ((Paths.of Q).obj a)).hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.val, Submodule.mem_sup_left x.property⟩ :=
  LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (congr_app (mkQ_secondIso_hom N₁ N₂) ((Paths.of Q).obj a))) x

/-- Explicit vertexwise action of `(secondIso N₁ N₂).inv` on every coset `[y₁ + y₂]` in
`(N₁ ⊔ N₂) / ι_{N₁ ⊔ N₂}⁻¹(N₂)` with `y₁ ∈ N₁` and `y₂ ∈ N₂`. -/
theorem secondIso_inv_app_mk_add (N₁ N₂ : QuiverSubrep M) (a : Q)
    {y₁ y₂ : M.obj ((Paths.of Q).obj a)}
    (hy₁ : y₁ ∈ N₁.toSubmodule a) (hy₂ : y₂ ∈ N₂.toSubmodule a) :
    ((secondIso N₁ N₂).inv.app ((Paths.of Q).obj a)).hom
        (Submodule.Quotient.mk ⟨y₁ + y₂, Submodule.add_mem_sup hy₁ hy₂⟩) =
      Submodule.Quotient.mk ⟨y₁, hy₁⟩ := by
  let K₂ := comap (N₁ ⊔ N₂).ι N₂
  have hq : (Submodule.Quotient.mk ⟨y₁ + y₂, Submodule.add_mem_sup hy₁ hy₂⟩ :
        (N₁ ⊔ N₂).toSubmodule a ⧸ K₂.toSubmodule a) =
      Submodule.Quotient.mk ⟨y₁, Submodule.mem_sup_left hy₁⟩ := by
    refine (Submodule.Quotient.eq (K₂.toSubmodule a)).mpr ?_
    change ((N₁ ⊔ N₂).ι.app a).hom
      (⟨y₁ + y₂, Submodule.add_mem_sup hy₁ hy₂⟩ - ⟨y₁, Submodule.mem_sup_left hy₁⟩) ∈
        N₂.toSubmodule a
    have hι : ((N₁ ⊔ N₂).ι.app a).hom
        (⟨y₁ + y₂, Submodule.add_mem_sup hy₁ hy₂⟩ - ⟨y₁, Submodule.mem_sup_left hy₁⟩) =
          (y₁ + y₂) - y₁ :=
      (N₁ ⊔ N₂).ι_app_apply a _
    rw [hι, add_sub_cancel_left]
    exact hy₂
  have hinv := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (congr_app (inclusionOfLE_mkQ_secondIso_inv N₁ N₂) ((Paths.of Q).obj a)))
    (⟨y₁, hy₁⟩ : N₁.toSubmodule a)
  exact (congrArg ((secondIso N₁ N₂).inv.app ((Paths.of Q).obj a)).hom hq).trans hinv

/-- **Third Isomorphism Theorem**: canonical isomorphism `(M / N) / π_N(K) ≅ M / K` for
`N ≤ K` in `QuiverSubrep M`. -/
def thirdIso {N K : QuiverSubrep M} (h : N ≤ K) :
    (map N.mkQ K).quotientRep ≅ K.quotientRep :=
  let q : N.quotientRep ⟶ K.quotientRep := N.descQ K.mkQ (h.trans_eq (kerSubrep_mkQ K).symm)
  have hle₁ : map N.mkQ K ≤ QuiverRep.kerSubrep q := fun a _ ⟨x, hx, hy⟩ ↦ by
    rw [QuiverRep.toSubmodule_kerSubrep, LinearMap.mem_ker, ← hy]
    exact (Submodule.Quotient.mk_eq_zero (K.toSubmodule a)).mpr hx
  have hle₂ : K ≤ QuiverRep.kerSubrep (N.mkQ ≫ (map N.mkQ K).mkQ) := fun a x hx ↦ by
    rw [QuiverRep.toSubmodule_kerSubrep, LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero ((map N.mkQ K).toSubmodule a)).mpr ⟨x, hx, rfl⟩
  { hom := (map N.mkQ K).descQ q hle₁
    inv := K.descQ (N.mkQ ≫ (map N.mkQ K).mkQ) hle₂
    hom_inv_id := (cancel_epi (map N.mkQ K).mkQ).mp <| (cancel_epi N.mkQ).mp <| by simp [q]
    inv_hom_id := (cancel_epi K.mkQ).mp <| by simp [q] }

/-- Compatibility of `(thirdIso h).hom` with the quotient projection from `M / N`. -/
@[reassoc (attr := simp)] theorem mkQ_thirdIso_hom {N K : QuiverSubrep M} (h : N ≤ K) :
    (map N.mkQ K).mkQ ≫ (thirdIso h).hom =
      N.descQ K.mkQ (h.trans_eq (kerSubrep_mkQ K).symm) := by
  dsimp only [thirdIso]; exact mkQ_comp_descQ _ _ _

/-- Compatibility of `(thirdIso h).inv` with the quotient projections from `M`. -/
@[reassoc (attr := simp)] theorem mkQ_thirdIso_inv {N K : QuiverSubrep M} (h : N ≤ K) :
    K.mkQ ≫ (thirdIso h).inv = N.mkQ ≫ (map N.mkQ K).mkQ := by
  dsimp only [thirdIso]; exact mkQ_comp_descQ _ _ _
end UniversalAndIsomorphismTheorems
end QuiverSubrep
end QuotientsAndIsomorphismTheorems

/-! ### 3. Authentic `[Nontrivial]` Witnesses over `ℚ` -/

section Witnesses
/-- Authentic `[Nontrivial]` witnesses over `ℚ` on `Quiver.Kronecker (Fin 2)` exhibiting a
morphism `f : M ⟶ M'` between nontrivial representations with proper nonzero `kerSubrep f`
(`⊥ < kerSubrep f`, `kerSubrep f < ⊤`, `¬ Mono f`, `Epi f`) and nontrivial quotient vertex space,
alongside a monomorphism `g` that is not an epimorphism (`kerSubrep g = ⊥`, `⊥ < imSubrep g < ⊤`).
-/
theorem exists_kronecker_rat_quotient_witnesses :
    Nontrivial (Quiver.Kronecker (Fin 2)) ∧
      ∃ (M M' L : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2)))
        (f : M ⟶ M') (g : L ⟶ M),
        Nontrivial (M.obj ((Paths.of (Quiver.Kronecker (Fin 2))).obj .src)) ∧
        Nontrivial (M'.obj ((Paths.of (Quiver.Kronecker (Fin 2))).obj .src)) ∧
        ⊥ < QuiverRep.kerSubrep f ∧ QuiverRep.kerSubrep f < ⊤ ∧
        ¬ Mono f ∧ Epi f ∧ Mono g ∧ ¬ Epi g ∧
        ⊥ < QuiverRep.imSubrep g ∧ QuiverRep.imSubrep g < ⊤ := by
  let f1 : Fin 2 → ℚ := fun _ ↦ 1
  let M : QuiverRep.{0, 0, 0, 0} ℚ (Quiver.Kronecker (Fin 2)) := kroneckerOneOneRep ℚ f1
  let N : QuiverSubrep M := kroneckerSinkSubrep ℚ f1
  have hntM : Nontrivial (M.obj ((Paths.of (Quiver.Kronecker (Fin 2))).obj .src)) :=
    inferInstanceAs (Nontrivial ℚ)
  have hntQ : Nontrivial (N.quotientRep.obj ((Paths.of (Quiver.Kronecker (Fin 2))).obj .src)) := by
    let x1 : M.obj ((Paths.of (Quiver.Kronecker (Fin 2))).obj .src) := (1 : ℚ)
    refine ⟨⟨0, Submodule.Quotient.mk (p := N.toSubmodule .src) x1, fun h0 ↦
      (one_ne_zero : (1 : ℚ) ≠ 0) ?_⟩⟩
    exact (Submodule.mem_bot ℚ).mp
      (kroneckerSinkSubrep_toSubmodule_src f1 ▸
        (Submodule.Quotient.mk_eq_zero (N.toSubmodule .src)).mp h0.symm)
  have hbot : ⊥ < QuiverRep.kerSubrep N.mkQ := by
    rw [QuiverSubrep.kerSubrep_mkQ]; exact bot_lt_kroneckerSinkSubrep f1
  have htop : QuiverRep.kerSubrep N.mkQ < ⊤ := by
    rw [QuiverSubrep.kerSubrep_mkQ]; exact kroneckerSinkSubrep_lt_top f1
  have him : QuiverRep.imSubrep N.ι = N := QuiverSubrep.ext fun a ↦ Submodule.ext fun x ↦ by
    rw [QuiverRep.toSubmodule_imSubrep, LinearMap.mem_range]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hx⟩, N.ι_app_apply a ⟨x, hx⟩⟩⟩
    have hι : (N.ι.app a).hom y = y.val := N.ι_app_apply a y; exact hy ▸ hι ▸ y.property
  refine ⟨⟨⟨.src, .tgt, Quiver.Kronecker.src_ne_tgt⟩⟩, M, N.quotientRep, N.toQuiverRep,
    N.mkQ, N.ι, hntM, hntQ, hbot, htop, ?_, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · rw [QuiverRep.mono_iff_kerSubrep_eq_bot]; exact hbot.ne'
  · rw [QuiverRep.epi_iff_imSubrep_eq_top, him]; exact (kroneckerSinkSubrep_lt_top f1).ne
  · rw [him]; exact bot_lt_kroneckerSinkSubrep f1
  · rw [him]; exact kroneckerSinkSubrep_lt_top f1
end Witnesses

end TauCeti
