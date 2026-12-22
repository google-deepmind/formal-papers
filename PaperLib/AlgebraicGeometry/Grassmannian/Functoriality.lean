module

public import TauCeti.AlgebraicGeometry.Grassmannian.Points

import Mathlib.RingTheory.Grassmannian
import TauCeti.AlgebraicGeometry.Grassmannian.Basic

/-!
# Linear Isomorphism Transport, Slice Automorphisms, and Base Change of Grassmannian Schemes

Let `R` be a commutative ring, let `M` and `M'` be `R`-modules (with no finiteness, freeness, or
projectivity hypotheses), and let `k : ℕ`. Following Grothendieck's quotient convention,
`Module.Grassmannian.scheme R M k` glues the affine charts `Spec (ChartAlgebra R x)`
(`x : Fin k → M`) to represent `A ↦ G(k, A ⊗[R] M; A)`. This module develops:

1. **Covariant linear-isomorphism transport and slice automorphisms**:
   `mapLinearEquiv e` transports `G(k, A ⊗[R] M; A) ≃ G(k, A ⊗[R] M'; A)` along `e : M ≃ₗ[R] M'`,
   `ChartAlgebra.congrAlgEquiv e x` identifies `ChartAlgebra R x ≃ₐ[R] ChartAlgebra R (e ∘ x)`,
   and `schemeCongrHom`, `schemeCongr`, and `schemeOverCongr` glue these to scheme and
   `Over (Spec (.of R))` isomorphisms, with `ℤ`-coordinate-swap witnesses at `k = 1` and `k = 0`.
2. **Universal base change along commutative ring extensions**:
   for `[Algebra R S]`, `baseChangePointEquiv` identifies
   `G(k, B ⊗[S] (S ⊗[R] M); B) ≃ G(k, B ⊗[R] M; B)`, `ChartAlgebra.baseChangeAlgEquiv` identifies
   `S ⊗[R] ChartAlgebra R x ≃ₐ[S] ChartAlgebra S (fun i ↦ 1 ⊗ₜ[R] x i)`, and `baseChangeProj`,
   `baseChangeComparison`, `baseChangeIso`, and `isPullback_baseChangeProj` prove that
   `scheme S (S ⊗[R] M) k` is the Cartesian base change of `scheme R M k` along `Spec S ⟶ Spec R`.

## Main declarations

* `Module.Grassmannian.scheme_hom_ext_of_chartι`:
  chart-cover extensionality for morphisms out of `scheme R M k`.
* `Module.Grassmannian.mapLinearEquiv`, `Module.Grassmannian.ChartAlgebra.congrAlgEquiv`:
  covariant point and chart-algebra equivalences attached to `e : M ≃ₗ[R] M'`.
* `Module.Grassmannian.schemeCongrHom`, `Module.Grassmannian.schemeCongr`,
  `Module.Grassmannian.schemeOverCongr`: glued scheme morphism, scheme isomorphism, and slice
  isomorphism in `Over (Spec (.of R))`, together with
  `Module.Grassmannian.schemeCongrHom_swap_fin_two_int_one_ne_id` and
  `Module.Grassmannian.schemeCongrHom_swap_fin_two_int_zero_eq_id`.
* `Module.Grassmannian.baseChangePointEquiv`,
  `Module.Grassmannian.ChartAlgebra.baseChangeAlgEquiv`: scalar-extension equivalences on points
  and chart coordinate algebras along `R → S`.
* `Module.Grassmannian.baseChangeProj`, `Module.Grassmannian.baseChangeComparison`,
  `Module.Grassmannian.baseChangeIso`, `Module.Grassmannian.isPullback_baseChangeProj`: base-change
  projection, pullback comparison isomorphism, and Cartesian square for `scheme S (S ⊗[R] M) k`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

/-! ### Auxiliary submodule transport and chart cover extensionality -/

section Aux

private def mapSubmoduleEquiv {A P P' : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup P'] [Module A P'] {k : ℕ} (e : P ≃ₗ[A] P') : G(k, P; A) ≃ G(k, P'; A) where
  toFun N :=
    have q := Submodule.Quotient.equiv N.toSubmodule (N.toSubmodule.map e.toLinearMap) e rfl
    ⟨N.toSubmodule.map e.toLinearMap, .equiv q, .of_equiv q,
      fun p ↦ Module.rankAtStalk_eq_of_equiv q ▸ N.rankAtStalk_eq p⟩
  invFun N :=
    have q := Submodule.Quotient.equiv N.toSubmodule (N.toSubmodule.map e.symm.toLinearMap) e.symm
      rfl
    ⟨N.toSubmodule.map e.symm.toLinearMap, .equiv q, .of_equiv q,
      fun p ↦ Module.rankAtStalk_eq_of_equiv q ▸ N.rankAtStalk_eq p⟩
  left_inv N := by
    ext1; change (N.toSubmodule.map e.toLinearMap).map e.symm.toLinearMap = N.toSubmodule
    rw [← Submodule.map_comp]; convert Submodule.map_id N.toSubmodule; ext v; simp
  right_inv N := by
    ext1; change (N.toSubmodule.map e.symm.toLinearMap).map e.toLinearMap = N.toSubmodule
    rw [← Submodule.map_comp]; convert Submodule.map_id N.toSubmodule; ext v; simp

universe u in
/-- Two morphisms out of the Grassmannian scheme `scheme R M k` coincide if they agree after
precomposition with every standard affine chart immersion `chartι R x`. -/
theorem scheme_hom_ext_of_chartι {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}
    {X : Scheme.{u}} {f g : scheme R M k ⟶ X}
    (h : ∀ x : Fin k → M, chartι R x ≫ f = chartι R x ≫ g) : f = g :=
  (Scheme.Cover.mkOfCovers (Fin k → M) _ (chartι R) chartι_jointly_surjective :
    (scheme R M k).OpenCover).hom_ext f g h

end Aux

/-! ### 1. Covariant linear-isomorphism transport on points and chart algebras -/

section LinearEquivPoints

universe u v₁ v₂ v₃ w

variable {R : Type u} [CommRing R] {M : Type v₁} [AddCommGroup M] [Module R M]
  {M' : Type v₂} [AddCommGroup M'] [Module R M'] {M'' : Type v₃} [AddCommGroup M''] [Module R M'']
  {k : ℕ} {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- Covariant transport of Grassmannian points `G(k, A ⊗[R] M; A) ≃ G(k, A ⊗[R] M'; A)` along an
`R`-linear module isomorphism `e : M ≃ₗ[R] M'`, sending a submodule `N` to its image under
`e.baseChange R A M M'`. -/
def mapLinearEquiv (e : M ≃ₗ[R] M') : G(k, A ⊗[R] M; A) ≃ G(k, A ⊗[R] M'; A) where
  toFun := mapSubmoduleEquiv (e.baseChange R A M M')
  invFun := mapSubmoduleEquiv (e.symm.baseChange R A M' M)
  left_inv N := by
    ext1; change (N.toSubmodule.map (e.baseChange R A M M').toLinearMap).map _ = _
    rw [← Submodule.map_comp]; convert Submodule.map_id N.toSubmodule; ext m; simp
  right_inv N := by
    ext1; change (N.toSubmodule.map (e.symm.baseChange R A M' M).toLinearMap).map _ = _
    rw [← Submodule.map_comp]; convert Submodule.map_id N.toSubmodule; ext m; simp

/-- The underlying submodule of `mapLinearEquiv e N` is the image of `N` under `e.baseChange`. -/
@[simp]
theorem toSubmodule_mapLinearEquiv (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    (mapLinearEquiv e N).toSubmodule = N.toSubmodule.map (e.baseChange R A M M').toLinearMap :=
  (rfl)

/-- The inverse of `mapLinearEquiv e` is `mapLinearEquiv e.symm`. -/
@[simp]
theorem mapLinearEquiv_symm_apply (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M'; A)) :
    (mapLinearEquiv e).symm N = mapLinearEquiv e.symm N :=
  (rfl)

/-- `mapLinearEquiv` at the identity linear equivalence acts as the identity on points. -/
@[simp]
theorem mapLinearEquiv_refl (N : G(k, A ⊗[R] M; A)) :
    mapLinearEquiv (LinearEquiv.refl R M) N = N := by
  ext z; simp [toSubmodule_mapLinearEquiv]

/-- Covariant composition law for `mapLinearEquiv` along composable `R`-linear equivalences. -/
theorem mapLinearEquiv_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') (N : G(k, A ⊗[R] M; A)) :
    mapLinearEquiv (e.trans e') N = mapLinearEquiv e' (mapLinearEquiv e N) := by
  ext1
  rw [toSubmodule_mapLinearEquiv, toSubmodule_mapLinearEquiv, toSubmodule_mapLinearEquiv,
    ← Submodule.map_comp]
  congr 1; ext m; simp

/-- Naturality of `mapLinearEquiv` with respect to scalar extension along an `R`-algebra
homomorphism `f : A →ₐ[R] B`. -/
theorem map_mapLinearEquiv (f : A →ₐ[R] B) (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    map f (mapLinearEquiv e N) = mapLinearEquiv e (map f N) := by
  algebraize [f.toRingHom]
  have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  ext1
  rw [← hf, map_toAlgHom_toSubmodule, toSubmodule_mapLinearEquiv, toSubmodule_mapLinearEquiv,
    map_toAlgHom_toSubmodule, ker_baseChangeMkQ, ker_baseChangeMkQ, Submodule.map_span,
    Submodule.map_coe, ← Set.image_comp, ← Set.image_comp]
  congr 2; ext x
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy =>
    simp only [Function.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]

/-- `mapLinearEquiv e` carries the standard chart at `x` bijectively onto the standard chart at
`e ∘ x`. -/
theorem mem_chart_mapLinearEquiv_iff (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) (x : Fin k → M) :
    mapLinearEquiv e N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] e (x i)) ↔
      N ∈ chart A (fun i ↦ (1 : A) ⊗ₜ[R] x i) := by
  rw [mem_chart_iff_sup_eq_top, mem_chart_iff_sup_eq_top, toSubmodule_mapLinearEquiv]
  have hspan : Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[R] e (x i)) =
      (Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[R] x i)).map
        (e.baseChange R A M M').toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  have htop : (⊤ : Submodule A (A ⊗[R] M)).map (e.baseChange R A M M').toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact (e.baseChange R A M M').surjective
  rw [hspan, ← Submodule.map_sup, ← htop]
  exact (Submodule.map_injective_of_injective (e.baseChange R A M M').injective).eq_iff

namespace ChartAlgebra

/-- The canonical `R`-algebra isomorphism `ChartAlgebra R x ≃ₐ[R] ChartAlgebra R (e ∘ x)` induced
by an `R`-linear isomorphism `e : M ≃ₗ[R] M'`, sending `universalLinearMap R x m j` to
`universalLinearMap R (e ∘ x) (e m) j`. -/
noncomputable def congrAlgEquiv (e : M ≃ₗ[R] M') (x : Fin k → M) :
    ChartAlgebra R x ≃ₐ[R] ChartAlgebra R (e ∘ x) :=
  AlgEquiv.ofAlgHom
    ((homEquiv R x).symm ⟨universalLinearMap R (e ∘ x) ∘ₗ e.toLinearMap, fun i ↦ by
      simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply] using
        universalLinearMap_apply_self R (e ∘ x) i⟩)
    ((homEquiv R (e ∘ x)).symm ⟨universalLinearMap R x ∘ₗ e.symm.toLinearMap, fun i ↦ by
      simpa only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.symm_apply_apply] using universalLinearMap_apply_self R x i⟩)
    (hom_ext R (e ∘ x) fun m' j ↦ by simp [homEquiv_symm_apply_universalLinearMap])
    (hom_ext R x fun m j ↦ by simp [homEquiv_symm_apply_universalLinearMap])

/-- `congrAlgEquiv e x` maps the universal coordinate `(m, j)` to `(e m, j)` at `e ∘ x`. -/
@[simp]
theorem congrAlgEquiv_universalLinearMap (e : M ≃ₗ[R] M') (x : Fin k → M) (m : M) (j : Fin k) :
    congrAlgEquiv e x (universalLinearMap R x m j) = universalLinearMap R (e ∘ x) (e m) j :=
  homEquiv_symm_apply_universalLinearMap R x _ m j

/-- `(congrAlgEquiv e x).symm` maps the universal coordinate `(m', j)` to `(e.symm m', j)`. -/
@[simp]
theorem congrAlgEquiv_symm_universalLinearMap (e : M ≃ₗ[R] M') (x : Fin k → M) (m' : M')
    (j : Fin k) :
    (congrAlgEquiv e x).symm (universalLinearMap R (e ∘ x) m' j) =
      universalLinearMap R x (e.symm m') j :=
  homEquiv_symm_apply_universalLinearMap R (e ∘ x) _ m' j

/-- `ChartAlgebra.congrAlgEquiv` at the identity linear equivalence is `AlgEquiv.refl`. -/
@[simp]
theorem congrAlgEquiv_refl (x : Fin k → M) :
    congrAlgEquiv (LinearEquiv.refl R M) x = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext R x fun m j ↦
    congrAlgEquiv_universalLinearMap (LinearEquiv.refl R M) x m j

/-- Composition law for `ChartAlgebra.congrAlgEquiv` along composable `R`-linear equivalences. -/
theorem congrAlgEquiv_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') (x : Fin k → M) :
    congrAlgEquiv (e.trans e') x =
      (congrAlgEquiv e x).trans (congrAlgEquiv e' (e ∘ x)) :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext R x fun m j ↦
    (congrAlgEquiv_universalLinearMap (e.trans e') x m j).trans <| by
      change universalLinearMap R ((e' ∘ e) ∘ x) (e' (e m)) j =
        congrAlgEquiv e' (e ∘ x) (congrAlgEquiv e x (universalLinearMap R x m j))
      rw [congrAlgEquiv_universalLinearMap, congrAlgEquiv_universalLinearMap]; rfl

end ChartAlgebra

/-- Precomposing `g : ChartAlgebra R x →ₐ[R] A` with `(ChartAlgebra.congrAlgEquiv e x).symm`
classifies the point `mapLinearEquiv e (chartHomEquiv R x A g).1` in the chart at `e ∘ x`. -/
theorem chartHomEquiv_comp_congrAlgEquiv_symm (e : M ≃ₗ[R] M') (x : Fin k → M)
    (g : ChartAlgebra R x →ₐ[R] A) :
    (chartHomEquiv R (e ∘ x) A (g.comp (ChartAlgebra.congrAlgEquiv e x).symm.toAlgHom)).val =
      mapLinearEquiv e (chartHomEquiv R x A g).val := by
  ext1
  rw [toSubmodule_chartHomEquiv_apply, toSubmodule_mapLinearEquiv,
    toSubmodule_chartHomEquiv_apply]
  have hcomp :
      ((g.comp (ChartAlgebra.congrAlgEquiv e x).symm.toAlgHom).toLinearMap.compLeft (Fin k) ∘ₗ
          ChartAlgebra.universalLinearMap R (e ∘ x)).liftBaseChange A =
        (g.toLinearMap.compLeft (Fin k) ∘ₗ
            ChartAlgebra.universalLinearMap R x).liftBaseChange A ∘ₗ
          (e.baseChange R A M M').symm.toLinearMap := by
    ext m' j; simp
  rw [hcomp, LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

/-- Precomposing `g : ChartAlgebra R (e ∘ x) →ₐ[R] A` with `ChartAlgebra.congrAlgEquiv e x`
classifies `mapLinearEquiv e.symm (chartHomEquiv R (e ∘ x) A g).1` in the chart at `x`. -/
theorem chartHomEquiv_comp_congrAlgEquiv (e : M ≃ₗ[R] M') (x : Fin k → M)
    (g : ChartAlgebra R (e ∘ x) →ₐ[R] A) :
    (chartHomEquiv R x A (g.comp (ChartAlgebra.congrAlgEquiv e x).toAlgHom)).val =
      mapLinearEquiv e.symm (chartHomEquiv R (e ∘ x) A g).val := by
  apply (mapLinearEquiv e).injective
  rw [← chartHomEquiv_comp_congrAlgEquiv_symm, ← mapLinearEquiv_trans, LinearEquiv.symm_trans_self,
    mapLinearEquiv_refl]
  congr 2; ext c; simp

end LinearEquivPoints

/-! ### 2. Glued scheme congruence, slice automorphisms, and non-identity witnesses -/

section SchemeCongr

universe u

variable {R : Type u} [CommRing R]
  {M M' M'' : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {k : ℕ} {A : Type u} [CommRing A] [Algebra R A]

variable (k) in
/-- The covariant morphism of Grassmannian schemes `scheme R M k ⟶ scheme R M' k` induced by an
`R`-linear isomorphism `e : M ≃ₗ[R] M'`, glued from the chart coordinate algebra isomorphisms
`(ChartAlgebra.congrAlgEquiv e x).symm`. -/
noncomputable def schemeCongrHom (e : M ≃ₗ[R] M') : scheme R M k ⟶ scheme R M' k :=
  homOfPoints
    (fun _ _ _ N ↦ toSchemeHom (mapLinearEquiv e N))
    fun _ _ _ _ _ _ f N ↦ by rw [← map_mapLinearEquiv, toSchemeHom_map]

/-- `schemeCongrHom k e` intertwines classifying morphisms `toSchemeHom` with `mapLinearEquiv e`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_schemeCongrHom (e : M ≃ₗ[R] M') (N : G(k, A ⊗[R] M; A)) :
    toSchemeHom N ≫ schemeCongrHom k e = toSchemeHom (mapLinearEquiv e N) :=
  toSchemeHom_comp_homOfPoints _ _ N

/-- `schemeCongrHom k e` intertwines the chart immersions at `x` and `e ∘ x` via `congrAlgEquiv`. -/
@[reassoc (attr := simp)]
theorem chartι_schemeCongrHom (e : M ≃ₗ[R] M') (x : Fin k → M) :
    chartι R x ≫ schemeCongrHom k e =
      Spec.map (CommRingCat.ofHom
        ((ChartAlgebra.congrAlgEquiv e x).symm : ChartAlgebra R (e ∘ x) →+* ChartAlgebra R x)) ≫
        chartι R (e ∘ x) := by
  rw [← toSchemeHom_chartHomEquiv_id, toSchemeHom_schemeCongrHom,
    ← chartHomEquiv_comp_congrAlgEquiv_symm, toSchemeHom_chartHomEquiv]
  rfl

/-- `schemeCongrHom k e` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem schemeCongrHom_toSpec (e : M ≃ₗ[R] M') :
    schemeCongrHom k e ≫ toSpec R M' k = toSpec R M k := by
  refine scheme_hom_ext_of_chartι fun x ↦ ?_
  rw [chartι_schemeCongrHom_assoc, chartι_toSpec, chartι_toSpec, ← Spec.map_comp]
  congr 1; ext r
  exact (ChartAlgebra.congrAlgEquiv e x).symm.commutes r

/-- `schemeCongrHom` at `LinearEquiv.refl R M` is the identity morphism on `scheme R M k`. -/
@[simp]
theorem schemeCongrHom_refl :
    schemeCongrHom k (LinearEquiv.refl R M) = 𝟙 (scheme R M k) := by
  refine scheme_hom_ext_of_chartι fun x ↦ ?_
  rw [Category.comp_id, ← toSchemeHom_chartHomEquiv_id, toSchemeHom_schemeCongrHom,
    mapLinearEquiv_refl]

/-- Covariant functoriality of `schemeCongrHom` under composition of `R`-linear equivalences. -/
theorem schemeCongrHom_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') :
    schemeCongrHom k (e.trans e') = schemeCongrHom k e ≫ schemeCongrHom k e' := by
  refine scheme_hom_ext_of_chartι fun x ↦ ?_
  rw [← toSchemeHom_chartHomEquiv_id, toSchemeHom_schemeCongrHom, toSchemeHom_schemeCongrHom_assoc,
    toSchemeHom_schemeCongrHom, mapLinearEquiv_trans]

variable (k) in
/-- The covariant scheme isomorphism `scheme R M k ≅ scheme R M' k` induced by an `R`-linear
isomorphism `e : M ≃ₗ[R] M'`. -/
noncomputable def schemeCongr (e : M ≃ₗ[R] M') : scheme R M k ≅ scheme R M' k where
  hom := schemeCongrHom k e
  inv := schemeCongrHom k e.symm
  hom_inv_id := by rw [← schemeCongrHom_trans, LinearEquiv.self_trans_symm, schemeCongrHom_refl]
  inv_hom_id := by rw [← schemeCongrHom_trans, LinearEquiv.symm_trans_self, schemeCongrHom_refl]

/-- The forward morphism of `schemeCongr k e` is `schemeCongrHom k e`. -/
@[simp]
theorem schemeCongr_hom (e : M ≃ₗ[R] M') : (schemeCongr k e).hom = schemeCongrHom k e := (rfl)

/-- The inverse morphism of `schemeCongr k e` is `schemeCongrHom k e.symm`. -/
@[simp]
theorem schemeCongr_inv (e : M ≃ₗ[R] M') : (schemeCongr k e).inv = schemeCongrHom k e.symm := (rfl)

/-- `schemeCongr` at `LinearEquiv.refl R M` is `Iso.refl (scheme R M k)`. -/
@[simp]
theorem schemeCongr_refl : schemeCongr k (LinearEquiv.refl R M) = Iso.refl (scheme R M k) := by
  ext1; exact schemeCongrHom_refl

/-- Symmetry of `schemeCongr` corresponds to `e.symm`. -/
@[simp]
theorem schemeCongr_symm (e : M ≃ₗ[R] M') : (schemeCongr k e).symm = schemeCongr k e.symm := by
  ext1; rfl

/-- Covariant composition law for `schemeCongr`. -/
theorem schemeCongr_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') :
    schemeCongr k (e.trans e') = schemeCongr k e ≪≫ schemeCongr k e' :=
  Iso.ext (schemeCongrHom_trans e e')

variable (k) in
/-- The covariant isomorphism `Over.mk (toSpec R M k) ≅ Over.mk (toSpec R M' k)` in the slice
category `Over (Spec (.of R))` induced by an `R`-linear isomorphism `e : M ≃ₗ[R] M'`. When
`M' = M`, this equips `Over.mk (toSpec R M k)` with a canonical slice-automorphism action of
`M ≃ₗ[R] M`. -/
noncomputable def schemeOverCongr (e : M ≃ₗ[R] M') :
    Over.mk (toSpec R M k) ≅ Over.mk (toSpec R M' k) :=
  Over.isoMk (schemeCongr k e) (schemeCongrHom_toSpec e)

/-- Underlying scheme morphism of `(schemeOverCongr k e).hom`. -/
@[simp]
theorem schemeOverCongr_hom_left (e : M ≃ₗ[R] M') :
    (schemeOverCongr k e).hom.left = schemeCongrHom k e := (rfl)

/-- Underlying scheme morphism of `(schemeOverCongr k e).inv`. -/
@[simp]
theorem schemeOverCongr_inv_left (e : M ≃ₗ[R] M') :
    (schemeOverCongr k e).inv.left = schemeCongrHom k e.symm := (rfl)

/-- `schemeOverCongr` at `LinearEquiv.refl R M` is the identity slice isomorphism. -/
@[simp]
theorem schemeOverCongr_refl :
    schemeOverCongr k (LinearEquiv.refl R M) = Iso.refl (Over.mk (toSpec R M k)) := by
  ext1; exact Over.OverMorphism.ext schemeCongrHom_refl

/-- Symmetry of `schemeOverCongr` corresponds to `e.symm`. -/
@[simp]
theorem schemeOverCongr_symm (e : M ≃ₗ[R] M') :
    (schemeOverCongr k e).symm = schemeOverCongr k e.symm := by
  ext1; exact Over.OverMorphism.ext rfl

/-- Covariant composition law for `schemeOverCongr` in `Over (Spec (.of R))`. -/
theorem schemeOverCongr_trans (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'') :
    schemeOverCongr k (e.trans e') = schemeOverCongr k e ≪≫ schemeOverCongr k e' :=
  Iso.ext (Over.OverMorphism.ext (schemeCongrHom_trans e e'))

end SchemeCongr

/-! ### Non-vacuity and non-tautology witnesses over `ℤ` -/

section SwapWitnesses

/-- Over `ℤ`, the coordinate-swap involution of `Fin 2 → ℤ` induces a non-identity automorphism
of the rank-`1` Grassmannian scheme `scheme ℤ (Fin 2 → ℤ) 1`. -/
theorem schemeCongrHom_swap_fin_two_int_one_ne_id :
    schemeCongrHom 1 (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (0 : Fin 2) 1)) ≠
      𝟙 (scheme ℤ (Fin 2 → ℤ) 1) := by
  set swap := LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (0 : Fin 2) 1)
  let x : Fin 1 → (Fin 2 → ℤ) := fun _ ↦ Pi.single 1 1
  let ψ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := LinearMap.pi fun _ ↦ LinearMap.proj 1
  have hψ : ∀ i : Fin 1, ψ (x i) = Pi.single i 1 := fun i ↦ by
    fin_cases i; ext j; fin_cases j; simp [ψ, x]
  let N : G(1, ℤ ⊗[ℤ] (Fin 2 → ℤ); ℤ) := ((chartBaseChangeEquiv ℤ ℤ x).symm ⟨ψ, hψ⟩).val
  have hker : N.toSubmodule = LinearMap.ker (ψ.liftBaseChange ℤ) :=
    toSubmodule_chartBaseChangeEquiv_symm_apply x ⟨ψ, hψ⟩
  intro heq
  have hN : mapLinearEquiv swap N = N :=
    toSchemeHom_injective (by rw [← toSchemeHom_schemeCongrHom, heq, Category.comp_id])
  have hv0 : (1 : ℤ) ⊗ₜ[ℤ] (Pi.single 0 1 : Fin 2 → ℤ) ∈ N.toSubmodule := by
    rw [hker]
    refine LinearMap.mem_ker.mpr ?_
    ext j; fin_cases j; simp [ψ]
  have hv1 : (1 : ℤ) ⊗ₜ[ℤ] (Pi.single 1 1 : Fin 2 → ℤ) ∈ (mapLinearEquiv swap N).toSubmodule := by
    rw [toSubmodule_mapLinearEquiv]
    refine ⟨(1 : ℤ) ⊗ₜ[ℤ] Pi.single 0 1, hv0, ?_⟩
    have hsw : swap (Pi.single 0 1) = Pi.single 1 1 := by funext i; fin_cases i <;> decide
    simp [hsw]
  rw [hN, hker] at hv1
  have h10 : ψ.liftBaseChange ℤ ((1 : ℤ) ⊗ₜ[ℤ] Pi.single 1 1) 0 = 0 :=
    congrFun (LinearMap.mem_ker.mp hv1) 0
  simp [ψ] at h10

/-- Over `ℤ`, the coordinate-swap involution of `Fin 2 → ℤ` acts as the identity morphism on the
rank-`0` Grassmannian scheme `scheme ℤ (Fin 2 → ℤ) 0`, since every quotient of constant stalk rank
`0` is subsingleton. -/
theorem schemeCongrHom_swap_fin_two_int_zero_eq_id :
    schemeCongrHom 0 (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (0 : Fin 2) 1)) =
      𝟙 (scheme ℤ (Fin 2 → ℤ) 0) := by
  set swap := LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap (0 : Fin 2) 1)
  refine scheme_hom_ext_of_chartι fun x ↦ ?_
  rw [Category.comp_id, ← toSchemeHom_chartHomEquiv_id, toSchemeHom_schemeCongrHom]
  congr 1; ext1
  have htop (A P : Type) [CommRing A] [AddCommGroup P] [Module A P] (Q : G(0, P; A)) :
      Q.toSubmodule = ⊤ := by
    rw [← Submodule.Quotient.subsingleton_iff,
      ← Module.rankAtStalk_eq_zero_iff_subsingleton (R := A)]
    funext p; exact Q.rankAtStalk_eq p
  exact (htop (ChartAlgebra ℤ x) _ _).trans (htop (ChartAlgebra ℤ x) _ _).symm

end SwapWitnesses

/-! ### 3. Universal base change along commutative ring extensions -/

section BaseChangePoints

universe u v w

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

/-- For a scalar tower `R → S → B` of commutative rings, Grassmannian points of `S ⊗[R] M` over `B`
correspond bijectively to Grassmannian points of `M` over `B` via the tensor-cancellation linear
equivalence `AlgebraTensorModule.cancelBaseChange R S B B M`. -/
def baseChangePointEquiv {B : Type w} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] :
    G(k, B ⊗[S] (S ⊗[R] M); B) ≃ G(k, B ⊗[R] M; B) :=
  mapSubmoduleEquiv (AlgebraTensorModule.cancelBaseChange R S B B M)

/-- Underlying submodule of `baseChangePointEquiv N` via `cancelBaseChange`. -/
@[simp]
theorem toSubmodule_baseChangePointEquiv {B : Type w} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (N : G(k, B ⊗[S] (S ⊗[R] M); B)) :
    (baseChangePointEquiv (R := R) (S := S) N).toSubmodule =
      N.toSubmodule.map (AlgebraTensorModule.cancelBaseChange R S B B M).toLinearMap :=
  (rfl)

/-- Underlying submodule of `baseChangePointEquiv.symm N` via `cancelBaseChange.symm`. -/
@[simp]
theorem toSubmodule_baseChangePointEquiv_symm {B : Type w} [CommRing B] [Algebra R B]
    [Algebra S B] [IsScalarTower R S B] (N : G(k, B ⊗[R] M; B)) :
    ((baseChangePointEquiv (R := R) (S := S)).symm N).toSubmodule =
      N.toSubmodule.map (AlgebraTensorModule.cancelBaseChange R S B B M).symm.toLinearMap :=
  (rfl)

/-- Naturality of `baseChangePointEquiv` along an `S`-algebra homomorphism `f : B →ₐ[S] B'`. -/
theorem map_baseChangePointEquiv {B B' : Type w} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] [CommRing B'] [Algebra R B'] [Algebra S B'] [IsScalarTower R S B']
    (f : B →ₐ[S] B') (N : G(k, B ⊗[S] (S ⊗[R] M); B)) :
    map (f.restrictScalars R) (baseChangePointEquiv (R := R) (S := S) N) =
      baseChangePointEquiv (R := R) (S := S) (map f N) := by
  algebraize [f.toRingHom]
  have hfS : IsScalarTower.toAlgHom S B B' = f := AlgHom.ext fun _ ↦ rfl
  have : IsScalarTower R B B' := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R B' r = f (algebraMap R B r)
    exact ((f.restrictScalars R).commutes r).symm
  have hfR : IsScalarTower.toAlgHom R B B' = f.restrictScalars R := AlgHom.ext fun _ ↦ rfl
  ext1
  rw [← hfR, ← hfS, map_toAlgHom_toSubmodule, toSubmodule_baseChangePointEquiv,
    toSubmodule_baseChangePointEquiv, map_toAlgHom_toSubmodule, ker_baseChangeMkQ,
    ker_baseChangeMkQ, Submodule.map_span, Submodule.map_coe, ← Set.image_comp, ← Set.image_comp]
  congr 2; ext z
  induction z using TensorProduct.inductionOn with
  | tmul b y =>
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap,
        AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, hfR, hfS, AlgHom.restrictScalars_apply, map_smul]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [tmul_add, Function.comp_apply, map_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [Function.comp_apply, map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]

/-- Naturality of `baseChangePointEquiv.symm` along an `S`-algebra homomorphism `f : B →ₐ[S] B'`. -/
theorem map_baseChangePointEquiv_symm {B B' : Type w} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] [CommRing B'] [Algebra R B'] [Algebra S B'] [IsScalarTower R S B']
    (f : B →ₐ[S] B') (N : G(k, B ⊗[R] M; B)) :
    map f ((baseChangePointEquiv (R := R) (S := S)).symm N) =
      (baseChangePointEquiv (R := R) (S := S)).symm (map (f.restrictScalars R) N) := by
  apply (baseChangePointEquiv (R := R) (S := S)).injective
  rw [← map_baseChangePointEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

namespace ChartAlgebra

variable (R S) in
/-- Scalar extension of the chart coordinate algebra along `R → S`: `S ⊗[R] ChartAlgebra R x` is
canonically isomorphic as an `S`-algebra to `ChartAlgebra S (fun i ↦ (1 : S) ⊗ₜ[R] x i)`. -/
noncomputable def baseChangeAlgEquiv (x : Fin k → M) :
    S ⊗[R] ChartAlgebra R x ≃ₐ[S] ChartAlgebra S (fun i ↦ (1 : S) ⊗ₜ[R] x i) := by
  let toFun : S ⊗[R] ChartAlgebra R x →ₐ[S] ChartAlgebra S (fun i ↦ (1 : S) ⊗ₜ[R] x i) :=
    Algebra.TensorProduct.lift (Algebra.ofId S _)
      ((homEquiv R x).symm ⟨(universalLinearMap S (fun i ↦ (1 : S) ⊗ₜ[R] x i)).restrictScalars R ∘ₗ
        TensorProduct.mk R S M 1, fun i ↦ by simp⟩)
      fun _ _ ↦ Commute.all _ _
  let invLin : S ⊗[R] M →ₗ[S] Fin k → S ⊗[R] ChartAlgebra R x :=
    (Algebra.TensorProduct.includeRight.toLinearMap.compLeft (Fin k) ∘ₗ
      universalLinearMap R x).liftBaseChange S
  have hinv : ∀ i, invLin ((1 : S) ⊗ₜ[R] x i) = Pi.single i 1 := fun i ↦ by
    ext j
    simp only [invLin, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.compLeft_apply, AlgHom.toLinearMap_apply, universalLinearMap_apply_self, one_smul,
      Pi.single_apply]
    split_ifs
    · exact map_one _
    · exact map_zero _
  let invFun : ChartAlgebra S (fun i ↦ (1 : S) ⊗ₜ[R] x i) →ₐ[S] S ⊗[R] ChartAlgebra R x :=
    (homEquiv S (fun i ↦ (1 : S) ⊗ₜ[R] x i) (A := S ⊗[R] ChartAlgebra R x)).symm ⟨invLin, hinv⟩
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · refine hom_ext S (fun i ↦ (1 : S) ⊗ₜ[R] x i) fun y j ↦ ?_
    induction y using TensorProduct.inductionOn with
    | tmul s m =>
      have hsm : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hsm, map_smul, Pi.smul_apply, map_smul, map_smul, AlgHom.id_apply]
      congr 1; simp [toFun, invFun, invLin]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, Pi.add_apply] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
  · refine Algebra.TensorProduct.ext (AlgHom.ext fun s ↦ by simp [toFun, invFun]) ?_
    refine hom_ext R x fun m j ↦ ?_
    simp [toFun, invFun, invLin]

/-- Action of `ChartAlgebra.baseChangeAlgEquiv` on pure-tensor universal coordinates. -/
@[simp]
theorem baseChangeAlgEquiv_tmul_universalLinearMap (x : Fin k → M) (s : S) (m : M) (j : Fin k) :
    baseChangeAlgEquiv R S x (s ⊗ₜ[R] universalLinearMap R x m j) =
      s • universalLinearMap S (fun i ↦ (1 : S) ⊗ₜ[R] x i) ((1 : S) ⊗ₜ[R] m) j := by
  simp [baseChangeAlgEquiv, ← Algebra.smul_def]

/-- Action of `(ChartAlgebra.baseChangeAlgEquiv R S x).symm` on scalar-extended coordinates. -/
@[simp]
theorem baseChangeAlgEquiv_symm_universalLinearMap (x : Fin k → M) (m : M) (j : Fin k) :
    (baseChangeAlgEquiv R S x).symm
      (universalLinearMap S (fun i ↦ (1 : S) ⊗ₜ[R] x i) ((1 : S) ⊗ₜ[R] m) j) =
      (1 : S) ⊗ₜ[R] universalLinearMap R x m j := by
  simp [baseChangeAlgEquiv]

end ChartAlgebra

end BaseChangePoints

/-! ### 4. Glued base-change projection and Cartesian pullback isomorphism -/

section BaseChangeScheme

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

private theorem toSchemeHom_baseChangePointEquiv_congr {B : Type u} [CommRing B] [Algebra S B]
    {alg₁ alg₂ : Algebra R B} {hst₁ : @IsScalarTower R S B _ _ alg₁.toSMul}
    {hst₂ : @IsScalarTower R S B _ _ alg₂.toSMul} (N : G(k, B ⊗[S] (S ⊗[R] M); B)) :
    @toSchemeHom R _ M _ _ k B _ alg₁
        (@baseChangePointEquiv R _ S _ _ M _ _ k B _ alg₁ _ hst₁ N) =
      @toSchemeHom R _ M _ _ k B _ alg₂
        (@baseChangePointEquiv R _ S _ _ M _ _ k B _ alg₂ _ hst₂ N) := by
  have halg : alg₁ = alg₂ := Algebra.algebra_ext alg₁ alg₂ fun r ↦
    (@IsScalarTower.algebraMap_apply R S B _ _ _ _ _ alg₁ hst₁ r).trans
      (@IsScalarTower.algebraMap_apply R S B _ _ _ _ _ alg₂ hst₂ r).symm
  subst halg
  rfl

variable (R S M k) in
/-- The canonical base-change projection `scheme S (S ⊗[R] M) k ⟶ scheme R M k` along `R → S`,
glued from the morphisms classifying `baseChangePointEquiv` of the universal chart points over
`S`. -/
noncomputable def baseChangeProj : scheme S (S ⊗[R] M) k ⟶ scheme R M k :=
  homOfPoints
    (fun B _ _ N ↦
      letI : Algebra R B := Algebra.compHom B (algebraMap R S)
      haveI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
      toSchemeHom (baseChangePointEquiv (R := R) (S := S) N))
    fun B B' _ _ _ _ f N ↦ by
      let : Algebra R B := Algebra.compHom B (algebraMap R S)
      have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
      let : Algebra R B' := Algebra.compHom B' (algebraMap R S)
      have : IsScalarTower R S B' := IsScalarTower.of_algebraMap_eq' rfl
      rw [← map_baseChangePointEquiv, toSchemeHom_map]
      rfl

/-- `baseChangeProj` intertwines classifying morphisms `toSchemeHom` with `baseChangePointEquiv`. -/
@[reassoc (attr := simp)]
theorem toSchemeHom_baseChangeProj {B : Type u} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (N : G(k, B ⊗[S] (S ⊗[R] M); B)) :
    toSchemeHom N ≫ baseChangeProj R S M k =
      toSchemeHom (baseChangePointEquiv (R := R) (S := S) N) := by
  rw [baseChangeProj, toSchemeHom_comp_homOfPoints]
  exact toSchemeHom_baseChangePointEquiv_congr N

variable (R S M k) in
/-- `baseChangeProj` forms a commutative square with the structure morphisms `toSpec` and
`Spec.map (CommRingCat.ofHom (algebraMap R S))`. -/
@[reassoc]
theorem baseChangeProj_toSpec :
    baseChangeProj R S M k ≫ toSpec R M k =
      toSpec S (S ⊗[R] M) k ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) := by
  refine scheme_hom_ext_of_chartι fun y ↦ ?_
  rw [← toSchemeHom_chartHomEquiv_id, ← Category.assoc, toSchemeHom_baseChangeProj,
    toSchemeHom_toSpec, toSchemeHom_toSpec_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

/-- `baseChangeProj` intertwines the scalar-extended chart immersion at `1 ⊗ₜ x` with the base
chart immersion at `x` via `ChartAlgebra.baseChangeAlgEquiv`. -/
@[reassoc]
theorem chartι_tmul_baseChangeProj (x : Fin k → M) :
    chartι S (fun i ↦ (1 : S) ⊗ₜ[R] x i) ≫ baseChangeProj R S M k =
      Spec.map (CommRingCat.ofHom
        (((ChartAlgebra.baseChangeAlgEquiv R S x).toAlgHom.restrictScalars R).comp
          Algebra.TensorProduct.includeRight : ChartAlgebra R x →+* _)) ≫ chartι R x := by
  let A := ChartAlgebra S (fun i ↦ (1 : S) ⊗ₜ[R] x i)
  rw [← toSchemeHom_chartHomEquiv_id, toSchemeHom_baseChangeProj, ← toSchemeHom_chartHomEquiv x
    (((ChartAlgebra.baseChangeAlgEquiv R S x).toAlgHom.restrictScalars R).comp
      Algebra.TensorProduct.includeRight)]
  congr 1; ext1
  rw [toSubmodule_baseChangePointEquiv, toSubmodule_chartHomEquiv_apply,
    toSubmodule_chartHomEquiv_apply]
  have hcomp :
      ((((ChartAlgebra.baseChangeAlgEquiv R S x).toAlgHom.restrictScalars R).comp
          Algebra.TensorProduct.includeRight).toLinearMap.compLeft (Fin k) ∘ₗ
        ChartAlgebra.universalLinearMap R x).liftBaseChange A =
      (((AlgHom.id S A).toLinearMap.compLeft (Fin k) ∘ₗ
          ChartAlgebra.universalLinearMap S (fun i ↦ (1 : S) ⊗ₜ[R] x i)).liftBaseChange A) ∘ₗ
        (AlgebraTensorModule.cancelBaseChange R S A A M).symm.toLinearMap := by
    ext m j; simp [A]
  rw [hcomp, LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]

variable (R S M k) in
/-- The canonical comparison morphism from `scheme S (S ⊗[R] M) k` to the fiber product
`pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S)))`. -/
noncomputable def baseChangeComparison :
    scheme S (S ⊗[R] M) k ⟶
      pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  pullback.lift (baseChangeProj R S M k) (toSpec S (S ⊗[R] M) k) (baseChangeProj_toSpec R S M k)

/-- First projection of `baseChangeComparison` is `baseChangeProj`. -/
@[reassoc (attr := simp)]
theorem baseChangeComparison_fst :
    baseChangeComparison R S M k ≫ pullback.fst _ _ = baseChangeProj R S M k :=
  pullback.lift_fst _ _ _

/-- Second projection of `baseChangeComparison` is `toSpec S (S ⊗[R] M) k`. -/
@[reassoc (attr := simp)]
theorem baseChangeComparison_snd :
    baseChangeComparison R S M k ≫ pullback.snd _ _ = toSpec S (S ⊗[R] M) k :=
  pullback.lift_snd _ _ _

private theorem exists_liftToBaseChange {X : Scheme.{u}} [IsAffine X]
    (h : X ⟶ pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    ∃ f : X ⟶ scheme S (S ⊗[R] M) k, f ≫ baseChangeComparison R S M k = h := by
  let A : CommRingCat.{u} := Γ(X, ⊤)
  let h' := X.isoSpec.inv ≫ h
  let φS : CommRingCat.of S ⟶ A := Spec.preimage (h' ≫ pullback.snd _ _)
  let φR : CommRingCat.of R ⟶ A := CommRingCat.ofHom (algebraMap R S) ≫ φS
  let algS : Algebra S A := φS.hom.toAlgebra
  let algR : Algebra R A := φR.hom.toAlgebra
  have hst : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  have hR : (h' ≫ pullback.fst _ _) ≫ toSpec R M k =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      ← Spec.map_preimage (h' ≫ pullback.snd _ _), ← Spec.map_comp]
    rfl
  let pt := (baseChangePointEquiv (R := R) (S := S)).symm
    ((schemeHomEquiv R M k A).symm ⟨h' ≫ pullback.fst _ _, hR⟩)
  refine ⟨X.isoSpec.hom ≫ toSchemeHom pt, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, baseChangeComparison_fst, toSchemeHom_baseChangeProj]
    have hpt : baseChangePointEquiv (R := R) (S := S) pt =
        (schemeHomEquiv R M k A).symm ⟨h' ≫ pullback.fst _ _, hR⟩ := Equiv.apply_symm_apply _ _
    rw [hpt, toSchemeHom_schemeHomEquiv_symm_apply]
    simp only [h', Category.assoc, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, Category.assoc, baseChangeComparison_snd, toSchemeHom_toSpec]
    have heq : Spec.map (CommRingCat.ofHom (algebraMap S A)) = h' ≫ pullback.snd _ _ := by
      change Spec.map (CommRingCat.ofHom φS.hom) = _
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    rw [heq]
    simp only [h', Category.assoc, Iso.hom_inv_id_assoc]

private noncomputable def liftToBaseChange {X : Scheme.{u}} [IsAffine X]
    (h : X ⟶ pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    X ⟶ scheme S (S ⊗[R] M) k :=
  (exists_liftToBaseChange h).choose

private theorem liftToBaseChange_comparison {X : Scheme.{u}} [IsAffine X]
    (h : X ⟶ pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    liftToBaseChange h ≫ baseChangeComparison R S M k = h :=
  (exists_liftToBaseChange h).choose_spec

private theorem comp_baseChangeComparison_eq_iff {X : Scheme.{u}} [IsAffine X]
    (g₁ g₂ : X ⟶ scheme S (S ⊗[R] M) k) :
    g₁ ≫ baseChangeComparison R S M k = g₂ ≫ baseChangeComparison R S M k ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : g₁ ≫ baseChangeProj R S M k = g₂ ≫ baseChangeProj R S M k := by
    simpa using congrArg (· ≫ pullback.fst _ _) h
  have h2 : g₁ ≫ toSpec S (S ⊗[R] M) k = g₂ ≫ toSpec S (S ⊗[R] M) k := by
    simpa using congrArg (· ≫ pullback.snd _ _) h
  let A : CommRingCat.{u} := Γ(X, ⊤)
  let φS : CommRingCat.of S ⟶ A := Spec.preimage (X.isoSpec.inv ≫ g₁ ≫ toSpec S (S ⊗[R] M) k)
  let φR : CommRingCat.of R ⟶ A := CommRingCat.ofHom (algebraMap R S) ≫ φS
  let algS : Algebra S A := φS.hom.toAlgebra
  let algR : Algebra R A := φR.hom.toAlgebra
  have hst : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  have hg1S : (X.isoSpec.inv ≫ g₁) ≫ toSpec S (S ⊗[R] M) k =
      Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
    rw [Category.assoc]
    change _ = Spec.map (CommRingCat.ofHom φS.hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hg2S : (X.isoSpec.inv ≫ g₂) ≫ toSpec S (S ⊗[R] M) k =
      Spec.map (CommRingCat.ofHom (algebraMap S A)) := by
    rw [Category.assoc, ← h2, ← Category.assoc, hg1S]
  obtain ⟨N₁, hN₁⟩ := exists_toSchemeHom_eq (X.isoSpec.inv ≫ g₁) hg1S
  obtain ⟨N₂, hN₂⟩ := exists_toSchemeHom_eq (X.isoSpec.inv ≫ g₂) hg2S
  have hN : N₁ = N₂ :=
    (baseChangePointEquiv (R := R) (S := S)).injective <| toSchemeHom_injective <| by
      rw [← toSchemeHom_baseChangeProj, ← toSchemeHom_baseChangeProj, hN₁, hN₂, Category.assoc,
        Category.assoc, h1]
  rw [← cancel_epi X.isoSpec.inv, ← hN₁, ← hN₂, hN]

variable (R S M k) in
private noncomputable abbrev baseChangeTarget : Scheme.{u} :=
  pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S)))

private noncomputable def baseChangeInv :
    baseChangeTarget R S M k ⟶ scheme S (S ⊗[R] M) k :=
  (baseChangeTarget R S M k).affineCover.glueMorphisms
    (fun i ↦ liftToBaseChange ((baseChangeTarget R S M k).affineCover.f i)) fun i j ↦ by
      refine (pullback ((baseChangeTarget R S M k).affineCover.f i)
        ((baseChangeTarget R S M k).affineCover.f j)).affineCover.hom_ext _ _ fun l ↦ ?_
      rw [← comp_baseChangeComparison_eq_iff (R := R) (S := S) (M := M) (k := k),
        Category.assoc, Category.assoc, liftToBaseChange_comparison,
        Category.assoc, Category.assoc, liftToBaseChange_comparison, pullback.condition]

private theorem baseChangeInv_comparison :
    baseChangeInv (R := R) (S := S) (M := M) (k := k) ≫ baseChangeComparison R S M k = 𝟙 _ := by
  refine (baseChangeTarget R S M k).affineCover.hom_ext _ _ fun i ↦ ?_
  rw [Category.comp_id, ← Category.assoc, baseChangeInv,
    (baseChangeTarget R S M k).affineCover.ι_glueMorphisms, liftToBaseChange_comparison]

private theorem comparison_baseChangeInv :
    baseChangeComparison R S M k ≫ baseChangeInv (R := R) (S := S) (M := M) (k := k) = 𝟙 _ := by
  refine scheme_hom_ext_of_chartι fun y ↦ ?_
  let c := chartι S y ≫ baseChangeComparison R S M k
  refine Scheme.Cover.hom_ext ((baseChangeTarget R S M k).affineCover.pullback₁ c) _ _ fun i ↦ ?_
  refine (((baseChangeTarget R S M k).affineCover.pullback₁ c).X i).affineCover.hom_ext _ _
    fun l ↦ ?_
  rw [← comp_baseChangeComparison_eq_iff (R := R) (S := S) (M := M) (k := k), Category.comp_id]
  simp only [Category.assoc]
  congr 3
  rw [baseChangeInv_comparison (R := R) (S := S) (M := M) (k := k), Category.comp_id]

variable (R S M k) in
/-- Universal base change of the Grassmannian scheme: for any commutative `R`-algebra `S`,
`scheme S (S ⊗[R] M) k` is canonically isomorphic to the scheme fiber product
`pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S)))`. -/
noncomputable def baseChangeIso :
    scheme S (S ⊗[R] M) k ≅
      pullback (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S))) where
  hom := baseChangeComparison R S M k
  inv := baseChangeInv
  hom_inv_id := comparison_baseChangeInv
  inv_hom_id := baseChangeInv_comparison

/-- Forward morphism of `baseChangeIso` is `baseChangeComparison`. -/
@[simp]
theorem baseChangeIso_hom : (baseChangeIso R S M k).hom = baseChangeComparison R S M k := (rfl)

/-- Composing `(baseChangeIso R S M k).hom` with the first pullback projection yields
`baseChangeProj R S M k`. -/
@[reassoc]
theorem baseChangeIso_hom_fst :
    (baseChangeIso R S M k).hom ≫ pullback.fst _ _ = baseChangeProj R S M k :=
  pullback.lift_fst _ _ _

/-- Composing `(baseChangeIso R S M k).hom` with the second pullback projection yields the
structure morphism `toSpec S (S ⊗[R] M) k`. -/
@[reassoc]
theorem baseChangeIso_hom_snd :
    (baseChangeIso R S M k).hom ≫ pullback.snd _ _ = toSpec S (S ⊗[R] M) k :=
  pullback.lift_snd _ _ _

/-- Composing `(baseChangeIso R S M k).inv` with `baseChangeProj` recovers `pullback.fst`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_inv_fst :
    (baseChangeIso R S M k).inv ≫ baseChangeProj R S M k = pullback.fst _ _ := by
  rw [← baseChangeIso_hom_fst, Iso.inv_hom_id_assoc]

/-- Composing `(baseChangeIso R S M k).inv` with `toSpec` recovers `pullback.snd`. -/
@[reassoc (attr := simp)]
theorem baseChangeIso_inv_snd :
    (baseChangeIso R S M k).inv ≫ toSpec S (S ⊗[R] M) k = pullback.snd _ _ := by
  rw [← baseChangeIso_hom_snd, Iso.inv_hom_id_assoc]

variable (R S M k) in
/-- The Grassmannian base-change square formed by `baseChangeProj R S M k` and the structure
morphisms `toSpec S (S ⊗[R] M) k` and `toSpec R M k` over `Spec S ⟶ Spec R` is Cartesian in
`Scheme`. -/
theorem isPullback_baseChangeProj :
    IsPullback (baseChangeProj R S M k) (toSpec S (S ⊗[R] M) k)
      (toSpec R M k) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  (IsPullback.of_hasPullback (toSpec R M k)
    (Spec.map (CommRingCat.ofHom (algebraMap R S)))).of_iso
    (baseChangeIso R S M k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end BaseChangeScheme

end Module.Grassmannian
