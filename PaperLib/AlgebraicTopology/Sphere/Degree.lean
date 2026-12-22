module

public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Homological Mapping Degree, Orthogonal Determinants, and Antipodal Parity

This module develops the basis-free homological mapping degree for continuous self-maps of unit
spheres of nontrivial finite-dimensional real normed spaces, its algebraic and homotopy calculus,
determinant formulas for orthogonal transformations and reflections, antipodal degree parity, and
fixed-point and free group action consequences on even-dimensional spheres.

## Main declarations

- `ContinuousMap.sphereDegree`, `TopCat.Hom.sphereDegree`: integer homological mapping degree of a
  continuous self-map of `Metric.sphere (0 : E) 1` and of `TopCat.sphere n`.
- `ContinuousMap.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul`,
  `ContinuousMap.sphereDegree_eq_iff`, `ContinuousMap.singularHomologyMap_eq_sphereDegree_smul`,
  `ContinuousMap.sphereDegree_eq_iff_singularHomologyMap`: generator-free characterizations via
  reduced and unreduced integral singular homology.
- `ContinuousMap.sphereDegree_id`, `ContinuousMap.sphereDegree_comp`,
  `ContinuousMap.Homotopic.sphereDegree_eq`, `ContinuousMap.Nullhomotopic.sphereDegree_eq_zero`,
  `ContinuousMap.sphereDegree_const`, `ContinuousMap.sphereDegree_eq_zero_of_notMem_range`,
  `ContinuousMap.surjective_of_sphereDegree_ne_zero`,
  `ContinuousMap.HomotopyEquiv.isUnit_sphereDegree`, `ContinuousMap.sphereDegree_conj_homeomorph`:
  functorial, homotopy, surjectivity, unit, and conjugation-invariance calculus.
- `ContinuousMap.sphereDegree_unitSphereMap`, `ContinuousMap.sphereDegree_reflection`:
  `deg(u|_{S(E)}) = sign(det u)` for linear isometries `u : E →ₗᵢ[ℝ] E` and `-1` for reflections.
- `ContinuousMap.sphereAntipodal`, `ContinuousMap.sphereDegree_sphereAntipodal`,
  `ContinuousMap.sphereDegree_eq_of_forall_ne`, `ContinuousMap.homotopic_sphereAntipodal_id_iff`:
  antipodal map `x ↦ -x`, degree `(-1) ^ (Module.finrank ℝ E)` of fixed-point-free maps, and the
  even-dimension `iff` characterization of antipodal homotopy to the identity.
- `TauCeti.sphereActionDegreeHom`, `TauCeti.finite_of_odd_finrank_of_smul_ne`,
  `TauCeti.natCard_le_two_of_odd_finrank_of_smul_ne`: degree homomorphism `G →* ℤˣ` and the sharp
  bound `Nat.card G ≤ 2` for free group actions on even-dimensional spheres.

## References

* Shiri Artstein-Avidan, Arnon Chor, Dan Florentin, *A full classification of the isometries of
  the class of ball-bodies*, arXiv:2503.02613 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module NormedSpace
open scoped unitInterval RealInnerProductSpace

universe w

section ULiftIntHelpers

private lemma uliftInt_end_eq_zsmul {M : ModuleCat.{w} ℤ}
    (e : M ≅ ModuleCat.of ℤ (ULift.{w} ℤ)) (φ : M ⟶ M) :
    φ = ((e.inv ≫ φ ≫ e.hom).hom (ULift.up 1)).down • 𝟙 M := by
  set d : ℤ := ((e.inv ≫ φ ≫ e.hom).hom (ULift.up 1)).down
  suffices h : e.inv ≫ φ ≫ e.hom = d • 𝟙 (ModuleCat.of ℤ (ULift.{w} ℤ)) by
    calc φ = e.hom ≫ (e.inv ≫ φ ≫ e.hom) ≫ e.inv := by simp
      _ = e.hom ≫ (d • 𝟙 _) ≫ e.inv := by rw [h]
      _ = d • 𝟙 M := by simp
  apply ModuleCat.hom_ext
  ext x : 1
  have hx : x = x.down • ULift.up (1 : ℤ) := by ext; simp
  conv_lhs => rw [hx]
  rw [map_smul]
  ext
  simp [d, mul_comm]

private lemma uliftInt_zsmul_id_inj {M : ModuleCat.{w} ℤ}
    (e : M ≅ ModuleCat.of ℤ (ULift.{w} ℤ)) {a b : ℤ} (h : a • 𝟙 M = b • 𝟙 M) : a = b := by
  simpa using congrArg (fun φ ↦ ((e.inv ≫ φ ≫ e.hom).hom (ULift.up 1)).down) h

private def uliftIntZeroIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  LinearEquiv.toModuleIso
    { toFun x := x.down, invFun y := ULift.up y, map_add' _ _ := rfl,
      map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

end ULiftIntHelpers

/-! ### 1. Basis-free homological mapping degree -/

namespace ContinuousMap

section DegreeDef

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

private lemma finrank_sub_one_add_one : Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 :=
  (Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))).symm

private def sphereReducedHomologyIso :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ))
      (Module.finrank ℝ E - 1)).obj (TopCat.of (sphere (0 : E) 1)) ≅
      ModuleCat.of ℤ (ULift.{w} ℤ) :=
  let n := Module.finrank ℝ E - 1
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  have hEF : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) :=
    finrank_sub_one_add_one.trans
      (TauCeti.finrank_euclideanSpace_ulift_fin.{w} (n + 1)).symm
  TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hEF n ≪≫
    TauCeti.reducedSingularHomologySphereIso R
      ((EuclideanSpace.basisFun (ULift.{w} (Fin (n + 1))) ℝ).reindex Equiv.ulift)

/-- Homological mapping degree `deg(f) ∈ ℤ` of a continuous self-map `f` of the unit sphere of a
nontrivial finite-dimensional real normed space `E`: the unique integer `d` such that `f` acts as
`d • 𝟙` on the top reduced integral singular homology `H̃_{finrank ℝ E - 1}(S(E); ℤ)`. -/
def sphereDegree (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) : ℤ :=
  let e := sphereReducedHomologyIso (E := E)
  ((e.inv ≫ (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ))
    (Module.finrank ℝ E - 1)).map (TopCat.ofHom f) ≫ e.hom).hom (ULift.up 1)).down

/-- Explicit formula for `ContinuousMap.sphereDegree`. -/
theorem sphereDegree_def (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    f.sphereDegree =
      let n := Module.finrank ℝ E - 1
      let R := ModuleCat.of ℤ (ULift.{w} ℤ)
      have hEF : Module.finrank ℝ E =
          Module.finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) :=
        (Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))).symm.trans
          (TauCeti.finrank_euclideanSpace_ulift_fin.{w} (n + 1)).symm
      let e := TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hEF n ≪≫
        TauCeti.reducedSingularHomologySphereIso R
          ((EuclideanSpace.basisFun (ULift.{w} (Fin (n + 1))) ℝ).reindex Equiv.ulift)
      ((e.inv ≫ (TauCeti.reducedSingularHomologyFunctor R n).map (TopCat.ofHom f) ≫
        e.hom).hom (ULift.up 1)).down := (rfl)

/-- **Generator-free characterization of `ContinuousMap.sphereDegree`**: when
`Module.finrank ℝ E = n + 1`, the map induced by `f` on `n`-th reduced integral singular homology is
scalar multiplication by `f.sphereDegree`. -/
theorem reducedSingularHomologyFunctor_map_eq_sphereDegree_smul
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) {n : ℕ} (hE : Module.finrank ℝ E = n + 1) :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) n).map
      (TopCat.ofHom f) = f.sphereDegree • 𝟙 _ := by
  obtain rfl : n = Module.finrank ℝ E - 1 := by omega
  exact uliftInt_end_eq_zsmul (sphereReducedHomologyIso (E := E))
    ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ))
      (Module.finrank ℝ E - 1)).map (TopCat.ofHom f))

/-- For `Module.finrank ℝ E = n + 1`, `f.sphereDegree = d` if and only if `f` acts as `d • 𝟙` on
`n`-th reduced integral singular homology. -/
theorem sphereDegree_eq_iff (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) {n : ℕ}
    (hE : Module.finrank ℝ E = n + 1) {d : ℤ} :
    f.sphereDegree = d ↔
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) n).map
        (TopCat.ofHom f) = d • 𝟙 _ := by
  refine ⟨fun hd ↦ hd ▸ f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hE, fun h ↦ ?_⟩
  obtain rfl : n = Module.finrank ℝ E - 1 := by omega
  exact uliftInt_zsmul_id_inj (sphereReducedHomologyIso (E := E))
    ((f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hE).symm.trans h)

end DegreeDef

section UnreducedHomologyBridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- On positive-dimensional spheres (`Module.finrank ℝ E = m + 2`), the linear map
`f.singularHomologyMap ℤ (m + 1)` on unreduced `(m + 1)`-st integral singular homology is scalar
multiplication by `f.sphereDegree`. -/
theorem singularHomologyMap_eq_sphereDegree_smul
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) {m : ℕ} (hE : Module.finrank ℝ E = m + 2) :
    f.singularHomologyMap ℤ (m + 1) = f.sphereDegree • LinearMap.id := by
  have hd := f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul (n := m + 1) hE
  let R₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let F := AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)
  let X := TopCat.of (sphere (0 : E) 1)
  let sIso := (TauCeti.reducedSingularHomologySuccIso R₀ m).app X
  have hs := (TauCeti.reducedSingularHomologySuccIso R₀ m).hom.naturality (TopCat.ofHom f)
  rw [hd, Preadditive.zsmul_comp, Category.id_comp] at hs
  have hd_F : (F.obj R₀).map (TopCat.ofHom f) = f.sphereDegree • 𝟙 _ := by
    rw [← cancel_epi sIso.hom]
    exact hs.symm.trans (by rw [Iso.app_hom, Preadditive.comp_zsmul, Category.comp_id])
  have hnat := (F.map uliftIntZeroIso.hom).naturality (TopCat.ofHom f)
  rw [hd_F, Preadditive.zsmul_comp, Category.id_comp] at hnat
  have hiso : IsIso ((F.map uliftIntZeroIso.hom).app X) :=
    ((F.mapIso uliftIntZeroIso).app X).isIso_hom
  have hmap : (F.obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f) = f.sphereDegree • 𝟙 _ := by
    rw [← cancel_epi ((F.map uliftIntZeroIso.hom).app X), ← hnat, Preadditive.comp_zsmul,
      Category.comp_id]
  exact congrArg ModuleCat.Hom.hom hmap

/-- On positive-dimensional spheres (`Module.finrank ℝ E = m + 2`), `f.sphereDegree = d` if and only
if `f.singularHomologyMap ℤ (m + 1) = d • LinearMap.id`. -/
theorem sphereDegree_eq_iff_singularHomologyMap
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) {m : ℕ} (hE : Module.finrank ℝ E = m + 2)
    {d : ℤ} :
    f.sphereDegree = d ↔ f.singularHomologyMap ℤ (m + 1) = d • LinearMap.id := by
  refine ⟨fun hd ↦ hd ▸ f.singularHomologyMap_eq_sphereDegree_smul hE, fun h ↦ ?_⟩
  have hab : (f.sphereDegree • LinearMap.id :
      ((TauCeti.singularChains ℤ).obj (TopCat.of (sphere (0 : E) 1))).homology (m + 1) →ₗ[ℤ] _) =
      d • LinearMap.id := (f.singularHomologyMap_eq_sphereDegree_smul hE).symm.trans h
  let R := ModuleCat.of.{0} ℤ ℤ
  have hEG : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (m + 2)))) :=
    hE.trans (TauCeti.finrank_euclideanSpace_ulift_fin.{0} (m + 2)).symm
  let e := (((TauCeti.reducedSingularHomologySuccIso R m).app _).symm ≪≫
    TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hEG (m + 1) ≪≫
    TauCeti.reducedSingularHomologySphereIso R
      ((EuclideanSpace.basisFun (ULift.{0} (Fin (m + 2))) ℝ).reindex Equiv.ulift)).toLinearEquiv
  have h2 := congrArg e (LinearMap.congr_fun hab (e.symm (1 : ℤ)))
  change e (f.sphereDegree • e.symm (1 : ℤ)) = e (d • e.symm (1 : ℤ)) at h2
  simpa [map_smul] using h2

end UnreducedHomologyBridge

end ContinuousMap

namespace TopCat.Hom

/-- Homological mapping degree `deg(f) ∈ ℤ` of an endomorphism
`f : TopCat.sphere n ⟶ TopCat.sphere n` in `TopCat`, extracted via
`TauCeti.reducedSingularHomologyTopCatSphereIso`. -/
def sphereDegree {n : ℕ} (f : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n) : ℤ :=
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let e := TauCeti.reducedSingularHomologyTopCatSphereIso.{w} R n
  ((e.inv ≫ (TauCeti.reducedSingularHomologyFunctor R n).map f ≫
    e.hom).hom (ULift.up 1)).down

/-- Explicit formula for `TopCat.Hom.sphereDegree`. -/
theorem sphereDegree_def {n : ℕ} (f : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n) :
    sphereDegree f =
      let R := ModuleCat.of ℤ (ULift.{w} ℤ)
      let e := TauCeti.reducedSingularHomologyTopCatSphereIso.{w} R n
      ((e.inv ≫ (TauCeti.reducedSingularHomologyFunctor R n).map f ≫
        e.hom).hom (ULift.up 1)).down := (rfl)

/-- Every endomorphism `f : TopCat.sphere n ⟶ TopCat.sphere n` acts on `n`-th reduced integral
singular homology by `(TopCat.Hom.sphereDegree f) • 𝟙 _`. -/
theorem reducedSingularHomologyFunctor_map_eq_sphereDegree_smul {n : ℕ}
    (f : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n) :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) n).map f =
      sphereDegree f • 𝟙 _ :=
  uliftInt_end_eq_zsmul
    (TauCeti.reducedSingularHomologyTopCatSphereIso.{w} (ModuleCat.of ℤ (ULift.{w} ℤ)) n)
    ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) n).map f)

/-- Characterization of `TopCat.Hom.sphereDegree` by the induced endomorphism on reduced integral
singular homology. -/
theorem sphereDegree_eq_iff {n : ℕ} (f : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n) {d : ℤ} :
    sphereDegree f = d ↔
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{w} ℤ)) n).map f =
        d • 𝟙 _ :=
  ⟨fun hd ↦ hd ▸ reducedSingularHomologyFunctor_map_eq_sphereDegree_smul f, fun h ↦
    uliftInt_zsmul_id_inj
      (TauCeti.reducedSingularHomologyTopCatSphereIso.{w} (ModuleCat.of ℤ (ULift.{w} ℤ)) n)
      ((reducedSingularHomologyFunctor_map_eq_sphereDegree_smul f).symm.trans h)⟩

/-- The identity morphism of `TopCat.sphere n` has mapping degree `1`. -/
@[simp]
theorem sphereDegree_id (n : ℕ) : sphereDegree (𝟙 (TopCat.sphere.{w} n)) = 1 := by
  rw [sphereDegree_eq_iff, CategoryTheory.Functor.map_id, one_smul]

/-- Mapping degree on `TopCat.sphere n` is multiplicative under categorical composition. -/
@[simp]
theorem sphereDegree_comp {n : ℕ} (f g : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n) :
    sphereDegree (f ≫ g) = sphereDegree f * sphereDegree g := by
  rw [sphereDegree_eq_iff, CategoryTheory.Functor.map_comp,
    reducedSingularHomologyFunctor_map_eq_sphereDegree_smul f,
    reducedSingularHomologyFunctor_map_eq_sphereDegree_smul g,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul, mul_comm]

/-- `TopCat.Hom.sphereDegree` agrees with `ContinuousMap.sphereDegree` after conjugating across
`TauCeti.diskBoundaryHomeomorph (n + 1)`. -/
theorem sphereDegree_eq_sphereDegree_conj_diskBoundaryHomeomorph {n : ℕ}
    (f : TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n) :
    sphereDegree f =
      (ContinuousMap.comp
        ⟨TauCeti.diskBoundaryHomeomorph.{w} (n + 1),
          (TauCeti.diskBoundaryHomeomorph.{w} (n + 1)).continuous⟩
        (f.hom.comp
          ⟨(TauCeti.diskBoundaryHomeomorph.{w} (n + 1)).symm,
            (TauCeti.diskBoundaryHomeomorph.{w} (n + 1)).symm.continuous⟩)).sphereDegree := by
  symm
  let h := TauCeti.diskBoundaryHomeomorph.{w} (n + 1)
  have hF : Module.finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) = n + 1 :=
    TauCeti.finrank_euclideanSpace_ulift_fin.{w} (n + 1)
  have : Nontrivial (EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) :=
    Module.nontrivial_of_finrank_eq_succ hF
  rw [ContinuousMap.sphereDegree_eq_iff _ hF]
  let iso : TopCat.sphere.{w} n ≅
      TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 1) :=
    TopCat.isoOfHomeo h
  have hconj : TopCat.ofHom (ContinuousMap.comp ⟨h, h.continuous⟩
        (f.hom.comp ⟨h.symm, h.symm.continuous⟩)) = iso.inv ≫ f ≫ iso.hom := by ext x; rfl
  rw [hconj, Functor.map_comp, Functor.map_comp,
    reducedSingularHomologyFunctor_map_eq_sphereDegree_smul f,
    Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, ← Functor.map_comp,
    iso.inv_hom_id, CategoryTheory.Functor.map_id]

end TopCat.Hom

/-! ### 2. Algebraic and homotopy calculus of `sphereDegree` -/

namespace ContinuousMap

section Calculus

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- The identity map of the unit sphere has degree `1`. -/
@[simp]
theorem sphereDegree_id : (ContinuousMap.id (sphere (0 : E) 1)).sphereDegree = 1 := by
  rw [sphereDegree_eq_iff _ finrank_sub_one_add_one, TopCat.ofHom_id,
    CategoryTheory.Functor.map_id, one_smul]

/-- Mapping degree is multiplicative under composition: `deg(g ∘ f) = deg(g) * deg(f)`. -/
@[simp]
theorem sphereDegree_comp (g f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    (g.comp f).sphereDegree = g.sphereDegree * f.sphereDegree := by
  have hE := finrank_sub_one_add_one (E := E)
  rw [sphereDegree_eq_iff _ hE, TopCat.ofHom_comp, CategoryTheory.Functor.map_comp,
    f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hE,
    g.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hE,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul, mul_comm]

/-- Homotopic continuous self-maps of the unit sphere have equal mapping degree. -/
theorem Homotopic.sphereDegree_eq {f g : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (h : f.Homotopic g) : f.sphereDegree = g.sphereDegree := by
  obtain ⟨H⟩ := h
  have hE := finrank_sub_one_add_one (E := E)
  rw [sphereDegree_eq_iff _ hE,
    TauCeti.reducedSingularHomologyFunctor_map_eq_of_homotopy _
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H _,
    g.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hE]

/-- Every constant self-map of the unit sphere has degree `0`. -/
@[simp]
theorem sphereDegree_const (c : sphere (0 : E) 1) :
    (ContinuousMap.const (sphere (0 : E) 1) c).sphereDegree = 0 := by
  have hE := finrank_sub_one_add_one (E := E)
  rw [sphereDegree_eq_iff _ hE, zero_smul]
  let n := Module.finrank ℝ E - 1
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let pt := TopCat.of PUnit.{w + 1}
  let u : TopCat.of (sphere (0 : E) 1) ⟶ pt := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let v : pt ⟶ TopCat.of (sphere (0 : E) 1) := TopCat.ofHom (ContinuousMap.const _ c)
  have hfac : TopCat.ofHom (ContinuousMap.const (sphere (0 : E) 1) c) = u ≫ v := rfl
  have hz : IsZero ((TauCeti.reducedSingularHomologyFunctor R n).obj pt) :=
    TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R pt n
  rw [hfac, CategoryTheory.Functor.map_comp,
    hz.eq_of_tgt ((TauCeti.reducedSingularHomologyFunctor R n).map u) 0, Limits.zero_comp]

/-- Every null-homotopic self-map of the unit sphere has degree `0`. -/
theorem Nullhomotopic.sphereDegree_eq_zero {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : f.Nullhomotopic) : f.sphereDegree = 0 := by
  obtain ⟨c, hc⟩ := hf
  exact hc.sphereDegree_eq.trans (sphereDegree_const c)

/-- A continuous self-map of the unit sphere omitting at least one point has degree `0`, since it
factors through the contractible punctured sphere. -/
theorem sphereDegree_eq_zero_of_notMem_range {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    {p : sphere (0 : E) 1} (hp : p ∉ Set.range f) : f.sphereDegree = 0 := by
  let g : C(sphere (0 : E) 1, ({p}ᶜ : Set (sphere (0 : E) 1))) :=
    ⟨fun x ↦ ⟨f x, fun hx ↦ hp ⟨x, Set.mem_singleton_iff.mp hx⟩⟩, f.continuous.subtype_mk _⟩
  have hfac : f = (ContinuousMap.mk (Subtype.val : ({p}ᶜ : Set (sphere (0 : E) 1)) →
      sphere (0 : E) 1) continuous_subtypeVal).comp g := rfl
  rw [hfac]
  have hnull := (TauCeti.nullhomotopic_inclusion_sphere_compl_singleton p).comp_left g
  exact hnull.sphereDegree_eq_zero

/-- Any continuous self-map of the unit sphere with nonzero degree is surjective. -/
theorem surjective_of_sphereDegree_ne_zero {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hd : f.sphereDegree ≠ 0) : Function.Surjective f := by
  intro p
  by_contra hp
  exact hd (f.sphereDegree_eq_zero_of_notMem_range (by simpa [Set.mem_range] using hp))

/-- The forward and backward maps of a self-homotopy equivalence of the unit sphere have degrees
multiplying to `1`. -/
theorem HomotopyEquiv.sphereDegree_mul_invFun (e : sphere (0 : E) 1 ≃ₕ sphere (0 : E) 1) :
    e.toFun.sphereDegree * e.invFun.sphereDegree = 1 := by
  rw [← sphereDegree_comp, e.right_inv.sphereDegree_eq, sphereDegree_id]

/-- A self-homotopy equivalence of the unit sphere has unit mapping degree (`±1`). -/
theorem HomotopyEquiv.isUnit_sphereDegree (e : sphere (0 : E) 1 ≃ₕ sphere (0 : E) 1) :
    IsUnit e.toFun.sphereDegree :=
  IsUnit.of_mul_eq_one e.invFun.sphereDegree e.sphereDegree_mul_invFun

/-- The mapping degree of a self-homotopy equivalence of the unit sphere is `1` or `-1`. -/
theorem HomotopyEquiv.sphereDegree_eq_one_or_neg_one (e : sphere (0 : E) 1 ≃ₕ sphere (0 : E) 1) :
    e.toFun.sphereDegree = 1 ∨ e.toFun.sphereDegree = -1 :=
  Int.isUnit_iff.mp e.isUnit_sphereDegree

/-- The mapping degree of a self-homotopy equivalence of the unit sphere has absolute value `1`. -/
@[simp]
theorem HomotopyEquiv.abs_sphereDegree (e : sphere (0 : E) 1 ≃ₕ sphere (0 : E) 1) :
    |e.toFun.sphereDegree| = 1 := by
  rcases e.sphereDegree_eq_one_or_neg_one with h | h <;> simp [h]

end Calculus

section DimensionInvariance

private lemma isEmpty_sphere_of_subsingleton {E : Type*} [NormedAddCommGroup E] [Subsingleton E] :
    IsEmpty (sphere (0 : E) 1) :=
  ⟨fun x ↦ by
    have hx0 : (x : E) = 0 := Subsingleton.elim _ _
    have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    rw [hx0, norm_zero] at hx1
    exact zero_ne_one hx1⟩

private lemma subsingleton_of_isEmpty_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsEmpty (sphere (0 : E) 1)) : Subsingleton E := by
  by_contra hns
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  exact h.false ⟨x, hx⟩

private lemma finrank_eq_of_sphere_homotopyEquiv_same_univ {E F : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    (e : sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  have hE := finrank_sub_one_add_one (E := E)
  have hF := finrank_sub_one_add_one (E := F)
  set n := Module.finrank ℝ E - 1
  set m := Module.finrank ℝ F - 1
  suffices hnm : n = m by omega
  by_contra hne
  let R := ModuleCat.of ℤ (ULift.{w} ℤ)
  have hFG : Module.finrank ℝ F =
      Module.finrank ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (m + 1)))) :=
    hF.trans (TauCeti.finrank_euclideanSpace_ulift_fin.{w} (m + 1)).symm
  have hzF : IsZero ((TauCeti.reducedSingularHomologyFunctor R n).obj
      (TopCat.of (sphere (0 : F) 1))) :=
    (TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne R
      (TauCeti.finrank_euclideanSpace_ulift_fin.{w} (m + 1)) hne).of_iso
      (TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hFG n)
  have hzR : IsZero R :=
    (hzF.of_iso (e.reducedSingularHomologyIso R n)).of_iso (sphereReducedHomologyIso (E := E)).symm
  have : Subsingleton (ULift.{w} ℤ) := ModuleCat.isZero_iff_subsingleton.mp hzR
  exact zero_ne_one (Subsingleton.elim (0 : ULift.{w} ℤ) 1)

/-- Homotopy dimension invariance of unit spheres across arbitrary universes and all finite
dimensions (including dimension `0`): if `sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1`, then
`Module.finrank ℝ E = Module.finrank ℝ F`. -/
theorem HomotopyEquiv.finrank_eq_of_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (e : sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  by_cases hE0 : Subsingleton E
  · have hEmptyE : IsEmpty (sphere (0 : E) 1) := isEmpty_sphere_of_subsingleton
    have hEmptyF : IsEmpty (sphere (0 : F) 1) := ⟨fun y ↦ hEmptyE.false (e.invFun y)⟩
    have : Subsingleton F := subsingleton_of_isEmpty_sphere hEmptyF
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE0
    obtain ⟨x₀, hx₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
    have : Nontrivial F := ⟨(e.toFun ⟨x₀, hx₀⟩ : F), 0,
      ne_zero_of_mem_unit_sphere (e.toFun ⟨x₀, hx₀⟩)⟩
    set m := Module.finrank ℝ E - 1
    set n := Module.finrank ℝ F - 1
    have hEm : Module.finrank ℝ E = m + 1 := finrank_sub_one_add_one (E := E)
    have hFn : Module.finrank ℝ F = n + 1 := finrank_sub_one_add_one (E := F)
    let h₁ := TauCeti.sphereHomeomorphOfFinrankEq
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)).trans hEm.symm)
    let h₂ := TauCeti.sphereHomeomorphOfFinrankEq
      (hFn.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm)
    have hmn := finrank_eq_of_sphere_homotopyEquiv_same_univ
      (h₁.toHomotopyEquiv.trans (e.trans h₂.toHomotopyEquiv))
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hmn
    exact hEm.trans (hmn.trans hFn.symm)

end DimensionInvariance

section Conjugation

variable {E F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]

/-- Conjugating a self-map `f` of `sphere (0 : E) 1` by a homotopy equivalence
`e : sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1` preserves `ContinuousMap.sphereDegree`. -/
theorem sphereDegree_conj_homotopyEquiv (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (e : sphere (0 : E) 1 ≃ₕ sphere (0 : F) 1) :
    (e.toFun.comp (f.comp e.invFun)).sphereDegree = f.sphereDegree := by
  have hEF : Module.finrank ℝ E = Module.finrank ℝ F := e.finrank_eq_of_sphere
  set n := Module.finrank ℝ E - 1
  have hE : Module.finrank ℝ E = n + 1 := finrank_sub_one_add_one (E := E)
  have hF : Module.finrank ℝ F = n + 1 := hEF.symm.trans hE
  rw [sphereDegree_eq_iff _ hF, TopCat.ofHom_comp, TopCat.ofHom_comp, Functor.map_comp,
    Functor.map_comp, f.reducedSingularHomologyFunctor_map_eq_sphereDegree_smul hE,
    ← e.reducedSingularHomologyIso_inv, ← e.reducedSingularHomologyIso_hom,
    Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp, Iso.inv_hom_id]

/-- Conjugating a self-map `f` of `sphere (0 : E) 1` by a homeomorphism
`h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1` preserves `ContinuousMap.sphereDegree`. -/
theorem sphereDegree_conj_homeomorph (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    (ContinuousMap.comp ⟨h, h.continuous⟩
      (f.comp ⟨h.symm, h.symm.continuous⟩)).sphereDegree = f.sphereDegree :=
  f.sphereDegree_conj_homotopyEquiv h.toHomotopyEquiv

end Conjugation

end ContinuousMap

namespace Homeomorph

section SphereHomeomorph

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- Every self-homeomorphism of the unit sphere has unit mapping degree (`±1`). -/
theorem isUnit_sphereDegree (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    IsUnit (⟨h, h.continuous⟩ : C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree :=
  h.toHomotopyEquiv.isUnit_sphereDegree

/-- The mapping degree of a self-homeomorphism of the unit sphere is `1` or `-1`. -/
theorem sphereDegree_eq_one_or_neg_one (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    (⟨h, h.continuous⟩ : C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree = 1 ∨
      (⟨h, h.continuous⟩ : C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree = -1 :=
  h.toHomotopyEquiv.sphereDegree_eq_one_or_neg_one

/-- The mapping degree of a self-homeomorphism of the unit sphere has absolute value `1`. -/
@[simp]
theorem abs_sphereDegree (h : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    |(⟨h, h.continuous⟩ : C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree| = 1 :=
  h.toHomotopyEquiv.abs_sphereDegree

end SphereHomeomorph

/-- Homeomorphism dimension invariance of unit spheres across arbitrary universes and all finite
dimensions (including dimension `0`): if `sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1`, then
`Module.finrank ℝ E = Module.finrank ℝ F`. -/
theorem finrank_eq_of_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1) :
    Module.finrank ℝ E = Module.finrank ℝ F :=
  h.toHomotopyEquiv.finrank_eq_of_sphere

end Homeomorph

/-! ### 3. Orthogonal maps, reflections, antipodal parity, and fixed-point-free maps -/

namespace ContinuousMap

section Orthogonal

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- The restriction of a linear isometry `u : E →ₗᵢ[ℝ] E` to the unit sphere has mapping degree
`sign (det u)`. -/
theorem sphereDegree_unitSphereMap (u : E →ₗᵢ[ℝ] E) :
    (⟨u.unitSphereMap, u.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree =
      SignType.sign (LinearMap.det u.toLinearMap) := by
  have hE := finrank_sub_one_add_one (E := E)
  rw [sphereDegree_eq_iff _ hE]
  exact TauCeti.reducedSingularHomologyFunctor_map_unitSphereMap _ hE u

/-- Reflection across the hyperplane orthogonal to a nonzero vector `v` induces a map of degree `-1`
on the unit sphere. -/
@[simp]
theorem sphereDegree_reflection {v : E} (hv : v ≠ 0) :
    (⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
      (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree = -1 := by
  have hE := finrank_sub_one_add_one (E := E)
  rw [sphereDegree_eq_iff _ hE, neg_one_smul]
  exact TauCeti.reducedSingularHomologyFunctor_map_reflection_unitSphereMap _ hE hv

end Orthogonal

end ContinuousMap

namespace TopCat.Hom

/-- An orthogonal equivalence `g` of `EuclideanSpace ℝ (Fin (n + 1))` acts on `TopCat.sphere n` with
degree `sign (det g)`. -/
@[simp]
theorem sphereDegree_diskBoundaryMap {n : ℕ}
    (g : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDegree (g.diskBoundaryMap.{w}) = SignType.sign (LinearMap.det g.toLinearMap) :=
  (sphereDegree_eq_iff g.diskBoundaryMap.{w}).mpr
    (TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryMap _ g)

/-- The antipodal map `TauCeti.diskBoundaryNeg (n + 1)` on `TopCat.sphere n` has degree
`(-1) ^ (n + 1)`. -/
@[simp]
theorem sphereDegree_diskBoundaryNeg (n : ℕ) :
    sphereDegree (TauCeti.diskBoundaryNeg.{w} (n + 1)) = (-1 : ℤ) ^ (n + 1) :=
  (sphereDegree_eq_iff (TauCeti.diskBoundaryNeg.{w} (n + 1))).mpr
    (TauCeti.reducedSingularHomologyFunctor_map_diskBoundaryNeg _ n)

end TopCat.Hom

namespace ContinuousMap

section AntipodalDef

/-- Bundled antipodal map `x ↦ -x` on the unit sphere `Metric.sphere (0 : E) 1`. -/
def sphereAntipodal (E : Type*) [SeminormedAddCommGroup E] :
    C(sphere (0 : E) 1, sphere (0 : E) 1) := ⟨Neg.neg, continuous_neg⟩

/-- Explicit definition of `ContinuousMap.sphereAntipodal`. -/
theorem sphereAntipodal_def (E : Type*) [SeminormedAddCommGroup E] :
    sphereAntipodal E = ⟨Neg.neg, continuous_neg⟩ := (rfl)

/-- Evaluation of `ContinuousMap.sphereAntipodal` sends `x` to `-x`. -/
@[simp, grind =]
theorem sphereAntipodal_apply {E : Type*} [SeminormedAddCommGroup E] (x : sphere (0 : E) 1) :
    sphereAntipodal E x = -x := (rfl)

/-- The antipodal map is an involution: composing it with itself gives the identity. -/
@[simp]
theorem sphereAntipodal_comp_self (E : Type*) [SeminormedAddCommGroup E] :
    (sphereAntipodal E).comp (sphereAntipodal E) = ContinuousMap.id (sphere (0 : E) 1) := by
  ext x : 1; exact neg_neg x

end AntipodalDef

section SegmentHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every fixed-point-free continuous self-map of the unit sphere (`∀ x, f x ≠ x`) is homotopic to
the antipodal map `ContinuousMap.sphereAntipodal E`. -/
theorem homotopic_sphereAntipodal_of_forall_ne {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : ∀ x, f x ≠ x) : f.Homotopic (sphereAntipodal E) :=
  homotopic_of_forall_ne_neg fun x h ↦ hf x (Subtype.ext (by simpa using h))

/-- Every continuous self-map of the unit sphere without antipodal points (`∀ x, f x ≠ -x`) is
homotopic to the identity map. -/
theorem homotopic_id_of_forall_ne_neg {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : ∀ x, f x ≠ -x) : f.Homotopic (ContinuousMap.id (sphere (0 : E) 1)) :=
  homotopic_of_forall_ne_neg fun x h ↦ hf x (Subtype.ext h)

end SegmentHomotopy

section AntipodalDegree

private def planeRotPi (m : ℕ) (t : ℝ) (w : Fin m × Fin 2 → ℝ) : Fin m × Fin 2 → ℝ
  | (i, 0) => Real.cos (Real.pi * t) * w (i, 0) - Real.sin (Real.pi * t) * w (i, 1)
  | (i, 1) => Real.sin (Real.pi * t) * w (i, 0) + Real.cos (Real.pi * t) * w (i, 1)

private lemma planeRotPi_zero (m : ℕ) (w : Fin m × Fin 2 → ℝ) : planeRotPi m 0 w = w := by
  ext ⟨i, k⟩; fin_cases k <;> simp [planeRotPi]

private lemma planeRotPi_one (m : ℕ) (w : Fin m × Fin 2 → ℝ) : planeRotPi m 1 w = -w := by
  ext ⟨i, k⟩; fin_cases k <;> simp [planeRotPi]

private lemma planeRotPi_neg_comp (m : ℕ) (t : ℝ) (w : Fin m × Fin 2 → ℝ) :
    planeRotPi m (-t) (planeRotPi m t w) = w := by
  ext ⟨i, k⟩
  fin_cases k
  · change Real.cos (Real.pi * -t) * planeRotPi m t w (i, 0) -
        Real.sin (Real.pi * -t) * planeRotPi m t w (i, 1) = w (i, 0)
    simp only [planeRotPi, mul_neg, Real.cos_neg, Real.sin_neg]
    linear_combination w (i, 0) * Real.cos_sq_add_sin_sq (Real.pi * t)
  · change Real.sin (Real.pi * -t) * planeRotPi m t w (i, 0) +
        Real.cos (Real.pi * -t) * planeRotPi m t w (i, 1) = w (i, 1)
    simp only [planeRotPi, mul_neg, Real.cos_neg, Real.sin_neg]
    linear_combination w (i, 1) * Real.cos_sq_add_sin_sq (Real.pi * t)

private lemma planeRotPi_ne_zero {m : ℕ} {t : ℝ} {w : Fin m × Fin 2 → ℝ} (hw : w ≠ 0) :
    planeRotPi m t w ≠ 0 := by
  intro h0; refine hw ?_; rw [← planeRotPi_neg_comp m t w, h0]
  ext ⟨i, k⟩; fin_cases k <;> simp [planeRotPi]

private lemma continuous_planeRotPi {Y : Type*} [TopologicalSpace Y] (m : ℕ)
    {τ : Y → ℝ} {ω : Y → Fin m × Fin 2 → ℝ} (hτ : Continuous τ) (hω : Continuous ω) :
    Continuous (fun y ↦ planeRotPi m (τ y) (ω y)) := by
  refine continuous_pi fun ⟨i, k⟩ ↦ ?_; fin_cases k <;> simp only [planeRotPi] <;> fun_prop

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- Every continuous self-map of the unit sphere without antipodal points (`∀ x, f x ≠ -x`) has
mapping degree `1`. -/
theorem sphereDegree_eq_one_of_forall_ne_neg {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : ∀ x, f x ≠ -x) : f.sphereDegree = 1 :=
  (homotopic_id_of_forall_ne_neg hf).sphereDegree_eq.trans sphereDegree_id

/-- The antipodal map on the unit sphere of any nontrivial finite-dimensional real normed space `E`
has mapping degree `(-1) ^ (Module.finrank ℝ E)`. -/
@[simp]
theorem sphereDegree_sphereAntipodal :
    (sphereAntipodal E).sphereDegree = (-1 : ℤ) ^ Module.finrank ℝ E := by
  set n := Module.finrank ℝ E - 1
  have hE : Module.finrank ℝ E = n + 1 := finrank_sub_one_add_one (E := E)
  let F := EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))
  have hF : Module.finrank ℝ F = n + 1 := TauCeti.finrank_euclideanSpace_ulift_fin.{w} (n + 1)
  have : Nontrivial F := Module.nontrivial_of_finrank_eq_succ hF
  have hEF : Module.finrank ℝ E = Module.finrank ℝ F := hE.trans hF.symm
  let h := TauCeti.sphereHomeomorphOfFinrankEq hEF
  let g : C(sphere (0 : F) 1, sphere (0 : F) 1) :=
    ContinuousMap.comp ⟨h, h.continuous⟩
      ((sphereAntipodal E).comp ⟨h.symm, h.symm.continuous⟩)
  have hg_deg : g.sphereDegree = (sphereAntipodal E).sphereDegree :=
    (sphereAntipodal E).sphereDegree_conj_homeomorph h
  have hg_free : ∀ y : sphere (0 : F) 1, g y ≠ y := fun y hy ↦
    ne_neg_of_mem_unit_sphere ℝ (h.symm y)
      (by simpa [g] using (congrArg h.symm hy).symm)
  have hF_neg : (sphereAntipodal F).sphereDegree = (-1 : ℤ) ^ (n + 1) := by
    rw [sphereDegree_eq_iff _ hF, sphereAntipodal_def]
    exact TauCeti.reducedSingularHomologyFunctor_map_sphere_neg _ hF
  rw [← hg_deg, (homotopic_sphereAntipodal_of_forall_ne hg_free).sphereDegree_eq, hF_neg, hE]

/-- Every fixed-point-free continuous self-map of the unit sphere (`∀ x, f x ≠ x`) has mapping
degree `(-1) ^ (Module.finrank ℝ E)`. -/
theorem sphereDegree_eq_of_forall_ne {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : ∀ x, f x ≠ x) : f.sphereDegree = (-1 : ℤ) ^ Module.finrank ℝ E :=
  (homotopic_sphereAntipodal_of_forall_ne hf).sphereDegree_eq.trans sphereDegree_sphereAntipodal

/-- **Antipodal parity theorem**: on the unit sphere of any nontrivial finite-dimensional real
normed space `E`, the antipodal map is homotopic to the identity if and only if
`Module.finrank ℝ E` is even. -/
theorem homotopic_sphereAntipodal_id_iff :
    (sphereAntipodal E).Homotopic (ContinuousMap.id (sphere (0 : E) 1)) ↔
      Even (Module.finrank ℝ E) := by
  refine ⟨fun h ↦ ?_, fun heven ↦ ?_⟩
  · have hdeg := h.sphereDegree_eq
    rw [sphereDegree_sphereAntipodal, sphereDegree_id] at hdeg
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp hdeg
  · obtain ⟨m, hm0⟩ := heven
    have hm : Module.finrank ℝ E = m * 2 := by omega
    let b : Module.Basis (Fin m × Fin 2) ℝ E :=
      (Module.finBasisOfFinrankEq ℝ E hm).reindex finProdFinEquiv.symm
    let L : E ≃L[ℝ] (Fin m × Fin 2 → ℝ) := b.equivFun.toContinuousLinearEquiv
    let G : I × sphere (0 : E) 1 → E := fun z ↦
      L.symm (planeRotPi m (1 - (z.1 : ℝ)) (L (z.2 : E)))
    have hG_cont : Continuous G :=
      L.symm.continuous.comp <|
        continuous_planeRotPi m (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))
          (L.continuous.comp (continuous_subtypeVal.comp continuous_snd))
    have hG_ne : ∀ z, G z ≠ 0 := fun z hz ↦
      planeRotPi_ne_zero
        (fun h0 ↦ ne_zero_of_mem_unit_sphere z.2 (L.injective (h0.trans (map_zero L).symm)))
        (L.symm.injective (hz.trans (map_zero L.symm).symm))
    refine ⟨{
      toFun := TauCeti.normalizeToSphere G hG_cont hG_ne
      continuous_toFun := (TauCeti.normalizeToSphere G hG_cont hG_ne).continuous
      map_zero_left x := Subtype.ext <| by
        simp [G, planeRotPi_one,
          normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)]
      map_one_left x := Subtype.ext <| by
        simp [G, planeRotPi_zero,
          normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)] }⟩

/-- If `f.sphereDegree ≠ (-1) ^ (Module.finrank ℝ E)`, then `f` has a fixed point on the unit
sphere. -/
theorem exists_eq_of_sphereDegree_ne {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (h : f.sphereDegree ≠ (-1 : ℤ) ^ Module.finrank ℝ E) : ∃ x, f x = x := by
  by_contra! hf; exact h (f.sphereDegree_eq_of_forall_ne hf)

/-- If `f.sphereDegree ≠ 1`, then `f` sends at least one point of the unit sphere to its
antipode. -/
theorem exists_eq_neg_of_sphereDegree_ne_one {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (h : f.sphereDegree ≠ 1) : ∃ x, f x = -x := by
  by_contra! hf; exact h (f.sphereDegree_eq_one_of_forall_ne_neg hf)

/-- On an even-dimensional sphere (`Odd (Module.finrank ℝ E)`), every continuous self-map either has
a fixed point or sends some point to its antipode. -/
theorem exists_eq_or_exists_eq_neg_of_odd_finrank (hodd : Odd (Module.finrank ℝ E))
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    (∃ x, f x = x) ∨ (∃ x, f x = -x) := by
  by_cases h : f.sphereDegree = -1
  · exact Or.inr (f.exists_eq_neg_of_sphereDegree_ne_one (by omega))
  · exact Or.inl (f.exists_eq_of_sphereDegree_ne (by rwa [hodd.neg_one_pow]))

/-- Every null-homotopic self-map of the unit sphere has both a fixed point and an antipodal
point. -/
theorem Nullhomotopic.exists_eq_and_exists_eq_neg {f : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    (hf : f.Nullhomotopic) : (∃ x, f x = x) ∧ (∃ x, f x = -x) := by
  have hd : f.sphereDegree = 0 := hf.sphereDegree_eq_zero
  refine ⟨f.exists_eq_of_sphereDegree_ne ?_, f.exists_eq_neg_of_sphereDegree_ne_one (by omega)⟩
  rw [hd]; exact (pow_ne_zero _ (by norm_num)).symm

end AntipodalDegree

end ContinuousMap

/-! ### Free topological group actions on even-dimensional spheres -/

namespace TauCeti

section FreeSphereAction

variable {G : Type*} [Group G] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MulAction G (sphere (0 : E) 1)]
  [ContinuousConstSMul G (sphere (0 : E) 1)]

/-- Group homomorphism `G →* ℤˣ` sending each group element `g` acting continuously on
`sphere (0 : E) 1` to the mapping degree of `x ↦ g • x`. -/
def sphereActionDegreeHom : G →* ℤˣ :=
  MonoidHom.toHomUnits
    { toFun g := (⟨fun x ↦ g • x, continuous_const_smul g⟩ :
        C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree
      map_one' := by
        rw [(ContinuousMap.ext (one_smul G) :
          (⟨fun x : sphere (0 : E) 1 ↦ (1 : G) • x, continuous_const_smul 1⟩ :
            C(sphere (0 : E) 1, sphere (0 : E) 1)) = ContinuousMap.id _)]
        exact ContinuousMap.sphereDegree_id
      map_mul' g₁ g₂ := by
        rw [(ContinuousMap.ext (mul_smul g₁ g₂) :
          (⟨fun x : sphere (0 : E) 1 ↦ (g₁ * g₂) • x, continuous_const_smul (g₁ * g₂)⟩ :
            C(sphere (0 : E) 1, sphere (0 : E) 1)) =
            ContinuousMap.comp ⟨fun x ↦ g₁ • x, continuous_const_smul g₁⟩
              ⟨fun x ↦ g₂ • x, continuous_const_smul g₂⟩)]
        exact ContinuousMap.sphereDegree_comp _ _ }

/-- Explicit definition of `TauCeti.sphereActionDegreeHom`. -/
theorem sphereActionDegreeHom_def :
    sphereActionDegreeHom (G := G) (E := E) =
      MonoidHom.toHomUnits
        { toFun g := (⟨fun x ↦ g • x, continuous_const_smul g⟩ :
            C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree
          map_one' := by
            rw [(ContinuousMap.ext (one_smul G) :
              (⟨fun x : sphere (0 : E) 1 ↦ (1 : G) • x, continuous_const_smul 1⟩ :
                C(sphere (0 : E) 1, sphere (0 : E) 1)) = ContinuousMap.id _)]
            exact ContinuousMap.sphereDegree_id
          map_mul' g₁ g₂ := by
            rw [(ContinuousMap.ext (mul_smul g₁ g₂) :
              (⟨fun x : sphere (0 : E) 1 ↦ (g₁ * g₂) • x, continuous_const_smul (g₁ * g₂)⟩ :
                C(sphere (0 : E) 1, sphere (0 : E) 1)) =
                ContinuousMap.comp ⟨fun x ↦ g₁ • x, continuous_const_smul g₁⟩
                  ⟨fun x ↦ g₂ • x, continuous_const_smul g₂⟩)]
            exact ContinuousMap.sphereDegree_comp _ _ } := (rfl)

/-- The integer degree associated to `g : G` via `TauCeti.sphereActionDegreeHom` equals the
mapping degree of `x ↦ g • x`. -/
@[simp, grind =]
theorem coe_sphereActionDegreeHom_apply (g : G) :
    ((sphereActionDegreeHom (G := G) (E := E) g : ℤˣ) : ℤ) =
      (⟨fun x ↦ g • x, continuous_const_smul g⟩ :
        C(sphere (0 : E) 1, sphere (0 : E) 1)).sphereDegree := (rfl)

/-- If a group `G` acts freely by homeomorphisms on an even-dimensional unit sphere
(`Odd (Module.finrank ℝ E)`), then `TauCeti.sphereActionDegreeHom : G →* ℤˣ` is injective. -/
theorem injective_sphereActionDegreeHom_of_odd_finrank (hodd : Odd (Module.finrank ℝ E))
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x ≠ x) :
    Function.Injective (sphereActionDegreeHom (G := G) (E := E)) := by
  intro g₁ g₂ hEq
  by_contra hne
  have hg : g₁ * g₂⁻¹ ≠ 1 := mt mul_inv_eq_one.mp hne
  have h1 : sphereActionDegreeHom (G := G) (E := E) (g₁ * g₂⁻¹) = 1 := by
    rw [map_mul, map_inv, hEq, mul_inv_cancel]
  have hval := congrArg Units.val h1
  rw [coe_sphereActionDegreeHom_apply,
    ContinuousMap.sphereDegree_eq_of_forall_ne (hfree (g₁ * g₂⁻¹) hg), hodd.neg_one_pow] at hval
  norm_num at hval

/-- Any group acting freely by homeomorphisms on an even-dimensional sphere
(`Odd (Module.finrank ℝ E)`) is finite. -/
theorem finite_of_odd_finrank_of_smul_ne (hodd : Odd (Module.finrank ℝ E))
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x ≠ x) : Finite G :=
  Finite.of_injective _ (injective_sphereActionDegreeHom_of_odd_finrank hodd hfree)

/-- **Free group actions on even-dimensional spheres have order at most `2`**: if a group `G` acts
freely and continuously on `sphere (0 : E) 1` with `Odd (Module.finrank ℝ E)`, then
`Nat.card G ≤ 2`. -/
theorem natCard_le_two_of_odd_finrank_of_smul_ne (hodd : Odd (Module.finrank ℝ E))
    (hfree : ∀ g : G, g ≠ 1 → ∀ x : sphere (0 : E) 1, g • x ≠ x) : Nat.card G ≤ 2 := by
  have hle := Nat.card_le_card_of_injective (sphereActionDegreeHom (G := G) (E := E))
    (injective_sphereActionDegreeHom_of_odd_finrank hodd hfree)
  have hZ : Nat.card ℤˣ = 2 := by simp [Nat.card_eq_fintype_card]
  omega

end FreeSphereAction

section FreeActionWitnesses

private lemma realUnitSphere_eq_one_or_neg_one (u : sphere (0 : ℝ) 1) :
    (u : ℝ) = 1 ∨ (u : ℝ) = -1 := by
  have hpair : sphere (0 : ℝ) 1 = {(1 : ℝ), -1} :=
    sphere_eq_pair_of_finrank_eq_one (Module.finrank_self ℝ) (by simp)
  have hu : (u : ℝ) ∈ ({(1 : ℝ), -1} : Set ℝ) := hpair ▸ u.property
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hu

/-- The nontrivial real unit-scalar group `sphere (0 : ℝ) 1 = {1, -1}` has cardinality `2`. -/
theorem natCard_realUnitSphere_eq_two : Nat.card (sphere (0 : ℝ) 1) = 2 := by
  let e : Bool ≃ sphere (0 : ℝ) 1 :=
    { toFun b := if b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
      invFun u := decide ((u : ℝ) = 1)
      left_inv b := by
        cases b
        · norm_num
        · simp
      right_inv u := by
        rcases realUnitSphere_eq_one_or_neg_one u with hu | hu
        · exact Subtype.ext (by simp [hu])
        · have h1 : (-1 : ℝ) ≠ 1 := by norm_num
          exact Subtype.ext (by simp [hu, h1]) }
  simpa using Nat.card_congr e.symm

/-- The `0`-sphere `sphere (0 : ℝ) 1` is nontrivial, witnessed by `1 ≠ -1`. -/
scoped instance instNontrivialRealUnitSphere : Nontrivial (sphere (0 : ℝ) 1) :=
  ⟨⟨1, by simp⟩, ⟨-1, by simp⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩

/-- Active `[Nontrivial]` witness achieving `Nat.card G = 2` in
`TauCeti.natCard_le_two_of_odd_finrank_of_smul_ne`: the nontrivial group `sphere (0 : ℝ) 1` acts
freely on `S² = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem realUnitSphere_smul_ne_on_fin_three (g : sphere (0 : ℝ) 1) (hg : g ≠ 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : g • x ≠ x := by
  rcases realUnitSphere_eq_one_or_neg_one g with h1 | hm1
  · exact absurd (Subtype.ext h1) hg
  · intro hfix
    have hval := congrArg Subtype.val hfix
    rw [Sphere.coe_sphere_smul, hm1, neg_one_smul] at hval
    exact ne_neg_of_mem_unit_sphere ℝ x (Subtype.ext hval.symm)

end FreeActionWitnesses

end TauCeti

end
