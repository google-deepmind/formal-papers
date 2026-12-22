module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Analysis.Complex.Basic

/-!
# Topological Analytification of Schemes

For a commutative ring `K` and a scheme `X` over `Spec K`, this module defines the space
`X.Analytification K` of `K`-valued points (sections `Spec K ⟶ X` of the structure morphism
`X ↘ Spec K`) and equips it with the local-section evaluation topology when `K` is a topological
ring.

Over a topological field `K`, we construct the continuous comparison map
`Scheme.Analytification.toScheme : X.Analytification K → X` to the underlying Zariski topological
space, establish the bijection with closed points when `K` is algebraically closed and
`X ↘ Spec K` is locally of finite type, and prove that open immersions over `Spec K` induce open
topological embeddings on analytifications.

## Main declarations

- `AlgebraicGeometry.Scheme.Analytification`: `K`-points of `X` over `Spec K`.
- `AlgebraicGeometry.Scheme.Analytification.evalSection`: evaluation of a local section
  `s ∈ Γ(X, U)` at `p : X.Analytification K` satisfying `⊤ ≤ p.hom ⁻¹ᵁ U`.
- `AlgebraicGeometry.Scheme.Analytification.evalTop`: evaluation of global sections `Γ(X, ⊤) →+* K`.
- `AlgebraicGeometry.Scheme.Analytification.evalTopAlgHom`: global section evaluation bundled as a
  `K`-algebra homomorphism `Γ(X, ⊤) →ₐ[K] K`.
- `AlgebraicGeometry.Scheme.Analytification.globalSectionsAlgebra`: canonical `K`-algebra structure
  on `Γ(X, ⊤)` induced by `X ↘ Spec K`.
- `AlgebraicGeometry.Scheme.Analytification.basicSet`: subbasic sets cut out by local section
  evaluation into subsets of `K`.
- `AlgebraicGeometry.Scheme.Analytification.instUniqueAnalytificationSelf`: uniqueness of the
  `K`-point of `Spec K` over itself.
- `AlgebraicGeometry.Scheme.Analytification.instTopologicalSpaceAnalytification`: the analytic
  (fine) topology on `X.Analytification K`.
- `AlgebraicGeometry.Scheme.Analytification.toScheme`: comparison map `X.Analytification K → X`
  evaluating at the closed point of `Spec K` over a field `K`.
- `AlgebraicGeometry.Scheme.Analytification.toClosedPointsEquiv`: bijection
  `X.Analytification K ≃ closedPoints X` over an algebraically closed field for locally of finite
  type `K`-schemes.
- `AlgebraicGeometry.Scheme.Hom.analytificationMap`: functorial action of a `Spec K`-morphism
  `f : X ⟶ Y` on analytifications.
- `AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap`: `analytificationMap` bundled as a
  continuous map.
- `AlgebraicGeometry.Scheme.Iso.analytificationHomeomorph`: homeomorphism of analytifications
  induced by an isomorphism over `Spec K`.
- `AlgebraicGeometry.Scheme.Hom.isOpenEmbedding_analytificationMap`: open immersions over `Spec K`
  induce open embeddings on analytifications.
- `AlgebraicGeometry.compactSpace_analytification_spec_complex`: compactness witness for
  `(Spec ℂ).Analytification ℂ`.
- `AlgebraicGeometry.nontrivial_analytification_spec_prod_complex`: non-vacuity witness showing
  `(Spec (ℂ × ℂ)).Analytification ℂ` is nontrivial.

## References

* Paolo Dolce, Francesco Tropeano, *Relative monodromy of ramified sections on abelian schemes*,
  arXiv:2407.19476 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

/-- The space of `K`-valued points of a scheme `X` over `Spec K`, consisting of scheme morphisms
`Spec K ⟶ X` that are sections of the structure morphism `X ↘ Spec K`. -/
def Scheme.Analytification (K : Type u) [CommRing K] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of K))] : Type u :=
  { p : Spec (.of K) ⟶ X // p ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) }

namespace Scheme.Analytification

section CommRing

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Constructs a point of `X.Analytification K` from a morphism `Spec K ⟶ X` and proof that it is
a section of `X ↘ Spec K`. -/
def mk (hom : Spec (.of K) ⟶ X) (hover : hom ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    X.Analytification K :=
  ⟨hom, hover⟩

/-- The underlying scheme morphism `Spec K ⟶ X` of a point in `X.Analytification K`. -/
def hom (p : X.Analytification K) : Spec (.of K) ⟶ X := p.val

/-- The underlying morphism `p.hom : Spec K ⟶ X` is a section of `X ↘ Spec K`. -/
@[reassoc (attr := simp)]
theorem over (p : X.Analytification K) : p.hom ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := p.property

/-- Two `K`-points are equal if their underlying scheme morphisms are equal. -/
@[ext]
theorem ext {p q : X.Analytification K} (h : p.hom = q.hom) : p = q := Subtype.ext h

/-- Projection to the underlying scheme morphism is injective. -/
theorem hom_injective : Function.Injective (hom (K := K) (X := X)) := fun _ _ ↦ ext

/-- Projecting a constructed `K`-point `mk hom hover` to its underlying morphism recovers `hom`. -/
@[simp, grind =]
theorem mk_hom (hom : Spec (.of K) ⟶ X) (hover : hom ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) :
    (mk hom hover).hom = hom := rfl

/-- Reconstructing a `K`-point `p` from `p.hom` and `p.over` recovers `p`. -/
@[simp, grind =]
theorem eta (p : X.Analytification K) : mk p.hom p.over = p := rfl

/-- Evaluates a local section `s ∈ Γ(X, U)` at a point `p : X.Analytification K` satisfying
`⊤ ≤ p.hom ⁻¹ᵁ U`, pulling `s` back to `Γ(Spec K, ⊤)` and identifying with `K` via
`Scheme.ΓSpecIso`. -/
noncomputable def evalSection (p : X.Analytification K) (U : X.Opens)
    (hp : ⊤ ≤ p.hom ⁻¹ᵁ U) : Γ(X, U) →+* K :=
  (p.hom.app U ≫ (Spec (.of K)).presheaf.map (homOfLE hp).op ≫
    (Scheme.ΓSpecIso (.of K)).hom).hom

/-- Unfolding lemma for `evalSection` in terms of `p.hom.app`, restriction, and
`Scheme.ΓSpecIso`. -/
theorem evalSection_def (p : X.Analytification K) (U : X.Opens) (hp : ⊤ ≤ p.hom ⁻¹ᵁ U) :
    p.evalSection U hp =
      (p.hom.app U ≫ (Spec (.of K)).presheaf.map (homOfLE hp).op ≫
        (Scheme.ΓSpecIso (.of K)).hom).hom := rfl

/-- Formula for evaluating a local section `s ∈ Γ(X, U)` at a `K`-point `p` satisfying
`⊤ ≤ p.hom ⁻¹ᵁ U`. -/
theorem evalSection_apply (p : X.Analytification K) (U : X.Opens) (hp : ⊤ ≤ p.hom ⁻¹ᵁ U)
    (s : Γ(X, U)) :
    p.evalSection U hp s =
      (Scheme.ΓSpecIso (.of K)).hom ((Spec (.of K)).presheaf.map (homOfLE hp).op (p.hom.app U s)) :=
  rfl

/-- Local section evaluation is compatible with restriction of sections from `U` to a smaller
Zariski open `V ≤ U`. -/
@[simp, grind =]
theorem evalSection_res {V U : X.Opens} (hVU : V ≤ U) (p : X.Analytification K)
    (hV : ⊤ ≤ p.hom ⁻¹ᵁ V) (hU : ⊤ ≤ p.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    p.evalSection V hV (X.presheaf.map (homOfLE hVU).op s) = p.evalSection U hU s := by
  have hcomm :
      X.presheaf.map (homOfLE hVU).op ≫ p.hom.app V ≫
          (Spec (.of K)).presheaf.map (homOfLE hV).op =
        p.hom.app U ≫ (Spec (.of K)).presheaf.map (homOfLE hU).op := by
    rw [p.hom.naturality_assoc, ← Functor.map_comp]
    congr 2
  exact congrArg (fun f : Γ(X, U) ⟶ .of K ↦ f s)
    (congrArg (· ≫ (Scheme.ΓSpecIso (.of K)).hom) hcomm)

/-- Evaluates a global section `s ∈ Γ(X, ⊤)` at `p : X.Analytification K`. -/
noncomputable def evalTop (p : X.Analytification K) : Γ(X, ⊤) →+* K :=
  p.evalSection ⊤ (fun _ _ ↦ trivial)

/-- Unfolding lemma identifying global section evaluation `evalTop` with `evalSection` on `⊤`. -/
theorem evalTop_def (p : X.Analytification K) :
    p.evalTop = p.evalSection ⊤ (fun _ _ ↦ trivial) := rfl

/-- Evaluating a global section via `evalSection ⊤ hp` coincides with `evalTop`. -/
@[simp, grind =]
theorem evalSection_top (p : X.Analytification K) (hp : ⊤ ≤ p.hom ⁻¹ᵁ ⊤) :
    p.evalSection ⊤ hp = p.evalTop := rfl

/-- Global section evaluation factors through `p.hom.appTop` and `Scheme.ΓSpecIso`. -/
theorem evalTop_eq_appTop (p : X.Analytification K) :
    p.evalTop = (p.hom.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom).hom := by
  change (p.hom.app ⊤ ≫ (Spec (.of K)).presheaf.map _ ≫ (Scheme.ΓSpecIso (.of K)).hom).hom = _
  rw [Scheme.Hom.appTop]
  congr 3

/-- Applying `evalTop` to a global section `s ∈ Γ(X, ⊤)` sends `s` through `p.hom.appTop` and
`Scheme.ΓSpecIso`. -/
theorem evalTop_apply (p : X.Analytification K) (s : Γ(X, ⊤)) :
    p.evalTop s = (Scheme.ΓSpecIso (.of K)).hom (p.hom.appTop s) := by
  rw [evalTop_eq_appTop]
  rfl

/-- Evaluating the pullback of `a ∈ Γ(Spec K, ⊤)` along `X ↘ Spec K` recovers its image under
`Scheme.ΓSpecIso`. -/
@[simp, grind =]
theorem evalTop_appTop_over (p : X.Analytification K) (a : Γ(Spec (.of K), ⊤)) :
    p.evalTop ((X ↘ Spec (.of K)).appTop a) = (Scheme.ΓSpecIso (.of K)).hom a := by
  rw [evalTop_apply]
  have hover := congrArg (fun f : Spec (.of K) ⟶ Spec (.of K) ↦
    (Scheme.ΓSpecIso (.of K)).hom (f.appTop a)) p.over
  simpa only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, Scheme.Hom.id_appTop,
    CategoryTheory.id_apply] using hover

/-- Global section evaluation at `p : X.Analytification K` bundled as a `K`-algebra homomorphism
`Γ(X, ⊤) →ₐ[K] K` when the `K`-algebra structure on `Γ(X, ⊤)` agrees with `X ↘ Spec K`. -/
noncomputable def evalTopAlgHom [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom)
    (p : X.Analytification K) : Γ(X, ⊤) →ₐ[K] K where
  __ := p.evalTop
  commutes' k := by
    rw [RingHom.toFun_eq_coe, halg, CommRingCat.hom_comp, RingHom.comp_apply,
      evalTop_appTop_over, Iso.inv_hom_id_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- The underlying ring homomorphism of `evalTopAlgHom halg` is `evalTop`. -/
theorem evalTopAlgHom_def [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom)
    (p : X.Analytification K) :
    (p.evalTopAlgHom halg).toRingHom = p.evalTop := rfl

/-- Evaluating `evalTopAlgHom halg` at a global section `s ∈ Γ(X, ⊤)` agrees with
`p.evalTop s`. -/
@[simp, grind =]
theorem evalTopAlgHom_apply [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom)
    (p : X.Analytification K) (s : Γ(X, ⊤)) :
    p.evalTopAlgHom halg s = p.evalTop s := rfl

/-- Coercing `evalTopAlgHom halg` to a ring homomorphism yields `p.evalTop`. -/
@[simp]
theorem coe_evalTopAlgHom [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom)
    (p : X.Analytification K) :
    (p.evalTopAlgHom halg : Γ(X, ⊤) →+* K) = p.evalTop := rfl

/-- Canonical `K`-algebra structure on `Γ(X, ⊤)` induced by the structure morphism
`X ↘ Spec K` via `Scheme.ΓSpecIso`. -/
@[instance_reducible]
noncomputable def globalSectionsAlgebra : Algebra K Γ(X, ⊤) :=
  (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom).toAlgebra

/-- Unfolding lemma for the canonical `K`-algebra structure `globalSectionsAlgebra` on
`Γ(X, ⊤)`. -/
theorem globalSectionsAlgebra_def :
    globalSectionsAlgebra (K := K) (X := X) =
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom).toAlgebra := rfl

/-- The structure map of `globalSectionsAlgebra` is `(Scheme.ΓSpecIso (.of K)).inv` followed by
`(X ↘ Spec (.of K)).appTop`. -/
theorem algebraMap_globalSectionsAlgebra :
    @algebraMap K Γ(X, ⊤) _ _ (globalSectionsAlgebra (K := K) (X := X)) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom := rfl

/-- Subbasic subset of `X.Analytification K` consisting of points whose image lies in `U` and at
which the local section `s ∈ Γ(X, U)` evaluates into `W ⊆ K`. -/
def basicSet (U : X.Opens) (s : Γ(X, U)) (W : Set K) : Set (X.Analytification K) :=
  { p | ∃ hp : ⊤ ≤ p.hom ⁻¹ᵁ U, p.evalSection U hp s ∈ W }

/-- Unfolding lemma for the subbasic evaluation set `basicSet U s W`. -/
theorem basicSet_def (U : X.Opens) (s : Γ(X, U)) (W : Set K) :
    basicSet (K := K) U s W = { p | ∃ hp : ⊤ ≤ p.hom ⁻¹ᵁ U, p.evalSection U hp s ∈ W } := rfl

/-- A `K`-point `p` belongs to `basicSet U s W` if and only if `⊤ ≤ p.hom ⁻¹ᵁ U` and
`p.evalSection U hp s ∈ W`. -/
@[grind =]
theorem mem_basicSet_iff {U : X.Opens} {s : Γ(X, U)} {W : Set K} {p : X.Analytification K} :
    p ∈ basicSet U s W ↔ ∃ hp : ⊤ ≤ p.hom ⁻¹ᵁ U, p.evalSection U hp s ∈ W := Iff.rfl

/-- On `⊤ : X.Opens`, `basicSet ⊤ s W` is the preimage of `W` under `evalTop · s`. -/
theorem basicSet_top (s : Γ(X, ⊤)) (W : Set K) :
    basicSet (K := K) (X := X) ⊤ s W = (fun p ↦ p.evalTop s) ⁻¹' W := by
  ext p
  have htop : (⊤ : (Spec (.of K)).Opens) ≤ p.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
  exact ⟨fun ⟨hp, hs⟩ ↦ by rwa [evalSection_top p hp] at hs, fun hs ↦ ⟨htop, hs⟩⟩

/-- For any commutative ring `K`, the analytification of the base scheme `Spec K` over itself
consists of a single point. -/
noncomputable instance instUniqueAnalytificationSelf :
    Unique ((Spec (.of K)).Analytification K) where
  default := mk (𝟙 (Spec (.of K))) (by
    have hover : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      simp [specOverSpec_over]
    rw [Category.id_comp, hover])
  uniq p := by
    ext
    have hover : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      simp [specOverSpec_over]
    simpa [hover] using p.over

end CommRing

section Topology

variable {K : Type u} [CommRing K] [TopologicalSpace K]
  {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- The analytic (fine) topology on `X.Analytification K`, generated by the sets `basicSet U s W`
for Zariski opens `U : X.Opens`, local sections `s ∈ Γ(X, U)`, and open subsets `W ⊆ K`. -/
instance instTopologicalSpaceAnalytification : TopologicalSpace (X.Analytification K) :=
  TopologicalSpace.generateFrom
    { S | ∃ (U : X.Opens) (s : Γ(X, U)) (W : Set K), IsOpen W ∧ S = basicSet U s W }

/-- Unfolding lemma characterizing `instTopologicalSpaceAnalytification` as the topology generated
by the subbasic sets `basicSet U s W` with `W` open in `K`. -/
theorem instTopologicalSpaceAnalytification_def :
    instTopologicalSpaceAnalytification (K := K) (X := X) =
      TopologicalSpace.generateFrom
        { S | ∃ (U : X.Opens) (s : Γ(X, U)) (W : Set K), IsOpen W ∧ S = basicSet U s W } := rfl

/-- Every subbasic evaluation set `basicSet U s W` with `W` open in `K` is open in the analytic
topology. -/
theorem isOpen_basicSet (U : X.Opens) (s : Γ(X, U)) {W : Set K} (hW : IsOpen W) :
    IsOpen (basicSet (K := K) U s W) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, s, W, hW, rfl⟩

/-- Evaluation of any global section `s ∈ Γ(X, ⊤)` is continuous on `X.Analytification K`. -/
@[continuity, fun_prop]
theorem continuous_evalTop (s : Γ(X, ⊤)) : Continuous (fun p : X.Analytification K ↦ p.evalTop s) :=
  continuous_def.mpr fun W hW ↦ by
    rw [← basicSet_top]
    exact isOpen_basicSet ⊤ s hW

/-- For any Zariski open `U : X.Opens`, the locus of points `p : X.Analytification K` satisfying
`⊤ ≤ p.hom ⁻¹ᵁ U` is open in the analytic topology. -/
theorem isOpen_setOf_le_preimage (U : X.Opens) :
    IsOpen { p : X.Analytification K | ⊤ ≤ p.hom ⁻¹ᵁ U } := by
  have heq : { p : X.Analytification K | ⊤ ≤ p.hom ⁻¹ᵁ U } = basicSet U 0 Set.univ := by
    ext p
    simp [mem_basicSet_iff]
  rw [heq]
  exact isOpen_basicSet U 0 isOpen_univ

end Topology

section Field

variable {K : Type u} [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Over a field `K`, the canonical comparison map sending a `K`-point `p : X.Analytification K`
to the image of the unique closed point of `Spec K` in `X`. -/
noncomputable def toScheme (p : X.Analytification K) : X := p.hom (IsLocalRing.closedPoint K)

/-- Over a field `K`, `p.toScheme` is `p.hom (IsLocalRing.closedPoint K)`. -/
theorem toScheme_def (p : X.Analytification K) : p.toScheme = p.hom (IsLocalRing.closedPoint K) :=
  rfl

/-- Over a field `K`, `p.hom` sends every point of `Spec K` to `p.toScheme`. -/
theorem hom_apply_eq_toScheme (p : X.Analytification K) (q : Spec (.of K)) :
    p.hom q = p.toScheme := congrArg p.hom (Subsingleton.elim q (IsLocalRing.closedPoint K))

/-- Over a field `K`, `p.hom` factors set-theoretically through a Zariski open `U` if and only if
`p.toScheme ∈ U`. -/
theorem top_le_preimage_iff_toScheme_mem {U : X.Opens} {p : X.Analytification K} :
    (⊤ : (Spec (.of K)).Opens) ≤ p.hom ⁻¹ᵁ U ↔ p.toScheme ∈ U :=
  ⟨fun h ↦ h (trivial : IsLocalRing.closedPoint K ∈ (⊤ : (Spec (.of K)).Opens)),
    fun hp q _ ↦ show p.hom q ∈ U from (hom_apply_eq_toScheme p q).symm ▸ hp⟩

/-- Over a field `K`, the preimage `p.hom ⁻¹ᵁ U` equals `⊤` if and only if `p.toScheme ∈ U`. -/
@[simp, grind =]
theorem preimage_eq_top_iff_toScheme_mem {U : X.Opens} {p : X.Analytification K} :
    p.hom ⁻¹ᵁ U = ⊤ ↔ p.toScheme ∈ U :=
  top_le_iff.symm.trans top_le_preimage_iff_toScheme_mem

/-- Over a field `K`, `p.toScheme` belongs to the basic open `X.basicOpen s` of a local section
`s ∈ Γ(X, U)` (with `⊤ ≤ p.hom ⁻¹ᵁ U`) if and only if `p.evalSection U hp s ≠ 0`. -/
theorem toScheme_mem_basicOpen_iff {U : X.Opens} (p : X.Analytification K)
    (hp : ⊤ ≤ p.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    p.toScheme ∈ X.basicOpen s ↔ p.evalSection U hp s ≠ 0 := by
  let pt : Spec (.of K) := IsLocalRing.closedPoint K
  have hmem : p.toScheme ∈ X.basicOpen s ↔
      pt ∈ (Spec (.of K)).basicOpen
        ((Spec (.of K)).presheaf.map (homOfLE hp).op (p.hom.app U s)) := by
    rw [Scheme.basicOpen_res, Opens.mem_inf]
    simp only [← Scheme.preimage_basicOpen]
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
  rw [hmem, basicOpen_eq_of_affine', ← evalSection_apply]
  change IsLocalRing.closedPoint K ∈ PrimeSpectrum.basicOpen (p.evalSection U hp s) ↔
    p.evalSection U hp s ≠ 0
  rw [PrimeSpectrum.mem_basicOpen]
  change p.evalSection U hp s ∉ IsLocalRing.maximalIdeal K ↔ p.evalSection U hp s ≠ 0
  rw [IsLocalRing.notMem_maximalIdeal, isUnit_iff_ne_zero]

/-- Over a field `K`, `p.toScheme` lies in the global basic open `X.basicOpen s` if and only if
`p.evalTop s ≠ 0`. -/
@[simp, grind =]
theorem toScheme_mem_basicOpen_top_iff (p : X.Analytification K) (s : Γ(X, ⊤)) :
    p.toScheme ∈ X.basicOpen s ↔ p.evalTop s ≠ 0 :=
  toScheme_mem_basicOpen_iff p (show ⊤ ≤ p.hom ⁻¹ᵁ ⊤ from fun _ _ ↦ trivial) s

/-- Over a topological field `K`, the canonical comparison map `toScheme : X.Analytification K → X`
from the analytic topology to the Zariski topology is continuous. -/
@[continuity, fun_prop]
theorem continuous_toScheme [TopologicalSpace K] : Continuous (toScheme (K := K) (X := X)) := by
  refine continuous_def.mpr fun U hU ↦ ?_
  let U' : X.Opens := ⟨U, hU⟩
  have heq : toScheme (K := K) (X := X) ⁻¹' U = { p | ⊤ ≤ p.hom ⁻¹ᵁ U' } := by
    ext p
    exact (top_le_preimage_iff_toScheme_mem (p := p) (U := U')).symm
  rw [heq]
  exact isOpen_setOf_le_preimage U'

/-- When `K` is algebraically closed and `X` is locally of finite type over `Spec K`, `toScheme`
induces a bijection between `X.Analytification K` and `closedPoints X`. -/
noncomputable def toClosedPointsEquiv [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    X.Analytification K ≃ closedPoints X := pointEquivClosedPoint (X ↘ Spec (.of K))

/-- Unfolding lemma identifying `toClosedPointsEquiv` with Mathlib's
`pointEquivClosedPoint (X ↘ Spec (.of K))`. -/
theorem toClosedPointsEquiv_def [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    toClosedPointsEquiv (K := K) (X := X) = pointEquivClosedPoint (X ↘ Spec (.of K)) := rfl

/-- The underlying scheme point of `p.toClosedPointsEquiv` is `p.toScheme`. -/
@[simp, grind =]
theorem coe_toClosedPointsEquiv_apply [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (p : X.Analytification K) :
    (p.toClosedPointsEquiv : X) = p.toScheme := rfl

/-- Over an algebraically closed field, every `K`-point of a locally of finite type `K`-scheme
maps to a closed point. -/
theorem toScheme_mem_closedPoints [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (p : X.Analytification K) :
    p.toScheme ∈ closedPoints X := p.toClosedPointsEquiv.property

/-- The underlying morphism of `toClosedPointsEquiv.symm x` is `pointOfClosedPoint` at `x`. -/
@[simp, grind =]
theorem toClosedPointsEquiv_symm_hom [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (x : closedPoints X) :
    (toClosedPointsEquiv (K := K) (X := X).symm x).hom =
      pointOfClosedPoint (X ↘ Spec (.of K)) x.val x.property := rfl

/-- Applying `toScheme` to `toClosedPointsEquiv.symm x` recovers the underlying point `x.1`. -/
@[simp, grind =]
theorem toScheme_toClosedPointsEquiv_symm [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (x : closedPoints X) :
    (toClosedPointsEquiv (K := K) (X := X).symm x).toScheme = x.val :=
  pointOfClosedPoint_apply (X ↘ Spec (.of K)) x.val x.property (IsLocalRing.closedPoint K)

/-- Over an algebraically closed field, `toScheme` is injective on locally of finite type
`K`-schemes. -/
theorem toScheme_injective [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    Function.Injective (toScheme (K := K) (X := X)) :=
  fun _ _ h ↦ (toClosedPointsEquiv (K := K) (X := X)).injective (Subtype.ext h)

/-- Over an algebraically closed field, the image of `toScheme` on a locally of finite type
`K`-scheme is `closedPoints X`. -/
theorem range_toScheme [IsAlgClosed K] [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    Set.range (toScheme (K := K) (X := X)) = closedPoints X := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(toClosedPointsEquiv (K := K) (X := X)).symm ⟨x, hx⟩,
    toScheme_toClosedPointsEquiv_symm ⟨x, hx⟩⟩⟩
  rintro ⟨p, rfl⟩
  exact p.toScheme_mem_closedPoints

end Field

end Scheme.Analytification

namespace Scheme.Hom

section CommRing

variable {K : Type u} [CommRing K] {X Y Z : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]

/-- Functorial map on `K`-points induced by a morphism `f : X ⟶ Y` over `Spec K`. -/
noncomputable def analytificationMap (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))]
    (p : X.Analytification K) : Y.Analytification K :=
  ⟨p.hom ≫ f, by rw [Category.assoc, comp_over, p.over]⟩

/-- Unfolding lemma expressing `f.analytificationMap p` via `Scheme.Analytification.mk` and
morphism composition `p.hom ≫ f`. -/
theorem analytificationMap_def (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))]
    (p : X.Analytification K) :
    f.analytificationMap p =
      Scheme.Analytification.mk (p.hom ≫ f) (by rw [Category.assoc, comp_over, p.over]) := rfl

/-- The underlying morphism of `f.analytificationMap p` is `p.hom ≫ f`. -/
@[simp, grind =]
theorem analytificationMap_hom (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))]
    (p : X.Analytification K) :
    (f.analytificationMap p).hom = p.hom ≫ f := rfl

/-- The identity morphism `𝟙 X` induces the identity map on `X.Analytification K`. -/
@[simp, grind =]
theorem analytificationMap_id (p : X.Analytification K) :
    Scheme.Hom.analytificationMap (𝟙 X) p = p := by ext; simp

/-- Functoriality of `analytificationMap` on composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`
over `Spec K`. -/
@[simp, grind =]
theorem analytificationMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))]
    (p : X.Analytification K) :
    (f ≫ g).analytificationMap p = g.analytificationMap (f.analytificationMap p) := by ext; simp

/-- Evaluating a local section `s ∈ Γ(Y, V)` at `f.analytificationMap p` agrees with evaluating
its pullback `f.app V s` at `p`. -/
@[simp, grind =]
theorem evalSection_analytificationMap (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))]
    (p : X.Analytification K) (V : Y.Opens) (hp : ⊤ ≤ p.hom ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    (f.analytificationMap p).evalSection V hp s = p.evalSection (f ⁻¹ᵁ V) hp (f.app V s) := rfl

/-- Evaluating a global section `s ∈ Γ(Y, ⊤)` at `f.analytificationMap p` agrees with evaluating
`f.appTop s` at `p`. -/
@[simp, grind =]
theorem evalTop_analytificationMap (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))]
    (p : X.Analytification K) (s : Γ(Y, ⊤)) :
    (f.analytificationMap p).evalTop s = p.evalTop (f.appTop s) := by
  rw [Scheme.Analytification.evalTop_apply, Scheme.Analytification.evalTop_apply,
    analytificationMap_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- Pulling back a subbasic evaluation set along `f.analytificationMap` pulls back both the open
and the local section along `f`. -/
theorem preimage_analytificationMap_basicSet (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))]
    (V : Y.Opens) (s : Γ(Y, V)) (W : Set K) :
    f.analytificationMap (K := K) ⁻¹' Scheme.Analytification.basicSet V s W =
      Scheme.Analytification.basicSet (f ⁻¹ᵁ V) (f.app V s) W := rfl

/-- A monomorphism of `Spec K`-schemes induces an injective map on `K`-points. -/
theorem analytificationMap_injective (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))] [Mono f] :
    Function.Injective (f.analytificationMap (K := K)) := by
  intro p q h
  ext
  exact (cancel_mono f).mp (congrArg Scheme.Analytification.hom h)

/-- Any morphism `f : X ⟶ Y` over `Spec K` induces a continuous map on analytifications. -/
@[continuity, fun_prop]
theorem continuous_analytificationMap [TopologicalSpace K] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of K))] :
    Continuous (f.analytificationMap (K := K)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨V, s, W, hW, rfl⟩
  rw [preimage_analytificationMap_basicSet]
  exact Scheme.Analytification.isOpen_basicSet (f ⁻¹ᵁ V) (f.app V s) hW

/-- Functorial action of `f : X ⟶ Y` over `Spec K` bundled as a `ContinuousMap`. -/
noncomputable def analytificationContinuousMap [TopologicalSpace K] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of K))] :
    C(X.Analytification K, Y.Analytification K) :=
  ⟨f.analytificationMap, f.continuous_analytificationMap⟩

/-- Unfolding lemma bundling `f.analytificationMap` and its continuity into
`f.analytificationContinuousMap`. -/
theorem analytificationContinuousMap_def [TopologicalSpace K] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of K))] :
    f.analytificationContinuousMap (K := K) =
      ⟨f.analytificationMap, f.continuous_analytificationMap⟩ := rfl

/-- Evaluating `f.analytificationContinuousMap` at `p` coincides with
`f.analytificationMap p`. -/
@[simp, grind =]
theorem analytificationContinuousMap_apply [TopologicalSpace K] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of K))] (p : X.Analytification K) :
    f.analytificationContinuousMap p = f.analytificationMap p := rfl

/-- The identity morphism `𝟙 X` induces `ContinuousMap.id` on `X.Analytification K`. -/
@[simp, grind =]
theorem analytificationContinuousMap_id [TopologicalSpace K] :
    Scheme.Hom.analytificationContinuousMap (K := K) (𝟙 X) =
      ContinuousMap.id (X.Analytification K) := by ext p; simp

/-- Functoriality of `analytificationContinuousMap` on composable morphisms over `Spec K`. -/
@[simp, grind =]
theorem analytificationContinuousMap_comp [TopologicalSpace K] (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of K))] [Scheme.Hom.IsOver g (Spec (.of K))] :
    (f ≫ g).analytificationContinuousMap (K := K) =
      (g.analytificationContinuousMap (K := K)).comp
        (f.analytificationContinuousMap (K := K)) := by
  ext p; simp

end CommRing

end Scheme.Hom

namespace Scheme.Iso

section CommRing

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]

/-- For an isomorphism `e : X ≅ Y` over `Spec K`, `e.inv.analytificationMap` is a left inverse to
`e.hom.analytificationMap`. -/
@[simp, grind =]
theorem inv_analytificationMap_hom_analytificationMap (e : X ≅ Y)
    [Scheme.Hom.IsOver e.hom (Spec (.of K))] (p : X.Analytification K) :
    e.inv.analytificationMap (e.hom.analytificationMap p) = p := by ext; simp

/-- For an isomorphism `e : X ≅ Y` over `Spec K`, `e.inv.analytificationMap` is a right inverse
to `e.hom.analytificationMap`. -/
@[simp, grind =]
theorem hom_analytificationMap_inv_analytificationMap (e : X ≅ Y)
    [Scheme.Hom.IsOver e.hom (Spec (.of K))] (p : Y.Analytification K) :
    e.hom.analytificationMap (e.inv.analytificationMap p) = p := by ext; simp

/-- Homeomorphism `X.Analytification K ≃ₜ Y.Analytification K` induced by an isomorphism
`e : X ≅ Y` over `Spec K`. -/
noncomputable def analytificationHomeomorph [TopologicalSpace K] (e : X ≅ Y)
    [Scheme.Hom.IsOver e.hom (Spec (.of K))] :
    X.Analytification K ≃ₜ Y.Analytification K where
  toFun := e.hom.analytificationMap
  invFun := e.inv.analytificationMap
  left_inv := inv_analytificationMap_hom_analytificationMap e
  right_inv := hom_analytificationMap_inv_analytificationMap e
  continuous_toFun := e.hom.continuous_analytificationMap
  continuous_invFun := e.inv.continuous_analytificationMap

/-- Applying `e.analytificationHomeomorph` to `p` equals `e.hom.analytificationMap p`. -/
@[simp, grind =]
theorem analytificationHomeomorph_apply [TopologicalSpace K] (e : X ≅ Y)
    [Scheme.Hom.IsOver e.hom (Spec (.of K))] (p : X.Analytification K) :
    Scheme.Iso.analytificationHomeomorph e p = e.hom.analytificationMap p := rfl

/-- Applying `(e.analytificationHomeomorph).symm` to `p` equals `e.inv.analytificationMap p`. -/
@[simp, grind =]
theorem analytificationHomeomorph_symm_apply [TopologicalSpace K] (e : X ≅ Y)
    [Scheme.Hom.IsOver e.hom (Spec (.of K))] (p : Y.Analytification K) :
    (Scheme.Iso.analytificationHomeomorph e).symm p = e.inv.analytificationMap p := rfl

end CommRing

end Scheme.Iso

namespace Scheme.Analytification

section FieldFunctoriality

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]

/-- Over a field `K`, the comparison map `toScheme` is natural with respect to morphisms
`f : X ⟶ Y` over `Spec K`. -/
@[simp, grind =]
theorem toScheme_analytificationMap (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of K))]
    (p : X.Analytification K) :
    (f.analytificationMap p).toScheme = f p.toScheme :=
  Scheme.Hom.comp_apply p.hom f (IsLocalRing.closedPoint K)

end FieldFunctoriality

end Scheme.Analytification

namespace Scheme.Hom

section OpenImmersion

variable {K : Type u} [Field K] {U X : Scheme.{u}}
  [Scheme.Over U (Spec (.of K))] [Scheme.Over X (Spec (.of K))]

/-- For an open immersion `j : U ⟶ X` over `Spec K` with `K` a field, the image of
`j.analytificationMap` consists precisely of the `K`-points whose underlying Zariski point lies in
`j.opensRange`. -/
theorem range_analytificationMap_of_isOpenImmersion (j : U ⟶ X) [IsOpenImmersion j]
    [Scheme.Hom.IsOver j (Spec (.of K))] :
    Set.range (j.analytificationMap (K := K)) = { p | p.toScheme ∈ j.opensRange } := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change (j.analytificationMap q).toScheme ∈ j.opensRange
    rw [Scheme.Analytification.toScheme_analytificationMap]
    exact ⟨q.toScheme, rfl⟩
  · intro hp
    have hrange : Set.range p.hom ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Analytification.hom_apply_eq_toScheme]
      exact hp
    refine ⟨Scheme.Analytification.mk (IsOpenImmersion.lift j p.hom hrange) ?_, ?_⟩
    · rw [← comp_over j (Spec (.of K)), ← Category.assoc, IsOpenImmersion.lift_fac, p.over]
    · exact Scheme.Analytification.ext (IsOpenImmersion.lift_fac j p.hom hrange)

private theorem image_analytificationMap_basicSet_of_isOpenImmersion (j : U ⟶ X)
    [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of K))]
    (V : U.Opens) (s : Γ(U, V)) (W : Set K) :
    j.analytificationMap (K := K) '' Scheme.Analytification.basicSet V s W =
      Set.range (j.analytificationMap (K := K)) ∩
        Scheme.Analytification.basicSet (j ''ᵁ V) ((j.appIso V).inv s) W := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
    refine ⟨⟨q, rfl⟩, ?_⟩
    have hq' : (⊤ : (Spec (.of K)).Opens) ≤ q.hom ⁻¹ᵁ (j ⁻¹ᵁ (j ''ᵁ V)) := by
      rw [j.preimage_image_eq]
      exact hq
    refine ⟨hq', ?_⟩
    rw [evalSection_analytificationMap j q (j ''ᵁ V) hq']
    have happ : j.app (j ''ᵁ V) ((j.appIso V).inv s) =
        U.presheaf.map (homOfLE (j.preimage_image_eq V).le).op s := by
      rw [← CommRingCat.comp_apply, j.appIso_inv_app]
      rfl
    rw [happ, Scheme.Analytification.evalSection_res (j.preimage_image_eq V).le q hq' hq]
    exact hs
  · rintro ⟨⟨q, rfl⟩, hq', hs⟩
    have hq'' : (⊤ : (Spec (.of K)).Opens) ≤ q.hom ⁻¹ᵁ (j ⁻¹ᵁ (j ''ᵁ V)) := hq'
    have hq : (⊤ : (Spec (.of K)).Opens) ≤ q.hom ⁻¹ᵁ V := by
      rwa [j.preimage_image_eq] at hq''
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    rw [evalSection_analytificationMap j q (j ''ᵁ V) hq''] at hs
    have happ : j.app (j ''ᵁ V) ((j.appIso V).inv s) =
        U.presheaf.map (homOfLE (j.preimage_image_eq V).le).op s := by
      rw [← CommRingCat.comp_apply, j.appIso_inv_app]
      rfl
    rwa [happ, Scheme.Analytification.evalSection_res (j.preimage_image_eq V).le q hq'' hq] at hs

/-- Over a topological field `K`, every open immersion `j : U ⟶ X` over `Spec K` induces an open
embedding `U.Analytification K → X.Analytification K`. -/
theorem isOpenEmbedding_analytificationMap [TopologicalSpace K] (j : U ⟶ X)
    [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of K))] :
    Topology.IsOpenEmbedding (j.analytificationMap (K := K)) := by
  have hinj : Function.Injective (j.analytificationMap (K := K)) :=
    j.analytificationMap_injective
  have hrange_open : IsOpen (Set.range (j.analytificationMap (K := K))) := by
    rw [j.range_analytificationMap_of_isOpenImmersion]
    exact j.opensRange.isOpen.preimage Scheme.Analytification.continuous_toScheme
  refine .of_continuous_injective_isOpenMap j.continuous_analytificationMap hinj ?_
  intro S hS
  induction hS with
  | basic S hmem =>
    obtain ⟨V, s, W, hW, rfl⟩ := hmem
    rw [image_analytificationMap_basicSet_of_isOpenImmersion]
    exact hrange_open.inter (Scheme.Analytification.isOpen_basicSet _ _ hW)
  | univ =>
    simpa only [Set.image_univ] using hrange_open
  | inter S₁ S₂ _ _ ih₁ ih₂ =>
    rw [Set.image_inter hinj]
    exact ih₁.inter ih₂
  | sUnion ℱ _ ih =>
    rw [Set.image_sUnion]
    refine isOpen_sUnion ?_
    rintro _ ⟨T, hT, rfl⟩
    exact ih T hT

end OpenImmersion

end Scheme.Hom

section Witnesses

/-- Non-vacuity compactness witness: `(Spec ℂ).Analytification ℂ` is a compact space. -/
theorem compactSpace_analytification_spec_complex :
    CompactSpace ((Spec (.of ℂ)).Analytification ℂ) := inferInstance

/-- Non-vacuity nontriviality witness: `(Spec (ℂ × ℂ)).Analytification ℂ` has at least two
distinct points, given by the two coordinate projections `ℂ × ℂ →ₐ[ℂ] ℂ`. -/
theorem nontrivial_analytification_spec_prod_complex :
    Nontrivial ((Spec (.of (ℂ × ℂ))).Analytification ℂ) := by
  have hK : Spec.algebraMap ℂ ℂ = 𝟙 (Spec (.of ℂ)) := by simp [Spec.algebraMap]
  let f₁ := Spec.homEquivAlgHom.symm (AlgHom.fst ℂ ℂ ℂ)
  let f₂ := Spec.homEquivAlgHom.symm (AlgHom.snd ℂ ℂ ℂ)
  let p₁ : (Spec (.of (ℂ × ℂ))).Analytification ℂ :=
    Scheme.Analytification.mk f₁.val (by simpa only [specOverSpec_over, hK] using f₁.property)
  let p₂ : (Spec (.of (ℂ × ℂ))).Analytification ℂ :=
    Scheme.Analytification.mk f₂.val (by simpa only [specOverSpec_over, hK] using f₂.property)
  refine ⟨p₁, p₂, fun h ↦ ?_⟩
  have hf : f₁ = f₂ := Subtype.ext (congrArg Scheme.Analytification.hom h)
  have halg : AlgHom.fst ℂ ℂ ℂ = AlgHom.snd ℂ ℂ ℂ := Spec.homEquivAlgHom.symm.injective hf
  exact one_ne_zero (DFunLike.congr_fun halg ((1 : ℂ), (0 : ℂ)))

end Witnesses

end AlgebraicGeometry

end
