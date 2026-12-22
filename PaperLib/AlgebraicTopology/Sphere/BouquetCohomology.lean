module

public import PaperLib.AlgebraicTopology.SingularHomology.WedgeSum
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Singular Homology and Cohomology of Bouquets of Spheres and Circle-Bouquet Wedges

This module computes the reduced and ordinary singular homology and singular cohomology over any
field `K` of arbitrary wedges of spheres `⋁_{i : J} S^{dim i}`, finite bouquets of `d`-spheres
`⋁_{i : Fin m} S^d` (`TopCat.sphereBouquet m d`), and circle-bouquet wedges
`S^1 ∨ ⋁_{i : Fin m} S^d` (`TopCat.circleWedgeSphereBouquet m d`), uniformly across all `m, d : ℕ`
(including `d = 0` and `m = 0`).

Every `TopCat.sphere d` carries a canonical basepoint `TopCat.sphereBasepoint d` whose
punctured-antipode neighborhood `TopCat.sphereBasepointNbhd d` strong deformation retracts onto
`{sphereBasepoint d}` via normalized straight-line interpolation (and for `d = 0` is itself
clopen). Combining `TauCeti.WedgeSum.reducedSingularHomologyIso`,
`TauCeti.reducedSingularHomologyTopCatSphereIso`, and `TopCat.singularCohomologyDualEquiv` yields
explicit `K`-linear equivalences, finiteness, `finrank` formulas, degree-wise vanishing (`IsZero`),
and `ContinuousMap.HomotopyEquiv` cohomology transfer lemmas.

## Main declarations

- Good-basepoint data on `TopCat.sphere d`: `TopCat.sphereBasepoint`, `TopCat.sphereBasepointNbhd`,
  `TopCat.isClosed_singleton_sphereBasepoint`, `TopCat.isOpen_sphereBasepointNbhd`,
  `TopCat.sphereBasepoint_mem_sphereBasepointNbhd`,
  `TopCat.nonempty_homotopyRel_sphereBasepointNbhd`.
- General sphere wedges: `TopCat.sphereWedge`, `TopCat.sphereWedgeIncl`,
  `TopCat.reducedSingularHomologySphereWedgeIso`,
  `TopCat.reducedSingularHomologySphereWedgeLinearEquiv`,
  `TopCat.finrank_singularCohomology_sphereWedge`,
  `TopCat.singularCohomologySuccSphereWedgeEquiv`, `TopCat.singularCohomologyZeroSphereWedgeEquiv`.
- Sphere bouquets: `TopCat.sphereBouquet`, `TopCat.reducedSingularHomologySphereBouquetEquiv`,
  `TopCat.finrank_reducedSingularHomology_sphereBouquet`,
  `TopCat.finrank_singularCohomology_sphereBouquet`,
  `TopCat.singularCohomologyZeroSphereBouquetZeroEquiv`,
  `TopCat.singularCohomologyZeroSphereBouquetEquiv`,
  `TopCat.singularCohomologyDimSphereBouquetEquiv`.
- Circle-bouquet wedges: `TopCat.circleWedgeSphereBouquet`,
  `TopCat.finrank_singularCohomology_circleWedgeSphereBouquet`,
  `TopCat.singularCohomologyZeroCircleWedgeSphereBouquetEquiv`,
  `TopCat.singularCohomologyOneCircleWedgeSphereBouquetEquiv`,
  `TopCat.singularCohomologyDimCircleWedgeSphereBouquetEquiv`,
  `TopCat.singularCohomologyOneCircleWedgeSphereBouquetOneEquiv`.
- Homotopy-invariance transfer:
  `ContinuousMap.HomotopyEquiv.singularCohomologyLinearEquiv`,
  `ContinuousMap.HomotopyEquiv.finite_singularCohomology_iff`,
  `ContinuousMap.HomotopyEquiv.finrank_singularCohomology_eq`,
  `ContinuousMap.HomotopyEquiv.isZero_singularCohomology_iff`.
- Rational witnesses: `TopCat.finrank_singularCohomology_sphereBouquet_two_two_rat`,
  `TopCat.finrank_singularCohomology_circleWedgeSphereBouquet_two_two_rat`,
  `TopCat.finrank_singularCohomology_sphereBouquet_one_zero_rat_ne_one`.

## References

* Dmitry Kerner, Rodrigo Mendes, *Fast vanishing cycles on perturbations of complex
  weighted-homogeneous complete intersection germs*, arXiv:2311.13423 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology Metric Module
open scoped unitInterval

universe w v u

/-! ### 1. Homotopy-invariance transfer lemmas for singular cohomology -/

namespace ContinuousMap.HomotopyEquiv

section SingularCohomologyTransfer

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (e : ContinuousMap.HomotopyEquiv X Y)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Linear equivalence on singular cohomology induced by a homotopy equivalence.** A homotopy
equivalence `e : X ≃ₕ Y` induces a `k`-linear equivalence `H^q(Y; R, M) ≃ₗ[k] H^q(X; R, M)` in
every degree `q : ℕ`. -/
def singularCohomologyLinearEquiv (q : ℕ) :
    (TopCat.of Y).singularCohomology R k M q ≃ₗ[k] (TopCat.of X).singularCohomology R k M q :=
  (e.singularCohomologyIso R k M q).toLinearEquiv

/-- Explicit definition of `singularCohomologyLinearEquiv`. -/
theorem singularCohomologyLinearEquiv_def (q : ℕ) :
    e.singularCohomologyLinearEquiv R k M q =
      (e.singularCohomologyIso R k M q).toLinearEquiv :=
  (rfl)

/-- Forward evaluation of `singularCohomologyLinearEquiv` is pullback along `e.toFun`. -/
@[simp, grind =]
theorem singularCohomologyLinearEquiv_apply (q : ℕ)
    (α : (TopCat.of Y).singularCohomology R k M q) :
    e.singularCohomologyLinearEquiv R k M q α =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.toFun) q α := by
  simp [singularCohomologyLinearEquiv]

/-- Inverse evaluation of `singularCohomologyLinearEquiv` is pullback along `e.invFun`. -/
@[simp, grind =]
theorem singularCohomologyLinearEquiv_symm_apply (q : ℕ)
    (β : (TopCat.of X).singularCohomology R k M q) :
    (e.singularCohomologyLinearEquiv R k M q).symm β =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom e.invFun) q β := by
  simp [singularCohomologyLinearEquiv]

include e in
/-- Homotopy equivalence preserves `Module.Finite` on singular cohomology in every degree `q`. -/
theorem finite_singularCohomology_iff (q : ℕ) :
    Module.Finite k ((TopCat.of X).singularCohomology R k M q) ↔
      Module.Finite k ((TopCat.of Y).singularCohomology R k M q) :=
  (Module.Finite.equiv_iff (e.singularCohomologyLinearEquiv R k M q)).symm

include e in
/-- Homotopy equivalence preserves `Module.finrank` on singular cohomology in every degree `q`. -/
theorem finrank_singularCohomology_eq (q : ℕ) :
    Module.finrank k ((TopCat.of X).singularCohomology R k M q) =
      Module.finrank k ((TopCat.of Y).singularCohomology R k M q) :=
  (e.singularCohomologyLinearEquiv R k M q).finrank_eq.symm

include e in
/-- Homotopy equivalence preserves vanishing (`IsZero`) of singular cohomology in every degree. -/
theorem isZero_singularCohomology_iff (q : ℕ) :
    IsZero ((TopCat.of X).singularCohomology R k M q) ↔
      IsZero ((TopCat.of Y).singularCohomology R k M q) :=
  ⟨fun h ↦ h.of_iso (e.singularCohomologyIso R k M q),
    fun h ↦ h.of_iso (e.singularCohomologyIso R k M q).symm⟩

end SingularCohomologyTransfer

end ContinuousMap.HomotopyEquiv

/-! ### 2. Canonical sphere basepoint and good-basepoint neighborhood -/

namespace TopCat

section GoodBasepoint

/-- The canonical basepoint `e_0 = (1, 0, …, 0)` on `TopCat.sphere.{w} d` (`d : ℕ`). -/
def sphereBasepoint (d : ℕ) : TopCat.sphere.{w} d :=
  ULift.up ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by simp⟩

/-- Explicit definition of `TopCat.sphereBasepoint`. -/
theorem sphereBasepoint_def (d : ℕ) :
    sphereBasepoint.{w} d =
      ULift.up ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by simp⟩ :=
  (rfl)

/-- Underlying Euclidean unit vector of `TopCat.sphereBasepoint d`. -/
@[simp, grind =]
theorem sphereBasepoint_down_val (d : ℕ) :
    ((sphereBasepoint.{w} d).down : EuclideanSpace ℝ (Fin (d + 1))) =
      EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) :=
  (rfl)

/-- The singleton `{sphereBasepoint d}` is closed in `TopCat.sphere.{w} d`. -/
theorem isClosed_singleton_sphereBasepoint (d : ℕ) :
    IsClosed ({sphereBasepoint.{w} d} : Set (TopCat.sphere.{w} d)) := by
  have : T2Space (TopCat.sphere.{w} d) := TauCeti.t2Space_diskBoundary (d + 1)
  exact isClosed_singleton

/-- The punctured-antipode open neighborhood `S^d \ {-e_0}` of `TopCat.sphereBasepoint d` in
`TopCat.sphere.{w} d`. For `d = 0`, this set equals the clopen singleton `{sphereBasepoint 0}`. -/
def sphereBasepointNbhd (d : ℕ) : Set (TopCat.sphere.{w} d) :=
  {x | x ≠ ULift.up (-(sphereBasepoint.{w} d).down)}

/-- Explicit definition of `TopCat.sphereBasepointNbhd`. -/
theorem sphereBasepointNbhd_def (d : ℕ) :
    sphereBasepointNbhd.{w} d = {x | x ≠ ULift.up (-(sphereBasepoint.{w} d).down)} :=
  (rfl)

/-- Membership criterion for `TopCat.sphereBasepointNbhd`. -/
@[simp, grind =]
theorem mem_sphereBasepointNbhd_iff {d : ℕ} {x : TopCat.sphere.{w} d} :
    x ∈ sphereBasepointNbhd.{w} d ↔ x ≠ ULift.up (-(sphereBasepoint.{w} d).down) :=
  Iff.rfl

/-- `TopCat.sphereBasepointNbhd d` is open in `TopCat.sphere.{w} d`. -/
theorem isOpen_sphereBasepointNbhd (d : ℕ) : IsOpen (sphereBasepointNbhd.{w} d) := by
  have : T2Space (TopCat.sphere.{w} d) := TauCeti.t2Space_diskBoundary (d + 1)
  exact isOpen_ne

/-- The basepoint `TopCat.sphereBasepoint d` belongs to `TopCat.sphereBasepointNbhd d`. -/
theorem sphereBasepoint_mem_sphereBasepointNbhd (d : ℕ) :
    sphereBasepoint.{w} d ∈ sphereBasepointNbhd.{w} d := by
  intro h
  exact ne_neg_of_mem_unit_sphere ℝ (sphereBasepoint.{w} d).down (congrArg ULift.down h)

private lemma smul_add_smul_ne_zero_of_ne_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x b : E} (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) (hxb : x ≠ -b) (t : ℝ) :
    (1 - t) • x + t • b ≠ 0 := by
  intro h
  have h' : (1 - t) • x = (-t) • b := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
  have habs : |1 - t| = |t| := by
    simpa [norm_smul, hx, hb, Real.norm_eq_abs] using congrArg norm h'
  have ht : t = 1 / 2 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) habs
    simp only [sq_abs] at hsq; nlinarith
  have h2 := congrArg (fun v : E ↦ (2 : ℝ) • v) h'
  simp only [smul_smul, ht] at h2; norm_num at h2
  exact hxb h2

private lemma normalize_smul_add_smul_ne_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x b : E} (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) (hxb : x ≠ -b) (t : I) :
    NormedSpace.normalize ((1 - (t : ℝ)) • x + (t : ℝ) • b) ≠ -b := by
  let v : E := (1 - (t : ℝ)) • x + (t : ℝ) • b
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 (smul_add_smul_ne_zero_of_ne_neg hx hb hxb (t : ℝ))
  intro hvb
  have hscale : ‖v‖ • (-b) = v := by rw [← hvb]; exact NormedSpace.norm_smul_normalize v
  have heq : (‖v‖ + (t : ℝ)) • (-b) = (1 - (t : ℝ)) • x := by
    rw [add_smul, hscale]; simp only [v, smul_neg]; abel
  have hleft : 0 < ‖v‖ + (t : ℝ) := add_pos_of_pos_of_nonneg hvpos t.property.1
  have hright : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.property.2
  have hcoeff : ‖v‖ + (t : ℝ) = 1 - (t : ℝ) := by
    simpa [norm_smul, norm_neg, hb, hx, Real.norm_eq_abs, abs_of_pos hleft, abs_of_nonneg hright]
      using congrArg norm heq
  have hinv := congrArg (fun y : E ↦ (1 - (t : ℝ))⁻¹ • y) (hcoeff ▸ heq)
  simp only [smul_smul, inv_mul_cancel₀ (hcoeff ▸ hleft).ne', one_smul] at hinv
  exact hxb hinv.symm

/-- **Good basepoint property for spheres.** For every `d : ℕ` (including `d = 0`), the
punctured-antipode open neighborhood `TopCat.sphereBasepointNbhd d` strong deformation retracts
onto `{sphereBasepoint d}` via radial projection of the straight-line homotopy in `ℝ^{d+1}`. -/
theorem nonempty_homotopyRel_sphereBasepointNbhd (d : ℕ) :
    Nonempty ((ContinuousMap.id (sphereBasepointNbhd.{w} d)).HomotopyRel
      (.const (sphereBasepointNbhd.{w} d)
        ⟨sphereBasepoint.{w} d, sphereBasepoint_mem_sphereBasepointNbhd.{w} d⟩)
      {⟨sphereBasepoint.{w} d, sphereBasepoint_mem_sphereBasepointNbhd.{w} d⟩}) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let b : Metric.sphere (0 : E) 1 := (sphereBasepoint.{w} d).down
  have hb : ‖(b : E)‖ = 1 := mem_sphere_zero_iff_norm.1 b.property
  let inc : sphereBasepointNbhd.{w} d → E := fun y ↦ (y.val.down : E)
  have hinc_cont : Continuous inc :=
    continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_subtypeVal)
  have hne_neg : ∀ y : sphereBasepointNbhd.{w} d, inc y ≠ -(b : E) := fun y h ↦
    y.property (ULift.ext (Subtype.ext h))
  let raw : I × sphereBasepointNbhd.{w} d → E :=
    fun z ↦ (1 - (z.1 : ℝ)) • inc z.2 + (z.1 : ℝ) • (b : E)
  have hseg : ∀ z, raw z ≠ 0 := fun ⟨t, y⟩ ↦
    smul_add_smul_ne_zero_of_ne_neg (mem_sphere_zero_iff_norm.1 y.val.down.property) hb
        (hne_neg y) (t : ℝ)
  have hraw_cont : Continuous raw :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (hinc_cont.comp continuous_snd)).add
      ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
  let G := TauCeti.normalizeToSphere raw hraw_cont hseg
  have hG_mem : ∀ z, (ULift.up (G z) : TopCat.sphere.{w} d) ∈ sphereBasepointNbhd.{w} d := by
    rintro ⟨t, y⟩ h
    have hval : (G (t, y) : E) = -(b : E) :=
      congrArg (fun s : TopCat.sphere.{w} d ↦ (s.down : E)) h
    rw [TauCeti.coe_normalizeToSphere_apply] at hval
    exact normalize_smul_add_smul_ne_neg (mem_sphere_zero_iff_norm.1 y.val.down.property) hb
        (hne_neg y) t
      hval
  refine ⟨{
    toFun := fun z ↦ ⟨ULift.up (G z), hG_mem z⟩
    continuous_toFun := (continuous_uliftUp.comp G.continuous).subtype_mk hG_mem
    map_zero_left := fun y ↦ by
      apply Subtype.ext ∘ ULift.ext ∘ Subtype.ext
      simp only [ContinuousMap.id_apply, G, TauCeti.coe_normalizeToSphere_apply, raw,
        Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one
          (mem_sphere_zero_iff_norm.1 y.val.down.property)
    map_one_left := fun y ↦ by
      apply Subtype.ext ∘ ULift.ext ∘ Subtype.ext
      simp only [ContinuousMap.const_apply, G, TauCeti.coe_normalizeToSphere_apply, raw,
        Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one hb
    prop' := fun t y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy
      apply Subtype.ext ∘ ULift.ext ∘ Subtype.ext
      change (G (t, ⟨sphereBasepoint.{w} d,
        sphereBasepoint_mem_sphereBasepointNbhd.{w} d⟩) : E) = (b : E)
      rw [TauCeti.coe_normalizeToSphere_apply]
      change NormedSpace.normalize ((1 - (t : ℝ)) • (b : E) + (t : ℝ) • (b : E)) = (b : E)
      rw [← add_smul, sub_add_cancel, one_smul]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one hb }⟩

end GoodBasepoint

/-! ### 3. General wedges of spheres and reduced singular homology additivity -/

section SphereWedge

/-- The wedge sum `⋁_{i : J} S^{dim i}` of spheres `TopCat.sphere (dim i)` glued along
`TopCat.sphereBasepoint (dim i)`, as an object of `TopCat.{w}`. -/
@[expose]
def sphereWedge {J : Type w} (dim : J → ℕ) : TopCat.{w} :=
  TopCat.of (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i)))

/-- Explicit definition of `TopCat.sphereWedge`. -/
theorem sphereWedge_def {J : Type w} (dim : J → ℕ) :
    sphereWedge dim = TopCat.of (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i))) :=
  (rfl)

instance nonempty_sphereWedge {J : Type w} (dim : J → ℕ) : Nonempty (sphereWedge dim) :=
  inferInstanceAs (Nonempty (TauCeti.WedgeSum (fun i : J ↦ sphereBasepoint.{w} (dim i))))

/-- The canonical `i`-th summand inclusion `TopCat.sphere (dim i) ⟶ TopCat.sphereWedge dim`. -/
def sphereWedgeIncl {J : Type w} (dim : J → ℕ) (i : J) :
    TopCat.sphere.{w} (dim i) ⟶ sphereWedge dim :=
  TopCat.ofHom (TauCeti.WedgeSum.incl (fun j : J ↦ sphereBasepoint.{w} (dim j)) i)

/-- Evaluating `TopCat.sphereWedgeIncl dim i` yields `TauCeti.WedgeSum.incl`. -/
@[simp, grind =]
theorem sphereWedgeIncl_apply {J : Type w} (dim : J → ℕ) (i : J)
    (x : TopCat.sphere.{w} (dim i)) :
    sphereWedgeIncl dim i x =
      TauCeti.WedgeSum.incl (fun j : J ↦ sphereBasepoint.{w} (dim j)) i x :=
  (rfl)

/-- **Reduced singular homology additivity for an arbitrary wedge of spheres.** In any abelian
category `C` with `[AB4OfSize.{w} C]`, `H̃_q(⋁_{i : J} S^{dim i}; R) ≅ ∐_i H̃_q(S^{dim i}; R)`. -/
def reducedSingularHomologySphereWedgeIso {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] [AB4OfSize.{w} C] (R : C) {J : Type w} (dim : J → ℕ) (q : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor R q).obj (sphereWedge dim) ≅
      ∐ fun i : J ↦ (TauCeti.reducedSingularHomologyFunctor R q).obj (TopCat.sphere.{w} (dim i)) :=
  TauCeti.WedgeSum.reducedSingularHomologyIso (fun i : J ↦ sphereBasepoint.{w} (dim i)) R
    (fun i ↦ isClosed_singleton_sphereBasepoint.{w} (dim i))
    (fun i ↦ sphereBasepointNbhd.{w} (dim i))
    (fun i ↦ isOpen_sphereBasepointNbhd.{w} (dim i))
    (fun i ↦ sphereBasepoint_mem_sphereBasepointNbhd.{w} (dim i))
    (fun i ↦ nonempty_homotopyRel_sphereBasepointNbhd.{w} (dim i)) q

/-- The inverse of `reducedSingularHomologySphereWedgeIso` is the coproduct morphism assembled from
`TopCat.sphereWedgeIncl`. -/
theorem reducedSingularHomologySphereWedgeIso_inv {C : Type u} [Category.{v} C]
    [HasCoproducts.{w} C] [Abelian C] [AB4OfSize.{w} C] (R : C) {J : Type w} (dim : J → ℕ)
    (q : ℕ) :
    (reducedSingularHomologySphereWedgeIso R dim q).inv =
      Sigma.desc (fun i : J ↦
        (TauCeti.reducedSingularHomologyFunctor R q).map (sphereWedgeIncl dim i)) :=
  TauCeti.WedgeSum.reducedSingularHomologyIso_inv _ R _ _ _ _ _ q

section CommRingCoeff

variable {K : Type w} [CommRing K]

private def directSumSphereHomologyEquivFinsupp {J : Type w} (dim : J → ℕ) (q : ℕ) :
    DirectSum J (fun i : J ↦
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
        (TopCat.sphere.{w} (dim i))) ≃ₗ[K]
      ({i : J // dim i = q} →₀ K) := by
  classical
  let eDim : ∀ i : J, dim i = q →
      (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
        (TopCat.sphere.{w} (dim i)) ≃ₗ[K] K := fun i h ↦
    h ▸ (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of K K) (dim i)).toLinearEquiv
  let toFunLin := DirectSum.toModule K J ({i : J // dim i = q} →₀ K) fun i ↦
    if h : dim i = q then (Finsupp.lsingle ⟨i, h⟩).comp (eDim i h).toLinearMap else 0
  let invFunLin := Finsupp.lsum K fun j : {i : J // dim i = q} ↦
    (DirectSum.lof K J
      (fun i ↦ (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
        (TopCat.sphere.{w} (dim i))) j.val).comp (eDim j.val j.property).symm.toLinearMap
  refine LinearEquiv.ofLinearMap toFunLin invFunLin ?_ ?_
  · apply Finsupp.lhom_ext'; intro j; apply LinearMap.ext; intro c
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin,
      Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero, DirectSum.toModule_lof,
      dite_eq_left, j.property, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          Finsupp.lsingle_apply]
  · apply DirectSum.linearMap_ext; intro i; apply LinearMap.ext; intro x
    by_cases h : dim i = q
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, toFunLin, invFunLin,
        DirectSum.toModule_lof, dite_eq_left, h, Finsupp.lsingle_apply, Finsupp.lsum_apply,
        Finsupp.sum_single_index, map_zero, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply]
    · have hsub : Subsingleton
          ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj
            (TopCat.sphere.{w} (dim i))) :=
        ModuleCat.isZero_iff_subsingleton.1
          (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of K K)
            (Ne.symm h))
      rw [hsub.elim x 0]; simp

/-- **Reduced singular homology of an arbitrary wedge of spheres over a commutative ring `K`**:
`H̃_q(⋁_{i : J} S^{dim i}; K) ≃ₗ[K] ({i : J // dim i = q} →₀ K)`. -/
def reducedSingularHomologySphereWedgeLinearEquiv {J : Type w} (dim : J → ℕ) (q : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim) ≃ₗ[K]
      ({i : J // dim i = q} →₀ K) := by
  classical
  exact ((reducedSingularHomologySphereWedgeIso (ModuleCat.of K K) dim q ≪≫
    ModuleCat.coprodIsoDirectSum _).toLinearEquiv).trans
    (directSumSphereHomologyEquivFinsupp (K := K) dim q)

/-- For finite `J`, `H̃_q(⋁_{i : J} S^{dim i}; K)` is a finitely generated `K`-module. -/
instance finite_reducedSingularHomology_sphereWedge {J : Type w} [Finite J] (dim : J → ℕ)
    (q : ℕ) :
    Module.Finite K
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) :=
  Module.Finite.equiv (reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim q).symm

/-- For finite `J` and `[StrongRankCondition K]`, `dim_K H̃_q(⋁_i S^{dim i}; K) = #{i | dim i = q}`.
-/
theorem finrank_reducedSingularHomology_sphereWedge [StrongRankCondition K] {J : Type w}
    [Fintype J] (dim : J → ℕ) (q : ℕ) :
    Module.finrank K
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) =
      (Finset.univ.filter fun i : J ↦ dim i = q).card := by
  classical
  rw [(reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim q).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_subtype]

/-- If no summand of `⋁_{i : J} S^{dim i}` has dimension `q`, then `H̃_q(⋁_i S^{dim i}; K) = 0`. -/
theorem isZero_reducedSingularHomology_sphereWedge_of_forall_ne {J : Type w} {dim : J → ℕ} {q : ℕ}
    (hq : ∀ i : J, dim i ≠ q) :
    IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) := by
  have : IsEmpty {i : J // dim i = q} := ⟨fun ⟨i, hi⟩ ↦ hq i hi⟩
  have : Subsingleton
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereWedge dim)) :=
    (reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim q).toEquiv.subsingleton_congr.2
      inferInstance
  exact ModuleCat.isZero_of_subsingleton _

end CommRingCoeff

section FieldCoeff

variable {K : Type w} [Field K]

private def dualFinsuppEquivFun (α : Type w) : Dual K (α →₀ K) ≃ₗ[K] (α → K) where
  toFun φ a := φ (Finsupp.single a 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Finsupp.lsum K fun a ↦ (f a) • LinearMap.id
  left_inv φ := by
    apply Finsupp.lhom_ext'; intro a; apply LinearMap.ext; intro c
    simp only [Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  right_inv f := funext fun a ↦ by
    simp only [Finsupp.lsum_apply, Finsupp.sum_single_index, map_zero, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, mul_one]

/-- For finite `J`, `H_q(⋁_{i : J} S^{dim i}; K)` is finite-dimensional over any field `K`. -/
instance finite_singularHomology_sphereWedge {J : Type w} [Finite J] (dim : J → ℕ) (q : ℕ) :
    Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{w} K) q).obj (ModuleCat.of K K)).obj
        (sphereWedge dim)) :=
  ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology (ModuleCat.of K K) q

/-- For finite `J`, `H^q(⋁_{i : J} S^{dim i}; K)` is finite-dimensional over any field `K`. -/
instance finite_singularCohomology_sphereWedge {J : Type w} [Finite J] (dim : J → ℕ) (q : ℕ) :
    Module.Finite K
      ((sphereWedge dim).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :=
  ((sphereWedge dim).finite_singularCohomology_iff (k := K) q).2 inferInstance

/-- **General `finrank` formula for ordinary singular cohomology of a finite wedge of spheres**:
`dim_K H^q(⋁_{i : J} S^{dim i}; K) = #{i : J | dim i = q} + δ_{q, 0}` for all `q : ℕ`. -/
theorem finrank_singularCohomology_sphereWedge {J : Type w} [Fintype J] (dim : J → ℕ) (q : ℕ) :
    Module.finrank K
        ((sphereWedge dim).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) =
      (Finset.univ.filter fun i : J ↦ dim i = q).card + if q = 0 then 1 else 0 := by
  classical
  rw [TopCat.finrank_singularCohomology,
    ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add,
    finrank_reducedSingularHomology_sphereWedge, Module.finrank_self]

/-- **Positive-degree `K`-linear equivalence for a wedge of spheres**:
`H^{m+1}(⋁_{i : J} S^{dim i}; K) ≃ₗ[K] ({i : J // dim i = m + 1} → K)`. -/
def singularCohomologySuccSphereWedgeEquiv {J : Type w} (dim : J → ℕ) (m : ℕ) :
    (sphereWedge dim).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (m + 1) ≃ₗ[K]
      ({i : J // dim i = m + 1} → K) := by
  let eRed := (((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of K K) m).app
    (sphereWedge dim)).symm.toLinearEquiv).trans
      (reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim (m + 1))
  exact ((sphereWedge dim).singularCohomologyDualEquiv (k := K) (m + 1)).trans
    ((eRed.symm.dualMap).trans (dualFinsuppEquivFun (K := K) {i : J // dim i = m + 1}))

/-- **Degree-zero `K`-linear equivalence for a wedge of spheres**:
`H^0(⋁_{i : J} S^{dim i}; K) ≃ₗ[K] (Unit ⊕ {i : J // dim i = 0} → K)`. -/
def singularCohomologyZeroSphereWedgeEquiv {J : Type w} (dim : J → ℕ) :
    (sphereWedge dim).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K]
      (Unit ⊕ {i : J // dim i = 0} → K) := by
  let w₀ : sphereWedge dim := TauCeti.WedgeSum.base _
  let eH0 := ((TauCeti.singularHomology₀SplitIso (ModuleCat.of K K) w₀ ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv).trans
      ((reducedSingularHomologySphereWedgeLinearEquiv (K := K) dim 0).prodCongr
        (LinearEquiv.refl K K))
  let eDualProd := (Module.dualProdDualEquivDual K ({i : J // dim i = 0} →₀ K) K).symm
  let eFun : (Dual K ({i : J // dim i = 0} →₀ K) × Dual K K) ≃ₗ[K]
      (Unit ⊕ {i : J // dim i = 0} → K) :=
    ((dualFinsuppEquivFun (K := K) {i : J // dim i = 0}).prodCongr
      (LinearMap.ringLmapEquivSelf K K K)).trans
      { toFun := fun p s ↦ s.elim (fun _ ↦ p.2) p.1
        map_add' := fun _ _ ↦ funext fun s ↦ by cases s <;> rfl
        map_smul' := fun _ _ ↦ funext fun s ↦ by cases s <;> rfl
        invFun := fun f ↦ (fun i ↦ f (.inr i), f (.inl ()))
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun s ↦ by cases s <;> rfl }
  exact ((sphereWedge dim).singularCohomologyDualEquiv (k := K) 0).trans
    ((eH0.symm.dualMap).trans (eDualProd.trans eFun))

/-- In positive degree `q ≥ 1`, if no summand has dimension `q`, `H^q(⋁_i S^{dim i}; K) = 0`. -/
theorem isZero_singularCohomology_sphereWedge_of_pos_of_forall_ne {J : Type w} {dim : J → ℕ}
    {q : ℕ} (hq0 : q ≠ 0) (hq : ∀ i : J, dim i ≠ q) :
    IsZero ((sphereWedge dim).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  let H := ((singularHomologyFunctor (ModuleCat.{w} K) (m + 1)).obj (ModuleCat.of K K)).obj
    (sphereWedge dim)
  have hOrdZero : IsZero H :=
    (isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := K) hq).of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of K K) m).app _).symm
  have : Subsingleton H := ModuleCat.isZero_iff_subsingleton.1 hOrdZero
  have : Subsingleton (Dual K H) :=
    ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  have : Subsingleton
      ((sphereWedge dim).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (m + 1)) :=
    ((sphereWedge dim).singularCohomologyDualEquiv (k := K) (m + 1)).toEquiv.subsingleton_congr.2
      inferInstance
  exact ModuleCat.isZero_of_subsingleton _

end FieldCoeff

end SphereWedge

/-! ### 4. Bouquets of spheres `⋁_{i : Fin m} S^d` -/

section SphereBouquet

/-- The bouquet `⋁_{i : Fin m} S^d` of `m` copies of the `d`-sphere glued at their canonical
basepoints, as an object of `TopCat.{0}`. For `m = 0`, this is a one-point space. -/
def sphereBouquet (m d : ℕ) : TopCat.{0} := sphereWedge.{0} (fun _ : Fin m ↦ d)

/-- Explicit definition of `TopCat.sphereBouquet`. -/
theorem sphereBouquet_def (m d : ℕ) : sphereBouquet m d = sphereWedge.{0} (fun _ : Fin m ↦ d) :=
  (rfl)

instance nonempty_sphereBouquet (m d : ℕ) : Nonempty (sphereBouquet m d) :=
  nonempty_sphereWedge (fun _ : Fin m ↦ d)

section Homology

variable (K : Type) [Field K]

/-- **Reduced singular homology of a sphere bouquet in its own dimension**:
`H̃_d(⋁_{i : Fin m} S^d; K) ≃ₗ[K] (Fin m → K)`, valid for all `m, d : ℕ`. -/
def reducedSingularHomologySphereBouquetEquiv (m d : ℕ) :
    (TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) d).obj (sphereBouquet m d) ≃ₗ[K]
      (Fin m → K) :=
  (reducedSingularHomologySphereWedgeLinearEquiv (K := K) (fun _ : Fin m ↦ d) d).trans
    ((Finsupp.linearEquivFunOnFinite K K (Subtype fun _ : Fin m ↦ d = d)).trans
      (LinearEquiv.funCongrLeft K K (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm))

/-- Reduced singular homology of `TopCat.sphereBouquet m d` is finite-dimensional over `K`. -/
instance finite_reducedSingularHomology_sphereBouquet (m d q : ℕ) :
    Module.Finite K
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereBouquet m d)) :=
  finite_reducedSingularHomology_sphereWedge (K := K) (fun _ : Fin m ↦ d) q

/-- `dim_K H̃_q(⋁_{i : Fin m} S^d; K) = m` when `q = d` and `0` otherwise (all `m, d, q : ℕ`). -/
@[simp]
theorem finrank_reducedSingularHomology_sphereBouquet (m d q : ℕ) :
    Module.finrank K
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereBouquet m d)) =
      if q = d then m else 0 := by
  rw [sphereBouquet_def, finrank_reducedSingularHomology_sphereWedge]
  by_cases h : q = d
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Reduced singular homology of `TopCat.sphereBouquet m d` vanishes in every degree `q ≠ d`. -/
theorem isZero_reducedSingularHomology_sphereBouquet_of_ne (m d q : ℕ) (hq : q ≠ d) :
    IsZero
      ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of K K) q).obj (sphereBouquet m d)) :=
  isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := K) (fun _ ↦ hq.symm)

end Homology

section Cohomology

variable (K : Type) [Field K]

/-- Ordinary singular cohomology of `TopCat.sphereBouquet m d` is finite-dimensional over `K`. -/
instance finite_singularCohomology_sphereBouquet (m d q : ℕ) :
    Module.Finite K
      ((sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :=
  finite_singularCohomology_sphereWedge (K := K) (fun _ : Fin m ↦ d) q

/-- Unified `finrank` formula for `H^q(⋁_{i : Fin m} S^d; K)` over any field `K`. -/
theorem finrank_singularCohomology_sphereBouquet (m d q : ℕ) :
    Module.finrank K
        ((sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) =
      (if q = d then m else 0) + if q = 0 then 1 else 0 := by
  rw [sphereBouquet_def, finrank_singularCohomology_sphereWedge]
  by_cases h : q = d
  · subst h; simp
  · simp [h, Ne.symm h]

/-- For `d = 0`, `H^0(⋁_{i : Fin m} S^0; K) ≃ₗ[K] (Unit ⊕ Fin m → K)`. -/
def singularCohomologyZeroSphereBouquetZeroEquiv (m : ℕ) :
    (sphereBouquet m 0).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K]
      (Unit ⊕ Fin m → K) :=
  (singularCohomologyZeroSphereWedgeEquiv (K := K) (fun _ : Fin m ↦ 0)).trans
    (LinearEquiv.funCongrLeft K K
      (Equiv.sumCongr (Equiv.refl Unit) (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm))

/-- For `d = 0`, `dim_K H^0(⋁_{i : Fin m} S^0; K) = m + 1`. -/
theorem finrank_singularCohomology_sphereBouquet_zero_zero (m : ℕ) :
    Module.finrank K
        ((sphereBouquet m 0).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0) =
      m + 1 := by
  rw [finrank_singularCohomology_sphereBouquet]; simp

/-- For `d = 0`, singular cohomology of `⋁_{i : Fin m} S^0` vanishes in all degrees `q ≥ 1`. -/
theorem isZero_singularCohomology_sphereBouquet_zero_of_one_le (m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    IsZero ((sphereBouquet m 0).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :=
  isZero_singularCohomology_sphereWedge_of_pos_of_forall_ne (K := K) (by omega)
    (fun _ ↦ by omega)

/-- For `d ≥ 1`, `H^0(⋁_{i : Fin m} S^d; K) ≃ₗ[K] K`. -/
def singularCohomologyZeroSphereBouquetEquiv (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0 ≃ₗ[K] K := by
  have : IsEmpty {i : Fin m // d = 0} := ⟨fun ⟨_, h⟩ ↦ by omega⟩
  exact (singularCohomologyZeroSphereWedgeEquiv (K := K) (fun _ : Fin m ↦ d)).trans
    ((LinearEquiv.funCongrLeft K K (Equiv.sumEmpty Unit {i : Fin m // d = 0}).symm).trans
      (LinearEquiv.funUnique Unit K K))

/-- For `d ≥ 1`, `H^d(⋁_{i : Fin m} S^d; K) ≃ₗ[K] (Fin m → K)`. -/
def singularCohomologyDimSphereBouquetEquiv (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d ≃ₗ[K]
      (Fin m → K) := by
  cases d with
  | zero => exact absurd hd (by omega)
  | succ k =>
    exact (singularCohomologySuccSphereWedgeEquiv (K := K) (fun _ : Fin m ↦ k + 1) k).trans
      (LinearEquiv.funCongrLeft K K (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm)

/-- For `d ≥ 1`, `dim_K H^0(⋁_{i : Fin m} S^d; K) = 1`. -/
theorem finrank_singularCohomology_sphereBouquet_zero (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank K
        ((sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0) = 1 := by
  rw [finrank_singularCohomology_sphereBouquet]
  simp [show (0 : ℕ) ≠ d by omega]

/-- For `d ≥ 1`, `dim_K H^d(⋁_{i : Fin m} S^d; K) = m`. -/
theorem finrank_singularCohomology_sphereBouquet_dim (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank K
        ((sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d) = m := by
  rw [finrank_singularCohomology_sphereBouquet]
  simp [show d ≠ 0 by omega]

/-- Singular cohomology of `⋁_{i : Fin m} S^d` vanishes for `q ≠ 0` and `q ≠ d`. -/
theorem isZero_singularCohomology_sphereBouquet_of_ne (m : ℕ) {d q : ℕ} (hq0 : q ≠ 0)
    (hqd : q ≠ d) :
    IsZero ((sphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q) :=
  isZero_singularCohomology_sphereWedge_of_pos_of_forall_ne (K := K) hq0 (fun _ ↦ hqd.symm)

/-- When `m = 0` and `d ≥ 1`, `H^d(⋁_0 S^d; K) = 0`. -/
theorem isZero_singularCohomology_sphereBouquet_zero_count {d : ℕ} (hd : 1 ≤ d) :
    IsZero ((sphereBouquet 0 d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d) :=
  isZero_singularCohomology_sphereWedge_of_pos_of_forall_ne (K := K) (by omega)
    (fun i ↦ Fin.elim0 i)

end Cohomology

end SphereBouquet

/-! ### 5. Circle-bouquet wedges `S^1 ∨ ⋁_{i : Fin m} S^d` -/

section CircleWedgeSphereBouquet

/-- Dimension assignment on `Unit ⊕ Fin m` giving `1` on `Sum.inl ()` and `d` on `Sum.inr i`. -/
def circleWedgeSphereBouquetDim (m d : ℕ) : Unit ⊕ Fin m → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ d)

/-- Explicit definition of `TopCat.circleWedgeSphereBouquetDim`. -/
theorem circleWedgeSphereBouquetDim_def (m d : ℕ) :
    circleWedgeSphereBouquetDim m d = Sum.elim (fun _ ↦ 1) (fun _ ↦ d) := (rfl)

@[simp, grind =]
theorem circleWedgeSphereBouquetDim_inl (m d : ℕ) (u : Unit) :
    circleWedgeSphereBouquetDim m d (Sum.inl u) = 1 := (rfl)

@[simp, grind =]
theorem circleWedgeSphereBouquetDim_inr (m d : ℕ) (i : Fin m) :
    circleWedgeSphereBouquetDim m d (Sum.inr i) = d := (rfl)

/-- The wedge sum `S^1 ∨ ⋁_{i : Fin m} S^d`, indexed by `Unit ⊕ Fin m`, in `TopCat.{0}`. -/
def circleWedgeSphereBouquet (m d : ℕ) : TopCat.{0} :=
  sphereWedge.{0} (circleWedgeSphereBouquetDim m d)

/-- Explicit definition of `TopCat.circleWedgeSphereBouquet`. -/
theorem circleWedgeSphereBouquet_def (m d : ℕ) :
    circleWedgeSphereBouquet m d = sphereWedge.{0} (circleWedgeSphereBouquetDim m d) := (rfl)

instance nonempty_circleWedgeSphereBouquet (m d : ℕ) :
    Nonempty (circleWedgeSphereBouquet m d) :=
  nonempty_sphereWedge (circleWedgeSphereBouquetDim m d)

section Cohomology

variable (K : Type) [Field K]

/-- Ordinary singular cohomology of `S^1 ∨ ⋁_{i : Fin m} S^d` is finite-dimensional over `K`. -/
instance finite_singularCohomology_circleWedgeSphereBouquet (m d q : ℕ) :
    Module.Finite K
      ((circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K
        (ModuleCat.of K K) q) :=
  finite_singularCohomology_sphereWedge (K := K) (circleWedgeSphereBouquetDim m d) q

/-- Unified `finrank` formula for `H^q(S^1 ∨ ⋁_{i : Fin m} S^d; K)` over any field `K`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet (m d q : ℕ) :
    Module.finrank K
        ((circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) q) =
      (if q = 1 then 1 else 0) + (if q = d then m else 0) + if q = 0 then 1 else 0 := by
  classical
  rw [circleWedgeSphereBouquet_def, finrank_singularCohomology_sphereWedge, ← Fintype.card_subtype]
  let e : {x : Unit ⊕ Fin m // circleWedgeSphereBouquetDim m d x = q} ≃
      ({u : Unit // (1 : ℕ) = q} ⊕ {i : Fin m // d = q}) :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with | .inl u => .inl ⟨u, hx⟩ | .inr i => .inr ⟨i, hx⟩
      invFun := fun y ↦ match y with | .inl ⟨u, hu⟩ => ⟨.inl u, hu⟩ | .inr ⟨i, hi⟩ => ⟨.inr i, hi⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]
  congr 1; congr 1
  · by_cases h1 : q = 1
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  · by_cases hd : q = d
    · subst hd; simp
    · simp [hd, Ne.symm hd]

/-- For `d ≥ 1`, `H^0(S^1 ∨ ⋁_{i : Fin m} S^d; K) ≃ₗ[K] K`. -/
def singularCohomologyZeroCircleWedgeSphereBouquetEquiv (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0
      ≃ₗ[K] K := by
  have : IsEmpty {x : Unit ⊕ Fin m // circleWedgeSphereBouquetDim m d x = 0} :=
    ⟨fun ⟨x, hx⟩ ↦ by cases x <;> simp at hx; omega⟩
  exact (singularCohomologyZeroSphereWedgeEquiv (K := K) (circleWedgeSphereBouquetDim m d)).trans
    ((LinearEquiv.funCongrLeft K K
      (Equiv.sumEmpty Unit {x : Unit ⊕ Fin m // circleWedgeSphereBouquetDim m d x = 0}).symm).trans
      (LinearEquiv.funUnique Unit K K))

/-- For `d ≥ 2`, `H^1(S^1 ∨ ⋁_{i : Fin m} S^d; K) ≃ₗ[K] K`. -/
def singularCohomologyOneCircleWedgeSphereBouquetEquiv (m : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 1
      ≃ₗ[K] K := by
  let eIdx : Unit ≃ {x : Unit ⊕ Fin m // circleWedgeSphereBouquetDim m d x = 1} :=
    { toFun := fun u ↦ ⟨.inl u, rfl⟩
      invFun := fun ⟨x, hx⟩ ↦ match x with | .inl u => u | .inr _ => by simp at hx; omega
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl u => rfl | inr i => simp at hx; omega }
  exact (singularCohomologySuccSphereWedgeEquiv (K := K) (circleWedgeSphereBouquetDim m d) 0).trans
    ((LinearEquiv.funCongrLeft K K eIdx).trans (LinearEquiv.funUnique Unit K K))

/-- For `d ≥ 2`, `H^d(S^1 ∨ ⋁_{i : Fin m} S^d; K) ≃ₗ[K] (Fin m → K)`. -/
def singularCohomologyDimCircleWedgeSphereBouquetEquiv (m : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    (circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) d
      ≃ₗ[K] (Fin m → K) := by
  cases d with
  | zero => exact absurd hd (by omega)
  | succ k =>
    let eIdx : Fin m ≃ {x : Unit ⊕ Fin m // circleWedgeSphereBouquetDim m (k + 1) x = k + 1} :=
      { toFun := fun i ↦ ⟨.inr i, rfl⟩
        invFun := fun ⟨x, hx⟩ ↦ match x with | .inl _ => by simp at hx; omega | .inr i => i
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl _ => simp at hx; omega | inr i => rfl }
    exact (singularCohomologySuccSphereWedgeEquiv (K := K)
      (circleWedgeSphereBouquetDim m (k + 1)) k).trans (LinearEquiv.funCongrLeft K K eIdx)

/-- For `d ≥ 1`, `dim_K H^0(S^1 ∨ ⋁_{i : Fin m} S^d; K) = 1`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet_zero (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank K
        ((circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) 0) = 1 := by
  rw [finrank_singularCohomology_circleWedgeSphereBouquet]
  simp [show (0 : ℕ) ≠ d by omega]

/-- For `d ≥ 2`, `dim_K H^1(S^1 ∨ ⋁_{i : Fin m} S^d; K) = 1`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet_one (m : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank K
        ((circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) 1) = 1 := by
  rw [finrank_singularCohomology_circleWedgeSphereBouquet]
  simp [show (1 : ℕ) ≠ d by omega]

/-- For `d ≥ 2`, `dim_K H^d(S^1 ∨ ⋁_{i : Fin m} S^d; K) = m`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet_dim (m : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank K
        ((circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) d) = m := by
  rw [finrank_singularCohomology_circleWedgeSphereBouquet]
  simp [show d ≠ 0 by omega, show d ≠ 1 by omega]

/-- Singular cohomology of `S^1 ∨ ⋁_{i : Fin m} S^d` vanishes in every degree `q ∉ {0, 1, d}`. -/
theorem isZero_singularCohomology_circleWedgeSphereBouquet_of_ne (m d : ℕ) {q : ℕ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqd : q ≠ d) :
    IsZero ((circleWedgeSphereBouquet m d).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) q) :=
  isZero_singularCohomology_sphereWedge_of_pos_of_forall_ne (K := K) hq0 fun x ↦ by
    cases x with | inl _ => exact hq1.symm | inr _ => exact hqd.symm

/-- For `d = 1`, `H^1(S^1 ∨ ⋁_{i : Fin m} S^1; K) ≃ₗ[K] (Unit ⊕ Fin m → K)`. -/
def singularCohomologyOneCircleWedgeSphereBouquetOneEquiv (m : ℕ) :
    (circleWedgeSphereBouquet m 1).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 1
      ≃ₗ[K] (Unit ⊕ Fin m → K) := by
  have hall : ∀ x : Unit ⊕ Fin m, circleWedgeSphereBouquetDim m 1 x = 1 := fun x ↦ by
    cases x <;> rfl
  exact (singularCohomologySuccSphereWedgeEquiv (K := K) (circleWedgeSphereBouquetDim m 1) 0).trans
    (LinearEquiv.funCongrLeft K K (Equiv.subtypeUnivEquiv hall).symm)

/-- For `d = 1`, `dim_K H^1(S^1 ∨ ⋁_{i : Fin m} S^1; K) = m + 1`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet_one_one (m : ℕ) :
    Module.finrank K
        ((circleWedgeSphereBouquet m 1).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) 1) = m + 1 := by
  rw [finrank_singularCohomology_circleWedgeSphereBouquet]; simp [Nat.add_comm]

/-- For `d = 1`, singular cohomology of `S^1 ∨ ⋁_{i : Fin m} S^1` vanishes for `q ≥ 2`. -/
theorem isZero_singularCohomology_circleWedgeSphereBouquet_one_of_two_le (m : ℕ) {q : ℕ}
    (hq : 2 ≤ q) :
    IsZero ((circleWedgeSphereBouquet m 1).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) q) :=
  isZero_singularCohomology_circleWedgeSphereBouquet_of_ne K m 1 (by omega) (by omega) (by omega)

/-- For `d = 0`, `dim_K H^0(S^1 ∨ ⋁_{i : Fin m} S^0; K) = m + 1`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet_zero_zero (m : ℕ) :
    Module.finrank K
        ((circleWedgeSphereBouquet m 0).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) 0) = m + 1 := by
  rw [finrank_singularCohomology_circleWedgeSphereBouquet]; simp

/-- For `d = 0`, `dim_K H^1(S^1 ∨ ⋁_{i : Fin m} S^0; K) = 1`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet_zero_one (m : ℕ) :
    Module.finrank K
        ((circleWedgeSphereBouquet m 0).singularCohomology (ModuleCat.of K K) K
          (ModuleCat.of K K) 1) = 1 := by
  rw [finrank_singularCohomology_circleWedgeSphereBouquet]; simp

/-- For `d = 0`, singular cohomology of `S^1 ∨ ⋁_{i : Fin m} S^0` vanishes for `q ≥ 2`. -/
theorem isZero_singularCohomology_circleWedgeSphereBouquet_zero_of_two_le (m : ℕ) {q : ℕ}
    (hq : 2 ≤ q) :
    IsZero ((circleWedgeSphereBouquet m 0).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) q) :=
  isZero_singularCohomology_circleWedgeSphereBouquet_of_ne K m 0 (by omega) (by omega) (by omega)

end Cohomology

end CircleWedgeSphereBouquet

/-! ### 6. Concrete `[Nontrivial]` witnesses over `ℚ` -/

section Witnesses

/-- Concrete witness over `ℚ`: `dim_ℚ H^2(S^2 ∨ S^2; ℚ) = 2`. -/
theorem finrank_singularCohomology_sphereBouquet_two_two_rat :
    Module.finrank ℚ
        ((sphereBouquet 2 2).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) = 2 :=
  finrank_singularCohomology_sphereBouquet_dim ℚ 2 (d := 2) (by omega)

/-- Concrete witness over `ℚ`: `dim_ℚ H^2(S^1 ∨ S^2 ∨ S^2; ℚ) = 2` and `dim_ℚ H^1 = 1`. -/
theorem finrank_singularCohomology_circleWedgeSphereBouquet_two_two_rat :
    Module.finrank ℚ
          ((circleWedgeSphereBouquet 2 2).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2) = 2 ∧
      Module.finrank ℚ
          ((circleWedgeSphereBouquet 2 2).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 1) = 1 :=
  ⟨finrank_singularCohomology_circleWedgeSphereBouquet_dim ℚ 2 (d := 2) (by omega),
    finrank_singularCohomology_circleWedgeSphereBouquet_one ℚ 2 (d := 2) (by omega)⟩

/-- Boundary sharpness witness at `d = 0`: `dim_ℚ H^0(⋁_1 S^0; ℚ) = 2 ≠ 1`. -/
theorem finrank_singularCohomology_sphereBouquet_one_zero_rat_ne_one :
    Module.finrank ℚ
        ((sphereBouquet 1 0).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0) ≠ 1 := by
  rw [finrank_singularCohomology_sphereBouquet_zero_zero ℚ 1]; omega

end Witnesses

end TopCat
