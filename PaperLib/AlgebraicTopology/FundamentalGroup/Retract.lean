module

public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.HSpace
public import TauCeti.Topology.Homotopy.Homotopic.Rel

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy

/-!
# Pointed Homotopies, Retractions, and H-Space Commutativity

This module develops pointed homotopy invariance, retraction splittings and obstructions, strong
deformation retraction isomorphisms, and H-space Eckmann--Hilton commutativity on fundamental
groups (`FundamentalGroup X x`):

1. **Pointed homotopy invariance (`prop:fg-pointed-homotopy-invariance`)**: continuous maps `f₀` and
   `f₁` homotopic relative to `{x}` agree at `x` (`ContinuousMap.HomotopicRel.fst_eq_snd` from
   `Mathlib.Topology.Homotopy.Basic`) and induce identical basepoint-adjusted homomorphisms
   (`FundamentalGroup.mapOfEq_congr_homotopicRel`,
   `FundamentalGroup.mapOfEq_eq_map_of_homotopicRel`).
   Mutual pointed homotopy inverses therefore assemble into an explicit group isomorphism
   `FundamentalGroup.pointedHomotopyMulEquiv` whose forward and inverse maps are `mapOfEq` without
   path-trace conjugation.
2. **Retractions, subgroup factorization, and obstructions (`thm:fg-retraction-splitting`)**: for
   `i : C(A, X)` and `r : C(X, A)` with `r.comp i = ContinuousMap.id A` (building alongside
   `TauCeti.isIncompressible_of_leftInverse` from
   `TauCeti.AlgebraicTopology.FundamentalGroup.Incompressible`), `r_* ∘ i_* = id`, `i_*` is
   injective (`ker = ⊥`), `r_*` is surjective (`range = ⊤`), `ker r_*` and `range i_*` are disjoint
   and generate `FundamentalGroup X (i a)`, and every element `g : FundamentalGroup X (i a)` factors
   uniquely as `k * map i a h` with `k ∈ ker r_*` and `h : FundamentalGroup A a`. Consequently, a
   space with nontrivial `π₁` admits no continuous retraction from a simply connected space (nor a
   categorical `CategoryTheory.Retract` in `TopCat` from a space with trivial `π₁` everywhere),
   witnessed negatively by `Circle → Metric.closedBall (0 : ℂ) 1` and positively by
   `Circle → Circle × ℝ`.
3. **Strong deformation retractions (`thm:fg-strong-deformation-retract`)**: when additionally
   `(i.comp r).HomotopicRel (.id X) (Set.range i)`,
   `FundamentalGroup.strongDeformationRetractMulEquiv`
   identifies `FundamentalGroup A a ≃* FundamentalGroup X (i a)` strictly via `map i a` and
   `mapOfEq r`, and `FundamentalGroup.map_retraction_bijective_of_strongDeformationRetract` proves
   that `FundamentalGroup.map r x` is bijective at every `x : X`.
4. **H-space Eckmann--Hilton commutativity (`thm:fg-hspace-abelian`)**: transporting
   `HSpace.pathHmul` along `HSpace.hmul_e_e` defines `HSpace.fundamentalGroupHmul` on
   `FundamentalGroup Y (HSpace.e : Y)`, which coincides with loop concatenation and makes
   `FundamentalGroup Y (HSpace.e : Y)` (and `FundamentalGroup Y y` at every `y` when `Y` is
   path-connected) abelian. Non-commuting elements in `π₁(X, x)` obstruct any `HSpace X` structure,
   witnessed positively on `Circle` and negatively on the figure-eight wedge sum `S¹ ∨ S¹`.

## Main declarations

- `FundamentalGroup.mapOfEq_eq_map_of_homotopicRel`,
  `FundamentalGroup.mapOfEq_congr_homotopicRel`,
  `FundamentalGroup.leftInverse_mapOfEq_of_homotopicRel`,
  `FundamentalGroup.pointedHomotopyMulEquiv`: pointed homotopy invariance and explicit pointed
  homotopy equivalence isomorphism on `FundamentalGroup`.
- `FundamentalGroup.mapOfEq_comp_map_of_retraction`,
  `FundamentalGroup.mapOfEq_map_of_retraction`,
  `FundamentalGroup.leftInverse_mapOfEq_map_of_retraction`,
  `FundamentalGroup.map_injective_of_retraction`,
  `FundamentalGroup.ker_map_eq_bot_of_retraction`,
  `FundamentalGroup.mapOfEq_surjective_of_retraction`,
  `FundamentalGroup.map_surjective_of_retraction`,
  `FundamentalGroup.range_mapOfEq_eq_top_of_retraction`,
  `FundamentalGroup.disjoint_ker_range_of_retraction`,
  `FundamentalGroup.existsUnique_mul_mem_ker_of_retraction`,
  `FundamentalGroup.ker_sup_range_of_retraction`: splitting and unique subgroup factorization of
  `FundamentalGroup X (i a)` induced by a continuous retraction.
- `FundamentalGroup.not_exists_retraction_of_nontrivial_of_subsingleton`,
  `FundamentalGroup.not_exists_retraction_of_simplyConnectedSpace`,
  `FundamentalGroup.isEmpty_retract_topCat_of_nontrivial_fundamentalGroup`,
  `TauCeti.circleToClosedUnitDisk`,
  `TauCeti.not_exists_retraction_circleToClosedUnitDisk`,
  `TauCeti.isEmpty_retract_circle_closedUnitDisk`,
  `TauCeti.exists_retraction_circle_prod_real`: retraction obstructions and `[Nontrivial]` planar
  and product witnesses.
- `FundamentalGroup.strongDeformationRetractMulEquiv`,
  `FundamentalGroup.map_retraction_bijective_of_strongDeformationRetract`,
  `TauCeti.exists_strongDeformationRetract_circle_prod_real`: strict `MulEquiv` at subspace
  basepoints, global bijectivity of `map r x`, and `[Nontrivial]` witness on `Circle ↪ Circle × ℝ`
  for strong deformation retractions.
- `HSpace.fundamentalGroupHmul`, `HSpace.fundamentalGroupHmul_eq_mul`,
  `HSpace.mul_comm_fundamentalGroup_e`, `HSpace.commGroupFundamentalGroup`,
  `HSpace.mul_comm_fundamentalGroup`, `HSpace.isEmpty_of_not_commute_fundamentalGroup`,
  `Circle.nonempty_hSpace_and_nontrivial_fundamentalGroup`,
  `TauCeti.isEmpty_hSpace_wedgeSum_circle_fin_two`: Eckmann--Hilton commutativity and non-abelian
  obstruction for H-spaces, with positive `Circle` and negative `S¹ ∨ S¹` witnesses.
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology
open scoped ContinuousMap HSpaces

universe u

namespace FundamentalGroup

section PointedHomotopy

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- If `f₀` and `f₁` are homotopic relative to `{x}`, then the basepoint-adjusted homomorphism
`mapOfEq f₀ hx` along `hx : f₀ x = f₁ x` coincides with `map f₁ x`. -/
theorem mapOfEq_eq_map_of_homotopicRel {f₀ f₁ : C(X, Y)} {x : X}
    (h : f₀.HomotopicRel f₁ {x}) (hx : f₀ x = f₁ x) :
    mapOfEq f₀ hx = map f₁ x :=
  (mapOfEq_eq_of_homotopicRel hx rfl (mem_singleton x) h).trans (mapOfEq_rfl f₁)

/-- If `f₀` and `f₁` are homotopic relative to `{x}`, then their basepoint-adjusted homomorphisms
into `FundamentalGroup Y y` along `h₀ : f₀ x = y` and `h₁ : f₁ x = y` are equal. -/
theorem mapOfEq_congr_homotopicRel {f₀ f₁ : C(X, Y)} {x : X} {y : Y}
    (h : f₀.HomotopicRel f₁ {x}) (h₀ : f₀ x = y) (h₁ : f₁ x = y) :
    mapOfEq f₀ h₀ = mapOfEq f₁ h₁ :=
  mapOfEq_eq_of_homotopicRel h₀ h₁ (mem_singleton x) h

/-- Left-inverse identity on `FundamentalGroup` induced by a pointed homotopy
`(g.comp f).HomotopicRel (.id X) {x}`. -/
theorem leftInverse_mapOfEq_of_homotopicRel {f : C(X, Y)} {g : C(Y, X)} {x : X} {y : Y}
    (hf : f x = y) (hg : g y = x) (hgf : (g.comp f).HomotopicRel (.id X) {x}) :
    Function.LeftInverse (mapOfEq g hg) (mapOfEq f hf) := fun p ↦ by
  rw [mapOfEq_comp g f hf hg p]
  exact (DFunLike.congr_fun
    (mapOfEq_congr_homotopicRel hgf _ (rfl : ContinuousMap.id X x = x)) p).trans
    (mapOfEq_id rfl p)

/-- A pointed homotopy equivalence `(X, x) ≃ (Y, y)` given by continuous maps `f : C(X, Y)` and
`g : C(Y, X)` with `hf : f x = y`, `hg : g y = x`, `(g.comp f).HomotopicRel (.id X) {x}`, and
`(f.comp g).HomotopicRel (.id Y) {y}` induces a group isomorphism
`FundamentalGroup X x ≃* FundamentalGroup Y y` whose forward map is `mapOfEq f hf` and whose
inverse map is `mapOfEq g hg`, without path-trace conjugation. -/
def pointedHomotopyMulEquiv {f : C(X, Y)} {g : C(Y, X)} {x : X} {y : Y}
    (hf : f x = y) (hg : g y = x)
    (hgf : (g.comp f).HomotopicRel (.id X) {x})
    (hfg : (f.comp g).HomotopicRel (.id Y) {y}) :
    FundamentalGroup X x ≃* FundamentalGroup Y y where
  toFun := mapOfEq f hf
  invFun := mapOfEq g hg
  left_inv := leftInverse_mapOfEq_of_homotopicRel hf hg hgf
  right_inv := leftInverse_mapOfEq_of_homotopicRel hg hf hfg
  map_mul' := (mapOfEq f hf).map_mul

/-- Explicit `MonoidHom.toMulEquiv` characterization of `pointedHomotopyMulEquiv`. -/
theorem pointedHomotopyMulEquiv_def {f : C(X, Y)} {g : C(Y, X)} {x : X} {y : Y}
    (hf : f x = y) (hg : g y = x)
    (hgf : (g.comp f).HomotopicRel (.id X) {x})
    (hfg : (f.comp g).HomotopicRel (.id Y) {y}) :
    pointedHomotopyMulEquiv hf hg hgf hfg =
      MonoidHom.toMulEquiv (mapOfEq f hf) (mapOfEq g hg)
        (MonoidHom.ext (leftInverse_mapOfEq_of_homotopicRel hf hg hgf))
        (MonoidHom.ext (leftInverse_mapOfEq_of_homotopicRel hg hf hfg)) :=
  (rfl)

/-- Forward action of `pointedHomotopyMulEquiv` on `FundamentalGroup X x` via `mapOfEq f hf`. -/
@[simp, grind =]
theorem pointedHomotopyMulEquiv_apply {f : C(X, Y)} {g : C(Y, X)} {x : X} {y : Y}
    (hf : f x = y) (hg : g y = x)
    (hgf : (g.comp f).HomotopicRel (.id X) {x})
    (hfg : (f.comp g).HomotopicRel (.id Y) {y})
    (p : FundamentalGroup X x) :
    pointedHomotopyMulEquiv hf hg hgf hfg p = mapOfEq f hf p :=
  (rfl)

/-- Inverse action of `pointedHomotopyMulEquiv` on `FundamentalGroup Y y` via `mapOfEq g hg`. -/
@[simp, grind =]
theorem pointedHomotopyMulEquiv_symm_apply {f : C(X, Y)} {g : C(Y, X)} {x : X} {y : Y}
    (hf : f x = y) (hg : g y = x)
    (hgf : (g.comp f).HomotopicRel (.id X) {x})
    (hfg : (f.comp g).HomotopicRel (.id Y) {y})
    (q : FundamentalGroup Y y) :
    (pointedHomotopyMulEquiv hf hg hgf hfg).symm q = mapOfEq g hg q :=
  (rfl)

/-- The identity pointed homotopy equivalence induces `MulEquiv.refl` on `FundamentalGroup X x`. -/
@[simp, grind =]
theorem pointedHomotopyMulEquiv_id (x : X) :
    pointedHomotopyMulEquiv (rfl : ContinuousMap.id X x = x)
      (rfl : ContinuousMap.id X x = x) (.refl _) (.refl _) =
      MulEquiv.refl (FundamentalGroup X x) :=
  MulEquiv.ext fun p ↦ mapOfEq_id rfl p

/-- Swapping the forward and inverse pointed maps in `pointedHomotopyMulEquiv` yields the inverse
group isomorphism. -/
@[grind =]
theorem pointedHomotopyMulEquiv_symm {f : C(X, Y)} {g : C(Y, X)} {x : X} {y : Y}
    (hf : f x = y) (hg : g y = x)
    (hgf : (g.comp f).HomotopicRel (.id X) {x})
    (hfg : (f.comp g).HomotopicRel (.id Y) {y}) :
    (pointedHomotopyMulEquiv hf hg hgf hfg).symm =
      pointedHomotopyMulEquiv hg hf hfg hgf :=
  (rfl)

/-- Composing two pointed homotopy equivalences corresponds to `MulEquiv.trans` on
`pointedHomotopyMulEquiv`. -/
theorem pointedHomotopyMulEquiv_comp {f : C(X, Y)} {g : C(Y, X)} {f' : C(Y, Z)} {g' : C(Z, Y)}
    {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = x) (hf' : f' y = z) (hg' : g' z = y)
    (hgf : (g.comp f).HomotopicRel (.id X) {x})
    (hfg : (f.comp g).HomotopicRel (.id Y) {y})
    (hgf' : (g'.comp f').HomotopicRel (.id Y) {y})
    (hfg' : (f'.comp g').HomotopicRel (.id Z) {z})
    (hgf_comp : ((g.comp g').comp (f'.comp f)).HomotopicRel (.id X) {x})
    (hfg_comp : ((f'.comp f).comp (g.comp g')).HomotopicRel (.id Z) {z}) :
    pointedHomotopyMulEquiv
      (show (f'.comp f) x = z by rw [ContinuousMap.comp_apply, hf, hf'])
      (show (g.comp g') z = x by rw [ContinuousMap.comp_apply, hg', hg])
      hgf_comp hfg_comp =
      (pointedHomotopyMulEquiv hf hg hgf hfg).trans
        (pointedHomotopyMulEquiv hf' hg' hgf' hfg') :=
  MulEquiv.ext fun p ↦ (mapOfEq_comp f' f hf hf' p).symm

end PointedHomotopy

section Retraction

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- If `r : C(X, A)` is a continuous left inverse to `i : C(A, X)` (`r.comp i = .id A`), then at
every basepoint `a : A` the composite of `map i a` with the basepoint-adjusted homomorphism
`mapOfEq r` along `r (i a) = a` is the identity homomorphism on `FundamentalGroup A a`. -/
@[simp]
theorem mapOfEq_comp_map_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    (mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)).comp (map i a) =
      MonoidHom.id (FundamentalGroup A a) :=
  MonoidHom.ext fun p ↦ by
    simpa only [MonoidHom.comp_apply, MonoidHom.id_apply, mapOfEq_rfl] using
      mapOfEq_mapOfEq_of_comp_eq_id r i rfl (show r (i a) = a from DFunLike.congr_fun hri a) hri p

/-- Pointwise cancellation `mapOfEq r _ (map i a p) = p` on `FundamentalGroup A a` for a continuous
retraction `r.comp i = .id A`. -/
@[simp, grind =]
theorem mapOfEq_map_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) (p : FundamentalGroup A a) :
    mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a) (map i a p) = p :=
  DFunLike.congr_fun (mapOfEq_comp_map_of_retraction hri a) p

/-- Pointwise left-inverse identity `r_* ∘ i_* = id` on `FundamentalGroup A a` for a continuous
retraction `r.comp i = .id A`. -/
theorem leftInverse_mapOfEq_map_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    Function.LeftInverse (mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)) (map i a) :=
  mapOfEq_map_of_retraction hri a

/-- A continuous map admitting a continuous left inverse induces an injective homomorphism on
fundamental groups at every basepoint. -/
theorem map_injective_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    Function.Injective (map i a) :=
  (leftInverse_mapOfEq_map_of_retraction hri a).injective

/-- If `i : C(A, X)` admits a continuous left inverse `r : C(X, A)`, then `(map i a).ker = ⊥`. -/
theorem ker_map_eq_bot_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    (map i a).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff (map i a)).2 (map_injective_of_retraction hri a)

/-- If `r.comp i = .id A`, the basepoint-adjusted homomorphism
`mapOfEq r : FundamentalGroup X (i a) →* FundamentalGroup A a` is surjective. -/
theorem mapOfEq_surjective_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    Function.Surjective (mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)) :=
  (leftInverse_mapOfEq_map_of_retraction hri a).surjective

/-- If `r.comp i = .id A`, the unadjusted induced homomorphism
`map r (i a) : FundamentalGroup X (i a) →* FundamentalGroup A (r (i a))` is surjective. -/
theorem map_surjective_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    Function.Surjective (map r (i a)) := by
  have hbase : r (i a) = a := DFunLike.congr_fun hri a
  have hsurj : Function.Surjective
      ((eqToIso (congrArg FundamentalGroupoid.mk hbase)).conj.toMonoidHom.comp (map r (i a))) :=
    mapOfEq_surjective_of_retraction hri a
  intro q
  obtain ⟨p, hp⟩ := hsurj ((eqToIso (congrArg FundamentalGroupoid.mk hbase)).conj q)
  exact ⟨p, (eqToIso (congrArg FundamentalGroupoid.mk hbase)).conj.injective hp⟩

/-- If `r.comp i = .id A`, the range of `mapOfEq r` at `i a` is the entire group
`FundamentalGroup A a`. -/
theorem range_mapOfEq_eq_top_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    (mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)).range = ⊤ :=
  MonoidHom.range_eq_top.2 (mapOfEq_surjective_of_retraction hri a)

/-- In `FundamentalGroup X (i a)`, the kernel of the retraction homomorphism `mapOfEq r` and the
image of `map i a` have trivial intersection (`Disjoint`). -/
theorem disjoint_ker_range_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    Disjoint (mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)).ker
      (map i a).range := by
  rw [Subgroup.disjoint_def]
  rintro g hg ⟨h, rfl⟩
  rw [MonoidHom.mem_ker, leftInverse_mapOfEq_map_of_retraction hri a h] at hg
  rw [hg, map_one]

/-- Every element `g : FundamentalGroup X (i a)` factors uniquely as `g = k * map i a h` with
`k ∈ (mapOfEq r _).ker` and `h : FundamentalGroup A a`, namely `h = mapOfEq r _ g` and
`k = g * (map i a (mapOfEq r _ g))⁻¹`. -/
theorem existsUnique_mul_mem_ker_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) (g : FundamentalGroup X (i a)) :
    ∃! p : FundamentalGroup X (i a) × FundamentalGroup A a,
      p.1 ∈ (mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)).ker ∧
        g = p.1 * map i a p.2 := by
  let ρ := mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)
  refine ⟨(g * (map i a (ρ g))⁻¹, ρ g), ⟨?_, by group⟩, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, leftInverse_mapOfEq_map_of_retraction hri a (ρ g),
      mul_inv_cancel]
  · rintro ⟨k, h⟩ ⟨hk, rfl⟩
    have hh : h = ρ (k * map i a h) := by
      rw [map_mul, MonoidHom.mem_ker.1 hk, one_mul,
        leftInverse_mapOfEq_map_of_retraction hri a h]
    refine Prod.ext ?_ hh
    rw [← hh]
    group

/-- In the subgroup lattice of `FundamentalGroup X (i a)`, the kernel of `mapOfEq r` and the range
of `map i a` generate the whole group. -/
theorem ker_sup_range_of_retraction {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A) (a : A) :
    (mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a)).ker ⊔ (map i a).range = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨⟨k, h⟩, ⟨hk, rfl⟩, -⟩ := existsUnique_mul_mem_ker_of_retraction hri a g
  exact Subgroup.mul_mem_sup hk ⟨h, rfl⟩

/-- **Retraction obstruction from fundamental groups.** If `FundamentalGroup A a` is nontrivial
while `FundamentalGroup X (i a)` is a subsingleton, then `i : C(A, X)` admits no continuous left
inverse `r : C(X, A)`. -/
theorem not_exists_retraction_of_nontrivial_of_subsingleton (i : C(A, X)) (a : A)
    [Nontrivial (FundamentalGroup A a)] [Subsingleton (FundamentalGroup X (i a))] :
    ¬ ∃ r : C(X, A), r.comp i = ContinuousMap.id A := by
  rintro ⟨r, hri⟩
  exact not_subsingleton (FundamentalGroup A a) (map_injective_of_retraction hri a).subsingleton

/-- If `FundamentalGroup A a` is nontrivial and `X` is simply connected, then no continuous map
`i : C(A, X)` admits a continuous left inverse. -/
theorem not_exists_retraction_of_simplyConnectedSpace [SimplyConnectedSpace X]
    (i : C(A, X)) (a : A) [Nontrivial (FundamentalGroup A a)] :
    ¬ ∃ r : C(X, A), r.comp i = ContinuousMap.id A :=
  not_exists_retraction_of_nontrivial_of_subsingleton i a

end Retraction

section TopCatRetract

variable {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]

/-- **Categorical retract obstruction in `TopCat`.** If `FundamentalGroup A a` is nontrivial for
some `a : A` and `FundamentalGroup X x` is trivial at every `x : X`, then `TopCat.of A` is not a
retract of `TopCat.of X`. -/
theorem isEmpty_retract_topCat_of_nontrivial_fundamentalGroup (a : A)
    [Nontrivial (FundamentalGroup A a)]
    (hX : ∀ x : X, Subsingleton (FundamentalGroup X x)) :
    IsEmpty (CategoryTheory.Retract (TopCat.of A) (TopCat.of X)) := by
  refine ⟨fun R ↦ ?_⟩
  have : Subsingleton (FundamentalGroup X (R.i.hom a)) := hX (R.i.hom a)
  exact not_exists_retraction_of_nontrivial_of_subsingleton R.i.hom a
    ⟨R.r.hom, congrArg TopCat.Hom.hom R.retract⟩

end TopCatRetract

section StrongDeformationRetract

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- **Strong deformation retractions induce strict mutually inverse isomorphisms on `π₁`.** If
`i : C(A, X)` and `r : C(X, A)` satisfy `hri : r.comp i = .id A` and
`hir : (i.comp r).HomotopicRel (.id X) (Set.range i)`, then at every `a : A` the induced map
`map i a` and `mapOfEq r` along `r (i a) = a` form a group isomorphism
`FundamentalGroup A a ≃* FundamentalGroup X (i a)` without path-trace conjugation. -/
def strongDeformationRetractMulEquiv {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A)
    (hir : (i.comp r).HomotopicRel (.id X) (Set.range i)) (a : A) :
    FundamentalGroup A a ≃* FundamentalGroup X (i a) :=
  pointedHomotopyMulEquiv (rfl : i a = i a) (show r (i a) = a from DFunLike.congr_fun hri a)
    (hri ▸ .refl _) (hir.mono (singleton_subset_iff.2 (mem_range_self a)))

/-- Explicit `pointedHomotopyMulEquiv` characterization of `strongDeformationRetractMulEquiv`. -/
theorem strongDeformationRetractMulEquiv_def {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A)
    (hir : (i.comp r).HomotopicRel (.id X) (Set.range i)) (a : A) :
    strongDeformationRetractMulEquiv hri hir a =
      pointedHomotopyMulEquiv (rfl : i a = i a) (show r (i a) = a from DFunLike.congr_fun hri a)
        (hri ▸ .refl _) (hir.mono (singleton_subset_iff.2 (mem_range_self a))) :=
  (rfl)

/-- Forward action of `strongDeformationRetractMulEquiv` on `FundamentalGroup A a` via `map i a`. -/
@[simp, grind =]
theorem strongDeformationRetractMulEquiv_apply {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A)
    (hir : (i.comp r).HomotopicRel (.id X) (Set.range i)) (a : A)
    (p : FundamentalGroup A a) :
    strongDeformationRetractMulEquiv hri hir a p = map i a p :=
  DFunLike.congr_fun (mapOfEq_rfl i) p

/-- Inverse action of `strongDeformationRetractMulEquiv` on `FundamentalGroup X (i a)` via
`mapOfEq r`. -/
@[simp, grind =]
theorem strongDeformationRetractMulEquiv_symm_apply {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A)
    (hir : (i.comp r).HomotopicRel (.id X) (Set.range i)) (a : A)
    (q : FundamentalGroup X (i a)) :
    (strongDeformationRetractMulEquiv hri hir a).symm q =
      mapOfEq r (show r (i a) = a from DFunLike.congr_fun hri a) q :=
  (rfl)

/-- For a strong deformation retraction `(i, r)`, the unadjusted homomorphism
`map r x : FundamentalGroup X x →* FundamentalGroup A (r x)` is bijective at **every** point
`x : X` (not merely on `Set.range i`). -/
theorem map_retraction_bijective_of_strongDeformationRetract {i : C(A, X)} {r : C(X, A)}
    (hri : r.comp i = ContinuousMap.id A)
    (hir : (i.comp r).HomotopicRel (.id X) (Set.range i)) (x : X) :
    Function.Bijective (map r x) := by
  obtain ⟨H⟩ := hir.homotopic
  let φ : FundamentalGroup A (r x) ≃* FundamentalGroup X x :=
    (strongDeformationRetractMulEquiv hri hir (r x)).trans
      (fundamentalGroupMulEquivOfPath (H.evalAt x))
  have hcomp : (φ : FundamentalGroup A (r x) → FundamentalGroup X x) ∘ map r x = id := by
    funext g
    change fundamentalGroupMulEquivOfPath (H.evalAt x)
      (strongDeformationRetractMulEquiv hri hir (r x) (map r x g)) = g
    rw [strongDeformationRetractMulEquiv_apply, ← MonoidHom.comp_apply, ← map_comp]
    exact (H.fundamentalGroupMulEquivOfPath_evalAt_map x g).trans
      (DFunLike.congr_fun (map_id x) g)
  have hbi : Function.Bijective
      ((φ : FundamentalGroup A (r x) → FundamentalGroup X x) ∘ map r x) := by
    rw [hcomp]
    exact Function.bijective_id
  exact (Function.Bijective.of_comp_iff' φ.bijective (map r x)).1 hbi

end StrongDeformationRetract

end FundamentalGroup

namespace HSpace

section EckmannHilton

variable {Y : Type*} [TopologicalSpace Y] [HSpace Y]

/-- Pointwise H-space multiplication on `FundamentalGroup Y (HSpace.e : Y)`, defined by
transporting `HSpace.pathHmul a.asHom b.asHom` along `HSpace.hmul_e_e : e ⋀ e = e`. -/
def fundamentalGroupHmul (a b : FundamentalGroup Y (e : Y)) : FundamentalGroup Y (e : Y) :=
  (eqToIso (congrArg FundamentalGroupoid.mk (hmul_e_e (X := Y)))).conj
    (End.of (pathHmul a.asHom b.asHom))

/-- Explicit conjugation characterization of `HSpace.fundamentalGroupHmul`. -/
theorem fundamentalGroupHmul_def (a b : FundamentalGroup Y (e : Y)) :
    fundamentalGroupHmul a b =
      (eqToIso (congrArg FundamentalGroupoid.mk (hmul_e_e (X := Y)))).conj
        (End.of (pathHmul a.asHom b.asHom)) :=
  (rfl)

private lemma fundamentalGroupHmul_one_left (b : FundamentalGroup Y (e : Y)) :
    fundamentalGroupHmul 1 b = b := by
  ext
  rw [fundamentalGroupHmul_def, Iso.conj_apply_asHom]
  change eqToHom (congrArg FundamentalGroupoid.mk (hmul_e_e (X := Y))).symm ≫
      pathHmul (𝟙 (⟨e⟩ : FundamentalGroupoid Y)) b.asHom ≫
        eqToHom (congrArg FundamentalGroupoid.mk (hmul_e_e (X := Y))) = b.asHom
  rw [pathHmul_id_left_comp_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma fundamentalGroupHmul_one_right (a : FundamentalGroup Y (e : Y)) :
    fundamentalGroupHmul a 1 = a := by
  ext
  rw [fundamentalGroupHmul_def, Iso.conj_apply_asHom]
  change eqToHom (congrArg FundamentalGroupoid.mk (hmul_e_e (X := Y))).symm ≫
      pathHmul a.asHom (𝟙 (⟨e⟩ : FundamentalGroupoid Y)) ≫
        eqToHom (congrArg FundamentalGroupoid.mk (hmul_e_e (X := Y))) = a.asHom
  rw [pathHmul_id_right_comp_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma isUnital_fundamentalGroupHmul :
    EckmannHilton.IsUnital (fundamentalGroupHmul (Y := Y)) 1 :=
  EckmannHilton.IsUnital.mk
    { left_id := fundamentalGroupHmul_one_left
      right_id := fundamentalGroupHmul_one_right }

private lemma fundamentalGroupHmul_distrib (a b c d : FundamentalGroup Y (e : Y)) :
    fundamentalGroupHmul (a * b) (c * d) =
      fundamentalGroupHmul a c * fundamentalGroupHmul b d := by
  rw [fundamentalGroupHmul_def, fundamentalGroupHmul_def, fundamentalGroupHmul_def, ← map_mul]
  congr 1
  ext
  exact pathHmul_comp b.asHom a.asHom d.asHom c.asHom

/-- **Eckmann--Hilton identification for H-spaces.** The pointwise H-space product of loop classes
at `HSpace.e` coincides with loop concatenation in `FundamentalGroup Y (HSpace.e : Y)`. -/
@[simp, grind =]
theorem fundamentalGroupHmul_eq_mul (a b : FundamentalGroup Y (e : Y)) :
    fundamentalGroupHmul a b = a * b :=
  congrFun₂ (EckmannHilton.mul isUnital_fundamentalGroupHmul
    EckmannHilton.MulOneClass.isUnital fundamentalGroupHmul_distrib) a b

/-- **Eckmann--Hilton commutativity at the neutral point of an H-space.** For every H-space `Y`,
elements of `FundamentalGroup Y (HSpace.e : Y)` commute. -/
theorem mul_comm_fundamentalGroup_e (a b : FundamentalGroup Y (e : Y)) :
    a * b = b * a :=
  (EckmannHilton.mul_comm isUnital_fundamentalGroupHmul
    EckmannHilton.MulOneClass.isUnital fundamentalGroupHmul_distrib).comm a b

/-- Commutative group structure on `FundamentalGroup Y (HSpace.e : Y)` for an H-space `Y`. -/
@[instance_reducible]
def commGroupFundamentalGroup : CommGroup (FundamentalGroup Y (e : Y)) :=
  { (inferInstance : Group (FundamentalGroup Y (e : Y))) with
    mul_comm := mul_comm_fundamentalGroup_e }

/-- In a path-connected H-space `Y`, the fundamental group `FundamentalGroup Y y` is abelian at
every basepoint `y : Y`. -/
theorem mul_comm_fundamentalGroup [PathConnectedSpace Y] (y : Y)
    (a b : FundamentalGroup Y y) : a * b = b * a := by
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e : Y) y
  obtain ⟨a₀, rfl⟩ := φ.surjective a
  obtain ⟨b₀, rfl⟩ := φ.surjective b
  rw [← map_mul, mul_comm_fundamentalGroup_e a₀ b₀, map_mul]

end EckmannHilton

section Obstruction

/-- **Non-abelian fundamental-group obstruction to H-space structures.** If `X` is path-connected
and `FundamentalGroup X x` admits two non-commuting elements at some basepoint `x : X`, then `X`
admits no `HSpace` structure. -/
theorem isEmpty_of_not_commute_fundamentalGroup {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] {x : X} {a b : FundamentalGroup X x} (hab : a * b ≠ b * a) :
    IsEmpty (HSpace X) :=
  ⟨fun hH ↦ hab (@mul_comm_fundamentalGroup X _ hH _ x a b)⟩

end Obstruction

end HSpace

namespace Circle

/-- The fundamental group of the unit circle `Circle` is nontrivial at every basepoint `x`. -/
instance instNontrivialFundamentalGroup (x : Circle) :
    Nontrivial (FundamentalGroup Circle x) :=
  Circle.nontrivial_fundamentalGroup x

/-- Positive `[Nontrivial]` H-space witness: `Circle` carries an `HSpace` structure and has
nontrivial fundamental group at `1 : Circle`. -/
theorem nonempty_hSpace_and_nontrivial_fundamentalGroup :
    Nonempty (HSpace Circle) ∧ Nontrivial (FundamentalGroup Circle 1) :=
  ⟨⟨inferInstance⟩, inferInstance⟩

end Circle

namespace TauCeti

section RetractWitnesses

/-- The canonical boundary inclusion `Circle → Metric.closedBall (0 : ℂ) 1` into the closed unit
disk in `ℂ`. -/
def circleToClosedUnitDisk : C(Circle, closedBall (0 : ℂ) 1) :=
  ⟨fun z ↦ ⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- Explicit continuous-map characterization of `TauCeti.circleToClosedUnitDisk`. -/
theorem circleToClosedUnitDisk_def :
    circleToClosedUnitDisk =
      ⟨fun z ↦ ⟨(z : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩,
        continuous_subtypeVal.subtype_mk _⟩ :=
  (rfl)

/-- Coercion to `ℂ` of `TauCeti.circleToClosedUnitDisk z` recovers `(z : ℂ)`. -/
@[simp, grind =]
theorem coe_circleToClosedUnitDisk_apply (z : Circle) :
    (circleToClosedUnitDisk z : ℂ) = z :=
  (rfl)

private lemma contractibleSpace_closedUnitDiskComplex :
    ContractibleSpace (closedBall (0 : ℂ) 1) :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

/-- Negative `[Nontrivial]` planar retraction witness: the boundary inclusion
`Circle → Metric.closedBall (0 : ℂ) 1` admits no continuous retraction. -/
theorem not_exists_retraction_circleToClosedUnitDisk :
    ¬ ∃ r : C(closedBall (0 : ℂ) 1, Circle),
      r.comp circleToClosedUnitDisk = ContinuousMap.id Circle := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := contractibleSpace_closedUnitDiskComplex
  exact FundamentalGroup.not_exists_retraction_of_simplyConnectedSpace circleToClosedUnitDisk 1

/-- Categorical negative `[Nontrivial]` planar retract witness: `Circle` is not a retract of
`Metric.closedBall (0 : ℂ) 1` in `TopCat`. -/
theorem isEmpty_retract_circle_closedUnitDisk :
    IsEmpty (CategoryTheory.Retract (TopCat.of Circle)
      (TopCat.of (closedBall (0 : ℂ) 1))) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) := contractibleSpace_closedUnitDiskComplex
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) := inferInstance
  exact FundamentalGroup.isEmpty_retract_topCat_of_nontrivial_fundamentalGroup (1 : Circle)
    fun _ ↦ inferInstance

/-- Positive `[Nontrivial]` retraction witness: the zero-slice inclusion `Circle → Circle × ℝ`
admits a continuous left inverse between spaces with nontrivial fundamental groups. -/
theorem exists_retraction_circle_prod_real :
    Nontrivial (FundamentalGroup Circle 1) ∧
      Nontrivial (FundamentalGroup (Circle × ℝ) (1, 0)) ∧
      ∃ (i : C(Circle, Circle × ℝ)) (r : C(Circle × ℝ, Circle)),
        i 1 = (1, 0) ∧ r.comp i = ContinuousMap.id Circle := by
  let i : C(Circle, Circle × ℝ) :=
    ContinuousMap.prodMk (ContinuousMap.id Circle) (ContinuousMap.const Circle (0 : ℝ))
  have hri : (ContinuousMap.fst : C(Circle × ℝ, Circle)).comp i = ContinuousMap.id Circle := by
    ext z
    rfl
  have hnt : Nontrivial (FundamentalGroup (Circle × ℝ) (1, 0)) :=
    ⟨⟨FundamentalGroup.map i 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)), 1, fun h ↦ by
      have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop) = 1 :=
        FundamentalGroup.map_injective_of_retraction hri 1 (h.trans (map_one _).symm)
      have h2 := congrArg (Multiplicative.toAdd ∘ Circle.fundamentalGroupMulEquiv 1) h1
      simp only [Function.comp_apply, Circle.fundamentalGroupMulEquiv_expLoop,
        toAdd_ofAdd, map_one, toAdd_one] at h2
      exact one_ne_zero h2⟩⟩
  exact ⟨inferInstance, hnt, i, ContinuousMap.fst, rfl, hri⟩

/-- Positive `[Nontrivial]` strong deformation retraction witness: the zero-slice inclusion
`z ↦ (z, 0)` of `Circle` into `Circle × ℝ` and the first projection `(z, t) ↦ z` form a strong
deformation retraction via the straight-line homotopy `(s, (z, t)) ↦ (z, s * t)` fixing
`Set.range i`, so `FundamentalGroup.strongDeformationRetractMulEquiv` induces an isomorphism
`FundamentalGroup Circle 1 ≃* FundamentalGroup (Circle × ℝ) (1, 0)` between nontrivial groups and
`FundamentalGroup.map r x` is bijective at every `x : Circle × ℝ`. -/
theorem exists_strongDeformationRetract_circle_prod_real :
    let i : C(Circle, Circle × ℝ) :=
      ContinuousMap.prodMk (ContinuousMap.id Circle) (ContinuousMap.const Circle (0 : ℝ))
    let r : C(Circle × ℝ, Circle) := ContinuousMap.fst
    Nontrivial (FundamentalGroup Circle 1) ∧
      Nontrivial (FundamentalGroup (Circle × ℝ) (1, 0)) ∧
      ∃ (hri : r.comp i = ContinuousMap.id Circle)
        (hir : (i.comp r).HomotopicRel (.id (Circle × ℝ)) (Set.range i)),
        (∀ p : FundamentalGroup Circle 1,
          (FundamentalGroup.strongDeformationRetractMulEquiv hri hir 1 :
            FundamentalGroup Circle 1 ≃* FundamentalGroup (Circle × ℝ) (1, 0)) p =
            FundamentalGroup.map i 1 p) ∧
          ∀ x : Circle × ℝ, Function.Bijective (FundamentalGroup.map r x) := by
  let i : C(Circle, Circle × ℝ) :=
    ContinuousMap.prodMk (ContinuousMap.id Circle) (ContinuousMap.const Circle (0 : ℝ))
  let r : C(Circle × ℝ, Circle) := ContinuousMap.fst
  have hri : r.comp i = ContinuousMap.id Circle := by
    ext z
    rfl
  let H : (i.comp r).HomotopyRel (.id (Circle × ℝ)) (Set.range i) :=
    { toFun := fun p ↦ (p.2.1, (p.1 : ℝ) * p.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by
        ext <;> simp [i, r]
      map_one_left := fun x ↦ by
        ext <;> simp
      prop' := fun s x hx ↦ by
        rcases hx with ⟨z, rfl⟩
        ext <;> simp [i, r] }
  have hir : (i.comp r).HomotopicRel (.id (Circle × ℝ)) (Set.range i) := ⟨H⟩
  let e : FundamentalGroup Circle 1 ≃* FundamentalGroup (Circle × ℝ) (1, 0) :=
    FundamentalGroup.strongDeformationRetractMulEquiv hri hir 1
  have hnt : Nontrivial (FundamentalGroup (Circle × ℝ) (1, 0)) := e.injective.nontrivial
  exact ⟨inferInstance, hnt, hri, hir,
    fun p ↦ FundamentalGroup.strongDeformationRetractMulEquiv_apply hri hir 1 p,
    fun x ↦ FundamentalGroup.map_retraction_bijective_of_strongDeformationRetract hri hir x⟩

end RetractWitnesses

section WedgeHSpaceWitness

/-- Negative `[Nontrivial]` H-space witness: the figure-eight wedge sum `S¹ ∨ S¹`
(`TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)`) admits no `HSpace` structure because its
fundamental group `FreeGroup (Fin 2)` is non-abelian. -/
theorem isEmpty_hSpace_wedgeSum_circle_fin_two :
    IsEmpty (HSpace (WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) := by
  let φ := WedgeSum.circleFundamentalGroupMulEquiv (Fin 2)
  refine HSpace.isEmpty_of_not_commute_fundamentalGroup
    (a := φ.symm (FreeGroup.of 0)) (b := φ.symm (FreeGroup.of 1)) fun h ↦ ?_
  have hc : Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)) := by
    simpa only [Commute, SemiconjBy, map_mul, MulEquiv.apply_symm_apply] using congrArg φ h
  exact absurd (FreeGroup.eq_of_commute_of_of hc) (by decide)

/-- Typeclass instance witnessing that `S¹ ∨ S¹` admits no `HSpace` structure. -/
scoped instance instIsEmptyHSpaceWedgeSumCircleFinTwo :
    IsEmpty (HSpace (WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) :=
  isEmpty_hSpace_wedgeSum_circle_fin_two

end WedgeHSpaceWitness

end TauCeti

end
