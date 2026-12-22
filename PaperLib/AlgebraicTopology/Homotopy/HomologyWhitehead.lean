module

public import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap

import PaperLib.AlgebraicTopology.Homotopy.RelativeHurewicz.Theorem
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.ClassifyingSpace.FirstHomology
import TauCeti.AlgebraicTopology.NotSimplyConnected
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

/-!
# The Homological Whitehead Theorem for Simply Connected Spaces

Combining the universe-polymorphic relative Hurewicz isomorphism
`TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected` on the mapping cylinder pair
`(M_f, A_f)` with scalar-restriction comparisons for singular homology (`ModuleCat.restrictScalars`)
yields the **Homological Whitehead Theorem** in arbitrary universes
`Type u`:

1. **Finite-degree homological connectivity equivalence**
   (`ContinuousMap.isNConnected_iff_singularHomology`,
   `ContinuousMap.isNConnected_iff_singularHomologyMap_bijective_surjective`,
   `ContinuousMap.isNConnected_iff_singularHomologyMap_int`): for simply connected topological
   spaces `X, Y` and `n ≥ 2`, a continuous map `f : C(X, Y)` is `n`-connected if and only if
   `H_k(f; ℤ)` is an isomorphism for all `k < n` and surjective in degree `k = n`;
2. **Global homological weak-equivalence criterion**
   (`ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomology`,
   `ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomology_ge_two`,
   `ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomologyMap_bijective`,
   `ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomologyMap_int`): on simply connected
   spaces, `f` is a weak homotopy equivalence if and only if `H_k(f; ℤ)` is bijective for every
   `k : ℕ` (equivalently, for every `k ≥ 2`);
3. **Simply connected CW Whitehead theorem and sharpness witnesses**
   (`ContinuousMap.homotopyEquivOfSingularHomology`,
   `ContinuousMap.exists_homotopyEquiv_iff_singularHomology`,
   `ContinuousMap.exists_homotopyEquiv_iff_singularHomology_ge_two`,
   `ContinuousMap.exists_homotopyEquiv_iff_singularHomologyMap_int`): on simply connected spaces of
   CW type (`TauCeti.CWType`), `f` is the forward map of a homotopy equivalence `X ≃ₕ Y` if and
   only if `H_k(f; ℤ)` is bijective for every `k ≥ 2`. Conversely, the Euclidean Hopf map
   `η : S³ → S²` fails bijectivity on `H₂` and `H₃` and is not a weak homotopy equivalence, while
   on Milnor's classifying space `B(A₅)` (`π₁ ≅ A₅ ≠ 1`, `H₁(B(A₅); ℤ) = 0`) the terminal map
   `B(A₅) → PUnit` induces bijections on `H₀` and `H₁` and a surjection on `H₂` without being
   `2`-connected or a weak homotopy equivalence.

## Main declarations

- `ContinuousMap.isNConnected_iff_singularHomology`,
  `ContinuousMap.isNConnected_iff_singularHomologyMap_bijective_surjective`,
  `ContinuousMap.isNConnected_iff_singularHomologyMap_int`: finite-degree homological Whitehead
  equivalence for `n ≥ 2` on simply connected spaces.
- `ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomology`,
  `ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomology_ge_two`,
  `ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomologyMap_bijective`,
  `ContinuousMap.isWeakHomotopyEquivalence_iff_singularHomologyMap_int`: global homological
  weak-equivalence criteria on simply connected spaces.
- `ContinuousMap.homotopyEquivOfSingularHomology`,
  `ContinuousMap.homotopyEquivOfSingularHomology_def`,
  `ContinuousMap.homotopyEquivOfSingularHomology_toFun`,
  `ContinuousMap.exists_homotopyEquiv_iff_singularHomology`,
  `ContinuousMap.exists_homotopyEquiv_iff_singularHomology_ge_two`,
  `ContinuousMap.exists_homotopyEquiv_iff_singularHomologyMap_int`: simply connected CW Whitehead
  homotopy equivalences and characterizations.
- `TauCeti.exists_homotopyEquiv_sphere_antipodal_of_homology`,
  `TauCeti.euclideanHopfMap_not_isWeakHomotopyEquivalence_and_not_bijective_H2_H3`,
  `TauCeti.classifyingSpaceAlternatingFive_not_isNConnected_two_of_homology`: `[Nontrivial]`
  positive witness and sharpness counterexamples (Hopf fibration and `B(A₅)`).

## References

* Grigori Avramidi, Thomas Delzant, *Group rings and hyperbolic geometry*, arXiv:2309.16791
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti Metric Set Topology
open scoped unitInterval Topology.Homotopy ContinuousMap

universe u

section MappingCylinderCore

private def singularHomologyRestrictScalarsIso (k : ℕ) :
    (singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) k).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ⋙
      ModuleCat.restrictScalars.{u} (algebraMap ℤ (ULift.{u} ℤ)) ≅
    (singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj (ModuleCat.of ℤ (ULift.{u} ℤ)) :=
  Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ULift.{u} ℤ)))
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) k ≪≫
    (singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ULift.{u} ℤ) (ULift.{u} ℤ))

private lemma isIso_moduleCat_uliftInt_iff_bijective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (k : ℕ) :
    IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) ↔
      Function.Bijective (f.singularHomologyMap (ULift.{u} ℤ) k) := by
  let natIso := singularHomologyRestrictScalarsIso.{u} k
  have hiff : IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) ↔
      IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) k).obj
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ⋙
        ModuleCat.restrictScalars.{u} (algebraMap ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) :=
    ⟨fun _ ↦ by rw [← NatIso.naturality_2 natIso (TopCat.ofHom f)]; infer_instance,
     fun _ ↦ by rw [← NatIso.naturality_1 natIso (TopCat.ofHom f)]; infer_instance⟩
  rw [hiff, ConcreteCategory.isIso_iff_bijective]
  rfl

private lemma epi_moduleCat_uliftInt_iff_surjective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (k : ℕ) :
    Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) ↔
      Function.Surjective (f.singularHomologyMap (ULift.{u} ℤ) k) := by
  let natIso := singularHomologyRestrictScalarsIso.{u} k
  have hiff : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) ↔
      Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) k).obj
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ⋙
        ModuleCat.restrictScalars.{u} (algebraMap ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) :=
    ⟨fun _ ↦ by rw [← NatIso.naturality_2 natIso (TopCat.ofHom f)]; infer_instance,
     fun _ ↦ by rw [← NatIso.naturality_1 natIso (TopCat.ofHom f)]; infer_instance⟩
  rw [hiff, ModuleCat.epi_iff_surjective]
  rfl

private lemma isZero_mappingCylinder_relHomology_of_epi_of_mono {R : Type u} [CommRing R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {m : ℕ}
    (hepi : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} R) (m + 1)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)))
    (hmono : Mono (((singularHomologyFunctor.{u} (ModuleCat.{u} R) m).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f))) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
      (range (MappingCylinder.incl f))).singularHomology (ModuleCat.of R R) (m + 1)) := by
  let RR := ModuleCat.of R R
  let H := fun k ↦ (singularHomologyFunctor.{u} (ModuleCat.{u} R) k).obj RR
  let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
    (range (MappingCylinder.incl f))
  let ψ := MappingCylinder.inclHomeomorph f
  let ψHom : TopCat.of X ⟶ P.snd := TopCat.ofHom ψ.toContinuousMap
  let projHom : P.fst ⟶ TopCat.of Y := TopCat.ofHom (MappingCylinder.proj f)
  have hψ_iso : ∀ k, IsIso ((H k).map ψHom) :=
    fun k ↦ (ψ.toHomotopyEquiv.isWeakHomotopyEquivalence).isIso_singularHomologyMap RR k
  have hproj_iso : ∀ k, IsIso ((H k).map projHom) := fun k ↦
    (MappingCylinder.homotopyEquiv_toFun (f := f) ▸
      (MappingCylinder.homotopyEquiv f).isWeakHomotopyEquivalence).isIso_singularHomologyMap RR k
  have hfac : ∀ k, (H k).map (TopCat.ofHom f) =
      (H k).map ψHom ≫ (H k).map P.map ≫ (H k).map projHom := by
    intro k
    have hcomp : ψHom ≫ P.map ≫ projHom = TopCat.ofHom f := by
      ext x
      exact DFunLike.congr_fun
        (MappingCylinder.proj_comp_subtypeVal_comp_inclHomeomorph (f := f)) x
    rw [← hcomp, Functor.map_comp, Functor.map_comp]
  have hepi_ι : Epi ((H (m + 1)).map P.map) := by
    have : IsIso ((H (m + 1)).map ψHom) := hψ_iso (m + 1)
    have : IsIso ((H (m + 1)).map projHom) := hproj_iso (m + 1)
    have hEq : (H (m + 1)).map P.map = inv ((H (m + 1)).map ψHom) ≫
        (H (m + 1)).map (TopCat.ofHom f) ≫ inv ((H (m + 1)).map projHom) := by
      simp [hfac]
    rw [hEq]
    infer_instance
  have hmono_ι : Mono ((H m).map P.map) := by
    have : IsIso ((H m).map ψHom) := hψ_iso m
    have : IsIso ((H m).map projHom) := hproj_iso m
    have hEq : (H m).map P.map = inv ((H m).map ψHom) ≫
        (H m).map (TopCat.ofHom f) ≫ inv ((H m).map projHom) := by
      simp [hfac]
    rw [hEq]
    infer_instance
  have hπ_zero : P.singularHomologyπ RR (m + 1) = 0 := by
    have : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) RR (m + 1)) := hepi_ι
    exact (cancel_epi (SSet.homologyMap (TopCat.toSSet.map P.map) RR (m + 1))).1 <|
      (P.homologyMap_comp_singularHomologyπ RR (m + 1)).trans Limits.comp_zero.symm
  have hδ_zero : P.singularHomologyδ RR (m + 1) m rfl = 0 := by
    have : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) RR m) := hmono_ι
    exact (cancel_mono (SSet.homologyMap (TopCat.toSSet.map P.map) RR m)).1 <|
      (P.singularHomologyδ_comp RR (m + 1) m rfl).trans Limits.zero_comp.symm
  have hex := P.singularHomology_exact_relative RR (m + 1) m rfl
  have : Mono (P.singularHomologyδ RR (m + 1) m rfl) := hex.mono_g hπ_zero
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono (P.singularHomologyδ RR (m + 1) m rfl)).1
  rw [Category.id_comp, Limits.zero_comp, hδ_zero]

private lemma isNConnected_of_relHomotopyGroup_subsingleton {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {f : C(X, Y)} {n : ℕ}
    (hrel : ∀ k : ℕ, k < n → ∀ b : range (MappingCylinder.incl f),
      Subsingleton (RelHomotopyGroup (Fin k)
        ⟨TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
          (range (MappingCylinder.incl f)), b⟩)) :
    f.IsNConnected n := by
  let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f))
    (range (MappingCylinder.incl f))
  let ψ : X ≃ₜ P.snd := MappingCylinder.inclHomeomorph f
  have hM_pc : PathConnectedSpace P.fst :=
    (MappingCylinder.homotopyEquiv f).symm.pathConnectedSpace
  have hA_pc : PathConnectedSpace P.snd :=
    @Homeomorph.pathConnectedSpace X P.snd _ _ ‹PathConnectedSpace X› ψ
  have hι_conn : P.map.hom.IsNConnected n := by
    refine ⟨fun y ↦ ?_, fun k hk (a : P.snd) ↦ ?_, fun k hk (a : P.snd) ↦ ?_⟩
    · obtain ⟨x₀⟩ : Nonempty X := inferInstance
      exact ⟨ψ x₀, @PathConnectedSpace.joined P.fst _ hM_pc (P.map (ψ x₀)) y⟩
    · cases k with
      | zero =>
        have : Subsingleton (π_ 0 P.snd a) :=
          (@pathConnectedSpace_iff_subsingleton_homotopyGroup_zero P.snd _ (Fin 0) _ a).1 hA_pc
        exact fun _ _ _ ↦ Subsingleton.elim _ _
      | succ m =>
        let BP : BasedTopPair.{u} := ⟨P, a⟩
        have hsub : Subsingleton (RelHomotopyGroup (Fin (m + 1)) BP) := hrel (m + 1) hk a
        let φ := HomotopyGroup.mapHom (N := Fin (m + 1)) P.map.hom (rfl : P.map a = P.map a)
        have hker : ∀ g : HomotopyGroup (Fin (m + 1)) P.snd a, φ g = 1 → g = 1 := by
          intro g hg
          have hg' : HomotopyGroup.map (N := Fin (m + 1)) BP.pair.map.hom rfl g =
              ⟦GenLoop.const⟧ := by
            rw [← HomotopyGroup.one_def]
            exact hg
          obtain ⟨r, rfl⟩ := RelHomotopyGroup.mem_range_boundary_iff.2 hg'
          rw [Subsingleton.elim r default, RelHomotopyGroup.boundary_default,
            HomotopyGroup.one_def]
        intro x y hxy
        have hxy' : φ (x * y⁻¹) = 1 := by
          rw [map_mul, map_inv]
          change HomotopyGroup.map P.map.hom rfl x * (HomotopyGroup.map P.map.hom rfl y)⁻¹ = 1
          rw [hxy, mul_inv_cancel]
        exact mul_inv_eq_one.1 (hker _ hxy')
    · cases k with
      | zero =>
        have : Subsingleton (π_ 0 P.fst (P.map a)) :=
          (@pathConnectedSpace_iff_subsingleton_homotopyGroup_zero
            P.fst _ (Fin 0) _ (P.map a)).1 hM_pc
        exact fun _ ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
      | succ m =>
        let BP : BasedTopPair.{u} := ⟨P, a⟩
        have hsub : Subsingleton (RelHomotopyGroup (Fin m) BP) := hrel m (by omega) a
        let e := HomotopyGroup.congrEquiv (X := P.fst) (x := P.map a) (finSuccEquiv m)
        let eA := HomotopyGroup.congrEquiv (X := P.snd) (x := a) (finSuccEquiv m)
        intro z
        have hdef : RelHomotopyGroup.ofHomotopyGroup (X := BP) (e z) = default :=
          Subsingleton.elim _ _
        obtain ⟨w, hw⟩ := RelHomotopyGroup.mem_range_homotopyGroupMap_iff.2 hdef
        refine ⟨eA.symm w, ?_⟩
        have hcomm := HomotopyGroup.map_eq_congrEquiv_symm_comp P.map.hom (rfl : P.map a = P.map a)
          (finSuccEquiv m)
        have h1 := congrFun hcomm (eA.symm w)
        dsimp at h1
        rw [h1]
        change e.symm (HomotopyGroup.map P.map.hom rfl (eA (eA.symm w))) = z
        rw [Equiv.apply_symm_apply, hw, Equiv.symm_apply_apply]
  have hψ_we : ψ.toContinuousMap.IsWeakHomotopyEquivalence :=
    ψ.toHomotopyEquiv.isWeakHomotopyEquivalence
  have hproj_we : (MappingCylinder.proj f).IsWeakHomotopyEquivalence :=
    MappingCylinder.homotopyEquiv_toFun (f := f) ▸
      (MappingCylinder.homotopyEquiv f).isWeakHomotopyEquivalence
  have hι' : (ContinuousMap.subtypeVal (range (MappingCylinder.incl f))).IsNConnected n := hι_conn
  have hcomp1 : ((ContinuousMap.subtypeVal (range (MappingCylinder.incl f))).comp
      (MappingCylinder.inclHomeomorph f).toContinuousMap).IsNConnected n :=
    (hψ_we.isNConnected_comp_iff').2 hι'
  have hcomp2 : ((MappingCylinder.proj f).comp
      ((ContinuousMap.subtypeVal (range (MappingCylinder.incl f))).comp
        (MappingCylinder.inclHomeomorph f).toContinuousMap)).IsNConnected n :=
    (hproj_we.isNConnected_comp_iff).2 hcomp1
  rwa [MappingCylinder.proj_comp_subtypeVal_comp_inclHomeomorph] at hcomp2

private lemma isNConnected_of_singularHomology_ring (R : Type u) [CommRing R] {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    {f : C(X, Y)} {n : ℕ} (hn : 2 ≤ n)
    (hiso : ∀ k < n, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)))
    (hepi : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)))
    (hHurewicz : ∀ (A : Set (TopCat.of (MappingCylinder f))) [SimplyConnectedSpace A]
      (b : A) (m : ℕ),
      (∀ z : TopCat.of (MappingCylinder f), ∃ a ∈ A, Joined z a) →
      (∀ j < m + 1, Subsingleton (RelHomotopyGroup (Fin j) ⟨TopPair.ofSubset A, b⟩)) →
      Additive (RelHomotopyGroup (Fin (m + 1)) ⟨TopPair.ofSubset A, b⟩) ≃+
        ↑((TopPair.ofSubset A).singularHomology (ModuleCat.of R R) (m + 2) : ModuleCat.{u} R)) :
    f.IsNConnected n := by
  let RR := ModuleCat.of R R
  let A : Set (TopCat.of (MappingCylinder f)) := range (MappingCylinder.incl f)
  let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of (MappingCylinder f)) A
  let ψ := MappingCylinder.inclHomeomorph f
  have hA_sc : SimplyConnectedSpace A := ψ.symm.toHomotopyEquiv.simplyConnectedSpace
  have hM_sc : SimplyConnectedSpace (MappingCylinder f) :=
    (MappingCylinder.homotopyEquiv f).simplyConnectedSpace
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let b₀ : A := ψ x₀
  have hjoined : ∀ y : Y, ∃ x : X, Joined (f x) y :=
    fun y ↦ ⟨x₀, PathConnectedSpace.joined (f x₀) y⟩
  have hjoinedM : ∀ m : TopCat.of (MappingCylinder f), ∃ a ∈ A, Joined m a :=
    MappingCylinder.exists_mem_range_incl_joined hjoined
  have hHrel : ∀ m : ℕ, m + 1 ≤ n → IsZero (P.singularHomology RR (m + 1)) := by
    intro m hm
    have hepi_m : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} R) (m + 1)).obj RR).map
        (TopCat.ofHom f)) := by
      rcases hm.eq_or_lt with rfl | hlt
      · exact hepi
      · have := hiso (m + 1) hlt
        infer_instance
    have hmono_m : Mono (((singularHomologyFunctor.{u} (ModuleCat.{u} R) m).obj RR).map
        (TopCat.ofHom f)) := by
      have := hiso m (by omega)
      infer_instance
    exact isZero_mappingCylinder_relHomology_of_epi_of_mono hepi_m hmono_m
  have hrel : ∀ k : ℕ, k < n → ∀ b : A,
      Subsingleton (RelHomotopyGroup (Fin k) ⟨P, b⟩) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro b
      suffices Subsingleton (RelHomotopyGroup (Fin k) ⟨P, b₀⟩) from
        (RelHomotopyGroup.subsingleton_iff_of_joined (X := ⟨P, b₀⟩)
          (PathConnectedSpace.joined b₀ b)).1 this
      cases k with
      | zero =>
        have hA0 : Subsingleton (HomotopyGroup (Fin 0) P.snd b₀) :=
          (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b₀).1 inferInstance
        have hM1 : Subsingleton (HomotopyGroup (Option (Fin 0)) P.fst (P.map b₀)) := by
          have hfg : Subsingleton (FundamentalGroup (MappingCylinder f) (P.map b₀)) :=
            (TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.1 hM_sc).2 _
          exact (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).subsingleton_congr.2
            hfg
        exact RelHomotopyGroup.subsingleton_of_subsingleton_homotopyGroup hA0 hM1
      | succ m =>
        have hsubH : Subsingleton ↑(P.singularHomology RR (m + 2) : ModuleCat.{u} R) :=
          @ModuleCat.subsingleton_of_isZero R _ (P.singularHomology RR (m + 2))
            (hHrel (m + 1) (by omega))
        have heq := hHurewicz A b₀ m hjoinedM (fun j hj ↦ ih j (by omega) (by omega) b₀)
        exact (Additive.ofMul.trans heq.toEquiv).subsingleton_congr.2 hsubH
  exact isNConnected_of_relHomotopyGroup_subsingleton (f := f) hrel

private lemma isNConnected_of_singularHomology_uliftRing {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    {f : C(X, Y)} {n : ℕ} (hn : 2 ≤ n)
    (hiso : ∀ k < n, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) k).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom f)))
    (hepi : Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) n).obj
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map (TopCat.ofHom f))) :
    f.IsNConnected n :=
  isNConnected_of_singularHomology_ring (ULift.{u} ℤ) hn hiso hepi
    fun _ _ b m h₀ h ↦ RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected b (n := m) h₀ h

private lemma isIso_singularHomology_zero_of_pathConnected {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C) (f : C(X, Y)) :
    IsIso (((singularHomologyFunctor.{u} C 0).obj R).map (TopCat.ofHom f)) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let sX := TauCeti.singularHomology₀Section R (X := TopCat.of X) x₀
  let εX := (TopCat.of X).singularHomology₀ε R
  let sY := TauCeti.singularHomology₀Section R (X := TopCat.of Y) (f x₀)
  let εY := (TopCat.of Y).singularHomology₀ε R
  have hsX : IsIso sX := ⟨εX,
    TauCeti.singularHomology₀Section_singularHomology₀ε R (X := TopCat.of X) x₀,
    TauCeti.singularHomology₀ε_singularHomology₀Section R (X := TopCat.of X) x₀⟩
  have hsY : IsIso sY := ⟨εY,
    TauCeti.singularHomology₀Section_singularHomology₀ε R (X := TopCat.of Y) (f x₀),
    TauCeti.singularHomology₀ε_singularHomology₀Section R (X := TopCat.of Y) (f x₀)⟩
  have hnat : sX ≫ ((singularHomologyFunctor.{u} C 0).obj R).map (TopCat.ofHom f) = sY :=
    TauCeti.singularHomology₀Section_naturality R (TopCat.ofHom f) x₀
  have : ((singularHomologyFunctor.{u} C 0).obj R).map (TopCat.ofHom f) = inv sX ≫ sY := by
    rw [← hnat, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [this]
  infer_instance

private lemma isZero_singularHomology_one_of_simplyConnected (R : Type u) [CommRing R] {X : Type u}
    [TopologicalSpace X] [SimplyConnectedSpace X] :
    IsZero (((singularHomologyFunctor.{u} (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.of X)) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hsub : ∀ k < 2, Subsingleton (HomotopyGroup (Fin k) (TopCat.of X) x₀) := by
    intro k hk
    interval_cases k
    · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).1 inferInstance
    · have hfg : Subsingleton (FundamentalGroup X x₀) :=
        (TauCeti.simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.1 inferInstance).2 x₀
      exact (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.2 hfg
  exact TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
    (X := TopCat.of X) hsub R (by decide) (by decide)

private lemma isIso_singularHomology_one_of_simplyConnected (R : Type u) [CommRing R]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y)) :
    IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).map (TopCat.ofHom f)) := by
  have hX := isZero_singularHomology_one_of_simplyConnected R (X := X)
  have hY := isZero_singularHomology_one_of_simplyConnected R (X := Y)
  exact ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩

end MappingCylinderCore

namespace ContinuousMap

section HomologicalWhitehead

/-- **Finite-degree Homological Whitehead Theorem** (categorical `IsIso` / `Epi` form in arbitrary
universe `Type u`): for simply connected topological spaces `X, Y : Type u` and `n ≥ 2`, a
continuous map `f : C(X, Y)` is `n`-connected if and only if the induced map on integral singular
homology (`ModuleCat.of ℤ (ULift.{u} ℤ)`) is an isomorphism for every `k < n` and an epimorphism in
degree `k = n`. -/
theorem isNConnected_iff_singularHomology {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) {n : ℕ} (hn : 2 ≤ n) :
    f.IsNConnected n ↔
      (∀ k < n, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f))) ∧
      Epi (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  refine ⟨fun hf ↦ ⟨fun k hk ↦ ?_, ?_⟩, fun ⟨hiso, hepi⟩ ↦ ?_⟩
  · rw [isIso_moduleCat_uliftInt_iff_bijective]
    exact (ConcreteCategory.isIso_iff_bijective _).1 (hf.isIso_singularHomologyMap (ULift.{u} ℤ) hk)
  · rw [epi_moduleCat_uliftInt_iff_surjective, ← ModuleCat.epi_iff_surjective]
    exact hf.epi_singularHomologyMap (ULift.{u} ℤ) le_rfl
  · refine isNConnected_of_singularHomology_uliftRing hn (fun k hk ↦ ?_) ?_
    · rw [ConcreteCategory.isIso_iff_bijective]
      exact (isIso_moduleCat_uliftInt_iff_bijective f k).1 (hiso k hk)
    · rw [ModuleCat.epi_iff_surjective]
      exact (epi_moduleCat_uliftInt_iff_surjective f n).1 hepi

/-- **Finite-degree Homological Whitehead Theorem** (`Function.Bijective` / `Function.Surjective`
form on `ContinuousMap.singularHomologyMap` in arbitrary universe `Type u`): for simply connected
spaces `X, Y : Type u` and `n ≥ 2`, `f : C(X, Y)` is `n`-connected if and only if
`f.singularHomologyMap (ULift.{u} ℤ) k` is bijective for `k < n` and surjective for `k = n`. -/
theorem isNConnected_iff_singularHomologyMap_bijective_surjective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) {n : ℕ} (hn : 2 ≤ n) :
    f.IsNConnected n ↔
      (∀ k < n, Function.Bijective (f.singularHomologyMap (ULift.{u} ℤ) k)) ∧
      Function.Surjective (f.singularHomologyMap (ULift.{u} ℤ) n) := by
  rw [isNConnected_iff_singularHomology f hn]
  exact and_congr
    (forall_congr' fun k ↦ imp_congr_right fun _ ↦ isIso_moduleCat_uliftInt_iff_bijective f k)
    (epi_moduleCat_uliftInt_iff_surjective f n)

/-- Specialization of `isNConnected_iff_singularHomologyMap_bijective_surjective` to `Type 0` with
plain `ℤ` coefficients: for simply connected spaces `X, Y : Type` and `n ≥ 2`, `f : C(X, Y)` is
`n`-connected if and only if `f.singularHomologyMap ℤ k` is bijective for `k < n` and surjective
for `k = n`. -/
theorem isNConnected_iff_singularHomologyMap_int {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) {n : ℕ} (hn : 2 ≤ n) :
    f.IsNConnected n ↔
      (∀ k < n, Function.Bijective (f.singularHomologyMap ℤ k)) ∧
      Function.Surjective (f.singularHomologyMap ℤ n) := by
  refine ⟨fun hf ↦ ⟨fun k hk ↦ ?_, ?_⟩, fun ⟨hbij, hsurj⟩ ↦ ?_⟩
  · exact (ConcreteCategory.isIso_iff_bijective _).1 (hf.isIso_singularHomologyMap ℤ hk)
  · exact (ModuleCat.epi_iff_surjective _).1 (hf.epi_singularHomologyMap ℤ le_rfl)
  · exact isNConnected_of_singularHomology_ring ℤ hn
      (fun k hk ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hbij k hk))
      ((ModuleCat.epi_iff_surjective _).2 hsurj)
      fun _ _ b m h₀ h ↦ RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected b (n := m) h₀ h

/-- **Global Homological Whitehead Theorem** (all degrees `k : ℕ`): on simply connected spaces
`X, Y : Type u`, a continuous map `f : C(X, Y)` is a weak homotopy equivalence if and only if
`H_k(f; ℤ)` is an isomorphism for every `k : ℕ`. -/
theorem isWeakHomotopyEquivalence_iff_singularHomology {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence ↔
      ∀ k : ℕ, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  refine ⟨fun hf k ↦ hf.isIso_singularHomologyMap _ k, fun hiso ↦ ?_⟩
  rw [isWeakHomotopyEquivalence_iff_forall_isNConnected]
  intro n
  have hmax : f.IsNConnected (max n 2) := by
    rw [isNConnected_iff_singularHomology f (le_max_right n 2)]
    refine ⟨fun k _ ↦ hiso k, ?_⟩
    have := hiso (max n 2)
    infer_instance
  exact hmax.mono (le_max_left n 2)

/-- **Global Homological Whitehead Theorem** (degrees `k ≥ 2` only, since `H₀` and `H₁` are
automatic on simply connected spaces): on simply connected spaces `X, Y : Type u`, `f : C(X, Y)` is
a weak homotopy equivalence if and only if `H_k(f; ℤ)` is an isomorphism for every `k ≥ 2`. -/
theorem isWeakHomotopyEquivalence_iff_singularHomology_ge_two {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence ↔
      ∀ k ≥ 2, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  rw [isWeakHomotopyEquivalence_iff_singularHomology]
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k
    · exact isIso_singularHomology_zero_of_pathConnected (ModuleCat.of ℤ (ULift.{u} ℤ)) f
    · rw [isIso_moduleCat_uliftInt_iff_bijective, ← ConcreteCategory.isIso_iff_bijective]
      exact isIso_singularHomology_one_of_simplyConnected (ULift.{u} ℤ) f
  · exact h k hk

/-- Concrete `Function.Bijective` form of the global Homological Whitehead Theorem in arbitrary
universe `Type u`. -/
theorem isWeakHomotopyEquivalence_iff_singularHomologyMap_bijective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence ↔
      ∀ k : ℕ, Function.Bijective (f.singularHomologyMap (ULift.{u} ℤ) k) := by
  rw [isWeakHomotopyEquivalence_iff_singularHomology]
  exact forall_congr' fun k ↦ isIso_moduleCat_uliftInt_iff_bijective f k

/-- `Type 0` specialization of the global Homological Whitehead Theorem with plain `ℤ`
coefficients. -/
theorem isWeakHomotopyEquivalence_iff_singularHomologyMap_int {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) :
    f.IsWeakHomotopyEquivalence ↔
      ∀ k : ℕ, Function.Bijective (f.singularHomologyMap ℤ k) := by
  refine ⟨fun hf k ↦ (ConcreteCategory.isIso_iff_bijective _).1
    (hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) k), fun hbij ↦ ?_⟩
  rw [isWeakHomotopyEquivalence_iff_forall_isNConnected]
  intro n
  have hmax : f.IsNConnected (max n 2) :=
    (isNConnected_iff_singularHomologyMap_int f (le_max_right n 2)).2
      ⟨fun k _ ↦ hbij k, (hbij (max n 2)).2⟩
  exact hmax.mono (le_max_left n 2)

/-- **Simply Connected CW Whitehead Equivalence**: on simply connected spaces `X, Y : Type u` of CW
type (`TauCeti.CWType`), a continuous map `f : C(X, Y)` inducing isomorphisms on `H_k(-; ℤ)` for
all `k ≥ 2` upgrades to a homotopy equivalence `X ≃ₕ Y` with forward map `f`. -/
def homotopyEquivOfSingularHomology {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [CWType X] [CWType Y] (f : C(X, Y))
    (hiso : ∀ k ≥ 2, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f))) :
    X ≃ₕ Y :=
  ((isWeakHomotopyEquivalence_iff_singularHomology_ge_two f).2 hiso).homotopyEquiv

/-- Definitional unfolding of `homotopyEquivOfSingularHomology` in terms of
`IsWeakHomotopyEquivalence.homotopyEquiv`. -/
theorem homotopyEquivOfSingularHomology_def {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [CWType X] [CWType Y] (f : C(X, Y))
    (hiso : ∀ k ≥ 2, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f))) :
    homotopyEquivOfSingularHomology f hiso =
      ((isWeakHomotopyEquivalence_iff_singularHomology_ge_two f).2 hiso).homotopyEquiv := by
  rw [homotopyEquivOfSingularHomology]

/-- The forward map of `homotopyEquivOfSingularHomology f hiso` is `f`. -/
@[simp, grind =]
theorem homotopyEquivOfSingularHomology_toFun {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [CWType X] [CWType Y] (f : C(X, Y))
    (hiso : ∀ k ≥ 2, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f))) :
    (homotopyEquivOfSingularHomology f hiso).toFun = f := by
  rw [homotopyEquivOfSingularHomology_def]
  exact IsWeakHomotopyEquivalence.homotopyEquiv_toFun _

/-- **Simply Connected CW Whitehead Theorem** (all degrees `k : ℕ`): on simply connected spaces of
CW type, `f : C(X, Y)` is the forward map of a homotopy equivalence `X ≃ₕ Y` if and only if
`H_k(f; ℤ)` is an isomorphism for every `k : ℕ`. -/
theorem exists_homotopyEquiv_iff_singularHomology {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [CWType X] [CWType Y] (f : C(X, Y)) :
    (∃ e : X ≃ₕ Y, e.toFun = f) ↔
      ∀ k : ℕ, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  rw [← isWeakHomotopyEquivalence_iff_singularHomology]
  exact ⟨by rintro ⟨e, rfl⟩; exact e.isWeakHomotopyEquivalence,
    fun hf ↦ ⟨hf.homotopyEquiv, hf.homotopyEquiv_toFun⟩⟩

/-- **Simply Connected CW Whitehead Theorem** (degrees `k ≥ 2`): on simply connected spaces of CW
type, `f : C(X, Y)` is the forward map of a homotopy equivalence `X ≃ₕ Y` if and only if
`H_k(f; ℤ)` is an isomorphism for every `k ≥ 2`. -/
theorem exists_homotopyEquiv_iff_singularHomology_ge_two {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [CWType X] [CWType Y] (f : C(X, Y)) :
    (∃ e : X ≃ₕ Y, e.toFun = f) ↔
      ∀ k ≥ 2, IsIso (((singularHomologyFunctor.{u} (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)) := by
  rw [← isWeakHomotopyEquivalence_iff_singularHomology_ge_two]
  exact ⟨by rintro ⟨e, rfl⟩; exact e.isWeakHomotopyEquivalence,
    fun hf ↦ ⟨hf.homotopyEquiv, hf.homotopyEquiv_toFun⟩⟩

/-- `Type 0` specialization of the Simply Connected CW Whitehead Theorem with plain `ℤ`
coefficients (`k ≥ 2`). -/
theorem exists_homotopyEquiv_iff_singularHomologyMap_int {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [CWType X] [CWType Y] (f : C(X, Y)) :
    (∃ e : X ≃ₕ Y, e.toFun = f) ↔
      ∀ k ≥ 2, Function.Bijective (f.singularHomologyMap ℤ k) := by
  refine ⟨?_, fun hbij ↦ ?_⟩
  · rintro ⟨e, rfl⟩ k _
    exact e.bijective_singularHomologyMap ℤ k
  · have hwe : f.IsWeakHomotopyEquivalence := by
      rw [isWeakHomotopyEquivalence_iff_singularHomologyMap_int]
      intro k
      rcases lt_or_ge k 2 with hk | hk
      · interval_cases k
        · exact (ConcreteCategory.isIso_iff_bijective _).1
            (isIso_singularHomology_zero_of_pathConnected (ModuleCat.of ℤ ℤ) f)
        · exact (ConcreteCategory.isIso_iff_bijective _).1
            (isIso_singularHomology_one_of_simplyConnected ℤ f)
      · exact hbij k hk
    exact ⟨hwe.homotopyEquiv, hwe.homotopyEquiv_toFun⟩

end HomologicalWhitehead

end ContinuousMap

namespace TauCeti

section SharpnessWitnesses

/-- `[Nontrivial]` positive witness for the Homological Whitehead Theorem: on every simply connected
sphere `S^{d+2}` (`d : ℕ`), the antipodal map `x ↦ -x` is a nontrivial self-map (`f ≠ id`) that
induces bijections on `H_k(S^{d+2}; ℤ)` for all `k ≥ 2` and upgrades via
`exists_homotopyEquiv_iff_singularHomologyMap_int` to a homotopy equivalence
`S^{d+2} ≃ₕ S^{d+2}`. -/
theorem exists_homotopyEquiv_sphere_antipodal_of_homology (d : ℕ) :
    let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1
    let _ : CWComplex S := sphereCWComplex (Fintype.card_fin (d + 3))
    Nontrivial S ∧ SimplyConnectedSpace S ∧ CWType S ∧
      ∃ f : C(S, S), f ≠ ContinuousMap.id S ∧
        (∀ k ≥ 2, Function.Bijective (f.singularHomologyMap ℤ k)) ∧
        (∃ e : S ≃ₕ S, e.toFun = f) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1
  let _ : CWComplex S := sphereCWComplex (Fintype.card_fin (d + 3))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 3))) = d + 3 :=
    finrank_euclideanSpace_fin
  have hNS : Nontrivial S := by
    let xPos : EuclideanSpace ℝ (Fin (d + 3)) := EuclideanSpace.single 0 1
    let xNeg : EuclideanSpace ℝ (Fin (d + 3)) := EuclideanSpace.single 0 (-1)
    refine ⟨⟨xPos, by simp [S, xPos]⟩, ⟨xNeg, by simp [S, xNeg]⟩, fun h ↦ ?_⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin (d + 3)) ↦ w.ofLp 0) (congrArg Subtype.val h)
    simp [xPos, xNeg] at h0
    norm_num at h0
  have hSC : SimplyConnectedSpace S := by
    let b₀ : S := sphereNorthPole (d + 2)
    have : Nonempty S := ⟨b₀⟩
    have hsub0 : Subsingleton (HomotopyGroup (Fin 0) S b₀) :=
      subsingleton_homotopyGroup_sphere_of_lt (n := d + 2) hfin (by simp) b₀
    have hpc : PathConnectedSpace S :=
      pathConnectedSpace_iff_zerothHomotopy.2
        ⟨inferInstance, (HomotopyGroup.pi0EquivZerothHomotopy (x := b₀)).symm.subsingleton⟩
    refine simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.2 ⟨hpc, fun x ↦ ?_⟩
    have hsub1 : Subsingleton (HomotopyGroup (Fin 1) S x) :=
      subsingleton_homotopyGroup_sphere_of_lt (n := d + 2) hfin (by simp) x
    exact (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.1 hsub1
  have hneg (x : S) : -x.val ∈ S := by
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.1 x.property
  let antiHomeo : S ≃ₜ S :=
    { toFun := fun x ↦ ⟨-x.val, hneg x⟩
      invFun := fun x ↦ ⟨-x.val, hneg x⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.val)
      right_inv := fun x ↦ Subtype.ext (neg_neg x.val)
      continuous_toFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_neg.comp continuous_subtypeVal).subtype_mk _ }
  let f : C(S, S) := antiHomeo.toContinuousMap
  have hfne : f ≠ ContinuousMap.id S := by
    intro hfid
    let pPos : S := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
    have hval : (f pPos).val = pPos.val := congrArg Subtype.val (DFunLike.congr_fun hfid pPos)
    have hx := congrArg (fun w : EuclideanSpace ℝ (Fin (d + 3)) ↦ w.ofLp 0) hval
    simp [f, antiHomeo, pPos] at hx
    norm_num at hx
  have hbij : ∀ k ≥ 2, Function.Bijective (f.singularHomologyMap ℤ k) :=
    fun k _ ↦ antiHomeo.toHomotopyEquiv.bijective_singularHomologyMap ℤ k
  have hex : ∃ e : S ≃ₕ S, e.toFun = f :=
    (ContinuousMap.exists_homotopyEquiv_iff_singularHomologyMap_int f).2 hbij
  exact ⟨hNS, hSC, inferInstance, f, hfne, hbij, hex⟩

/-- Negative `[Nontrivial]` witness on simply connected CW spheres: the Euclidean Hopf fibration
`euclideanHopfMap : C(S³, S²)` between simply connected CW spheres fails surjectivity on `H₂`,
fails injectivity on `H₃`, is not `3`-connected, and is not a weak homotopy equivalence. -/
theorem euclideanHopfMap_not_isWeakHomotopyEquivalence_and_not_bijective_H2_H3 :
    let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    Nontrivial S3 ∧ Nontrivial S2 ∧ SimplyConnectedSpace S3 ∧ SimplyConnectedSpace S2 ∧
      ¬ Function.Surjective (euclideanHopfMap.singularHomologyMap ℤ 2) ∧
      ¬ Function.Injective (euclideanHopfMap.singularHomologyMap ℤ 3) ∧
      ¬ euclideanHopfMap.IsNConnected 3 ∧
      ¬ euclideanHopfMap.IsWeakHomotopyEquivalence := by
  obtain ⟨hNS3, hSC3, _⟩ := exists_homotopyEquiv_sphere_antipodal_of_homology 1
  obtain ⟨hNS2, hSC2, _⟩ := exists_homotopyEquiv_sphere_antipodal_of_homology 0
  obtain ⟨_, _, hN2, _⟩ := RelHomotopyGroup.exists_nontrivial_sphere_hurewiczAddEquiv 0
  obtain ⟨_, _, hN3, _⟩ := RelHomotopyGroup.exists_nontrivial_sphere_hurewiczAddEquiv 1
  let S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let iso2 := singularHomologyIsoOfSubsetSingleton (X := S2) (ModuleCat.of ℤ ℤ) 1
    (sphereNorthPole 2)
  let iso3 := singularHomologyIsoOfSubsetSingleton (X := S3) (ModuleCat.of ℤ ℤ) 2
    (sphereNorthPole 3)
  have hNT_H2 : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)) :=
    iso2.toLinearEquiv.toEquiv.nontrivial
  have hNT_H3 : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of S3)) :=
    iso3.toLinearEquiv.toEquiv.nontrivial
  have hnot_surj2 : ¬ Function.Surjective (euclideanHopfMap.singularHomologyMap ℤ 2) := by
    rw [singularHomologyMap_euclideanHopfMap ℤ 1]
    intro hsurj
    obtain ⟨y, hy⟩ := exists_ne (0 : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of S2)))
    obtain ⟨x, hx⟩ := hsurj y
    exact hy hx.symm
  have hnot_inj3 : ¬ Function.Injective (euclideanHopfMap.singularHomologyMap ℤ 3) := by
    rw [singularHomologyMap_euclideanHopfMap ℤ 2]
    intro hinj
    have hNT3 : Nontrivial (((singularChains ℤ).obj (TopCat.of S3)).homology 3) := hNT_H3
    obtain ⟨x, hx⟩ := exists_ne (0 : (((singularChains ℤ).obj (TopCat.of S3)).homology 3))
    exact hx (hinj (by simp))
  have hnot_conn3 : ¬ euclideanHopfMap.IsNConnected 3 := by
    intro hconn
    have hbij2 := (ContinuousMap.isNConnected_iff_singularHomologyMap_int
      euclideanHopfMap (by decide : 2 ≤ 3)).1 hconn
    exact hnot_surj2 (hbij2.1 2 (by decide)).2
  have hnot_we : ¬ euclideanHopfMap.IsWeakHomotopyEquivalence :=
    fun hwe ↦ hnot_conn3 (hwe.isNConnected 3)
  exact ⟨hNS3, hNS2, hSC3, hSC2, hnot_surj2, hnot_inj3, hnot_conn3, hnot_we⟩

/-- Sharpness of simple connectivity in the Homological Whitehead Theorem: on Milnor's classifying
space `B(A₅)` of the alternating group `alternatingGroup (Fin 5)` (`A₅` non-trivial and perfect),
`B(A₅)` is path-connected and of CW type, and the terminal map `f : C(B(A₅), PUnit)` induces
bijections on `H₀(-; ℤ)` and `H₁(-; ℤ)` and a surjection on `H₂(-; ℤ)` (satisfying the `n = 2`
homology hypothesis of `isNConnected_iff_singularHomologyMap_int`), yet `B(A₅)` is not simply
connected and `f` is neither `2`-connected nor a weak homotopy equivalence. -/
theorem classifyingSpaceAlternatingFive_not_isNConnected_two_of_homology :
    let BG := classifyingSpace (alternatingGroup (Fin 5))
    let f : C(BG, PUnit.{1}) := ContinuousMap.const BG PUnit.unit
    Nontrivial BG ∧ PathConnectedSpace BG ∧ CWType BG ∧ ¬ SimplyConnectedSpace BG ∧
      (∀ k < 2, Function.Bijective (f.singularHomologyMap ℤ k)) ∧
      Function.Surjective (f.singularHomologyMap ℤ 2) ∧
      ¬ f.IsNConnected 2 ∧ ¬ f.IsWeakHomotopyEquivalence := by
  let BG := classifyingSpace (alternatingGroup (Fin 5))
  let x₀ := classifyingSpaceBasepoint (alternatingGroup (Fin 5))
  let f : C(BG, PUnit.{1}) := ContinuousMap.const BG PUnit.unit
  have h5 : 5 ≤ Nat.card (Fin 5) := by simp
  have hcomm_top : commutator ↥(alternatingGroup (Fin 5)) = ⊤ :=
    commutator_alternatingGroup_eq_top h5
  have hG_nt : Nontrivial ↥(alternatingGroup (Fin 5)) := by
    let p_even : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    have hp_even : p_even ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      decide
    refine ⟨⟨p_even, hp_even⟩, 1, fun h ↦ ?_⟩
    have h0 : p_even 0 = (1 : Equiv.Perm (Fin 5)) 0 :=
      congrArg (fun g : ↥(alternatingGroup (Fin 5)) ↦ (g : Equiv.Perm (Fin 5)) 0) h
    have hs : p_even 0 = 1 := by decide
    exact absurd (hs.symm.trans h0) (by decide)
  have hFG_nt : Nontrivial (FundamentalGroup BG x₀) := by
    let eqv := (classifyingSpaceFundamentalGroupMulEquiv (alternatingGroup (Fin 5))).symm.toEquiv
    obtain ⟨g₁, g₂, hne⟩ := hG_nt
    exact ⟨eqv g₁, eqv g₂, fun h ↦ hne (eqv.injective h)⟩
  have hnot_sc : ¬ SimplyConnectedSpace BG :=
    @not_simplyConnectedSpace_of_nontrivial_fundamentalGroup BG _ x₀ hFG_nt
  have hBG_nt : Nontrivial BG := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnot_sc inferInstance
  have hAb_sub : Subsingleton (Group.Abelianization ↥(alternatingGroup (Fin 5))) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using QuotientGroup.induction_on with | H x =>
    induction b using QuotientGroup.induction_on with | H y =>
    exact QuotientGroup.eq.2 (by rw [hcomm_top]; trivial)
  have hH1_BG_sub : Subsingleton (((singularChains ℤ).obj (TopCat.of BG)).homology 1) := by
    have : Subsingleton (Additive (Group.Abelianization ↥(alternatingGroup (Fin 5)))) :=
      Additive.ofMul.symm.subsingleton
    exact (classifyingSpaceFirstHomologyAddEquiv (alternatingGroup (Fin 5))).toEquiv.subsingleton
  have hH_pt_zero : ∀ q : ℕ, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (q + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of PUnit.{1})) :=
    fun q ↦ isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of PUnit.{1}) (Nat.succ_ne_zero q)
  have hbij_lt2 : ∀ k < 2, Function.Bijective (f.singularHomologyMap ℤ k) := by
    intro k hk
    interval_cases k
    · exact (ConcreteCategory.isIso_iff_bijective _).1
        (isIso_singularHomology_zero_of_pathConnected (ModuleCat.of ℤ ℤ) f)
    · have hsub1 : Subsingleton (((singularChains ℤ).obj (TopCat.of PUnit.{1})).homology 1) :=
        ModuleCat.subsingleton_of_isZero (hH_pt_zero 0)
      exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hsurj2 : Function.Surjective (f.singularHomologyMap ℤ 2) := by
    have hsub2 : Subsingleton (((singularChains ℤ).obj (TopCat.of PUnit.{1})).homology 2) :=
      ModuleCat.subsingleton_of_isZero (hH_pt_zero 1)
    exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  have hnot_conn2 : ¬ f.IsNConnected 2 := by
    intro hconn
    have hinj1 := hconn.injective 1 (by decide) x₀
    have hsub_pi1 : Subsingleton (HomotopyGroup (Fin 1) PUnit.{1} (f x₀)) := inferInstance
    have hsub_BG1 : Subsingleton (HomotopyGroup (Fin 1) BG x₀) := hinj1.subsingleton
    have hsub_FG : Subsingleton (FundamentalGroup BG x₀) :=
      (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.1 hsub_BG1
    exact false_of_nontrivial_of_subsingleton (FundamentalGroup BG x₀)
  have hnot_we : ¬ f.IsWeakHomotopyEquivalence :=
    fun hwe ↦ hnot_conn2 (hwe.isNConnected 2)
  exact ⟨hBG_nt, inferInstance, inferInstance, hnot_sc, hbij_lt2, hsurj2, hnot_conn2, hnot_we⟩

end SharpnessWitnesses

end TauCeti

end
