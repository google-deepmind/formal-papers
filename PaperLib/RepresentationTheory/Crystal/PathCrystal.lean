module

public import PaperLib.RepresentationTheory.Crystal.WordTensor
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
public import TauCeti.RepresentationTheory.Crystal.Word
public import TauCeti.RepresentationTheory.LSPath.Central.Transport
public import TauCeti.RepresentationTheory.LSPath.Word

import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
import TauCeti.RepresentationTheory.Crystal.Highest
import TauCeti.RepresentationTheory.LSPath.Concatenation
import TauCeti.RepresentationTheory.LSPath.Crystal.Normal
import TauCeti.RepresentationTheory.LSPath.Raise
import TauCeti.RepresentationTheory.LSPath.Realization.Basic
import TauCeti.RepresentationTheory.LSPath.Realization.Faithful
import TauCeti.RepresentationTheory.LSPath.Tensor
import TauCeti.RepresentationTheory.LSPath.Weight

/-!
# The Lakshmibai--Seshadri Path Crystal and Tensor-Product Multiplicities

For a finite reduced root datum `P : RootDatum ι X Y` with base `b : P.Base` and dominant weight
`lam : X` (`hlam : lam ∈ P.dominantChamber b`), without assuming `[P.IsRootSystem]` or
`[Free ℤ Y]`, we construct Littelmann's normal crystal on `TauCeti.LSPath P b lam` via the
canonical rational scalar extension `X →+ (ℚ ⊗[ℤ] X)`, establish longest-element path duality,
raising stability, and straight-path generation, prove the central-transport strict crystal
isomorphism, and classify highest-weight elements and multiplicities in binary tensor products of
LS path crystals.

## Main definitions

* `PaperLib.LSPath.ratWeightMap`, `PaperLib.LSPath.ratCorootForm`, `PaperLib.LSPath.toRatPLPath`:
  canonical rational realization of the character lattice, simple coroots, and LS paths in
  `ℚ ⊗[ℤ] X`.
* `PaperLib.LSPath.longestWeyl`, `PaperLib.LSPath.dualPath`, `PaperLib.LSPath.dualPathEquiv`:
  longest Weyl element and involutive LS-path duality.
* `PaperLib.LSPath.crystal`, `PaperLib.LSPath.centralTransportIso`: the normal LS path crystal
  and its central-transport strict isomorphism.
* `PaperLib.LSPath.IsCrystalWeightDominant`, `PaperLib.LSPath.highestWeightTensorEquiv`:
  `lam`-dominant LS paths and tensor-product multiplicity bijection.
* `PaperLib.LSPath.typeA1HalfPath`, `PaperLib.LSPath.typeAOneSimpleNode`,
  `PaperLib.LSPath.typeAOneTwoOmega`, `PaperLib.LSPath.typeAOneSimplePath`: rank-one simply
  connected type `A₁` witness paths.

## Main results

* `PaperLib.LSPath.ratWeightMap_injective`, `PaperLib.LSPath.ratCorootForm_tmul`,
  `PaperLib.LSPath.ratCorootForm_apply_ratWeightMap`, `PaperLib.LSPath.ratCorootForm_apply_root`,
  `PaperLib.LSPath.pairwise_not_sameRay_ratWeightMap_orbit`,
  `PaperLib.LSPath.toRatPLPath_straight`, `PaperLib.LSPath.toRatPLPath_injective`,
  `PaperLib.LSPath.toRatPLPath_inj`, `PaperLib.LSPath.toPLPath_ratWeightMap_injective`:
  injectivity of the canonical rational realization and ray-disjointness of Weyl orbits.
* `PaperLib.LSPath.isLongest_longestWeyl`, `PaperLib.LSPath.toPLPath_dualPath`,
  `PaperLib.LSPath.exists_toPLPath_ratWeightMap_eq_of_raise_eq_some`: longest-element path duality
  and raising stability.
* `PaperLib.LSPath.isWeylInvariant_formalCharacter_crystal`,
  `PaperLib.LSPath.forall_crystal_e_eq_none_iff`, `PaperLib.LSPath.isHighestWeight_crystal_iff`,
  `PaperLib.LSPath.crystal_wt_straight`, `PaperLib.LSPath.exists_crystal_fWord_straight_eq_some`,
  `PaperLib.LSPath.connected_crystal_graph`: normal-crystal structure, highest-weight uniqueness,
  connectedness, and Weyl-invariant character.
* `PaperLib.LSPath.isHighestWeight_tensor_crystal_iff`,
  `PaperLib.LSPath.forall_tensor_crystal_e_eq_none_iff`,
  `PaperLib.LSPath.add_crystal_wt_mem_dominantChamber`,
  `PaperLib.LSPath.formalCharacter_tensor_crystal`: tensor-product highest-weight classification
  and formal character multiplicativity.
* `PaperLib.LSPath.typeA1_two_mem_dominantChamber`, `PaperLib.LSPath.nontrivial_typeA1_two`,
  `PaperLib.LSPath.typeAOneTwoOmega_mem_dominantChamber`,
  `PaperLib.LSPath.raise_toRatPLPath_typeAOneSimplePath`,
  `PaperLib.LSPath.raise_toRatPLPath_straight_typeAOne`: rank-one simply connected type `A₁`
  non-vacuity witnesses.

## References

* P. Littelmann, *A Littlewood-Richardson rule for symmetrizable Kac-Moody algebras*,
  Invent. Math. 116 (1994), 329--346.
* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. (2) 142
  (1995), 499--525.
* J. Hong and S.-J. Kang, *Introduction to Quantum Groups and Crystal Bases*, Grad. Stud. Math.,
  vol. 42, Amer. Math. Soc., 2002.
* S. Naito and D. Sagaki, *Crystal structure on the set of Lakshmibai-Seshadri paths of an
  arbitrary level-zero shape*, Proc. Lond. Math. Soc. (3) 96 (2007), 582--622.
* D. Bump and A. Schilling, *Crystal Bases: Representations and Combinatorics*, World Scientific,
  2017.
-/

public section

open scoped TensorProduct
open RootPairing TauCeti
open TauCeti.LSPath hiding toRatPLPath toRatPLPath_def toRatPLPath_straight toRatPLPath_injective
  crystal crystal_e_eq_some_iff crystal_f_eq_some_iff forall_crystal_e_eq_none_iff
  connected_crystal_graph

namespace PaperLib.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-! ### Canonical rational realization of a root datum -/

/-- Canonical scalar extension from the character lattice `X` of a root datum to `ℚ ⊗[ℤ] X`. -/
noncomputable def ratWeightMap : RootDatum ι X Y → X →+ (ℚ ⊗[ℤ] X) :=
  Function.const _ (TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom

/-- Definitional formula for `PaperLib.LSPath.ratWeightMap`. -/
theorem ratWeightMap_def (P : RootDatum ι X Y) :
    ratWeightMap P = (TensorProduct.mk ℤ ℚ X 1).toAddMonoidHom := (rfl)

/-- Pointwise evaluation of `PaperLib.LSPath.ratWeightMap` as `1 ⊗ₜ[ℤ] m`. -/
theorem ratWeightMap_apply (P : RootDatum ι X Y) (m : X) :
    ratWeightMap P m = (1 : ℚ) ⊗ₜ[ℤ] m := (rfl)

/-- The canonical scalar extension `X →+ (ℚ ⊗[ℤ] X)` of a root datum is injective. -/
theorem ratWeightMap_injective (P : RootDatum ι X Y) : Function.Injective (ratWeightMap P) :=
  LinearMap.tensorProduct_mk_injective_of_injective ℚ P.toLinearMap
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective

/-- The `ℚ`-linear coroot functional on `ℚ ⊗[ℤ] X` induced by the `i`-th coroot of `P`. -/
noncomputable def ratCorootForm (P : RootDatum ι X Y) (i : ι) : Module.Dual ℚ (ℚ ⊗[ℤ] X) :=
  (Algebra.linearMap ℤ ℚ ∘ₗ P.coroot' i).liftBaseChange ℚ

/-- Definitional formula for `PaperLib.LSPath.ratCorootForm`. -/
theorem ratCorootForm_def (P : RootDatum ι X Y) (i : ι) :
    ratCorootForm P i = (Algebra.linearMap ℤ ℚ ∘ₗ P.coroot' i).liftBaseChange ℚ := (rfl)

/-- Evaluating `ratCorootForm P i` on a pure tensor `q ⊗ₜ[ℤ] m` yields `q * (P.coroot' i m : ℚ)`.
-/
@[simp, grind =] theorem ratCorootForm_tmul (P : RootDatum ι X Y) (i : ι) (q : ℚ) (m : X) :
    ratCorootForm P i (q ⊗ₜ[ℤ] m) = q * (P.coroot' i m : ℚ) := by
  rw [ratCorootForm, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Algebra.coe_linearMap,
    eq_intCast, smul_eq_mul]

/-- Evaluating `ratCorootForm P i` on `ratWeightMap P m` gives `(P.coroot' i m : ℚ)`. -/
@[simp, grind =] theorem ratCorootForm_apply_ratWeightMap (P : RootDatum ι X Y) (i : ι) (m : X) :
    ratCorootForm P i (ratWeightMap P m) = (P.coroot' i m : ℚ) := by
  simp [ratCorootForm, ratWeightMap_apply]

/-- Each extended coroot functional evaluates to `2` on its corresponding root. -/
theorem ratCorootForm_apply_root (P : RootDatum ι X Y) (i : ι) :
    ratCorootForm P i (ratWeightMap P (P.root i)) = 2 := by
  rw [ratCorootForm_apply_ratWeightMap, P.root_coroot'_eq_pairing, P.pairing_same]; norm_num

/-- Distinct vectors in a Weyl orbit in `ℚ ⊗[ℤ] X` never lie on the same positive ray. -/
theorem pairwise_not_sameRay_ratWeightMap_orbit (P : RootDatum ι X Y) [Finite ι] [P.IsReduced]
    (b : P.Base) (lam : X) :
    (Set.range fun w : P.weylGroup ↦ ratWeightMap P (w • lam)).Pairwise
      fun u v ↦ ¬ SameRay ℚ u v :=
  P.pairwise_not_sameRay_image_orbit_of_compatible b
    (f := ratWeightMap P) (F := fun i ↦ ratCorootForm P i)
    (fun i m ↦ ratCorootForm_apply_ratWeightMap P i m) lam

/-- The canonical piecewise-linear realization of a Lakshmibai--Seshadri path in the rational
weight space `ℚ ⊗[ℤ] X`. -/
noncomputable def toRatPLPath {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base}
    {lam : X} (π : LSPath P b lam) : PLPath ℚ (ℚ ⊗[ℤ] X) :=
  TauCeti.LSPath.toRatPLPath π

/-- Unfolding equation for `PaperLib.LSPath.toRatPLPath`. -/
theorem toRatPLPath_def {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}
    (π : LSPath P b lam) : toRatPLPath π = π.toPLPath ℚ (ratWeightMap P) :=
  TauCeti.LSPath.toRatPLPath_def π

/-- The canonical rational realization of `LSPath.straight` is `PLPath.straight`. -/
@[simp] theorem toRatPLPath_straight {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base}
    {lam : X} :
    toRatPLPath (straight lam : LSPath P b lam) = PLPath.straight ℚ (ratWeightMap P lam) :=
  TauCeti.LSPath.toRatPLPath_straight

/-- For a dominant shape `lam`, the canonical rational realization `toRatPLPath` is injective,
with no finite-rank or root-spanning assumption on `X`. -/
theorem toRatPLPath_injective {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base}
    {lam : X} (hlam : lam ∈ P.dominantChamber b) :
    Function.Injective (toRatPLPath : LSPath P b lam → PLPath ℚ (ℚ ⊗[ℤ] X)) :=
  TauCeti.LSPath.toRatPLPath_injective hlam

/-- Two Lakshmibai--Seshadri paths of dominant shape have equal canonical rational realizations
if and only if they are equal. -/
@[simp] theorem toRatPLPath_inj {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base}
    {lam : X} (hlam : lam ∈ P.dominantChamber b) {π π' : LSPath P b lam} :
    toRatPLPath π = toRatPLPath π' ↔ π = π' :=
  (toRatPLPath_injective hlam).eq_iff

/-- The rational piecewise-linear realization is injective on `LSPath P b lam`. -/
theorem toPLPath_ratWeightMap_injective {P : RootDatum ι X Y} [Finite ι] [P.IsReduced]
    {b : P.Base} {lam : X} (hlam : lam ∈ P.dominantChamber b) :
    Function.Injective (fun π : LSPath P b lam ↦ π.toPLPath ℚ (ratWeightMap P)) :=
  fun _ _ h ↦ toRatPLPath_injective hlam (by rwa [toRatPLPath_def, toRatPLPath_def])

/-! ### Longest Weyl element and LS path duality -/

section LongestDuality
variable (P : RootDatum ι X Y) [Finite ι] [P.IsReduced] (b : P.Base)

/-- The unique longest Weyl element `w₀` of a finite reduced root datum with base `b`,
reusing `TauCeti.longestElement`. -/
noncomputable def longestWeyl : P.weylGroup := longestElement P b

/-- `longestWeyl P b` is the longest element of `weylCoxeterSystem P b`. -/
theorem isLongest_longestWeyl : (weylCoxeterSystem P b).IsLongest (longestWeyl P b) :=
  P.isLongest_longestElement b

end LongestDuality

section DualPath
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

private theorem conj_longestWeyl_mem_parabolic_wallIndices_iff (hlam : lam ∈ P.dominantChamber b)
    (p : P.weylGroup) :
    longestWeyl P b * p * longestWeyl P b ∈
        (weylCoxeterSystem P b).parabolic (P.wallIndices b (-(longestWeyl P b • lam))) ↔
      p ∈ (weylCoxeterSystem P b).parabolic (P.wallIndices b lam) := by
  have := P.flip_isReduced
  dsimp only [longestWeyl]
  rw [P.parabolic_wallIndices_eq_stabilizer b hlam,
    P.parabolic_wallIndices_eq_stabilizer b (neg_smul_mem_dominantChamber_longestElement hlam),
    MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    smul_neg, mul_smul, mul_smul, smul_smul_longestElement, neg_inj]
  exact ⟨fun h ↦ by simpa [smul_smul_longestElement] using congrArg (longestElement P b • ·) h,
    fun h ↦ by rw [h]⟩

private theorem mul_longestWeyl_smul_neg_smul (hlam : lam ∈ P.dominantChamber b) (u : P.weylGroup) :
    ((weylCoxeterSystem P b).minimalCosetRep
        (P.wallIndices b (-(longestWeyl P b • lam))) (u * longestWeyl P b)) •
      (-(longestWeyl P b • lam)) = -(u • lam) := by
  have := P.flip_isReduced
  dsimp only [longestWeyl]
  have hmem := (weylCoxeterSystem P b).inv_mul_minimalCosetRep_mem
    (P.wallIndices b (-(longestElement P b • lam))) (u * longestElement P b)
  rw [inv_mul_mem_parabolic_wallIndices_iff (neg_smul_mem_dominantChamber_longestElement hlam)]
    at hmem
  rw [hmem, smul_neg, mul_smul, smul_smul_longestElement]

private theorem reflectionBond_dual_eq (hlam : lam ∈ P.dominantChamber b) {x y : P.weylGroup}
    (hyx : (weylCoxeterSystem P b).MinimalCosetRepCovBy (P.wallIndices b lam) y x) :
    P.reflectionBond b
      (((weylCoxeterSystem P b).minimalCosetRep
        (P.wallIndices b (-(longestWeyl P b • lam))) (y * longestWeyl P b)) •
          (-(longestWeyl P b • lam)))
      (((weylCoxeterSystem P b).minimalCosetRep
        (P.wallIndices b (-(longestWeyl P b • lam))) (x * longestWeyl P b)) •
          (-(longestWeyl P b • lam))) =
    P.reflectionBond b (x • lam) (y • lam) := by
  have := P.flip_isReduced
  rw [mul_longestWeyl_smul_neg_smul hlam y, mul_longestWeyl_smul_neg_smul hlam x]
  obtain ⟨β, ⟨hβ, hβx⟩, -⟩ := existsUnique_isPos_reflection_smul_eq_of_minimalCosetRepCovBy hlam hyx
  have hne := smul_ne_smul_of_minimalCosetRepCovBy hlam hyx
  have hβy : P.reflection β (-(y • lam)) = -(x • lam) := by
    rw [map_neg, neg_inj, ← hβx, P.reflection_same]
  rw [reflectionBond_eq_coroot' hβ hβy (fun h ↦ hne (neg_inj.mp h).symm), map_neg,
    reflectionBond_eq_neg_coroot' hβ hβx hne]

/-- **Longest-element LS path duality**: reversing break times `k ↦ 1 - π.time k.rev` and
reversing minimal coset directions via right multiplication by `longestWeyl P b`. -/
noncomputable def dualPath (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    LSPath P b (-(longestWeyl P b • lam)) where
  length := π.length
  dir j := ⟨(weylCoxeterSystem P b).minimalCosetRep
      (P.wallIndices b (-(longestWeyl P b • lam))) ((π.dir j.rev).val * longestWeyl P b),
    (weylCoxeterSystem P b).isMinimalCosetRep_minimalCosetRep _ _⟩
  time k := 1 - π.time k.rev
  time_zero := by simp [Fin.rev_zero, π.time_last]
  time_last := by simp [Fin.rev_last, π.time_zero]
  strictMono_time _ _ hk := sub_lt_sub_left (π.strictMono_time (Fin.rev_lt_rev.mpr hk)) 1
  dir_succ_ne j h := by
    have hisL := isLongest_longestWeyl P b
    have hJK := conj_longestWeyl_mem_parabolic_wallIndices_iff hlam
    have hval := congrArg Subtype.val h; dsimp only at hval
    have h1 := hisL.minimalCosetRep_mul_minimalCosetRep_mul hJK (π.dir j.castSucc.rev).property
    have h2 := hisL.minimalCosetRep_mul_minimalCosetRep_mul hJK (π.dir j.succ.rev).property
    exact π.dir_succ_ne j.rev <| Subtype.ext <| by
      rw [← Fin.rev_castSucc j, ← Fin.rev_succ j, ← h1, ← hval, h2]
  exists_isAChain j := by
    have hisL := isLongest_longestWeyl P b
    have hJK := conj_longestWeyl_mem_parabolic_wallIndices_iff hlam
    obtain ⟨C, hhead, hlast, hC⟩ := π.exists_isAChain j.rev
    refine ⟨C.reverseMul hisL hJK,
      Subtype.ext (by rw [CoxeterSystem.MinimalCosetRepChain.head_reverseMul, hlast]; dsimp only
                      rw [Fin.rev_castSucc]),
      Subtype.ext (by rw [CoxeterSystem.MinimalCosetRepChain.last_reverseMul, hhead]; dsimp only
                      rw [Fin.rev_succ]), ?_⟩
    rw [isAChain_iff_forall_reflectionBond] at hC ⊢; intro m
    have hClen : (C.reverseMul hisL hJK).length = C.length := C.length_reverseMul hisL hJK
    set m₀ : Fin C.length := ⟨C.length - 1 - m, by have := m.isLt; omega⟩
    have hidx (a : Fin ((C.reverseMul hisL hJK).length + 1)) (b' : Fin (C.length + 1))
        (hab : C.length - (a : ℕ) = (b' : ℕ)) :
        ((C.reverseMul hisL hJK) a).val = (weylCoxeterSystem P b).minimalCosetRep
          (P.wallIndices b (-(longestWeyl P b • lam))) ((C b').val * longestWeyl P b) := by
      rw [CoxeterSystem.MinimalCosetRepChain.reverseMul_apply]
      exact congrArg (fun x : {w // _} ↦ (weylCoxeterSystem P b).minimalCosetRep _ (x.val * _))
        (congrArg C (Fin.ext (by simp [Fin.val_rev, hab])))
    rw [hidx m.castSucc m₀.succ (by have := m.isLt; simp [m₀]; omega),
      hidx m.succ m₀.castSucc (by have := m.isLt; simp [m₀]; omega),
      reflectionBond_dual_eq hlam (C.minimalCosetRepCovBy m₀)]
    obtain ⟨z, hz⟩ := hC m₀
    exact ⟨P.reflectionBond b ((C m₀.castSucc).val • lam) ((C m₀.succ).val • lam) - z, by
      push_cast; rw [← congrArg π.time (Fin.ext (by simp [Fin.val_rev]; omega) :
        j.rev.castSucc.succ = j.castSucc.succ.rev)]; linear_combination -hz⟩

/-- The dual LS path `dualPath hlam π` has the same length as `π`. -/
@[simp, grind =] theorem length_dualPath (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    (dualPath hlam π).length = π.length := (rfl)

/-- Minimal coset direction of `dualPath hlam π` at index `j`. -/
@[simp] theorem dir_dualPath (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam)
    (j : Fin ((dualPath hlam π).length + 1)) :
    ((dualPath hlam π).dir j).val = (weylCoxeterSystem P b).minimalCosetRep
      (P.wallIndices b (-(longestWeyl P b • lam)))
      ((π.dir (j.cast (by rw [length_dualPath])).rev).val * longestWeyl P b) := (rfl)

/-- Break time of `dualPath hlam π` at index `k`, equal to `1 - π.time k.rev`. -/
@[simp] theorem time_dualPath (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam)
    (k : Fin ((dualPath hlam π).length + 2)) :
    (dualPath hlam π).time k = 1 - π.time (k.cast (by rw [length_dualPath])).rev := (rfl)

/-- Segment duration of `dualPath hlam π` at index `j`, reversing the durations of `π`. -/
@[simp] theorem duration_dualPath (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam)
    (j : Fin ((dualPath hlam π).length + 1)) :
    (dualPath hlam π).duration j = π.duration (j.cast (by rw [length_dualPath])).rev := by
  have hlen := length_dualPath hlam π
  have hj : (j : ℕ) < π.length + 1 := by have := j.isLt; omega
  rw [duration_def, time_dualPath, time_dualPath, duration_def,
    show (j.succ.cast (by rw [length_dualPath])).rev =
      (j.cast (by rw [length_dualPath])).rev.castSucc from Fin.ext (by simp [Fin.val_rev]),
    show (j.castSucc.cast (by rw [length_dualPath])).rev =
      (j.cast (by rw [length_dualPath])).rev.succ from Fin.ext (by simp [Fin.val_rev]; omega)]
  ring

/-- Realization of `dualPath hlam π` as `(π.toPLPath ℚ (ratWeightMap P)).reverse`. -/
@[simp, grind =] theorem toPLPath_dualPath (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    (dualPath hlam π).toPLPath ℚ (ratWeightMap P) =
      (π.toPLPath ℚ (ratWeightMap P)).reverse := by
  rw [toPLPath_def, toPLPath_def, PLPath.reverse_ofSegments]; congr 1; simp only [timed_def]
  refine List.ext_getElem (by simp) fun n hn1 _ ↦ ?_
  have hn : n < π.length + 1 := by simpa using hn1
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_reverse, List.length_map,
    List.length_ofFn]
  set j : Fin ((dualPath hlam π).length + 1) := ⟨n, hn⟩
  set jr : Fin (π.length + 1) := ⟨π.length - n, by omega⟩
  have hjr : (j.cast (by rw [length_dualPath])).rev = jr := Fin.ext (by simp [j, jr, Fin.val_rev])
  change ((dualPath hlam π).duration j : ℚ) •
      ratWeightMap P (((dualPath hlam π).dir j).val • (-(longestWeyl P b • lam))) =
    -((π.duration ⟨π.length + 1 - 1 - n, by omega⟩ : ℚ) •
      ratWeightMap P ((π.dir ⟨π.length + 1 - 1 - n, by omega⟩).val • lam))
  rw [show (⟨π.length + 1 - 1 - n, by omega⟩ : Fin (π.length + 1)) = jr from
      Fin.ext (by simp [jr]),
    duration_dualPath, dir_dualPath, mul_longestWeyl_smul_neg_smul hlam, hjr, map_neg, smul_neg]

private def castShape {lam lam' : X} (h : lam = lam') : LSPath P b lam ≃ LSPath P b lam' :=
  h ▸ Equiv.refl _

private theorem toPLPath_castShape {lam lam' : X} (h : lam = lam') (π : LSPath P b lam) :
    (castShape h π).toPLPath ℚ (ratWeightMap P) = π.toPLPath ℚ (ratWeightMap P) := by subst h; rfl

/-- Longest-element path duality as an involutive bijection
`LSPath P b lam ≃ LSPath P b (-(w₀ • lam))`. -/
noncomputable def dualPathEquiv (hlam : lam ∈ P.dominantChamber b) :
    LSPath P b lam ≃ LSPath P b (-(longestWeyl P b • lam)) :=
  have := P.flip_isReduced
  have hdual : -(longestWeyl P b • lam) ∈ P.dominantChamber b :=
    neg_smul_mem_dominantChamber_longestElement hlam
  { toFun := dualPath hlam
    invFun η := castShape (by
      change -(longestElement P b • -(longestElement P b • lam)) = lam
      rw [smul_neg, neg_neg, smul_smul_longestElement]) (dualPath hdual η)
    left_inv π := toPLPath_ratWeightMap_injective hlam (by
      dsimp only; rw [toPLPath_castShape, toPLPath_dualPath, toPLPath_dualPath,
        PLPath.reverse_reverse])
    right_inv η := toPLPath_ratWeightMap_injective hdual (by
      dsimp only; rw [toPLPath_dualPath, toPLPath_castShape, toPLPath_dualPath,
        PLPath.reverse_reverse]) }

/-- Forward evaluation of `dualPathEquiv hlam` is `dualPath hlam`. -/
@[simp, grind =] theorem dualPathEquiv_apply (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) : dualPathEquiv hlam π = dualPath hlam π := (rfl)

/-- Existence form of Littelmann's raising stability theorem on `LSPath P b lam`. -/
theorem exists_toPLPath_ratWeightMap_eq_of_raise_eq_some (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) (i : b.support) {q : PLPath ℚ (ℚ ⊗[ℤ] X)}
    (hq : PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i))
      (π.toPLPath ℚ (ratWeightMap P)) = some q) :
    ∃ π' : LSPath P b lam, π'.toPLPath ℚ (ratWeightMap P) = q :=
  π.exists_toPLPath_eq_of_raise_eq_some hlam (ratWeightMap P) i (ratCorootForm P i)
    (ratCorootForm_apply_ratWeightMap P i) hq

end DualPath

/-! ### The normal crystal of Lakshmibai--Seshadri paths -/

section Crystal
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- **The normal crystal of Lakshmibai--Seshadri paths** of dominant shape `lam`. -/
noncomputable def crystal (hlam : lam ∈ P.dominantChamber b) :
    NormalCrystal P b (LSPath P b lam) :=
  TauCeti.LSPath.crystal hlam

/-- Rational realization of the crystal weight `(crystal hlam).wt π` equals the endpoint of
`π.toPLPath ℚ (ratWeightMap P)`. -/
@[simp, grind =] theorem ratWeightMap_crystal_wt (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) :
    ratWeightMap P ((crystal hlam).wt π) = (π.toPLPath ℚ (ratWeightMap P)).endpoint := by
  rw [crystal, crystal_wt, apply_weight ℚ]

/-- Raising `π` to `π'` in `crystal hlam` is equivalent to `PLPath.raise` sending `π.toPLPath` to
`π'.toPLPath`. -/
@[simp] theorem crystal_e_eq_some_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π π' : LSPath P b lam} : (crystal hlam).e i π = some π' ↔
      PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i))
        (π.toPLPath ℚ (ratWeightMap P)) = some (π'.toPLPath ℚ (ratWeightMap P)) :=
  TauCeti.LSPath.crystal_e_eq_some_iff hlam (toPLPath_ratWeightMap_injective hlam) i
    (ratCorootForm P i) (ratCorootForm_apply_ratWeightMap P i)

/-- Lowering `π` to `π'` in `crystal hlam` is equivalent to `PLPath.lower` sending `π.toPLPath` to
`π'.toPLPath`. -/
@[simp] theorem crystal_f_eq_some_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π π' : LSPath P b lam} : (crystal hlam).f i π = some π' ↔
      PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i))
        (π.toPLPath ℚ (ratWeightMap P)) = some (π'.toPLPath ℚ (ratWeightMap P)) :=
  TauCeti.LSPath.crystal_f_eq_some_iff hlam (toPLPath_ratWeightMap_injective hlam) i
    (ratCorootForm P i) (ratCorootForm_apply_ratWeightMap P i)

/-- Raising vanishes on `π` in `crystal hlam` iff `PLPath.raise` vanishes on `π.toPLPath`. -/
@[simp] theorem crystal_e_eq_none_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π : LSPath P b lam} : (crystal hlam).e i π = none ↔
      PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i))
        (π.toPLPath ℚ (ratWeightMap P)) = none := by
  rw [crystal, raise_toPLPath hlam (ratWeightMap P) i (ratCorootForm P i)
    (ratCorootForm_apply_ratWeightMap P i) π, Option.map_eq_none_iff]

/-- Lowering vanishes on `π` in `crystal hlam` iff `PLPath.lower` vanishes on `π.toPLPath`. -/
@[simp] theorem crystal_f_eq_none_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π : LSPath P b lam} : (crystal hlam).f i π = none ↔
      PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i))
        (π.toPLPath ℚ (ratWeightMap P)) = none := by
  rw [crystal, lower_toPLPath hlam (ratWeightMap P) i (ratCorootForm P i)
    (ratCorootForm_apply_ratWeightMap P i) π, Option.map_eq_none_iff]

/-- Casting `(crystal hlam).ε i π` to `ℚ` yields the negated minimum height of `π.toPLPath` along
`ratCorootForm P i`. -/
@[simp, grind =] theorem crystal_ε_cast (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) : ((crystal hlam).ε i π : ℚ) =
      -(π.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) := by
  rw [crystal, minHeight_toPLPath_eq_neg_crystal_ε hlam (ratWeightMap P) i (ratCorootForm P i)
    (ratCorootForm_apply_ratWeightMap P i) π, neg_neg]

/-- Casting `(crystal hlam).φ i π` to `ℚ` yields the endpoint height minus the minimum height of
`π.toPLPath` along `ratCorootForm P i`. -/
@[simp, grind =] theorem crystal_φ_cast (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    ((crystal hlam).φ i π : ℚ) = ratCorootForm P i (π.toPLPath ℚ (ratWeightMap P)).endpoint -
      (π.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) :=
  (apply_endpoint_sub_minHeight_toPLPath_eq_crystal_φ hlam (ratWeightMap P) i (ratCorootForm P i)
    (ratCorootForm_apply_ratWeightMap P i) π).symm

/-- The formal character of the LS path crystal is Weyl-invariant. -/
theorem isWeylInvariant_formalCharacter_crystal (hlam : lam ∈ P.dominantChamber b)
    [Fintype (LSPath P b lam)] : IsWeylInvariant P (crystal hlam).formalCharacter :=
  (crystal hlam).isWeylInvariant_formalCharacter

/-- `LSPath.straight lam` has crystal weight `lam`. -/
@[simp, grind =] theorem crystal_wt_straight (hlam : lam ∈ P.dominantChamber b) :
    (crystal hlam).wt (straight lam) = lam := by
  rw [crystal, crystal_wt, weight_straight]

/-- `LSPath.straight lam` is the unique LS path annihilated by all raising operators `e i`. -/
theorem forall_crystal_e_eq_none_iff (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) : (∀ i, (crystal hlam).e i π = none) ↔ π = straight lam :=
  TauCeti.LSPath.forall_crystal_e_eq_none_iff hlam π

/-- An LS path `π` is highest-weight in `crystal hlam` if and only if `π = straight lam`. -/
@[grind =] theorem isHighestWeight_crystal_iff (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) : (crystal hlam).IsHighestWeight π ↔ π = straight lam :=
  (crystal hlam).isHighestWeight_iff.trans (forall_crystal_e_eq_none_iff hlam π)

/-- Every LS path of dominant shape `lam` is generated from `straight lam` by a lowering word. -/
theorem exists_crystal_fWord_straight_eq_some (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) :
    ∃ w : List b.support, (crystal hlam).fWord w (straight lam) = some π :=
  exists_fWord_straight_eq_some hlam π

/-- Word-level compatibility between `(crystal hlam).fWord` and `PLPath.lowerWord`. -/
theorem map_toPLPath_crystal_fWord (hlam : lam ∈ P.dominantChamber b) :
    ∀ (w : List b.support) (π : LSPath P b lam),
      ((crystal hlam).fWord w π).map (fun η ↦ η.toPLPath ℚ (ratWeightMap P)) =
        PLPath.lowerWord (fun i : b.support ↦ ratCorootForm P i)
          (fun i : b.support ↦ ratWeightMap P (P.root i)) w (π.toPLPath ℚ (ratWeightMap P)) :=
  fun w π ↦ (lowerWord_toPLPath hlam (ratWeightMap P) (fun i ↦ ratCorootForm P i) w
    (fun i _ m ↦ ratCorootForm_apply_ratWeightMap P i m) π).symm

/-- The crystal graph of `crystal hlam` is connected. -/
theorem connected_crystal_graph (hlam : lam ∈ P.dominantChamber b) :
    (crystal hlam).graph.Connected :=
  TauCeti.LSPath.connected_crystal_graph hlam

end Crystal

section CentralTransport
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- **Central transport strict crystal isomorphism** from the `χ`-weight twist of `crystal hlam`
onto `crystal (lam + χ)` for any central weight `χ` killed by all simple coroots. -/
noncomputable def centralTransportIso (hlam : lam ∈ P.dominantChamber b) (χ : X)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0)
    (hlam_add : lam + χ ∈ P.dominantChamber b :=
      P.add_mem_dominantChamber_of_forall_toLinearMap_coroot_eq_zero b hlam hχ) :
    NormalCrystal.StrictIso ((crystal hlam).weightTwist χ hχ) (crystal hlam_add) where
  toEquiv := centralTransport χ
    ((P.forall_mem_support_coroot'_eq_zero_iff_forall_toLinearMap_coroot_eq_zero b χ).mpr hχ)
  wt_toFun π := by
    change (crystal hlam_add).wt (centralTransport χ _ π) =
      ((crystal hlam).weightTwist χ hχ).wt π
    rw [NormalCrystal.weightTwist_wt, crystal, crystal, crystal_wt, crystal_wt,
      weight_centralTransport]
  e_toFun i π := by
    have := P.flip_isReduced
    have hFχ : ratCorootForm P i (ratWeightMap P χ) = 0 := by
      rw [ratCorootForm_apply_ratWeightMap, LinearMap.flip_apply, hχ i, Int.cast_zero]
    change (crystal hlam_add).e i (centralTransport χ _ π) =
      (((crystal hlam).weightTwist χ hχ).e i π).map (centralTransport χ _)
    rw [NormalCrystal.weightTwist_e]
    cases he : (crystal hlam).e i π with
    | none =>
      rw [Option.map_none, crystal_e_eq_none_iff]
      have hnone := (crystal_e_eq_none_iff hlam).mp he
      rw [PLPath.raise_eq_none_iff] at hnone ⊢
      rwa [minHeight_toPLPath_centralTransport _ _ _ _ _ hFχ]
    | some π' =>
      rw [Option.map_some, crystal_e_eq_some_iff,
        PLPath.raise_eq_some_iff (ratCorootForm_apply_root P i)]
      have hlow := (PLPath.lower_eq_some_iff (ratCorootForm_apply_root P i)).mpr
        ((crystal_e_eq_some_iff hlam).mp he)
      have hSray := pairwise_not_sameRay_ratWeightMap_orbit P b lam
      have hSstab : Set.MapsTo
          (Module.preReflection (ratWeightMap P (P.root i)) (ratCorootForm P i))
          (Set.range fun w : P.weylGroup ↦ ratWeightMap P (w • lam))
          (Set.range fun w : P.weylGroup ↦ ratWeightMap P (w • lam)) := by
        have h := P.mapsTo_preReflection_image_orbit_weylGroup i
          (ratCorootForm_apply_ratWeightMap P i) lam
        rwa [MulAction.orbit, ← Set.range_comp] at h
      rw [toPLPath_def] at hlow
      obtain ⟨Γ, hΓ, hdist⟩ := PLPath.distinguished_of_lower_eq_some
        (π'.isDistinguished_timed ℚ (ratWeightMap P) hlam (ratWeightMap_injective P).injOn)
        hSstab hSray hlow
      have hΓseg : Γ.segments = π.timed ℚ (ratWeightMap P) := by
        rw [← hdist, toPLPath_def, PLPath.distinguished_ofSegments
          (π.isDistinguished_timed ℚ (ratWeightMap P) hlam (ratWeightMap_injective P).injOn) hSray]
      rw [toPLPath_centralTransport_eq_ofSegments, PLPath.lower_ofSegments_shiftTimed _ hFχ, hΓ,
        Option.map_some, ← PLPath.ofSegments_segments Γ, hΓseg, PLPath.shiftGraph_ofSegments,
        PLPath.map_ofSegments, LinearMap.coe_snd, ← toPLPath_centralTransport_eq_ofSegments]

/-- Underlying equivalence of `centralTransportIso` is `LSPath.centralTransport`. -/
@[simp] theorem centralTransportIso_toEquiv (hlam : lam ∈ P.dominantChamber b) (χ : X)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) (hlam_add) :
    (centralTransportIso hlam χ hχ hlam_add).toEquiv =
      centralTransport χ
        ((P.forall_mem_support_coroot'_eq_zero_iff_forall_toLinearMap_coroot_eq_zero b χ).mpr
          hχ) := (rfl)

/-- Pointwise evaluation of `centralTransportIso` is `LSPath.centralTransport`. -/
@[simp] theorem centralTransportIso_apply (hlam : lam ∈ P.dominantChamber b) (χ : X)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) (hlam_add) (π : LSPath P b lam) :
    centralTransportIso hlam χ hχ hlam_add π =
      centralTransport χ
        ((P.forall_mem_support_coroot'_eq_zero_iff_forall_toLinearMap_coroot_eq_zero b χ).mpr hχ)
        π := (rfl)

end CentralTransport

/-! ### Path tensor-product highest-weight rule and multiplicities -/

section Tensor
variable {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam mu : X}

/-- A Lakshmibai--Seshadri path `ρ` of dominant shape `mu` is **`lam`-dominant** when
`((crystal hmu).ε i ρ : ℤ) ≤ ⟨lam, αᵢ^∨⟩` for every simple root `i : b.support`. -/
def IsCrystalWeightDominant (lam : X) (hmu : mu ∈ P.dominantChamber b) (ρ : LSPath P b mu) : Prop :=
  ∀ i : b.support, ((crystal hmu).ε i ρ : ℤ) ≤ P.toLinearMap lam (P.coroot i)

/-- Defining equivalence for `PaperLib.LSPath.IsCrystalWeightDominant`. -/
theorem isCrystalWeightDominant_iff (lam : X) (hmu : mu ∈ P.dominantChamber b)
    (ρ : LSPath P b mu) :
    IsCrystalWeightDominant lam hmu ρ ↔
      ∀ i : b.support, ((crystal hmu).ε i ρ : ℤ) ≤ P.toLinearMap lam (P.coroot i) := Iff.rfl

/-- `ρ` is `lam`-dominant iff each simple-coroot minimum height is at least `-⟨lam, αᵢ^∨⟩`. -/
theorem isWeightDominant_iff_forall_minHeight (lam : X) (hmu : mu ∈ P.dominantChamber b)
    (ρ : LSPath P b mu) :
    IsCrystalWeightDominant lam hmu ρ ↔ ∀ i : b.support,
      -(P.coroot' i lam : ℚ) ≤ (ρ.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) :=
  forall_congr' fun i ↦ by
    have hε := crystal_ε_cast hmu i ρ; rw [← LinearMap.flip_apply]
    exact ⟨fun h ↦ by
        linarith [show ((crystal hmu).ε i ρ : ℚ) ≤ P.coroot' i lam by exact_mod_cast h],
      fun h ↦ by exact_mod_cast (by linarith : ((crystal hmu).ε i ρ : ℚ) ≤ P.coroot' i lam)⟩

/-- Translated-chamber characterization of `IsCrystalWeightDominant`. -/
theorem isCrystalWeightDominant_iff_forall_evalTimed (lam : X) (hmu : mu ∈ P.dominantChamber b)
    (ρ : LSPath P b mu) :
    IsCrystalWeightDominant lam hmu ρ ↔ ∀ t ∈ Set.Icc (0 : ℚ) 1, ∀ i : b.support,
      0 ≤ ratCorootForm P i
        (ratWeightMap P lam + PLPath.evalTimed (ρ.timed ℚ (ratWeightMap P)) t) := by
  rw [isWeightDominant_iff_forall_minHeight]
  simp only [toPLPath_def, PLPath.le_minHeight_ofSegments_iff (ρ.isTimed_timed ℚ (ratWeightMap P)),
    duration_timed, map_add, ratCorootForm_apply_ratWeightMap, neg_le_iff_add_nonneg]
  exact ⟨fun h t ht i ↦ by simpa only [add_comm] using h i t ht,
    fun h i t ht ↦ by simpa only [add_comm] using h t ht i⟩

/-- Concatenation compatibility between Kashiwara's tensor raising operator and Littelmann's
raising operator on concatenated piecewise-linear paths. -/
theorem map_toPLPath_mul_tensor_e (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) (ρ : LSPath P b mu) :
    (((crystal hlam).tensor (crystal hmu)).e i (π, ρ)).map
        (fun p ↦ p.1.toPLPath ℚ (ratWeightMap P) * p.2.toPLPath ℚ (ratWeightMap P)) =
      PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i))
        (π.toPLPath ℚ (ratWeightMap P) * ρ.toPLPath ℚ (ratWeightMap P)) := by
  have hgap : ∃ n : ℤ,
      ratCorootForm P i (π.toPLPath ℚ (ratWeightMap P)).endpoint -
          (π.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) +
        (ρ.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) = (n : ℚ) :=
    ⟨((crystal hlam).φ i π : ℤ) - ((crystal hmu).ε i ρ : ℤ),
      by push_cast; linarith [crystal_φ_cast hlam i π, crystal_ε_cast hmu i ρ]⟩
  rw [NormalCrystal.tensor_e, PLPath.raise_mul hgap]
  have hcond : (crystal hmu).ε i ρ ≤ (crystal hlam).φ i π ↔
      -(ρ.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) ≤
        ratCorootForm P i (π.toPLPath ℚ (ratWeightMap P)).endpoint -
          (π.toPLPath ℚ (ratWeightMap P)).minHeight (ratCorootForm P i) := by
    rw [← crystal_ε_cast hmu i ρ, ← crystal_φ_cast hlam i π, Nat.cast_le]
  by_cases hc : (crystal hmu).ε i ρ ≤ (crystal hlam).φ i π
  · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), Option.map_map]
    cases he : (crystal hlam).e i π with
    | none => rw [(crystal_e_eq_none_iff hlam).mp he, Option.map_none, Option.map_none]
    | some _ => rw [(crystal_e_eq_some_iff hlam).mp he, Option.map_some, Option.map_some]; rfl
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc), Option.map_map]
    cases he : (crystal hmu).e i ρ with
    | none => rw [(crystal_e_eq_none_iff hmu).mp he, Option.map_none, Option.map_none]
    | some _ => rw [(crystal_e_eq_some_iff hmu).mp he, Option.map_some, Option.map_some]; rfl

/-- **Highest-weight tensor pair classification** via `NormalCrystal.IsHighestWeight`: `(π, ρ)` is
highest-weight in `(crystal hlam).tensor (crystal hmu)` iff `π = straight lam` and `ρ` is
`lam`-dominant. -/
theorem isHighestWeight_tensor_crystal_iff (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (π : LSPath P b lam) (ρ : LSPath P b mu) :
    ((crystal hlam).tensor (crystal hmu)).IsHighestWeight (π, ρ) ↔
      π = straight lam ∧ IsCrystalWeightDominant lam hmu ρ := by
  rw [(crystal hlam).isHighestWeight_tensor_iff (crystal hmu) π ρ,
    isHighestWeight_crystal_iff hlam π, isCrystalWeightDominant_iff]
  exact ⟨fun ⟨hπ, hρ⟩ ↦ ⟨hπ, by rwa [hπ, crystal_wt_straight] at hρ⟩,
    fun ⟨hπ, hρ⟩ ↦ ⟨hπ, by rwa [hπ, crystal_wt_straight]⟩⟩

/-- Raising-vanishing form of **highest-weight tensor pair classification**: every `e i` vanishes
on `(π, ρ)` in `(crystal hlam).tensor (crystal hmu)` iff `π = straight lam` and `ρ` is
`lam`-dominant. -/
theorem forall_tensor_crystal_e_eq_none_iff (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (π : LSPath P b lam) (ρ : LSPath P b mu) :
    (∀ i, ((crystal hlam).tensor (crystal hmu)).e i (π, ρ) = none) ↔
      π = straight lam ∧ IsCrystalWeightDominant lam hmu ρ :=
  ((crystal hlam).tensor (crystal hmu)).isHighestWeight_iff.symm.trans
    (isHighestWeight_tensor_crystal_iff hlam hmu π ρ)

/-- Translated-chamber highest-weight criterion for `(crystal hlam).tensor (crystal hmu)`. -/
theorem forall_tensor_crystal_e_eq_none_iff_forall_evalTimed (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (π : LSPath P b lam) (ρ : LSPath P b mu) :
    (∀ i, ((crystal hlam).tensor (crystal hmu)).e i (π, ρ) = none) ↔
      π = straight lam ∧ ∀ t ∈ Set.Icc (0 : ℚ) 1, ∀ i : b.support,
        0 ≤ ratCorootForm P i
          (ratWeightMap P lam + PLPath.evalTimed (ρ.timed ℚ (ratWeightMap P)) t) := by
  rw [forall_tensor_crystal_e_eq_none_iff, isCrystalWeightDominant_iff_forall_evalTimed]

/-- If `ρ` is `lam`-dominant, then `lam + (crystal hmu).wt ρ` lies in the dominant chamber. -/
theorem add_crystal_wt_mem_dominantChamber (lam : X) (hmu : mu ∈ P.dominantChamber b)
    {ρ : LSPath P b mu} (hρ : IsCrystalWeightDominant lam hmu ρ) :
    lam + (crystal hmu).wt ρ ∈ P.dominantChamber b := by
  rw [mem_dominantChamber]; intro i hi
  have hsub := (crystal hmu).φ_sub_ε ⟨i, hi⟩ ρ; have hle := hρ ⟨i, hi⟩
  rw [map_add, LinearMap.flip_apply, LinearMap.flip_apply]
  change 0 ≤ P.toLinearMap lam (P.coroot (⟨i, hi⟩ : b.support)) +
    P.toLinearMap ((crystal hmu).wt ρ) (P.coroot (⟨i, hi⟩ : b.support)); omega

/-- **Highest-weight tensor multiplicity bijection** from highest-weight elements of weight `ν` in
`(crystal hlam).tensor (crystal hmu)` onto `lam`-dominant LS paths of shape `mu` and weight
`ν - lam`. -/
noncomputable def highestWeightTensorEquiv (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (ν : X) :
    {p : LSPath P b lam × LSPath P b mu //
        (∀ i, ((crystal hlam).tensor (crystal hmu)).e i p = none) ∧
          ((crystal hlam).tensor (crystal hmu)).wt p = ν} ≃
      {ρ : LSPath P b mu // (crystal hmu).wt ρ = ν - lam ∧ IsCrystalWeightDominant lam hmu ρ} where
  toFun p := ⟨p.val.2, by
    obtain ⟨hhigh, hwt⟩ := p.property
    obtain ⟨hπ, hdom⟩ := (forall_tensor_crystal_e_eq_none_iff hlam hmu p.val.1 p.val.2).mp hhigh
    rw [NormalCrystal.tensor_wt, hπ, crystal_wt_straight] at hwt
    exact ⟨eq_sub_of_add_eq' hwt, hdom⟩⟩
  invFun ρ := ⟨(straight lam, ρ.val), by
    rw [forall_tensor_crystal_e_eq_none_iff, NormalCrystal.tensor_wt, crystal_wt_straight,
      ρ.property.1, add_sub_cancel]; exact ⟨⟨rfl, ρ.property.2⟩, rfl⟩⟩
  left_inv := fun ⟨⟨π, ρ⟩, hp⟩ ↦ by
    obtain ⟨rfl, -⟩ := (forall_tensor_crystal_e_eq_none_iff hlam hmu π ρ).mp hp.1; rfl
  right_inv _ := rfl

/-- Underlying LS path of `highestWeightTensorEquiv hlam hmu ν p` is the second projection
`p.1.2`. -/
@[simp] theorem highestWeightTensorEquiv_apply_coe (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (ν : X) (p) :
    (highestWeightTensorEquiv hlam hmu ν p).val = p.val.2 := (rfl)

/-- Underlying pair of `(highestWeightTensorEquiv hlam hmu ν).symm ρ` is `(straight lam, ρ.1)`. -/
@[simp] theorem highestWeightTensorEquiv_symm_apply_coe (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (ν : X) (ρ) :
    ((highestWeightTensorEquiv hlam hmu ν).symm ρ).val = (straight lam, ρ.val) := (rfl)

/-- Formal character product identity for `(crystal hlam).tensor (crystal hmu)`. -/
theorem formalCharacter_tensor_crystal (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) [Fintype (LSPath P b lam)] [Fintype (LSPath P b mu)] :
    ((crystal hlam).tensor (crystal hmu)).formalCharacter =
      (crystal hlam).formalCharacter * (crystal hmu).formalCharacter :=
  (crystal hlam).formalCharacter_tensor

end Tensor

/-! ### Domain-authentic non-vacuity witnesses -/

section Witnesses

/-- Dominant weight `2 ω₁` on the simply connected type `A₁` root datum. -/
theorem typeA1_two_mem_dominantChamber :
    (Pi.single 0 2 : Fin 1 → ℤ) ∈
      (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).dominantChamber
        (TauCeti.DynkinType.typeASimplyConnectedBase 1) := by
  rw [mem_dominantChamber]; intro i hi
  rw [TauCeti.DynkinType.mem_typeASimplyConnectedBase_support] at hi
  rw [show i = TauCeti.DynkinType.typeASimpleIndex 1 0 from
      Fin.ext (by rw [TauCeti.DynkinType.typeASimpleIndex_val]; omega),
    LinearMap.flip_apply, TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeASimpleIndex]; simp

private def idxA1Zero : (TauCeti.DynkinType.typeASimplyConnectedBase 1).support :=
  ⟨TauCeti.DynkinType.typeASimpleIndex 1 0,
    TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mpr
      (by rw [TauCeti.DynkinType.typeASimpleIndex_val]; decide)⟩

private theorem coroot'_idxA1Zero_two :
    (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot' idxA1Zero
      (Pi.single 0 2 : Fin 1 → ℤ) = 2 := by
  rw [LinearMap.flip_apply, idxA1Zero,
    TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeASimpleIndex]; simp

/-- The bent Lakshmibai--Seshadri path `(s₀, 1; 0, 1/2, 1)` of shape `2 ω₁` in simply connected
type `A₁`. -/
noncomputable def typeA1HalfPath :
    LSPath (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
      (TauCeti.DynkinType.typeASimplyConnectedBase 1) (Pi.single 0 2) :=
  LSPath.simple idxA1Zero (by rw [coroot'_idxA1Zero_two]; decide) (1 / 2)
    (by norm_num) (by norm_num) ⟨1, by rw [coroot'_idxA1Zero_two]; norm_num⟩

/-- The bent type `A₁` path `typeA1HalfPath` has length `1`. -/
@[simp, grind =] theorem length_typeA1HalfPath : typeA1HalfPath.length = 1 := by
  simp [typeA1HalfPath]

/-- Non-vacuity witness: `LSPath` of `2 ω₁` in simply connected type `A₁` (which carries no
`[IsRootSystem]` instance) is nontrivial, containing distinct straight and bent paths. -/
theorem nontrivial_typeA1_two :
    Nontrivial (LSPath (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
      (TauCeti.DynkinType.typeASimplyConnectedBase 1) (Pi.single 0 2)) :=
  ⟨straight (Pi.single 0 2), typeA1HalfPath, fun h ↦ by
    have hlen := congrArg LSPath.length h; simp at hlen⟩

/-- Non-vacuity witness: `IsCrystalWeightDominant` at weight `0` holds for `straight` and fails for
`typeA1HalfPath` in simply connected type `A₁`. -/
private theorem isWeightDominant_witness_typeA1 :
    IsCrystalWeightDominant (0 : Fin 1 → ℤ) typeA1_two_mem_dominantChamber
        (straight (Pi.single 0 2)) ∧
      ¬IsCrystalWeightDominant (0 : Fin 1 → ℤ) typeA1_two_mem_dominantChamber typeA1HalfPath := by
  refine ⟨fun i ↦ ?_, fun h ↦ ?_⟩
  · have hε : (crystal typeA1_two_mem_dominantChamber).ε i (straight (Pi.single 0 2)) = 0 :=
      (crystal typeA1_two_mem_dominantChamber).ε_eq_zero_iff.mpr
        ((forall_crystal_e_eq_none_iff typeA1_two_mem_dominantChamber _).mpr rfl i)
    simp [hε]
  · have h0 := h idxA1Zero; simp only [map_zero, LinearMap.zero_apply] at h0
    have he0 := (crystal typeA1_two_mem_dominantChamber).ε_eq_zero_iff.mp (by omega :
      (crystal typeA1_two_mem_dominantChamber).ε idxA1Zero typeA1HalfPath = 0)
    have hall (i : _) : (crystal typeA1_two_mem_dominantChamber).e i typeA1HalfPath = none := by
      rwa [show i = idxA1Zero from Subtype.ext (Fin.ext (by
        have := TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mp i.property
        simp [idxA1Zero, TauCeti.DynkinType.typeASimpleIndex_val]; omega))]
    have hlen := congrArg LSPath.length
      ((forall_crystal_e_eq_none_iff typeA1_two_mem_dominantChamber _).mp hall)
    simp at hlen

/-- The unique simple root index in the Bourbaki base of the simply connected `A₁` root datum. -/
def typeAOneSimpleNode : (TauCeti.DynkinType.typeASimplyConnectedBase 1).support :=
  ⟨TauCeti.DynkinType.typeASimpleIndex 1 0,
    TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)⟩

/-- Underlying root index of `typeAOneSimpleNode`. -/
@[simp, grind =] theorem coe_typeAOneSimpleNode :
    (typeAOneSimpleNode : Fin 2) = TauCeti.DynkinType.typeASimpleIndex 1 0 := (rfl)

/-- The dominant weight `2 ω₁` on the character lattice `Fin 1 → ℤ` of `A₁`. -/
def typeAOneTwoOmega : Fin 1 → ℤ := fun _ ↦ 2

/-- Pointwise value of `typeAOneTwoOmega`. -/
@[grind =] theorem typeAOneTwoOmega_apply (k : Fin 1) : typeAOneTwoOmega k = 2 := (rfl)

private theorem coroot'_typeAOneSimpleNode_twoOmega :
    (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot'
      typeAOneSimpleNode typeAOneTwoOmega = 2 := by
  change (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).toLinearMap typeAOneTwoOmega
      ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).coroot
        (TauCeti.DynkinType.typeASimpleIndex 1 0)) = 2
  rw [TauCeti.DynkinType.toLinearMap_typeASimplyConnectedRootDatum,
    TauCeti.DynkinType.coroot_typeASimpleIndex, dotProduct_single]
  rfl

/-- The weight `2 ω₁` lies in the dominant chamber of the simply connected `A₁` root datum. -/
theorem typeAOneTwoOmega_mem_dominantChamber :
    typeAOneTwoOmega ∈
      (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).dominantChamber
        (TauCeti.DynkinType.typeASimplyConnectedBase 1) := by
  rw [mem_dominantChamber]
  intro k hk
  have hk0 : k = TauCeti.DynkinType.typeASimpleIndex 1 0 := Fin.ext (by
    simpa [TauCeti.DynkinType.typeASimpleIndex_val] using
      Nat.lt_one_iff.mp (TauCeti.DynkinType.mem_typeASimplyConnectedBase_support.mp hk))
  rw [hk0]
  exact coroot'_typeAOneSimpleNode_twoOmega.symm.le.trans' (by decide)

/-- The two-direction Lakshmibai--Seshadri path `(s₀, 1; 0, 1/2, 1)` of dominant shape `2 ω₁` on
the simply connected `A₁` root datum. -/
noncomputable def typeAOneSimplePath :
    LSPath (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
      (TauCeti.DynkinType.typeASimplyConnectedBase 1) typeAOneTwoOmega :=
  simple typeAOneSimpleNode (by rw [coroot'_typeAOneSimpleNode_twoOmega]; decide)
    (1 / 2) (by norm_num) (by norm_num) ⟨1, by rw [coroot'_typeAOneSimpleNode_twoOmega]; norm_num⟩

/-- The two-direction type `A₁` path `typeAOneSimplePath` has length `1`. -/
@[simp, grind =] theorem length_typeAOneSimplePath : typeAOneSimplePath.length = 1 := by
  simp [typeAOneSimplePath]

/-- Positive non-vacuity witness: on `A₁` at weight `2 ω₁`, Littelmann's raising operator actively
transforms `typeAOneSimplePath` into the straight path. -/
theorem raise_toRatPLPath_typeAOneSimplePath :
    PLPath.raise
      (ratCorootForm (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1) typeAOneSimpleNode)
      (ratWeightMap (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
        ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).root typeAOneSimpleNode))
      (toRatPLPath typeAOneSimplePath) =
    some (toRatPLPath (straight typeAOneTwoOmega :
      LSPath (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
        (TauCeti.DynkinType.typeASimplyConnectedBase 1) typeAOneTwoOmega)) := by
  set P1 := TauCeti.DynkinType.typeASimplyConnectedRootDatum 1
  set b1 := TauCeti.DynkinType.typeASimplyConnectedBase 1
  have hx := ratCorootForm_apply_root P1 typeAOneSimpleNode
  have hF2 : ratCorootForm P1 typeAOneSimpleNode (ratWeightMap P1 typeAOneTwoOmega) = 2 := by
    rw [ratCorootForm_apply_ratWeightMap, coroot'_typeAOneSimpleNode_twoOmega]; norm_num
  rw [PLPath.raise_eq_some_iff hx, toRatPLPath_straight,
    PLPath.lower_straight (by rw [hF2]; norm_num)]
  congr 1
  rw [typeAOneSimplePath, toRatPLPath_def, toPLPath_simple, PLPath.ofSegments_cons,
    PLPath.ofSegments_cons, PLPath.ofSegments_nil, mul_one]
  congr 1
  · congr 1
    rw [hF2, map_smul, ← P1.map_reflection_eq_preReflection typeAOneSimpleNode
        (ratCorootForm_apply_ratWeightMap P1 typeAOneSimpleNode)]
    have hrefl : P1.reflection typeAOneSimpleNode typeAOneTwoOmega =
        (weylCoxeterSystem P1 b1).simple typeAOneSimpleNode • typeAOneTwoOmega := by simp
    rw [hrefl]; norm_num; rfl
  · congr 1; rw [hF2]; norm_num

/-- Negative non-vacuity witness: on `A₁` at weight `2 ω₁`, Littelmann's raising operator
annihilates the straight path. -/
theorem raise_toRatPLPath_straight_typeAOne :
    PLPath.raise
      (ratCorootForm (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1) typeAOneSimpleNode)
      (ratWeightMap (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
        ((TauCeti.DynkinType.typeASimplyConnectedRootDatum 1).root typeAOneSimpleNode))
      (toRatPLPath (straight typeAOneTwoOmega :
        LSPath (TauCeti.DynkinType.typeASimplyConnectedRootDatum 1)
          (TauCeti.DynkinType.typeASimplyConnectedBase 1) typeAOneTwoOmega)) = none := by
  rw [toRatPLPath_straight, PLPath.raise_eq_none_iff, PLPath.minHeight_straight,
    ratCorootForm_apply_ratWeightMap, coroot'_typeAOneSimpleNode_twoOmega]
  norm_num

end Witnesses

end PaperLib.LSPath
