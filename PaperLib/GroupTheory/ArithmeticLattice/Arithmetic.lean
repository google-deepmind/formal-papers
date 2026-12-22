module

public import PaperLib.GroupTheory.ArithmeticLattice.Congruence
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.Foelner
public import TauCeti.GroupTheory.PropertyT.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Extension
import TauCeti.GroupTheory.PropertyT.Foelner
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Group.Units

/-!
# Arithmetic Subgroups, Borel's Rational Commensurator Theorem, and Normal Subgroup Dichotomy

Arithmetic subgroups of `GL(ι, R)` and `SL(ι, R)`, Borel's rational commensurator theorem over
characteristic-zero fields `K` (`ℚ`, `ℝ`), and the Kazhdan--Margulis normal subgroup dichotomy
criterion with infinite dihedral separation witnesses.

## Main declarations

* `Matrix.GeneralLinearGroup.map_intCast_injective`,
  `Matrix.SpecialLinearGroup.mapGL_int_injective`, `Matrix.GeneralLinearGroup.IsArithmeticSubgroup`,
  `Matrix.SpecialLinearGroup.IsArithmeticSubgroup`, `Matrix.GeneralLinearGroup.sqrtTwoDiag`,
  `Matrix.SpecialLinearGroup.index_range_toGL_int_le_two`,
  `Matrix.GeneralLinearGroup.commensurable_range_map_intCast_range_mapGL`,
  `Matrix.GeneralLinearGroup.isArithmeticSubgroup_fin_two_real_iff`,
  `Matrix.GeneralLinearGroup.exists_normal_finiteIndex_isMulTorsionFree_of_isArithmeticSubgroup`,
  `Matrix.SpecialLinearGroup.exists_normal_finiteIndex_isMulTorsionFree_of_isArithmeticSubgroup`.
* `Matrix.GeneralLinearGroup.range_units_map_algebraMap_eq_range_scalar`,
  `Matrix.GeneralLinearGroup.commensurator_eq_of_isArithmeticSubgroup`,
  `Matrix.GeneralLinearGroup.coe_commensurator_eq_mul_of_isArithmeticSubgroup`,
  `Matrix.GeneralLinearGroup.commensurator_eq_top_rat`,
  `Matrix.GeneralLinearGroup.commensurator_range_map_intCast_rat`,
  `Matrix.SpecialLinearGroup.commensurator_eq_top_rat`,
  `Matrix.SpecialLinearGroup.commensurator_range_map_intCast_rat`,
  `Matrix.GeneralLinearGroup.dense_range_map_ratCast_real`,
  `Matrix.GeneralLinearGroup.dense_commensurator_of_isArithmeticSubgroup`,
  `Matrix.GeneralLinearGroup.sqrtTwoDiag_notMem_commensurator`,
  `Matrix.GeneralLinearGroup.commensurator_lt_top_of_isArithmeticSubgroup`.
* `Group.HasMargulisNormalDichotomy`, `Group.IsJustInfinite`, `DihedralGroup.instIsSolvable`,
  `TauCeti.Amenable.of_isSolvable`, `TauCeti.HasFoelnerSets.of_isSolvable`,
  `Subgroup.finite_quotient_of_relativePropertyT_top_of_hasFoelnerSets`,
  `Subgroup.finiteIndex_of_relativePropertyT_top_of_hasFoelnerSets`,
  `Subgroup.finite_quotient_of_relativePropertyT_top_of_amenable`,
  `Subgroup.finiteIndex_of_relativePropertyT_top_of_amenable`,
  `Subgroup.finite_quotient_of_relativePropertyT_top_of_isSolvable`,
  `Subgroup.finiteIndex_of_relativePropertyT_top_of_isSolvable`,
  `Subgroup.finite_abelianization_of_relativePropertyT_top`,
  `Subgroup.finite_quotient_commutator_of_relativePropertyT_top`,
  `Subgroup.finiteIndex_commutator_of_relativePropertyT_top`,
  `Subgroup.eq_one_of_relativePropertyT_top_of_isSolvable_of_isMulTorsionFree`,
  `Subgroup.eq_one_of_relativePropertyT_top_multiplicative_int`,
  `Subgroup.eq_zero_of_relativePropertyT_top_int`,
  `Group.hasMargulisNormalDichotomy_of_relativePropertyT_top_of_hasFoelnerSets`,
  `Group.HasMargulisNormalDichotomy.isJustInfinite_quotient_center`,
  `DihedralGroup.hasFoelnerSets`, `DihedralGroup.amenable`, `DihedralGroup.instIsJustInfiniteZero`,
  `DihedralGroup.not_relativePropertyT_top_zero`, `DihedralGroup.center_prod_zero_eq_bot`,
  `DihedralGroup.not_hasMargulisNormalDichotomy_prod_zero`.

## References

* Philip Engel, Salim Tayou, *On the non-abelian Hodge locus I*, arXiv:2305.00943 (2023) (source
  licensed under CC BY 4.0).
-/

public section
open Finset Matrix
open scoped Pointwise Topology

private lemma commensurable_of_le_of_isFiniteRelIndex {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) [H.IsFiniteRelIndex K] : H.Commensurable K :=
  ⟨‹_›, ⟨by simp [Subgroup.relIndex_eq_one.mpr hHK]⟩⟩

private lemma exists_normal_finiteIndex_isMulTorsionFree_of_commensurable {G G₀ : Type*}
    [Group G] [Group G₀] {f : G₀ →* G} (hf : Function.Injective f) {P₀ : Subgroup G₀}
    [P₀.FiniteIndex] [IsMulTorsionFree P₀] {Γ : Subgroup G} (hΓ : Γ.Commensurable f.range) :
    ∃ Δ : Subgroup G, Δ ≤ Γ ∧ Δ.Commensurable f.range ∧
      (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧ IsMulTorsionFree Δ := by
  have hP : (P₀.map f).Commensurable f.range := by
    rw [MonoidHom.range_eq_map, Subgroup.Commensurable.map_injective_iff hf]
    exact Subgroup.Commensurable.top_right_iff.mpr inferInstance
  let eP := (P₀.equivMapOfInjective f hf).symm
  have : IsMulTorsionFree (P₀.map f) := eP.injective.isMulTorsionFree eP.toMonoidHom
  have : (Γ ⊓ P₀.map f).IsFiniteRelIndex Γ := ((hΓ.inf_left hP).trans hΓ.symm).1
  have : ((Γ ⊓ P₀.map f).subgroupOf Γ).FiniteIndex :=
    Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
  let K := (Γ ⊓ P₀.map f).subgroupOf Γ; let Δ : Subgroup G := K.normalCore.map Γ.subtype
  have hΔP : Δ ≤ P₀.map f := fun _ ⟨y, hy, hxy⟩ ↦
    hxy ▸ (Subgroup.mem_subgroupOf.mp (K.normalCore_le hy)).2
  have hΔΓ : Δ ≤ Γ := fun _ ⟨y, _, hxy⟩ ↦ hxy ▸ y.property
  have hsub : Δ.subgroupOf Γ = K.normalCore := Subgroup.ext fun y ↦
    ⟨fun ⟨z, hz, hzy⟩ ↦ Γ.subtype_injective hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hfin : (Δ.subgroupOf Γ).FiniteIndex := hsub ▸ inferInstance
  have : Δ.IsFiniteRelIndex Γ := ⟨hfin.index_ne_zero⟩
  exact ⟨Δ, hΔΓ, (commensurable_of_le_of_isFiniteRelIndex hΔΓ).trans hΓ, hsub ▸ inferInstance,
    hfin, (Subgroup.inclusion_injective hΔP).isMulTorsionFree (Subgroup.inclusion hΔP)⟩

private lemma map_conj_smul {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G)
    (K : Subgroup G) : (MulAut.conj g • K).map f = MulAut.conj (f g) • (K.map f) := by
  change (K.map (MulAut.conj g).toMonoidHom).map f = (K.map f).map (MulAut.conj (f g)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]; congr 1; ext y; simp

/-! ### Arithmetic subgroups and Borel's rational commensurator theorem -/

namespace Matrix
local notation "SL" => SpecialLinearGroup

namespace SpecialLinearGroup
section IntIndex
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
private lemma toGL_comp_map_intCast :
    (toGL (n := ι) (R := R)).comp (map (Int.castRingHom R)) = mapGL R := by
  ext1 g; apply Units.ext
  change ((map (Int.castRingHom R) g : SL ι R) : Matrix ι ι R) =
    ((mapGL R g : GL ι R) : Matrix ι ι R)
  rw [coe_mapGL_int, map_apply_coe, Int.coe_castRingHom]

/-- `(toGL : SL(ι, ℤ) →* GL(ι, ℤ)).range` has index at most `2` in `GL(ι, ℤ)`. -/
theorem index_range_toGL_int_le_two : (toGL (n := ι) (R := ℤ)).range.index ≤ 2 := by
  rw [range_toGL_eq_ker_det, Subgroup.index_ker]
  have hcard : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact hcard ▸ Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)

/-- The image of `SL(ι, ℤ)` in `GL(ι, ℤ)` has finite index. -/
instance instFiniteIndexRangeToGLInt : (toGL (n := ι) (R := ℤ)).range.FiniteIndex :=
  range_toGL_eq_ker_det (n := ι) (R := ℤ) ▸ Subgroup.finiteIndex_ker _

/-- Over a characteristic-zero commutative ring `R`, `mapGL R : SL(ι, ℤ) →* GL(ι, R)` injects. -/
theorem mapGL_int_injective [CharZero R] : Function.Injective (mapGL R : SL ι ℤ →* GL ι R) :=
  toGL_comp_map_intCast (ι := ι) (R := R) ▸ toGL_injective.comp map_intCast_injective
end IntIndex
end SpecialLinearGroup

namespace GeneralLinearGroup
/-- A subgroup `Γ ≤ GL(ι, R)` is arithmetic if it is commensurable with the image of `GL(ι, ℤ)`. -/
class IsArithmeticSubgroup {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (Γ : Subgroup (GL ι R)) : Prop where
  /-- `Γ` is commensurable with `(map (Int.castRingHom R)).range` in `GL(ι, R)`. -/
  is_commensurable : Γ.Commensurable (map (Int.castRingHom R)).range
section CommRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
/-- Over a characteristic-zero commutative ring `R`, `GL(ι, ℤ) →* GL(ι, R)` is injective. -/
theorem map_intCast_injective [CharZero R] :
    Function.Injective (map (Int.castRingHom R) : GL ι ℤ →* GL ι R) :=
  map_injective Int.cast_injective

/-- Propositional equality unfolding `IsArithmeticSubgroup` in `GL(ι, R)`. -/
theorem isArithmeticSubgroup_def (Γ : Subgroup (GL ι R)) :
    IsArithmeticSubgroup Γ = Γ.Commensurable (map (Int.castRingHom R)).range :=
  propext ⟨fun h ↦ h.is_commensurable, fun h ↦ ⟨h⟩⟩

/-- A subgroup `Γ ≤ GL(ι, R)` is arithmetic iff it is commensurable with the image of
`GL(ι, ℤ)`. -/
@[simp, grind =] theorem isArithmeticSubgroup_iff {Γ : Subgroup (GL ι R)} :
    IsArithmeticSubgroup Γ ↔ Γ.Commensurable (map (Int.castRingHom R)).range :=
  ⟨fun h ↦ h.is_commensurable, fun h ↦ ⟨h⟩⟩

/-- `(map (Int.castRingHom R)).range` is an arithmetic subgroup of `GL(ι, R)`. -/
instance instIsArithmeticSubgroupRangeMapIntCast :
    IsArithmeticSubgroup (map (Int.castRingHom R) : GL ι ℤ →* GL ι R).range := ⟨.refl _⟩

/-- The images of `GL(ι, ℤ)` and `SL(ι, ℤ)` in `GL(ι, R)` are commensurable. -/
theorem commensurable_range_map_intCast_range_mapGL :
    (map (Int.castRingHom R) : GL ι ℤ →* GL ι R).range.Commensurable
      (SpecialLinearGroup.mapGL R : SL ι ℤ →* GL ι R).range := by
  have hmap := (Subgroup.Commensurable.top_left_iff.mpr
    (SpecialLinearGroup.instFiniteIndexRangeToGLInt (ι := ι))).map (map (Int.castRingHom R))
  have hcomp : (map (Int.castRingHom R)).comp (SpecialLinearGroup.toGL (n := ι) (R := ℤ)) =
      SpecialLinearGroup.mapGL R := by
    rw [← SpecialLinearGroup.toGL_comp_map_intCast]
    exact MonoidHom.ext fun g ↦ (SpecialLinearGroup.toGL_map (Int.castRingHom R) g).symm
  rwa [← MonoidHom.range_eq_map, ← MonoidHom.range_comp, hcomp] at hmap

/-- `Γ ≤ GL(ι, R)` is arithmetic iff it is commensurable with the image of `SL(ι, ℤ)`. -/
theorem isArithmeticSubgroup_iff_commensurable_mapGL {Γ : Subgroup (GL ι R)} :
    IsArithmeticSubgroup Γ ↔
      Γ.Commensurable (SpecialLinearGroup.mapGL R : SL ι ℤ →* GL ι R).range :=
  ⟨fun h ↦ h.is_commensurable.trans commensurable_range_map_intCast_range_mapGL,
    fun h ↦ ⟨h.trans commensurable_range_map_intCast_range_mapGL.symm⟩⟩

/-- The image of `SL(ι, ℤ)` in `GL(ι, R)` is an arithmetic subgroup of `GL(ι, R)`. -/
instance instIsArithmeticSubgroupRangeMapGLInt :
    IsArithmeticSubgroup (SpecialLinearGroup.mapGL R : SL ι ℤ →* GL ι R).range :=
  isArithmeticSubgroup_iff_commensurable_mapGL.mpr (.refl _)

/-- Arithmeticity in `GL(ι, R)` transfers along commensurability. -/
theorem IsArithmeticSubgroup.of_commensurable {Γ Δ : Subgroup (GL ι R)} (h : Γ.Commensurable Δ)
    [IsArithmeticSubgroup Δ] : IsArithmeticSubgroup Γ := ⟨h.trans is_commensurable⟩

/-- Commensurable subgroups of `GL(ι, R)` have equivalent `IsArithmeticSubgroup` predicates. -/
theorem isArithmeticSubgroup_congr {Γ Δ : Subgroup (GL ι R)} (h : Γ.Commensurable Δ) :
    IsArithmeticSubgroup Γ ↔ IsArithmeticSubgroup Δ :=
  ⟨fun _ ↦ .of_commensurable h.symm, fun _ ↦ .of_commensurable h⟩

/-- The intersection of two arithmetic subgroups of `GL(ι, R)` is arithmetic. -/
instance instIsArithmeticSubgroupInf (Γ Δ : Subgroup (GL ι R)) [IsArithmeticSubgroup Γ]
    [IsArithmeticSubgroup Δ] : IsArithmeticSubgroup (Γ ⊓ Δ) :=
  ⟨IsArithmeticSubgroup.is_commensurable.inf_left IsArithmeticSubgroup.is_commensurable⟩

/-- For `Γ ≤ Δ` of finite relative index in `GL(ι, R)`, `Γ` is arithmetic iff `Δ` is. -/
theorem isArithmeticSubgroup_iff_of_isFiniteRelIndex {Γ Δ : Subgroup (GL ι R)} (hΓΔ : Γ ≤ Δ)
    [Γ.IsFiniteRelIndex Δ] : IsArithmeticSubgroup Γ ↔ IsArithmeticSubgroup Δ :=
  isArithmeticSubgroup_congr (commensurable_of_le_of_isFiniteRelIndex hΓΔ)

/-- Over `CharZero R`, `Λ.map (map (Int.castRingHom R))` is arithmetic iff `Λ.FiniteIndex`. -/
theorem isArithmeticSubgroup_map_intCast_iff [CharZero R] {Λ : Subgroup (GL ι ℤ)} :
    IsArithmeticSubgroup (Λ.map (map (Int.castRingHom R))) ↔ Λ.FiniteIndex := by
  rw [isArithmeticSubgroup_iff, MonoidHom.range_eq_map,
    Subgroup.Commensurable.map_injective_iff map_intCast_injective,
    Subgroup.Commensurable.top_right_iff]

/-- Images of finite-index subgroups of `GL(ι, ℤ)` are arithmetic in `GL(ι, R)`. -/
instance instIsArithmeticSubgroupMapIntCast [CharZero R] (Λ : Subgroup (GL ι ℤ)) [Λ.FiniteIndex] :
    IsArithmeticSubgroup (Λ.map (map (Int.castRingHom R))) :=
  isArithmeticSubgroup_map_intCast_iff.mpr ‹_›

/-- Images of congruence subgroups of `GL(ι, ℤ)` are arithmetic in `GL(ι, R)`. -/
theorem IsCongruenceSubgroup.isArithmeticSubgroup_map_intCast [CharZero R] {Λ : Subgroup (GL ι ℤ)}
    (hΛ : IsCongruenceSubgroup Λ) : IsArithmeticSubgroup (Λ.map (map (Int.castRingHom R))) :=
  let _ := hΛ.finiteIndex; inferInstance

/-- `Γ.detOnePart` of an arithmetic subgroup `Γ ≤ GL(ι, R)` is arithmetic. -/
instance instIsArithmeticSubgroupDetOnePart (Γ : Subgroup (GL ι R)) [IsArithmeticSubgroup Γ] :
    IsArithmeticSubgroup Γ.detOnePart := by
  let S₀ := (SpecialLinearGroup.mapGL R : SL ι ℤ →* GL ι R).range
  have hΓS₀ : Γ.Commensurable S₀ := isArithmeticSubgroup_iff_commensurable_mapGL.mp ‹_›
  have hL_le : Γ ⊓ S₀ ≤ Γ.detOnePart := fun _ ⟨hg, σ, hσ⟩ ↦
    Subgroup.mem_detOnePart.mpr ⟨hg, hσ ▸ SpecialLinearGroup.det_mapGL σ⟩
  have : (Γ ⊓ S₀).IsFiniteRelIndex Γ := ⟨Subgroup.inf_relIndex_left Γ S₀ ▸ hΓS₀.2.relIndex_ne_zero⟩
  have : (Γ ⊓ S₀).IsFiniteRelIndex Γ.detOnePart :=
    Subgroup.isFiniteRelIndex_of_le_right _ Γ.detOnePart_le
  exact isArithmeticSubgroup_iff_commensurable_mapGL.mpr
    ((commensurable_of_le_of_isFiniteRelIndex hL_le).symm.trans (hΓS₀.inf_left (.refl S₀)))

/-- Over `CharZero R`, arithmetic `Γ ≤ GL(ι, R)` contains a normal cofinite torsion-free `Δ`. -/
theorem exists_normal_finiteIndex_isMulTorsionFree_of_isArithmeticSubgroup [CharZero R]
    (Γ : Subgroup (GL ι R)) [IsArithmeticSubgroup Γ] : ∃ Δ ≤ Γ, IsArithmeticSubgroup Δ ∧
      (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧ IsMulTorsionFree Δ :=
  let _ := isMulTorsionFree_principalCongruenceSubgroupZMod (ι := ι) (le_refl 3)
  let ⟨Δ, hΔΓ, hΔc, hn, hf, htf⟩ := exists_normal_finiteIndex_isMulTorsionFree_of_commensurable
    map_intCast_injective (P₀ := principalCongruenceSubgroupZMod ι 3)
    (IsArithmeticSubgroup.is_commensurable (Γ := Γ))
  ⟨Δ, hΔΓ, ⟨hΔc⟩, hn, hf, htf⟩
end CommRing

/-- On `GL(Fin 2, ℝ)`, `IsArithmeticSubgroup` agrees with Mathlib's `Subgroup.IsArithmetic`. -/
theorem isArithmeticSubgroup_fin_two_real_iff {Γ : Subgroup (GL (Fin 2) ℝ)} :
    IsArithmeticSubgroup Γ ↔ Γ.IsArithmetic :=
  isArithmeticSubgroup_iff_commensurable_mapGL.trans (Subgroup.isArithmetic_iff (𝒢 := Γ)).symm

/-- Every arithmetic subgroup of `GL(ι, ℝ)` is discrete. -/
instance instDiscreteTopologyOfIsArithmeticSubgroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Subgroup (GL ι ℝ)) [IsArithmeticSubgroup Γ] : DiscreteTopology Γ :=
  (isArithmeticSubgroup_iff_commensurable_mapGL.mp ‹_›).discreteTopology_iff.mpr inferInstance

/-- Over any characteristic-zero commutative ring `R`, `⊥ ≤ GL(Fin 2, R)` is not arithmetic. -/
theorem not_isArithmeticSubgroup_bot_fin_two {R : Type*} [CommRing R] [CharZero R] :
    ¬ IsArithmeticSubgroup (⊥ : Subgroup (GL (Fin 2) R)) := by
  rw [isArithmeticSubgroup_iff_commensurable_mapGL, Subgroup.Commensurable.bot_left_iff]; intro _
  let u : ℕ → (SpecialLinearGroup.mapGL R : SL (Fin 2) ℤ →* GL (Fin 2) R).range := fun n ↦
    ⟨SpecialLinearGroup.mapGL R
      (SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (n : ℤ)), ⟨_, rfl⟩⟩
  have hu : Function.Injective u := fun m n hmn ↦ Int.ofNat.inj (by
    have hsub := SpecialLinearGroup.mapGL_int_injective (congrArg Subtype.val hmn)
    simpa [SpecialLinearGroup.transvection_coe] using
      congrArg (fun x : SL (Fin 2) ℤ ↦ (x : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hsub)
  have : Finite ℕ := Finite.of_injective u hu; exact not_finite ℕ

section ScalarAndBorel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- `(Units.map (algebraMap R (Matrix ι ι R)).toMonoidHom).range` equals `(scalar ι).range`. -/
theorem range_units_map_algebraMap_eq_range_scalar {R : Type*} [CommRing R] :
    (Units.map (algebraMap R (Matrix ι ι R)).toMonoidHom).range = (scalar ι).range := by
  have heq : (algebraMap R (Matrix ι ι R)).toMonoidHom = (Matrix.scalar ι).toMonoidHom := by
    ext r i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Pi.algebraMap_def]
  rw [heq]; rfl

private lemma exists_nat_ne_zero_rat_matrix_eq (A : Matrix ι ι ℚ) :
    ∃ (D : ℕ) (P : Matrix ι ι ℤ), D ≠ 0 ∧ (Int.castRingHom ℚ).mapMatrix P = (D : ℚ) • A := by
  set D : ℕ := ∏ p : ι × ι, (A p.1 p.2).den with hD
  have hmem : ∀ i j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * A i j := fun i j ↦ by
    obtain ⟨k, hk⟩ : (A i j).den ∣ D := hD ▸
      Finset.dvd_prod_of_mem (fun p : ι × ι ↦ (A p.1 p.2).den) (mem_univ (i, j))
    refine ⟨(k : ℤ) * (A i j).num, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul, mul_comm ((A i j).den : ℚ), mul_assoc,
      mul_comm _ (A i j), Rat.mul_den_eq_num]
  choose P hP using hmem
  refine ⟨D, Matrix.of P, (Finset.prod_pos fun p _ ↦ (A p.1 p.2).den_pos).ne', ?_⟩
  exact Matrix.ext fun i j ↦ by simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, Int.coe_castRingHom, Matrix.smul_apply, smul_eq_mul, hP i j]

private lemma mem_commensurator_range_mapGL_rat (q₀ : GL ι ℚ) :
    q₀ ∈ Subgroup.Commensurable.commensurator
      (SpecialLinearGroup.mapGL ℚ : SL ι ℤ →* GL ι ℚ).range := by
  let S₀ := (SpecialLinearGroup.mapGL ℚ : SL ι ℤ →* GL ι ℚ).range
  have aux : ∀ r : GL ι ℚ, S₀.IsFiniteRelIndex (MulAut.conj r • S₀) := fun r ↦ by
    obtain ⟨D₁, P₁, hD₁, hP₁⟩ := exists_nat_ne_zero_rat_matrix_eq (r : Matrix ι ι ℚ)
    obtain ⟨D₂, P₂, hD₂, hP₂⟩ := exists_nat_ne_zero_rat_matrix_eq (↑r⁻¹ : Matrix ι ι ℚ)
    have : NeZero (D₁ * D₂) := ⟨Nat.mul_ne_zero hD₁ hD₂⟩
    have hle : MulAut.conj r • ((SpecialLinearGroup.principalCongruenceSubgroupZMod ι (D₁ * D₂)).map
        (SpecialLinearGroup.mapGL ℚ)) ≤ S₀ := fun x hx ↦ by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply] at hx; obtain ⟨h₀, hh₀, hmap⟩ := Subgroup.mem_map.mp hx
      have hx_eq : x = r * SpecialLinearGroup.mapGL ℚ h₀ * r⁻¹ := by rw [hmap]; group
      let B : Matrix ι ι ℤ := fun i j ↦
        ((h₀ : Matrix ι ι ℤ) i j - (1 : Matrix ι ι ℤ) i j) / ((D₁ * D₂ : ℕ) : ℤ)
      let M : Matrix ι ι ℤ := 1 + P₁ * B * P₂
      have hM_map : (Int.castRingHom ℚ).mapMatrix M = (x : Matrix ι ι ℚ) := by
        have hh₀' : ((SpecialLinearGroup.mapGL ℚ h₀ : GL ι ℚ) : Matrix ι ι ℚ) =
            1 + ((D₁ : ℚ) * (D₂ : ℚ)) • (Int.castRingHom ℚ).mapMatrix B := Matrix.ext fun i j ↦ by
          have hij_int : (h₀ : Matrix ι ι ℤ) i j =
              (1 : Matrix ι ι ℤ) i j + ((D₁ * D₂ : ℕ) : ℤ) * B i j := by
            linarith [Int.mul_ediv_cancel'
              (SpecialLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd.mp hh₀ i j)]
          rw [SpecialLinearGroup.coe_mapGL_int, Matrix.map_apply, hij_int]
          by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
        rw [map_add, map_one, map_mul, map_mul, hP₁, hP₂, hx_eq, coe_mul, coe_mul, hh₀',
          Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Units.mul_inv]; congr 1; ext i j
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; ring
      let σ : SL ι ℤ := ⟨M, Int.cast_injective (α := ℚ) (by
        change (Int.castRingHom ℚ) M.det = 1; rw [(Int.castRingHom ℚ).map_det M, hM_map]
        simpa [SpecialLinearGroup.det_mapGL] using congrArg (Units.val ∘ det) hx_eq)⟩
      refine ⟨σ, ext fun i j ↦ ?_⟩; rw [SpecialLinearGroup.coe_mapGL_int, Matrix.map_apply]
      simpa [σ, RingHom.mapMatrix_apply] using congrArg (fun N : Matrix ι ι ℚ ↦ N i j) hM_map
    have hHS₀ : ((SpecialLinearGroup.principalCongruenceSubgroupZMod ι (D₁ * D₂)).map
        (SpecialLinearGroup.mapGL ℚ)).Commensurable S₀ := by
      simpa only [S₀, MonoidHom.range_eq_map] using
        (Subgroup.Commensurable.top_right_iff.mpr inferInstance).map (SpecialLinearGroup.mapGL ℚ)
    have := (hHS₀.smul (MulAut.conj r)).1
    exact Subgroup.isFiniteRelIndex_of_le_left (MulAut.conj r • S₀) hle
  rw [Subgroup.Commensurable.commensurator_mem_iff]
  have hm := (aux q₀⁻¹).map (MulAut.conj q₀).toMonoidHom
  change (MulAut.conj q₀ • S₀).IsFiniteRelIndex (MulAut.conj q₀ • (MulAut.conj q₀⁻¹ • S₀)) at hm
  rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at hm; exact ⟨hm, aux q₀⟩

private lemma mul_single_mul_apply {K : Type*} [CommRing K] (A B : Matrix ι ι K) (a b p r : ι) :
    (A * Matrix.single a b (1 : K) * B) p r = A p a * B b r := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b (fun x _ hxb ↦ by simp [hxb]) (by simp)]; simp
section BorelField
variable {K : Type*} [Field K] [CharZero K]
private lemma offDiag_conj_single_mem_rat {g : GL ι K}
    (hg : g ∈ Subgroup.Commensurable.commensurator
      (SpecialLinearGroup.mapGL K : SL ι ℤ →* GL ι K).range) {a b : ι} (hab : a ≠ b) (p r : ι) :
    ((g : Matrix ι ι K) * Matrix.single a b (1 : K) * (↑g⁻¹ : Matrix ι ι K)) p r ∈
      (Rat.castHom K).range := by
  let S := (SpecialLinearGroup.mapGL K : SL ι ℤ →* GL ι K).range
  have : ((MulAut.conj g⁻¹ • S).subgroupOf S).FiniteIndex :=
    let _ := ((Subgroup.Commensurable.commensurator_mem_iff S g⁻¹).mp (inv_mem hg)).1
    Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
  have : Finite (S ⧸ (MulAut.conj g⁻¹ • S).subgroupOf S) := Subgroup.finite_quotient_of_finiteIndex
  let τ : ℕ → S := fun n ↦
    ⟨SpecialLinearGroup.mapGL K (SpecialLinearGroup.transvection hab (n : ℤ)), ⟨_, rfl⟩⟩
  obtain ⟨n₁, n₂, hne, hquot⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (QuotientGroup.mk (τ n) : S ⧸ (MulAut.conj g⁻¹ • S).subgroupOf S))
  have hmem := QuotientGroup.eq.mp hquot
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    MulAut.smul_def, MulAut.conj_apply] at hmem
  obtain ⟨s, hs⟩ := hmem; let m : ℤ := -(n₁ : ℤ) + (n₂ : ℤ)
  have hm0 : (m : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hτ : (((τ n₁)⁻¹ * τ n₂ : S) : GL ι K) =
      SpecialLinearGroup.mapGL K (SpecialLinearGroup.transvection hab m) := by
    change (SpecialLinearGroup.mapGL K _)⁻¹ * SpecialLinearGroup.mapGL K _ = _
    rw [← map_inv, ← map_mul, SpecialLinearGroup.transvection_inv,
      ← SpecialLinearGroup.transvection_add]
  have htm : ((SpecialLinearGroup.mapGL K (SpecialLinearGroup.transvection hab m) : GL ι K) :
      Matrix ι ι K) = 1 + (m : K) • Matrix.single a b (1 : K) := Matrix.ext fun i j ↦ by
    rw [SpecialLinearGroup.coe_mapGL_int, Matrix.map_apply, SpecialLinearGroup.transvection_coe]
    by_cases hij : i = j <;> simp [hij, Matrix.single_apply]
  have hentry := congrArg (fun x : GL ι K ↦ (x : Matrix ι ι K) p r) (hτ ▸ hs)
  rw [SpecialLinearGroup.coe_mapGL_int, Matrix.map_apply, coe_mul, coe_mul, htm, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_mul, Units.mul_inv, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  have h1 : (1 : Matrix ι ι K) p r = (((1 : Matrix ι ι ℤ) p r : ℤ) : K) := by
    by_cases hpr : p = r <;> simp [hpr, Matrix.one_apply]
  refine ⟨((((s : Matrix ι ι ℤ) p r - (1 : Matrix ι ι ℤ) p r : ℤ) : ℚ) / (m : ℚ)), ?_⟩
  rw [map_div₀, map_intCast, map_intCast, Int.cast_sub, ← h1, ← eq_sub_of_add_eq' hentry.symm,
    mul_div_cancel_left₀ _ hm0]

private lemma mem_scalar_mul_rat_of_mem_commensurator {g : GL ι K}
    (hg : g ∈ Subgroup.Commensurable.commensurator
      (SpecialLinearGroup.mapGL K : SL ι ℤ →* GL ι K).range) :
    ∃ (u : Kˣ) (q : GL ι ℚ), scalar ι u * map (Rat.castHom K) q = g := by
  by_cases hsub : Subsingleton ι
  · rcases isEmpty_or_nonempty ι with hempty | ⟨⟨i₀⟩⟩
    · exact ⟨1, 1, ext fun i _ ↦ hempty.elim i⟩
    · have hu0 : (g : Matrix ι ι K) i₀ i₀ ≠ 0 :=
        Matrix.det_eq_elem_of_subsingleton (g : Matrix ι ι K) i₀ ▸ g.det_ne_zero
      refine ⟨Units.mk0 ((g : Matrix ι ι K) i₀ i₀) hu0, 1, ext fun i j ↦ ?_⟩
      rw [hsub.elim i i₀, hsub.elim j i₀]; simp [Matrix.scalar_apply]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hall : ∀ a b p r : ι,
        (g : Matrix ι ι K) p a * (↑g⁻¹ : Matrix ι ι K) b r ∈ (Rat.castHom K).range := by
      intro a b p r; rw [← mul_single_mul_apply]; by_cases hab : a = b
      · subst hab; obtain ⟨c, hca⟩ := exists_ne a
        have h11 : Matrix.single a a (1 : K) =
            Matrix.single a c (1 : K) * Matrix.single c a (1 : K) := by simp
        have hsq : (g : Matrix ι ι K) * Matrix.single a a (1 : K) * (↑g⁻¹ : Matrix ι ι K) =
            ((g : Matrix ι ι K) * Matrix.single a c (1 : K) * (↑g⁻¹ : Matrix ι ι K)) *
              ((g : Matrix ι ι K) * Matrix.single c a (1 : K) * (↑g⁻¹ : Matrix ι ι K)) := by
          rw [h11]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (↑g⁻¹ : Matrix ι ι K) (g : Matrix ι ι K), Units.inv_mul,
            Matrix.one_mul]
        rw [hsq, Matrix.mul_apply]; exact Subring.sum_mem _ fun k _ ↦ Subring.mul_mem _
          (offDiag_conj_single_mem_rat hg hca.symm p k) (offDiag_conj_single_mem_rat hg hca k r)
      · exact offDiag_conj_single_mem_rat hg hab p r
    have _ : Nonempty ι := hsub.to_nonempty
    obtain ⟨b₀, r₀, hμ₀⟩ : ∃ b₀ r₀ : ι, (↑g⁻¹ : Matrix ι ι K) b₀ r₀ ≠ 0 := by
      by_contra! hall0; have h0 : (↑g⁻¹ : Matrix ι ι K) = 0 := Matrix.ext hall0
      exact (g⁻¹ : GL ι K).det_ne_zero (h0 ▸ Matrix.det_zero)
    let u : Kˣ := Units.mk0 ((↑g⁻¹ : Matrix ι ι K) b₀ r₀)⁻¹ (inv_ne_zero hμ₀)
    choose Q hQ using fun p a : ι ↦
      (mul_comm ((↑g⁻¹ : Matrix ι ι K) b₀ r₀) ((g : Matrix ι ι K) p a)) ▸ hall a b₀ p r₀
    have huinv : ((u⁻¹ : Kˣ) : K) = (↑g⁻¹ : Matrix ι ι K) b₀ r₀ := by simp [u]
    have hQ_map : (Matrix.of Q).map (Rat.castHom K) =
        ((scalar ι u⁻¹ * g : GL ι K) : Matrix ι ι K) := Matrix.ext fun p a ↦ by
      rw [Matrix.map_apply, Matrix.of_apply, hQ p a, coe_mul, coe_scalar, huinv,
        Matrix.scalar_apply, Matrix.diagonal_mul]
    have hQdet : (Matrix.of Q).det ≠ 0 := fun h0 ↦ (scalar ι u⁻¹ * g).det_ne_zero (by
      rw [← hQ_map]; simpa only [RingHom.mapMatrix_apply, h0, map_zero] using
        ((Rat.castHom K).map_det (Matrix.of Q)).symm)
    have hq_eq : map (Rat.castHom K) (mkOfDetNeZero (Matrix.of Q) hQdet) = scalar ι u⁻¹ * g :=
      ext fun p a ↦ congrArg (fun M : Matrix ι ι K ↦ M p a) hQ_map
    exact ⟨u, mkOfDetNeZero (Matrix.of Q) hQdet, by
      rw [hq_eq, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]⟩

/-- Over a characteristic-zero field `K`, `g ∈ commensurator Γ` iff `g ∈ Kˣ · GL(ι, ℚ)`. -/
theorem mem_commensurator_iff_of_isArithmeticSubgroup {Γ : Subgroup (GL ι K)}
    [IsArithmeticSubgroup Γ] {g : GL ι K} : g ∈ Subgroup.Commensurable.commensurator Γ ↔
      ∃ (u : Kˣ) (q : GL ι ℚ), scalar ι u * map (Rat.castHom K) q = g := by
  let S := (SpecialLinearGroup.mapGL K : SL ι ℤ →* GL ι K).range
  rw [Subgroup.Commensurable.eq (isArithmeticSubgroup_iff_commensurable_mapGL.mp ‹_›)]
  refine ⟨mem_scalar_mul_rat_of_mem_commensurator, fun ⟨u, q₀, h⟩ ↦ h ▸ mul_mem ?_ ?_⟩
  · rw [Subgroup.Commensurable.commensurator_mem_iff]
    have hfix : MulAut.conj (scalar ι u) • S = S := Subgroup.ext fun x ↦ by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, ← map_inv, scalar_commute, mul_inv_cancel_right]
    exact hfix ▸ .refl S
  · rw [Subgroup.Commensurable.commensurator_mem_iff]
    let S₀ := (SpecialLinearGroup.mapGL ℚ : SL ι ℤ →* GL ι ℚ).range
    have hmap := ((Subgroup.Commensurable.commensurator_mem_iff S₀ q₀).mp
      (mem_commensurator_range_mapGL_rat q₀)).map (map (Rat.castHom K))
    have hS : S₀.map (map (Rat.castHom K)) = S := by
      rw [← MonoidHom.range_comp]; congr 1; ext σ i j
      change (Rat.castHom K) (((SpecialLinearGroup.mapGL ℚ σ : GL ι ℚ) : Matrix ι ι ℚ) i j) =
        ((SpecialLinearGroup.mapGL K σ : GL ι K) : Matrix ι ι K) i j
      rw [SpecialLinearGroup.coe_mapGL_int, SpecialLinearGroup.coe_mapGL_int, Matrix.map_apply,
        Matrix.map_apply, map_intCast]
    rwa [map_conj_smul, hS] at hmap

/-- **Borel's rational commensurator theorem**: `commensurator Γ` equals scalars `⊔ GL(ι, ℚ)`. -/
theorem commensurator_eq_of_isArithmeticSubgroup (Γ : Subgroup (GL ι K)) [IsArithmeticSubgroup Γ] :
    Subgroup.Commensurable.commensurator Γ =
      (Units.map (algebraMap K (Matrix ι ι K)).toMonoidHom).range ⊔
        (map (Rat.castHom K)).range := by
  rw [range_units_map_algebraMap_eq_range_scalar]; refine le_antisymm (fun g hg ↦ ?_) (sup_le ?_ ?_)
  · obtain ⟨u, q, rfl⟩ := mem_commensurator_iff_of_isArithmeticSubgroup.mp hg
    exact mul_mem (Subgroup.mem_sup_left ⟨u, rfl⟩) (Subgroup.mem_sup_right ⟨q, rfl⟩)
  · rintro _ ⟨u, rfl⟩; exact mem_commensurator_iff_of_isArithmeticSubgroup.mpr ⟨u, 1, by simp⟩
  · rintro _ ⟨q, rfl⟩; exact mem_commensurator_iff_of_isArithmeticSubgroup.mpr ⟨1, q, by simp⟩

/-- **Borel's commensurator theorem** (set product): `commensurator Γ = Kˣ I_ι · GL(ι, ℚ)`. -/
theorem coe_commensurator_eq_mul_of_isArithmeticSubgroup (Γ : Subgroup (GL ι K))
    [IsArithmeticSubgroup Γ] : (Subgroup.Commensurable.commensurator Γ : Set (GL ι K)) =
      ((Units.map (algebraMap K (Matrix ι ι K)).toMonoidHom).range : Set (GL ι K)) *
        ((map (Rat.castHom K) : GL ι ℚ →* GL ι K).range : Set (GL ι K)) := by
  rw [range_units_map_algebraMap_eq_range_scalar]; ext g
  simp only [SetLike.mem_coe, mem_commensurator_iff_of_isArithmeticSubgroup, Set.mem_mul,
    MonoidHom.mem_range]
  exact ⟨fun ⟨u, q, h⟩ ↦ ⟨_, ⟨u, rfl⟩, _, ⟨q, rfl⟩, h⟩,
    fun ⟨_, ⟨u, rfl⟩, _, ⟨q, rfl⟩, h⟩ ↦ ⟨u, q, h⟩⟩
end BorelField

/-- Over `ℚ`, the commensurator in `GL(ι, ℚ)` of every arithmetic subgroup `Γ` equals `⊤`. -/
theorem commensurator_eq_top_rat (Γ : Subgroup (GL ι ℚ)) [IsArithmeticSubgroup Γ] :
    Subgroup.Commensurable.commensurator Γ = ⊤ := by
  have hid : (map (Rat.castHom ℚ) : GL ι ℚ →* GL ι ℚ).range = ⊤ := by
    rw [Subsingleton.elim (Rat.castHom ℚ) (RingHom.id ℚ), map_id]
    exact MonoidHom.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  rw [commensurator_eq_of_isArithmeticSubgroup Γ, hid, sup_top_eq]

/-- The commensurator of `GL(ι, ℤ)` in `GL(ι, ℚ)` is `⊤`. -/
theorem commensurator_range_map_intCast_rat :
    Subgroup.Commensurable.commensurator (map (Int.castRingHom ℚ) : GL ι ℤ →* GL ι ℚ).range = ⊤ :=
  commensurator_eq_top_rat _

/-- `GL(ι, ℚ)` is dense in `GL(ι, ℝ)`. -/
theorem dense_range_map_ratCast_real :
    Dense ((map (Rat.castHom ℝ) : GL ι ℚ →* GL ι ℝ).range : Set (GL ι ℝ)) := by
  rw [dense_iff_inter_open]; intro U hU ⟨u, hu⟩
  obtain ⟨t, ht, t', ht', hsub⟩ := Units.mem_nhds_iff.mp (hU.mem_nhds hu)
  let ψ : Matrix ι ι ℝ → Matrix ι ι ℝ := fun A ↦ A.det⁻¹ • A.adjugate
  have hψu : ψ (u : Matrix ι ι ℝ) = (↑u⁻¹ : Matrix ι ι ℝ) := by
    rw [coe_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have hcont_ψ : ContinuousAt ψ (u : Matrix ι ι ℝ) :=
    (continuous_id.matrix_det.continuousAt.inv₀ u.det_ne_zero).smul
      continuous_id.matrix_adjugate.continuousAt
  have hV : t ∩ (ψ ⁻¹' t' ∩ {A : Matrix ι ι ℝ | A.det ≠ 0}) ∈ 𝓝 (u : Matrix ι ι ℝ) :=
    Filter.inter_mem ht (Filter.inter_mem (hcont_ψ (hψu ▸ ht'))
      ((isOpen_ne.preimage continuous_id.matrix_det).mem_nhds u.det_ne_zero))
  have hdense : DenseRange (fun Q : Matrix ι ι ℚ ↦ Q.map (Rat.castHom ℝ)) :=
    DenseRange.piMap (f := fun _ : ι ↦ Pi.map fun _ : ι ↦ (Rat.cast : ℚ → ℝ))
      fun _ ↦ DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  obtain ⟨Q, hQ⟩ := hdense.exists_mem_open isOpen_interior
    ⟨(u : Matrix ι ι ℝ), mem_interior_iff_mem_nhds.mpr hV⟩
  rcases interior_subset hQ with ⟨hQt, hQψ, hQdetR⟩; have hQdet : Q.det ≠ 0 := fun h0 ↦ hQdetR (by
    simpa only [RingHom.mapMatrix_apply, h0, map_zero] using ((Rat.castHom ℝ).map_det Q).symm)
  let v : GL ι ℝ := map (Rat.castHom ℝ) (mkOfDetNeZero Q hQdet)
  have hv_inv : (↑v⁻¹ : Matrix ι ι ℝ) = ψ (Q.map (Rat.castHom ℝ)) := by
    rw [coe_inv, show (v : Matrix ι ι ℝ) = Q.map (Rat.castHom ℝ) from rfl, Matrix.inv_def,
      Ring.inverse_eq_inv']
  exact ⟨v, hsub v hQt (hv_inv ▸ hQψ), ⟨mkOfDetNeZero Q hQdet, rfl⟩⟩

/-- Over `ℝ`, the commensurator of any arithmetic subgroup `Γ ≤ GL(ι, ℝ)` is dense in `GL(ι, ℝ)`. -/
theorem dense_commensurator_of_isArithmeticSubgroup (Γ : Subgroup (GL ι ℝ))
    [IsArithmeticSubgroup Γ] : Dense (Subgroup.Commensurable.commensurator Γ : Set (GL ι ℝ)) :=
  dense_range_map_ratCast_real.mono
    (commensurator_eq_of_isArithmeticSubgroup Γ ▸ SetLike.coe_subset_coe.mpr le_sup_right)

/-- The real diagonal matrix `diag(√2, 1, …, 1)` with `√2` in the `(i₀, i₀)` position. -/
@[expose] noncomputable def sqrtTwoDiag (i₀ : ι) : GL ι ℝ :=
  mkOfDetNeZero (Matrix.diagonal fun i ↦ if i = i₀ then √2 else 1) (by
    rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    split_ifs <;> simp [Real.sqrt_ne_zero'.mpr zero_lt_two])

/-- Matrix coercion of `sqrtTwoDiag i₀` as a diagonal matrix. -/
theorem sqrtTwoDiag_def (i₀ : ι) :
    (sqrtTwoDiag i₀ : Matrix ι ι ℝ) = Matrix.diagonal fun i ↦ if i = i₀ then √2 else 1 := rfl

/-- Entrywise formula for `sqrtTwoDiag i₀`. -/
@[simp, grind =] theorem sqrtTwoDiag_apply (i₀ i j : ι) :
    (sqrtTwoDiag i₀ : Matrix ι ι ℝ) i j = if i = j then (if i = i₀ then √2 else 1) else 0 := by
  rw [sqrtTwoDiag_def, Matrix.diagonal_apply]

/-- When `ι` is nontrivial, `sqrtTwoDiag i₁` does not belong to `commensurator Γ`. -/
theorem sqrtTwoDiag_notMem_commensurator [Nontrivial ι] {Γ : Subgroup (GL ι ℝ)}
    [IsArithmeticSubgroup Γ] (i₁ : ι) :
    sqrtTwoDiag i₁ ∉ Subgroup.Commensurable.commensurator Γ := by
  rw [mem_commensurator_iff_of_isArithmeticSubgroup]; rintro ⟨u, q, h⟩
  obtain ⟨i₂, hi₂⟩ := exists_ne i₁
  have hentry := fun i ↦ congrArg (fun x : GL ι ℝ ↦ (x : Matrix ι ι ℝ) i i) h
  have h2 : (u : ℝ) * (q i₂ i₂ : ℝ) = 1 := by simpa [Matrix.scalar_apply, hi₂] using hentry i₂
  have h1 : (u : ℝ) * (q i₁ i₁ : ℝ) = √2 := by simpa [Matrix.scalar_apply] using hentry i₁
  rw [eq_inv_of_mul_eq_one_left h2] at h1
  exact irrational_sqrt_two ⟨(q i₂ i₂)⁻¹ * q i₁ i₁, by push_cast; exact h1⟩

/-- When `ι` is nontrivial, `commensurator Γ ≠ ⊤` for every arithmetic subgroup `Γ ≤ GL(ι, ℝ)`. -/
theorem commensurator_ne_top_of_isArithmeticSubgroup [Nontrivial ι] (Γ : Subgroup (GL ι ℝ))
    [IsArithmeticSubgroup Γ] : Subgroup.Commensurable.commensurator Γ ≠ ⊤ := fun htop ↦
  let ⟨i₁⟩ := (inferInstance : Nonempty ι)
  sqrtTwoDiag_notMem_commensurator (Γ := Γ) i₁ (htop ▸ Subgroup.mem_top _)

/-- When `ι` is nontrivial, `commensurator Γ < ⊤` for every arithmetic subgroup `Γ ≤ GL(ι, ℝ)`. -/
theorem commensurator_lt_top_of_isArithmeticSubgroup [Nontrivial ι] (Γ : Subgroup (GL ι ℝ))
    [IsArithmeticSubgroup Γ] : Subgroup.Commensurable.commensurator Γ < ⊤ :=
  lt_top_iff_ne_top.mpr (commensurator_ne_top_of_isArithmeticSubgroup Γ)
end ScalarAndBorel
end GeneralLinearGroup

namespace SpecialLinearGroup
/-- A subgroup `Γ ≤ SL(ι, R)` is arithmetic if it is commensurable with the image of `SL(ι, ℤ)`. -/
class IsArithmeticSubgroup {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (Γ : Subgroup (SL ι R)) : Prop where
  /-- `Γ` is commensurable with `(map (Int.castRingHom R)).range` in `SL(ι, R)`. -/
  is_commensurable : Γ.Commensurable (map (Int.castRingHom R)).range

section CommRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
/-- Propositional equality unfolding `IsArithmeticSubgroup` in `SL(ι, R)`. -/
theorem isArithmeticSubgroup_def (Γ : Subgroup (SL ι R)) :
    IsArithmeticSubgroup Γ = Γ.Commensurable (map (Int.castRingHom R)).range :=
  propext ⟨fun h ↦ h.is_commensurable, fun h ↦ ⟨h⟩⟩

/-- A subgroup `Γ ≤ SL(ι, R)` is arithmetic iff it is commensurable with the image of
`SL(ι, ℤ)`. -/
@[simp, grind =] theorem isArithmeticSubgroup_iff {Γ : Subgroup (SL ι R)} :
    IsArithmeticSubgroup Γ ↔ Γ.Commensurable (map (Int.castRingHom R)).range :=
  ⟨fun h ↦ h.is_commensurable, fun h ↦ ⟨h⟩⟩

/-- `(map (Int.castRingHom R)).range` is an arithmetic subgroup of `SL(ι, R)`. -/
instance instIsArithmeticSubgroupRangeMapIntCast :
    IsArithmeticSubgroup (map (Int.castRingHom R) : SL ι ℤ →* SL ι R).range := ⟨.refl _⟩

/-- For `Γ ≤ SL(ι, R)`, `Γ.map toGL` is arithmetic in `GL(ι, R)` iff `Γ` is arithmetic. -/
theorem isArithmeticSubgroup_map_toGL_iff {Γ : Subgroup (SL ι R)} :
    GeneralLinearGroup.IsArithmeticSubgroup (Γ.map toGL) ↔ IsArithmeticSubgroup Γ := by
  rw [GeneralLinearGroup.isArithmeticSubgroup_iff_commensurable_mapGL, ← toGL_comp_map_intCast,
    MonoidHom.range_comp, Subgroup.Commensurable.map_injective_iff toGL_injective,
    isArithmeticSubgroup_iff]

/-- The image under `toGL` of an arithmetic subgroup of `SL(ι, R)` is arithmetic in `GL(ι, R)`. -/
instance instIsArithmeticSubgroupMapToGL (Γ : Subgroup (SL ι R)) [IsArithmeticSubgroup Γ] :
    GeneralLinearGroup.IsArithmeticSubgroup (Γ.map toGL) :=
  isArithmeticSubgroup_map_toGL_iff.mpr ‹_›

/-- Arithmeticity in `SL(ι, R)` transfers along commensurability. -/
theorem IsArithmeticSubgroup.of_commensurable {Γ Δ : Subgroup (SL ι R)} (h : Γ.Commensurable Δ)
    [IsArithmeticSubgroup Δ] : IsArithmeticSubgroup Γ := ⟨h.trans is_commensurable⟩

/-- Commensurable subgroups of `SL(ι, R)` have equivalent `IsArithmeticSubgroup` predicates. -/
theorem isArithmeticSubgroup_congr {Γ Δ : Subgroup (SL ι R)} (h : Γ.Commensurable Δ) :
    IsArithmeticSubgroup Γ ↔ IsArithmeticSubgroup Δ :=
  ⟨fun _ ↦ .of_commensurable h.symm, fun _ ↦ .of_commensurable h⟩

/-- The intersection of two arithmetic subgroups of `SL(ι, R)` is arithmetic. -/
instance instIsArithmeticSubgroupInf (Γ Δ : Subgroup (SL ι R)) [IsArithmeticSubgroup Γ]
    [IsArithmeticSubgroup Δ] : IsArithmeticSubgroup (Γ ⊓ Δ) :=
  ⟨IsArithmeticSubgroup.is_commensurable.inf_left IsArithmeticSubgroup.is_commensurable⟩

/-- For `Γ ≤ Δ` of finite relative index in `SL(ι, R)`, `Γ` is arithmetic iff `Δ` is. -/
theorem isArithmeticSubgroup_iff_of_isFiniteRelIndex {Γ Δ : Subgroup (SL ι R)} (hΓΔ : Γ ≤ Δ)
    [Γ.IsFiniteRelIndex Δ] : IsArithmeticSubgroup Γ ↔ IsArithmeticSubgroup Δ :=
  isArithmeticSubgroup_congr (commensurable_of_le_of_isFiniteRelIndex hΓΔ)

/-- Over `CharZero R`, `Λ.map (map (Int.castRingHom R))` is arithmetic iff `Λ.FiniteIndex`. -/
theorem isArithmeticSubgroup_map_intCast_iff [CharZero R] {Λ : Subgroup (SL ι ℤ)} :
    IsArithmeticSubgroup (Λ.map (map (Int.castRingHom R))) ↔ Λ.FiniteIndex := by
  rw [isArithmeticSubgroup_iff, MonoidHom.range_eq_map,
    Subgroup.Commensurable.map_injective_iff map_intCast_injective,
    Subgroup.Commensurable.top_right_iff]

/-- Images of finite-index subgroups of `SL(ι, ℤ)` are arithmetic in `SL(ι, R)`. -/
instance instIsArithmeticSubgroupMapIntCast [CharZero R] (Λ : Subgroup (SL ι ℤ)) [Λ.FiniteIndex] :
    IsArithmeticSubgroup (Λ.map (map (Int.castRingHom R))) :=
  isArithmeticSubgroup_map_intCast_iff.mpr ‹_›

/-- Images under `mapGL R` of finite-index subgroups of `SL(ι, ℤ)` are arithmetic in `GL(ι, R)`. -/
instance instIsArithmeticSubgroupMapMapGL [CharZero R] (Λ : Subgroup (SL ι ℤ)) [Λ.FiniteIndex] :
    GeneralLinearGroup.IsArithmeticSubgroup (Λ.map (mapGL R)) := by
  rw [← toGL_comp_map_intCast, ← Subgroup.map_map]; infer_instance

/-- Images of congruence subgroups of `SL(ι, ℤ)` are arithmetic in `SL(ι, R)`. -/
theorem IsCongruenceSubgroup.isArithmeticSubgroup_map_intCast [CharZero R] {Λ : Subgroup (SL ι ℤ)}
    (hΛ : IsCongruenceSubgroup Λ) : IsArithmeticSubgroup (Λ.map (map (Int.castRingHom R))) :=
  let _ := hΛ.finiteIndex; inferInstance

/-- Images under `mapGL R` of congruence subgroups of `SL(ι, ℤ)` are arithmetic in `GL(ι, R)`. -/
theorem IsCongruenceSubgroup.isArithmeticSubgroup_map_mapGL [CharZero R] {Λ : Subgroup (SL ι ℤ)}
    (hΛ : IsCongruenceSubgroup Λ) : GeneralLinearGroup.IsArithmeticSubgroup (Λ.map (mapGL R)) :=
  let _ := hΛ.finiteIndex; inferInstance

/-- Pulling an arithmetic subgroup `Γ ≤ GL(ι, R)` back along `toGL` gives an arithmetic subgroup. -/
instance instIsArithmeticSubgroupComapToGL (Γ : Subgroup (GL ι R))
    [GeneralLinearGroup.IsArithmeticSubgroup Γ] : IsArithmeticSubgroup (Γ.comap toGL) := by
  have heq : (Γ.comap toGL).map toGL = Γ.detOnePart := by
    rw [Subgroup.map_comap_eq, inf_comm]; ext; simp [Subgroup.mem_detOnePart, range_toGL_eq_ker_det]
  rw [← isArithmeticSubgroup_map_toGL_iff, heq]; infer_instance

/-- Over `CharZero R`, arithmetic `Γ ≤ SL(ι, R)` contains a normal cofinite torsion-free `Δ`. -/
theorem exists_normal_finiteIndex_isMulTorsionFree_of_isArithmeticSubgroup [CharZero R]
    (Γ : Subgroup (SL ι R)) [IsArithmeticSubgroup Γ] : ∃ Δ ≤ Γ, IsArithmeticSubgroup Δ ∧
      (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧ IsMulTorsionFree Δ :=
  let _ := isMulTorsionFree_principalCongruenceSubgroupZMod (ι := ι) (le_refl 3)
  let ⟨Δ, hΔΓ, hΔc, hn, hf, htf⟩ := exists_normal_finiteIndex_isMulTorsionFree_of_commensurable
    map_intCast_injective (P₀ := principalCongruenceSubgroupZMod ι 3)
    (IsArithmeticSubgroup.is_commensurable (Γ := Γ))
  ⟨Δ, hΔΓ, ⟨hΔc⟩, hn, hf, htf⟩
end CommRing

/-- Every arithmetic subgroup of `SL(ι, ℝ)` is discrete. -/
instance instDiscreteTopologyOfIsArithmeticSubgroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Subgroup (SL ι ℝ)) [IsArithmeticSubgroup Γ] : DiscreteTopology Γ :=
  IsArithmeticSubgroup.is_commensurable.discreteTopology_iff.mpr inferInstance

/-- Over any characteristic-zero commutative ring `R`, `⊥ ≤ SL(Fin 2, R)` is not arithmetic. -/
theorem not_isArithmeticSubgroup_bot_fin_two {R : Type*} [CommRing R] [CharZero R] :
    ¬ IsArithmeticSubgroup (⊥ : Subgroup (SL (Fin 2) R)) := fun h ↦
  GeneralLinearGroup.not_isArithmeticSubgroup_bot_fin_two
    (Subgroup.map_bot (toGL (n := Fin 2) (R := R)) ▸ isArithmeticSubgroup_map_toGL_iff.mpr h)

/-- Over `ℚ`, the commensurator in `SL(ι, ℚ)` of every arithmetic subgroup `Γ` equals `⊤`. -/
theorem commensurator_eq_top_rat {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Subgroup (SL ι ℚ))
    [IsArithmeticSubgroup Γ] : Subgroup.Commensurable.commensurator Γ = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ by rw [Subgroup.Commensurable.commensurator_mem_iff,
      ← Subgroup.Commensurable.map_injective_iff toGL_injective, map_conj_smul,
      ← Subgroup.Commensurable.commensurator_mem_iff,
      GeneralLinearGroup.commensurator_eq_top_rat (Γ.map toGL)]; exact Subgroup.mem_top _

/-- The commensurator of `SL(ι, ℤ)` in `SL(ι, ℚ)` is `⊤`. -/
theorem commensurator_range_map_intCast_rat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Subgroup.Commensurable.commensurator (map (Int.castRingHom ℚ) : SL ι ℤ →* SL ι ℚ).range = ⊤ :=
  commensurator_eq_top_rat _
end SpecialLinearGroup
end Matrix

/-! ### Amenability of solvable groups, Property (T), and Margulis normal subgroup dichotomy -/

private lemma amenable_of_derivedSeries_eq_bot :
    ∀ (n : ℕ) {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G],
      Subgroup.derivedSeries G n = ⊥ → TauCeti.Amenable G
  | 0, G, _, _, _, hn =>
    let _ : Subsingleton G := ⟨fun x y ↦ (Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top x)).trans
      (Subgroup.mem_bot.mp (hn ▸ Subgroup.mem_top y)).symm⟩
  TauCeti.Amenable.of_finite
  | n + 1, G, _, _, _, hn => by
    let N := Subgroup.derivedSeries G n; have : N.Normal := Subgroup.derivedSeries_normal G n
    have hcomm : ∀ x y : N, x * y = y * x := fun x y ↦ Subtype.ext (by
      have hmem : (x : G) * y * (x : G)⁻¹ * (y : G)⁻¹ ∈ Subgroup.derivedSeries G (n + 1) :=
        Subgroup.commutator_mem_commutator x.property y.property
      exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hn ▸ hmem)))
    let cg : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm }
    have : TauCeti.Amenable N := @TauCeti.Amenable.of_commGroup N cg _ _
    have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
    have hQ : Subgroup.derivedSeries (G ⧸ N) n = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) n, eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr hx
    have : TauCeti.Amenable (G ⧸ N) := amenable_of_derivedSeries_eq_bot n hQ
    exact TauCeti.Amenable.of_subgroup_quotient N

namespace TauCeti
/-- Every solvable topological group (in particular every discrete solvable group) is amenable. -/
theorem Amenable.of_isSolvable {G : Type*} [Group G] [Group.IsSolvable G]
    [TopologicalSpace G] [IsTopologicalGroup G] : Amenable G := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable G›; refine Amenable.of_discrete ?_
  let : TopologicalSpace G := ⊥; have : DiscreteTopology G := discreteTopology_bot G
  exact amenable_of_derivedSeries_eq_bot n hn

/-- Every solvable group admits Følner sets for counting measure. -/
theorem HasFoelnerSets.of_isSolvable {G : Type*} [Group G] [Group.IsSolvable G] :
    HasFoelnerSets G := by
  let : TopologicalSpace G := ⊥; have : DiscreteTopology G := discreteTopology_bot G
  have : Amenable G := Amenable.of_isSolvable; exact Amenable.hasFoelnerSets
end TauCeti

namespace Subgroup
universe u
section PropertyT
variable {Γ : Type u} [Group Γ] (hT : (⊤ : Subgroup Γ).RelativePropertyT.{u})
include hT
private lemma finite_of_relativePropertyT_top_of_hasFoelnerSets (hF : TauCeti.HasFoelnerSets Γ) :
    Finite Γ := by
  by_contra hinf; have : Infinite Γ := not_finite_iff_infinite.mp hinf
  exact not_relativePropertyT_top_of_hasFoelnerSets hF hT

/-- Every quotient with Følner sets of `Γ : Type u` having Property (T) is finite. -/
theorem finite_quotient_of_relativePropertyT_top_of_hasFoelnerSets (N : Subgroup Γ) [N.Normal]
    (hF : TauCeti.HasFoelnerSets (Γ ⧸ N)) : Finite (Γ ⧸ N) :=
  finite_of_relativePropertyT_top_of_hasFoelnerSets
    (Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N) ▸
      hT.map (QuotientGroup.mk' N)) hF

/-- Every normal subgroup `N` whose quotient `Γ ⧸ N` has Følner sets has finite index under (T). -/
theorem finiteIndex_of_relativePropertyT_top_of_hasFoelnerSets (N : Subgroup Γ) [N.Normal]
    (hF : TauCeti.HasFoelnerSets (Γ ⧸ N)) : N.FiniteIndex :=
  let _ := finite_quotient_of_relativePropertyT_top_of_hasFoelnerSets hT N hF
  finiteIndex_of_finite_quotient

/-- Every discrete amenable quotient of `Γ : Type u` having Property (T) is finite. -/
theorem finite_quotient_of_relativePropertyT_top_of_amenable (N : Subgroup Γ) [N.Normal]
    [TopologicalSpace (Γ ⧸ N)] [DiscreteTopology (Γ ⧸ N)] [TauCeti.Amenable (Γ ⧸ N)] :
    Finite (Γ ⧸ N) :=
  finite_quotient_of_relativePropertyT_top_of_hasFoelnerSets hT N TauCeti.Amenable.hasFoelnerSets

/-- Every normal subgroup with discrete amenable quotient has finite index under Property (T). -/
theorem finiteIndex_of_relativePropertyT_top_of_amenable (N : Subgroup Γ) [N.Normal]
    [TopologicalSpace (Γ ⧸ N)] [DiscreteTopology (Γ ⧸ N)] [TauCeti.Amenable (Γ ⧸ N)] :
    N.FiniteIndex :=
  finiteIndex_of_relativePropertyT_top_of_hasFoelnerSets hT N TauCeti.Amenable.hasFoelnerSets

/-- Every solvable (hence every abelian) quotient of `Γ : Type u` with Property (T) is finite. -/
theorem finite_quotient_of_relativePropertyT_top_of_isSolvable (N : Subgroup Γ) [N.Normal]
    [Group.IsSolvable (Γ ⧸ N)] : Finite (Γ ⧸ N) :=
  finite_quotient_of_relativePropertyT_top_of_hasFoelnerSets hT N
    TauCeti.HasFoelnerSets.of_isSolvable

/-- Every normal subgroup with solvable quotient has finite index under Property (T). -/
theorem finiteIndex_of_relativePropertyT_top_of_isSolvable (N : Subgroup Γ) [N.Normal]
    [Group.IsSolvable (Γ ⧸ N)] : N.FiniteIndex :=
  finiteIndex_of_relativePropertyT_top_of_hasFoelnerSets hT N TauCeti.HasFoelnerSets.of_isSolvable

/-- If `Γ : Type u` has Kazhdan's Property (T), then `Abelianization Γ` is finite. -/
theorem finite_abelianization_of_relativePropertyT_top : Finite (Group.Abelianization Γ) :=
  finite_of_relativePropertyT_top_of_hasFoelnerSets (Subgroup.map_top_of_surjective _
    (fun q ↦ QuotientGroup.induction_on q fun x ↦ ⟨x, rfl⟩ :
      Function.Surjective (Group.Abelianization.of (G :=
        Γ))) ▸ hT.map (Group.Abelianization.of (G := Γ)))
    TauCeti.HasFoelnerSets.of_isSolvable

/-- If `Γ : Type u` has Kazhdan's Property (T), then `Γ ⧸ commutator Γ` is finite. -/
theorem finite_quotient_commutator_of_relativePropertyT_top : Finite (Γ ⧸ _root_.commutator Γ) :=
  finite_quotient_of_relativePropertyT_top_of_isSolvable hT (_root_.commutator Γ)

/-- If `Γ : Type u` has Kazhdan's Property (T), then `commutator Γ` has finite index in `Γ`. -/
theorem finiteIndex_commutator_of_relativePropertyT_top : (_root_.commutator Γ).FiniteIndex :=
  finiteIndex_of_relativePropertyT_top_of_isSolvable hT (_root_.commutator Γ)

/-- Homomorphisms from `Γ : Type u` with Property (T) to torsion-free solvable groups equal `1`. -/
theorem eq_one_of_relativePropertyT_top_of_isSolvable_of_isMulTorsionFree {A : Type*} [Group A]
    [Group.IsSolvable A] [IsMulTorsionFree A] (φ : Γ →* A) : φ = 1 := by
  let e : Γ ⧸ φ.ker ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
  have : Group.IsSolvable (Γ ⧸ φ.ker) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have : Finite (Γ ⧸ φ.ker) := finite_quotient_of_relativePropertyT_top_of_isSolvable hT φ.ker
  have : Finite φ.range := Finite.of_equiv _ e.toEquiv; ext g; by_contra hne
  obtain ⟨m, hm0, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (⟨φ g, ⟨g, rfl⟩⟩ : φ.range))
  exact not_isOfFinOrder_of_isMulTorsionFree hne
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm0, congrArg Subtype.val hm⟩)

/-- Every homomorphism `Γ →* Multiplicative ℤ` from `Γ : Type u` with Property (T) is trivial. -/
theorem eq_one_of_relativePropertyT_top_multiplicative_int (φ : Γ →* Multiplicative ℤ) : φ = 1 :=
  eq_one_of_relativePropertyT_top_of_isSolvable_of_isMulTorsionFree hT φ

/-- Every additive homomorphism `Additive Γ →+ ℤ` from `Γ : Type u` with Property (T) is zero. -/
theorem eq_zero_of_relativePropertyT_top_int (φ : Additive Γ →+ ℤ) : φ = 0 := by
  let ψ : Γ →* Multiplicative ℤ := ⟨⟨fun g ↦ Multiplicative.ofAdd (φ (Additive.ofMul g)), by simp⟩,
    fun x y ↦ by simp [← ofAdd_add]⟩
  have hψ := eq_one_of_relativePropertyT_top_multiplicative_int hT ψ
  ext x; exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hψ (Additive.toMul x))
end PropertyT
end Subgroup

namespace Group
/-- `Γ` has Margulis normal dichotomy if every normal subgroup is central or of finite index. -/
class HasMargulisNormalDichotomy (Γ : Type*) [Group Γ] : Prop where
  /-- Every normal subgroup of `Γ` is central or of finite index. -/
  normal_le_center_or_finiteIndex :
    ∀ N : Subgroup Γ, N.Normal → N ≤ Subgroup.center Γ ∨ N.FiniteIndex

/-- `Γ` is just-infinite if `Γ` is infinite and every normal subgroup is `⊥` or finite-index. -/
class IsJustInfinite (Γ : Type*) [Group Γ] : Prop where
  /-- A just-infinite group is infinite. -/
  infinite : Infinite Γ
  /-- Every normal subgroup of `Γ` is trivial or of finite index. -/
  normal_eq_bot_or_finiteIndex : ∀ N : Subgroup Γ, N.Normal → N = ⊥ ∨ N.FiniteIndex
attribute [instance] IsJustInfinite.infinite
section Basic
variable {Γ : Type*} [Group Γ]
/-- Propositional equality unfolding `HasMargulisNormalDichotomy`. -/
theorem hasMargulisNormalDichotomy_def : HasMargulisNormalDichotomy Γ =
    (∀ N : Subgroup Γ, N.Normal → N ≤ Subgroup.center Γ ∨ N.FiniteIndex) :=
  propext ⟨fun h ↦ h.normal_le_center_or_finiteIndex, fun h ↦ ⟨h⟩⟩

/-- `Γ` has the Margulis normal subgroup dichotomy iff every normal subgroup is central or of
finite index. -/
@[simp, grind =] theorem hasMargulisNormalDichotomy_iff : HasMargulisNormalDichotomy Γ ↔
    ∀ N : Subgroup Γ, N.Normal → N ≤ Subgroup.center Γ ∨ N.FiniteIndex :=
  ⟨fun h ↦ h.normal_le_center_or_finiteIndex, fun h ↦ ⟨h⟩⟩

/-- Under `HasMargulisNormalDichotomy`, every normal subgroup is central or of finite index. -/
theorem HasMargulisNormalDichotomy.le_center_or_finiteIndex [HasMargulisNormalDichotomy Γ]
    (N : Subgroup Γ) [hN : N.Normal] : N ≤ Subgroup.center Γ ∨ N.FiniteIndex :=
  normal_le_center_or_finiteIndex N hN

/-- Propositional equality unfolding `IsJustInfinite`. -/
theorem isJustInfinite_def :
    IsJustInfinite Γ = (Infinite Γ ∧ ∀ N : Subgroup Γ, N.Normal → N = ⊥ ∨ N.FiniteIndex) :=
  propext ⟨fun h ↦ ⟨h.infinite, h.normal_eq_bot_or_finiteIndex⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- `Γ` is just-infinite iff it is infinite and every normal subgroup is trivial or of finite
index. -/
@[simp, grind =] theorem isJustInfinite_iff :
    IsJustInfinite Γ ↔ Infinite Γ ∧ ∀ N : Subgroup Γ, N.Normal → N = ⊥ ∨ N.FiniteIndex :=
  ⟨fun h ↦ ⟨h.infinite, h.normal_eq_bot_or_finiteIndex⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- In a just-infinite group, every normal subgroup is trivial or of finite index. -/
theorem IsJustInfinite.eq_bot_or_finiteIndex [IsJustInfinite Γ] (N : Subgroup Γ) [hN : N.Normal] :
    N = ⊥ ∨ N.FiniteIndex := normal_eq_bot_or_finiteIndex N hN
namespace IsJustInfinite
/-- Every just-infinite group satisfies the Margulis normal subgroup dichotomy. -/
instance (priority := 100) instHasMargulisNormalDichotomy [IsJustInfinite Γ] :
    HasMargulisNormalDichotomy Γ :=
  ⟨fun N hN ↦ (normal_eq_bot_or_finiteIndex N hN).imp (fun h : N = ⊥ ↦ h ▸ bot_le) id⟩
end IsJustInfinite
/-- An infinite centerless group is just-infinite iff it has the Margulis normal dichotomy. -/
theorem isJustInfinite_iff_hasMargulisNormalDichotomy_of_center_eq_bot [Infinite Γ]
    (hz : Subgroup.center Γ = ⊥) : IsJustInfinite Γ ↔ HasMargulisNormalDichotomy Γ :=
  ⟨fun _ ↦ inferInstance, fun h ↦ ⟨‹_›, fun N hN ↦
    (h.normal_le_center_or_finiteIndex N hN).imp (fun hle ↦ le_bot_iff.mp (hz ▸ hle)) id⟩⟩

/-- With `HasMargulisNormalDichotomy` and finite center, normal subgroups are finite or cofinite. -/
theorem HasMargulisNormalDichotomy.finite_or_finiteIndex [HasMargulisNormalDichotomy Γ]
    [Finite (Subgroup.center Γ)] (N : Subgroup Γ) [N.Normal] : Finite N ∨ N.FiniteIndex :=
  (le_center_or_finiteIndex N).imp
    (fun hle ↦ Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)) id

/-- Infinite `Γ` with finite center and Margulis dichotomy has just-infinite `Γ ⧸ Z(Γ)`. -/
theorem HasMargulisNormalDichotomy.isJustInfinite_quotient_center [HasMargulisNormalDichotomy Γ]
    [Infinite Γ] [Finite (Subgroup.center Γ)] : IsJustInfinite (Γ ⧸ Subgroup.center Γ) := by
  have hQ_inf : Infinite (Γ ⧸ Subgroup.center Γ) := by
    rw [← not_finite_iff_infinite]; intro _
    have : (Subgroup.center Γ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hcard : Nat.card Γ ≠ 0 := (Subgroup.center Γ).card_mul_index ▸
      mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero
    have : Finite Γ := Nat.finite_of_card_ne_zero hcard; exact not_finite Γ
  refine ⟨hQ_inf, fun M hM ↦ ?_⟩; let π := QuotientGroup.mk' (Subgroup.center Γ)
  have hπ := QuotientGroup.mk'_surjective (Subgroup.center Γ); have := hM.comap π
  rcases le_center_or_finiteIndex (M.comap π) with hle | hfin
  · refine Or.inl (eq_bot_iff.mpr fun q hq ↦ ?_)
    obtain ⟨g, rfl⟩ := hπ q; exact (QuotientGroup.eq_one_iff g).mpr (hle hq)
  · exact Or.inr ⟨Subgroup.index_comap_of_surjective M hπ ▸ hfin.index_ne_zero⟩
end Basic

universe u in
/-- **Kazhdan--Margulis criterion**: Property (T) and Følner quotients yield Margulis dichotomy. -/
theorem hasMargulisNormalDichotomy_of_relativePropertyT_top_of_hasFoelnerSets {Γ : Type u} [Group Γ]
    (hT : (⊤ : Subgroup Γ).RelativePropertyT.{u}) (hQ : ∀ (N : Subgroup Γ) [N.Normal],
      ¬ N ≤ Subgroup.center Γ → TauCeti.HasFoelnerSets (Γ ⧸ N)) :
    HasMargulisNormalDichotomy Γ := ⟨fun N _ ↦ by
  by_cases hle : N ≤ Subgroup.center Γ
  · exact Or.inl hle
  · exact Or.inr (Subgroup.finiteIndex_of_relativePropertyT_top_of_hasFoelnerSets hT N (hQ N hle))⟩

universe u in
/-- **Kazhdan--Margulis criterion**: discrete Property (T) and amenable quotients give dichotomy. -/
theorem hasMargulisNormalDichotomy_of_relativePropertyT_top_of_amenable {Γ : Type u} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] (hT : (⊤ : Subgroup Γ).RelativePropertyT.{u})
    (hQ : ∀ (N : Subgroup Γ) [N.Normal], ¬ N ≤ Subgroup.center Γ → TauCeti.Amenable (Γ ⧸ N)) :
    HasMargulisNormalDichotomy Γ :=
  hasMargulisNormalDichotomy_of_relativePropertyT_top_of_hasFoelnerSets hT fun N _ hle ↦ by
    have : DiscreteTopology (Γ ⧸ N) := QuotientGroup.discreteTopology (isOpen_discrete _)
    have : TauCeti.Amenable (Γ ⧸ N) := hQ N hle; exact TauCeti.Amenable.hasFoelnerSets
end Group

namespace MulEquiv
private lemma hasMargulisNormalDichotomy_of_mulEquiv {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (hA : Group.HasMargulisNormalDichotomy A) : Group.HasMargulisNormalDichotomy B := ⟨fun N hN ↦ by
  have : (N.comap f.toMonoidHom).Normal := hN.comap f.toMonoidHom
  rcases hA.le_center_or_finiteIndex (N.comap f.toMonoidHom) with hle | hfin
  · refine Or.inl fun y hy ↦ Subgroup.mem_center_iff.mpr fun b ↦ ?_
    have hx : f.symm y ∈ N.comap f.toMonoidHom := by simp [hy]
    simpa using congrArg f (Subgroup.mem_center_iff.mp (hle hx) (f.symm b))
  · exact Or.inr ⟨Subgroup.index_comap_of_surjective N (f := f.toMonoidHom) f.surjective ▸
      hfin.index_ne_zero⟩⟩

/-- `Group.HasMargulisNormalDichotomy` is invariant under multiplicative group isomorphism. -/
theorem hasMargulisNormalDichotomy_iff {Γ Δ : Type*} [Group Γ] [Group Δ] (e : Γ ≃* Δ) :
    Group.HasMargulisNormalDichotomy Γ ↔ Group.HasMargulisNormalDichotomy Δ :=
  ⟨hasMargulisNormalDichotomy_of_mulEquiv e, hasMargulisNormalDichotomy_of_mulEquiv e.symm⟩

private lemma isJustInfinite_of_mulEquiv {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (hA : Group.IsJustInfinite A) : Group.IsJustInfinite B :=
  ⟨f.toEquiv.infinite_iff.mp hA.infinite, fun N hN ↦ by
    have : (N.comap f.toMonoidHom).Normal := hN.comap f.toMonoidHom
    rcases hA.eq_bot_or_finiteIndex (N.comap f.toMonoidHom) with hbot | hfin
    · refine Or.inl (eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr ?_)
      have hx : f.symm y ∈ N.comap f.toMonoidHom := by simp [hy]
      exact f.symm.injective (Subgroup.mem_bot.mp (hbot ▸ hx) ▸ f.symm.map_one.symm)
    · exact Or.inr ⟨Subgroup.index_comap_of_surjective N (f := f.toMonoidHom) f.surjective ▸
        hfin.index_ne_zero⟩⟩

/-- `Group.IsJustInfinite` is invariant under multiplicative group isomorphism. -/
theorem isJustInfinite_iff {Γ Δ : Type*} [Group Γ] [Group Δ] (e : Γ ≃* Δ) :
    Group.IsJustInfinite Γ ↔ Group.IsJustInfinite Δ :=
  ⟨isJustInfinite_of_mulEquiv e, isJustInfinite_of_mulEquiv e.symm⟩
end MulEquiv

/-! ### Dihedral separation witnesses (`D_∞` and `D_∞ × D_∞`) -/

namespace DihedralGroup
/-- Every dihedral group `DihedralGroup n` (including `DihedralGroup 0`) is solvable. -/
instance instIsSolvable (n : ℕ) : Group.IsSolvable (DihedralGroup n) := by
  have : CommGroup (TauCeti.dihedralRotations n) := IsCyclic.commGroup
  refine Group.isSolvable_of_ker_le_range (TauCeti.dihedralRotations n).subtype
    (TauCeti.dihedralReflectionParity n) fun g hg ↦ ?_
  rw [Subgroup.range_subtype]; rcases g with i | i
  · exact TauCeti.r_mem_dihedralRotations i
  · rw [MonoidHom.mem_ker, TauCeti.dihedralReflectionParity_sr] at hg; exact absurd hg (by decide)

/-- Every dihedral group `DihedralGroup n` (in particular `DihedralGroup 0`) has Følner sets. -/
theorem hasFoelnerSets (n : ℕ) : TauCeti.HasFoelnerSets (DihedralGroup n) :=
  TauCeti.HasFoelnerSets.of_isSolvable

/-- Every topological group structure on `DihedralGroup n` is amenable. -/
theorem amenable (n : ℕ) [TopologicalSpace (DihedralGroup n)]
    [IsTopologicalGroup (DihedralGroup n)] : TauCeti.Amenable (DihedralGroup n) :=
  TauCeti.Amenable.of_isSolvable

universe u in
/-- `DihedralGroup 0` does not have Kazhdan's Property (T) in any Hilbert-space universe `u`. -/
theorem not_relativePropertyT_top_zero :
    ¬ (⊤ : Subgroup (DihedralGroup 0)).RelativePropertyT.{u} := fun hT ↦ by
  let e : ULift.{u} (DihedralGroup 0) ≃* DihedralGroup 0 := MulEquiv.ulift
  have : Infinite (ULift.{u} (DihedralGroup 0)) := e.toEquiv.infinite_iff.mpr inferInstance
  have hTG := Subgroup.map_top_of_surjective e.symm.toMonoidHom e.symm.surjective ▸
    hT.map e.symm.toMonoidHom
  exact Subgroup.not_relativePropertyT_top_of_hasFoelnerSets
    (e.hasFoelnerSets_iff.mpr (hasFoelnerSets 0)) hTG

private lemma finiteIndex_zpowers_r_zero {k : ℕ} (hk : 0 < k) :
    (Subgroup.zpowers (r (k : ZMod 0))).FiniteIndex := by
  let H := Subgroup.zpowers (r (k : ZMod 0))
  let f : Fin k ⊕ Fin k → DihedralGroup 0 ⧸ H := Sum.elim
    (fun j ↦ QuotientGroup.mk (r (j.val : ZMod 0))) (fun j ↦ QuotientGroup.mk (sr (j.val : ZMod 0)))
  have hf : Function.Surjective f := fun x ↦ QuotientGroup.induction_on x fun g ↦ by
    have hmod (i : ZMod 0) : ∃ (j : Fin k) (q : ℤ), (j.val : ZMod 0) + q • (k : ZMod 0) = i := by
      let z : ℤ := ZMod.cast i
      have hm0 : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr hk.ne')
      refine ⟨⟨(z % (k : ℤ)).toNat, ?_⟩, z / (k : ℤ), ?_⟩
      · have := Int.emod_lt_of_pos z (Nat.cast_pos.mpr hk); omega
      · have hlin : ((z % (k : ℤ)).toNat : ℤ) + (z / (k : ℤ)) * (k : ℤ) = z := by
          linarith [Int.toNat_of_nonneg hm0, Int.emod_add_mul_ediv z (k : ℤ)]
        simpa only [z, zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          ZMod.intCast_zmod_cast] using congrArg (Int.cast : ℤ → ZMod 0) hlin
    rcases g with i | i <;> obtain ⟨j, q, hjq⟩ := hmod i
    · refine ⟨.inl j, QuotientGroup.eq.mpr (Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩)⟩
      rw [r_zpow, inv_r, r_mul_r, ← hjq]; exact congrArg r (by rw [zsmul_eq_mul]; ring)
    · refine ⟨.inr j, QuotientGroup.eq.mpr (Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩)⟩
      rw [r_zpow, inv_sr, sr_mul_sr, ← hjq]; exact congrArg r (by rw [zsmul_eq_mul]; ring)
  have : Finite (DihedralGroup 0 ⧸ H) := Finite.of_surjective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

/-- `DihedralGroup 0` is just-infinite (hence satisfies `Group.HasMargulisNormalDichotomy`). -/
instance instIsJustInfiniteZero : Group.IsJustInfinite (DihedralGroup 0) where
  infinite := inferInstance
  normal_eq_bot_or_finiteIndex N hN := or_iff_not_imp_left.mpr fun hne ↦ by
    obtain ⟨g, hgN, hg1⟩ : ∃ g ∈ N, g ≠ 1 := by
      by_contra! hall; exact hne ((Subgroup.eq_bot_iff_forall N).mpr hall)
    obtain ⟨k, hk, hrk⟩ : ∃ k : ℕ, 0 < k ∧ r (k : ZMod 0) ∈ N := by
      rcases g with i | i
      · let z : ℤ := ZMod.cast i
        have hz : Int.castRingHom (ZMod 0) z = i := ZMod.intCast_zmod_cast i
        have hz0 : z ≠ 0 := fun h0 ↦ hg1 (by rw [← hz, h0, map_zero, r_zero])
        refine ⟨z.natAbs, Int.natAbs_pos.mpr hz0, ?_⟩
        rcases Int.natAbs_eq z with hpos | hneg
        · have hi := congrArg (Int.castRingHom (ZMod 0)) hpos
          rw [hz, map_natCast] at hi; exact hi ▸ hgN
        · have hi := congrArg (Int.castRingHom (ZMod 0)) hneg
          rw [hz, map_neg, map_natCast] at hi
          simpa only [neg_eq_iff_eq_neg.mp hi.symm, ← inv_r] using inv_mem hgN
      · refine ⟨2, by decide, ?_⟩
        have heq : (r 1 * sr i * (r 1)⁻¹) * (sr i)⁻¹ = r (2 : ZMod 0) := by
          rw [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]; exact congrArg r (by ring)
        exact heq ▸ mul_mem (hN.conj_mem (sr i) hgN (r 1)) (inv_mem hgN)
    have : (Subgroup.zpowers (r (k : ZMod 0))).FiniteIndex := finiteIndex_zpowers_r_zero hk
    exact Subgroup.finiteIndex_of_le (Subgroup.zpowers_le.mpr hrk)

/-- The direct square `DihedralGroup 0 × DihedralGroup 0` is centerless. -/
theorem center_prod_zero_eq_bot : Subgroup.center (DihedralGroup 0 × DihedralGroup 0) = ⊥ := by
  rw [Subgroup.center_prod, center_eq_bot_of_zero, Subgroup.bot_prod_bot]

/-- `DihedralGroup 0 × DihedralGroup 0` fails Margulis dichotomy, witnessed by `D_∞ × {1}`. -/
theorem not_hasMargulisNormalDichotomy_prod_zero :
    ¬ Group.HasMargulisNormalDichotomy (DihedralGroup 0 × DihedralGroup 0) := by
  rw [Group.hasMargulisNormalDichotomy_iff]; push Not
  let N₁ := (MonoidHom.snd (DihedralGroup 0) (DihedralGroup 0)).ker
  refine ⟨N₁, inferInstance, fun hle ↦ ?_, fun _ ↦ ?_⟩
  · rw [center_prod_zero_eq_bot] at hle
    exact TauCeti.dihedralSr_ne_one (n := 0) 0 (congrArg Prod.fst (Subgroup.mem_bot.mp
      (hle (rfl : ((sr 0, 1) : DihedralGroup 0 × DihedralGroup 0) ∈ N₁))))
  · have := Subgroup.finite_quotient_of_finiteIndex (H := N₁)
    let e := QuotientGroup.quotientKerEquivOfSurjective
      (MonoidHom.snd (DihedralGroup 0) (DihedralGroup 0)) (fun y ↦ ⟨(1, y), rfl⟩)
    have : Finite (DihedralGroup 0) := Finite.of_equiv _ e.toEquiv
    exact not_finite (DihedralGroup 0)

/-- The direct square `DihedralGroup 0 × DihedralGroup 0` is not just-infinite. -/
theorem not_isJustInfinite_prod_zero : ¬ Group.IsJustInfinite (DihedralGroup 0 × DihedralGroup 0) :=
  fun _ ↦ not_hasMargulisNormalDichotomy_prod_zero inferInstance
end DihedralGroup
