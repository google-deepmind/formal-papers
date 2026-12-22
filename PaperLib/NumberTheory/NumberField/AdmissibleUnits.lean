module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants
public import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Units

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue

/-!
# Admissible Unit Subgroups of Mixed-Signature Number Fields

Let $K$ be an algebraic number field of signature $(s, t)$ with $s = r_1(K) > 0$ real places and
$t = r_2(K) > 0$ complex places. A unit $u \in \mathcal{O}_K^\times$ is *totally real-positive*
(`NumberField.totallyPositiveIntegerUnits`) if $\sigma(u) > 0$ for every real embedding
$\sigma : K \hookrightarrow \mathbb{R}$. When $s > 0$, the additive group of totally real-positive
units is torsion-free (`NumberField.noZeroSMulDivisors_additive_totallyPositiveIntegerUnits`).

Projecting the full archimedean logarithmic map `NumberField.Units.fullLogMap` onto the real places
defines `NumberField.Units.realLogProj`. A subgroup $U \le \mathcal{O}_K^\times$ is *admissible*
(`NumberField.IsAdmissibleSubgroup K U`) when $U$ consists of totally real-positive units, has
$\mathbb{Z}$-rank $s$, and maps onto a discrete cocompact $\mathbb{Z}$-lattice
`NumberField.realLogSubmodule K U` in $\mathbb{R}^s$.

## Main declarations

- `NumberField.noZeroSMulDivisors_additive_totallyPositiveIntegerUnits`: $\mathbb{Z}$-torsion
  freeness of `Additive (totallyPositiveIntegerUnits (K := K))` when `0 < nrRealPlaces K`.
- `NumberField.Units.fullLogMap`, `NumberField.Units.sum_fullLogMap`,
  `NumberField.Units.realLogProj`,
  `NumberField.Units.realLogProj_apply_of_mem_totallyPositiveIntegerUnits`:
  full archimedean logarithmic embedding and real-place projection.
- `NumberField.realLogSubmodule`, `NumberField.IsAdmissibleSubgroup`,
  `NumberField.isAdmissibleSubgroup_def`, `NumberField.isAdmissibleSubgroup_iff`,
  `NumberField.IsAdmissibleSubgroup.isZLattice`,
  `NumberField.IsAdmissibleSubgroup.injective_realLogProj`,
  `NumberField.IsAdmissibleSubgroup.finite_preimage_closedBall`,
  `NumberField.IsAdmissibleSubgroup.exists_add_mem_closedBall`: lattice structure, injectivity,
  closed-ball finiteness, and bounded fundamental-domain representatives for admissible subgroups.
- `NumberField.exists_isAdmissibleSubgroup`: existence of an admissible unit subgroup in any
  number field with $r_1(K) > 0$ and $r_2(K) > 0$.
- `NumberField.exists_numberField_with_signature`: existence of a number field of any prescribed
  mixed signature $(s, t)$ with $s, t > 0$.
- `NumberField.Cubic23Field`, `NumberField.irreducible_cubic23Poly`,
  `NumberField.nrRealPlaces_cubic23Field`, `NumberField.nrComplexPlaces_cubic23Field`,
  `NumberField.cubic23FundamentalUnit`,
  `NumberField.isAdmissibleSubgroup_zpowers_cubic23FundamentalUnit`: explicit signature-$(1, 1)$
  cubic witness $\mathbb{Q}[X]/(X^3 - X^2 + 1)$ of discriminant $-23$.

## References

* Sima Verbitsky, *Curves on Oeljeklaus-Toma Manifolds*, arXiv:1111.3828 (2011) (source licensed
  under CC BY 3.0).
-/

public section

open scoped NumberField
open NumberField NumberField.InfinitePlace

namespace NumberField

/-! ### Totally Real-Positive Units -/

/-- When `K` has at least one real infinite place, the additive group of totally real-positive
units is `ℤ`-torsion-free. -/
theorem noZeroSMulDivisors_additive_totallyPositiveIntegerUnits {K : Type*} [Field K]
    [NumberField K] (hs : 0 < nrRealPlaces K) :
    NoZeroSMulDivisors ℤ (Additive (totallyPositiveIntegerUnits (K := K))) := by
  classical
  refine ⟨fun {n u} h ↦ ?_⟩
  by_cases hn : n = 0
  · exact Or.inl hn
  · refine Or.inr ?_
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp hs
    set v : totallyPositiveIntegerUnits (K := K) := Additive.toMul u
    have hv_pow : (v : (𝓞 K)ˣ) ^ n = 1 := Subtype.ext_iff.mp h
    have hv_nat : (v : (𝓞 K)ˣ) ^ n.natAbs = 1 := by
      rcases Int.natAbs_eq n with hpos | hneg
      · rw [← zpow_natCast, ← hpos, hv_pow]
      · have hinv : (v : (𝓞 K)ˣ) ^ (-(n.natAbs : ℤ)) = 1 := by
          rw [← hneg, hv_pow]
        rw [zpow_neg, inv_eq_one, zpow_natCast] at hinv
        exact hinv
    set φ : K →+* ℝ := InfinitePlace.embedding_of_isReal w.property
    have hpos : 0 < φ ((v : (𝓞 K)ˣ) : K) :=
      (isTotallyPositive_iff.mp (mem_totallyPositiveIntegerUnits.mp v.property)) w.val w.property
    have hpow_real : (φ ((v : (𝓞 K)ˣ) : K)) ^ n.natAbs = 1 := by
      rw [← map_pow, ← Units.coe_pow, hv_nat, Units.coe_one, map_one]
    have hone_real : φ ((v : (𝓞 K)ˣ) : K) = 1 :=
      (pow_eq_one_iff_of_nonneg hpos.le (Int.natAbs_ne_zero.mpr hn)).mp hpow_real
    have hone_K : ((v : (𝓞 K)ˣ) : K) = 1 :=
      φ.injective (hone_real.trans (map_one φ).symm)
    have hone_unit : (v : (𝓞 K)ˣ) = 1 :=
      Units.coe_injective K (hone_K.trans (Units.coe_one).symm)
    exact Additive.toMul.injective (Subtype.ext hone_unit)

/-! ### Archimedean Logarithmic Maps -/

namespace Units

/-- The full archimedean logarithmic homomorphism `Additive ((𝓞 K)ˣ) →+ (InfinitePlace K → ℝ)`,
sending a unit `u` to `w ↦ InfinitePlace.mult w * Real.log (w (u : K))`. -/
@[expose] noncomputable def fullLogMap (K : Type*) [Field K] :
    Additive ((𝓞 K)ˣ) →+ (InfinitePlace K → ℝ) where
  toFun u w := (InfinitePlace.mult w : ℝ) * Real.log (w ((Additive.toMul u : (𝓞 K)ˣ) : K))
  map_zero' := by
    ext w
    simp
  map_add' u v := by
    ext w
    have hwu : w ((Additive.toMul u : (𝓞 K)ˣ) : K) ≠ 0 :=
      (Units.pos_at_place (Additive.toMul u) w).ne'
    have hwv : w ((Additive.toMul v : (𝓞 K)ˣ) : K) ≠ 0 :=
      (Units.pos_at_place (Additive.toMul v) w).ne'
    simp only [toMul_add, Units.coe_mul, map_mul, Real.log_mul hwu hwv, mul_add, Pi.add_apply]

/-- Componentwise evaluation of `fullLogMap`. -/
@[simp]
theorem fullLogMap_apply {K : Type*} [Field K] (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    fullLogMap K (Additive.ofMul u) w =
      (InfinitePlace.mult w : ℝ) * Real.log (w (u : K)) := rfl

/-- By the product formula, the coordinates of `fullLogMap K (Additive.ofMul u)` sum to zero. -/
theorem sum_fullLogMap {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    ∑ w : InfinitePlace K, fullLogMap K (Additive.ofMul u) w = 0 := by
  simpa [fullLogMap_apply] using NumberField.Units.sum_mult_mul_log u

/-- The real-place logarithmic projection
`Additive ((𝓞 K)ˣ) →+ ({ w : InfinitePlace K // IsReal w } → ℝ)`,
sending a unit `u` to `w ↦ Real.log (w.1 (u : K))`. -/
@[expose] noncomputable def realLogProj (K : Type*) [Field K] :
    Additive ((𝓞 K)ˣ) →+ ({ w : InfinitePlace K // IsReal w } → ℝ) where
  toFun u w := Real.log (w.val ((Additive.toMul u : (𝓞 K)ˣ) : K))
  map_zero' := by
    ext w
    simp
  map_add' u v := by
    ext w
    have hwu : w.val ((Additive.toMul u : (𝓞 K)ˣ) : K) ≠ 0 :=
      (Units.pos_at_place (Additive.toMul u) w.val).ne'
    have hwv : w.val ((Additive.toMul v : (𝓞 K)ˣ) : K) ≠ 0 :=
      (Units.pos_at_place (Additive.toMul v) w.val).ne'
    simp only [toMul_add, Units.coe_mul, map_mul, Real.log_mul hwu hwv, Pi.add_apply]

/-- Componentwise evaluation of `realLogProj`. -/
@[simp]
theorem realLogProj_apply {K : Type*} [Field K] (u : (𝓞 K)ˣ)
    (w : { w : InfinitePlace K // IsReal w }) :
    realLogProj K (Additive.ofMul u) w = Real.log (w.val (u : K)) := rfl

/-- For a totally real-positive unit `u`, `realLogProj` evaluates to the logarithm of the real
embedding `InfinitePlace.embedding_of_isReal w.2 (u : K)`. -/
theorem realLogProj_apply_of_mem_totallyPositiveIntegerUnits {K : Type*} [Field K]
    {u : (𝓞 K)ˣ} (hu : u ∈ totallyPositiveIntegerUnits)
    (w : { w : InfinitePlace K // IsReal w }) :
    realLogProj K (Additive.ofMul u) w =
      Real.log (InfinitePlace.embedding_of_isReal w.property (u : K)) := by
  have hpos : 0 < InfinitePlace.embedding_of_isReal w.property ((u : (𝓞 K)ˣ) : K) :=
    (isTotallyPositive_iff.mp (mem_totallyPositiveIntegerUnits.mp hu)) w.val w.property
  rw [realLogProj_apply, ← InfinitePlace.norm_embedding_of_isReal w.property (u : K),
    Real.norm_eq_abs]
  exact congrArg Real.log (abs_of_pos hpos)

end Units

/-! ### Admissible Unit Subgroups -/

/-- The `ℤ`-submodule of `{ w : InfinitePlace K // IsReal w } → ℝ` given by the image of a unit
subgroup `U ≤ (𝓞 K)ˣ` under `NumberField.Units.realLogProj`. -/
@[expose] noncomputable def realLogSubmodule (K : Type*) [Field K] (U : Subgroup (𝓞 K)ˣ) :
    Submodule ℤ ({ w : InfinitePlace K // IsReal w } → ℝ) :=
  Submodule.map (NumberField.Units.realLogProj K).toIntLinearMap
    (AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup U))

/-- Membership in `realLogSubmodule K U` is representability as `realLogProj K (Additive.ofMul u)`
for some `u ∈ U`. -/
@[simp]
theorem mem_realLogSubmodule_iff {K : Type*} [Field K] {U : Subgroup (𝓞 K)ˣ}
    {x : { w : InfinitePlace K // IsReal w } → ℝ} :
    x ∈ realLogSubmodule K U ↔
      ∃ u ∈ U, NumberField.Units.realLogProj K (Additive.ofMul u) = x := by
  simp only [realLogSubmodule, Submodule.mem_map, AddMonoidHom.coe_toIntLinearMap]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Additive.toMul u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Additive.ofMul u, hu, rfl⟩

/-- A subgroup `U ≤ (𝓞 K)ˣ` is **admissible** if `U ≤ totallyPositiveIntegerUnits`,
`Module.finrank ℤ (Additive U) = nrRealPlaces K`, and `realLogSubmodule K U` is a discrete
spanning `ℤ`-lattice in `{ w : InfinitePlace K // IsReal w } → ℝ`. -/
@[expose] def IsAdmissibleSubgroup (K : Type*) [Field K] [NumberField K]
    (U : Subgroup (𝓞 K)ˣ) : Prop :=
  U ≤ totallyPositiveIntegerUnits ∧
    Module.finrank ℤ (Additive U) = nrRealPlaces K ∧
    DiscreteTopology (realLogSubmodule K U) ∧
    Submodule.span ℝ (realLogSubmodule K U : Set ({ w : InfinitePlace K // IsReal w } → ℝ)) = ⊤

/-- Defining equation for `NumberField.IsAdmissibleSubgroup`. -/
theorem isAdmissibleSubgroup_def {K : Type*} [Field K] [NumberField K] (U : Subgroup (𝓞 K)ˣ) :
    IsAdmissibleSubgroup K U ↔
      U ≤ totallyPositiveIntegerUnits ∧
        Module.finrank ℤ (Additive U) = nrRealPlaces K ∧
        DiscreteTopology (realLogSubmodule K U) ∧
        Submodule.span ℝ
          (realLogSubmodule K U : Set ({ w : InfinitePlace K // IsReal w } → ℝ)) = ⊤ :=
  Iff.rfl

/-- Characterization of `NumberField.IsAdmissibleSubgroup`. -/
theorem isAdmissibleSubgroup_iff {K : Type*} [Field K] [NumberField K] (U : Subgroup (𝓞 K)ˣ) :
    IsAdmissibleSubgroup K U ↔
      U ≤ totallyPositiveIntegerUnits ∧
        Module.finrank ℤ (Additive U) = nrRealPlaces K ∧
        DiscreteTopology (realLogSubmodule K U) ∧
        Submodule.span ℝ
          (realLogSubmodule K U : Set ({ w : InfinitePlace K // IsReal w } → ℝ)) = ⊤ :=
  Iff.rfl

namespace IsAdmissibleSubgroup

/-- Classical `Fintype` instance on real infinite places scoped to
`NumberField.IsAdmissibleSubgroup`. -/
noncomputable scoped instance instFintypeSubtypeIsReal
    {K : Type*} [Field K] [NumberField K] :
    Fintype { w : InfinitePlace K // IsReal w } :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

variable {K : Type*} [Field K] [NumberField K] {U : Subgroup (𝓞 K)ˣ}

/-- The real-log submodule of an admissible unit subgroup is a full `ℤ`-lattice. -/
theorem isZLattice (hU : IsAdmissibleSubgroup K U) :
    @IsZLattice ℝ _ _ _ _ (realLogSubmodule K U) ((isAdmissibleSubgroup_iff U).mp hU).2.2.1 :=
  @IsZLattice.mk _ _ _ _ _ _ ((isAdmissibleSubgroup_iff U).mp hU).2.2.1
    ((isAdmissibleSubgroup_iff U).mp hU).2.2.2

/-- When `0 < nrRealPlaces K`, the real-log projection restricts to an injective map on any
admissible subgroup `U`. -/
theorem injective_realLogProj (hs : 0 < nrRealPlaces K) (hU : IsAdmissibleSubgroup K U) :
    Function.Injective
      (fun u : U ↦ NumberField.Units.realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ))) := by
  classical
  have hU' := (isAdmissibleSubgroup_iff _).mp hU
  let V := { w : InfinitePlace K // IsReal w } → ℝ
  let f : Additive U →ₗ[ℤ] V :=
    { toFun := fun u ↦
        NumberField.Units.realLogProj K (Additive.ofMul ((Additive.toMul u : U) : (𝓞 K)ˣ))
      map_add' := fun u v ↦ by
        simp only [toMul_add, Subgroup.coe_mul, ofMul_mul, map_add]
      map_smul' := fun n u ↦ by
        simp only [toMul_zsmul, SubgroupClass.coe_zpow, ofMul_zpow, map_zsmul, RingHom.id_apply] }
  have hrange : LinearMap.range f = realLogSubmodule K U := by
    ext x
    rw [LinearMap.mem_range, mem_realLogSubmodule_iff]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(Additive.toMul u : U), (Additive.toMul u).property, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Additive.ofMul ⟨u, hu⟩, rfl⟩
  let inclUnits : Additive U →ₗ[ℤ] Additive (𝓞 K)ˣ :=
    { toFun := fun u ↦ Additive.ofMul ((Additive.toMul u : U) : (𝓞 K)ˣ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun n u ↦ by
        simp only [toMul_zsmul, SubgroupClass.coe_zpow, ofMul_zpow, RingHom.id_apply] }
  have hinclUnits : Function.Injective inclUnits := fun u v huv ↦ by
    have h1 : ((Additive.toMul u : U) : (𝓞 K)ˣ) = ((Additive.toMul v : U) : (𝓞 K)ˣ) :=
      Additive.ofMul.injective huv
    exact Additive.toMul.injective (Subtype.ext h1)
  have hfinU : Module.Finite ℤ (Additive U) := by
    have hfinRange : Module.Finite ℤ (LinearMap.range inclUnits) :=
      Module.Finite.iff_fg.mpr (isNoetherian_def.mp inferInstance _)
    exact Module.Finite.equiv (LinearEquiv.ofInjective inclUnits hinclUnits).symm
  let inclTP : Additive U →ₗ[ℤ] Additive (totallyPositiveIntegerUnits (K := K)) :=
    { toFun := fun u ↦
        Additive.ofMul ⟨((Additive.toMul u : U) : (𝓞 K)ˣ), hU'.1 (Additive.toMul u).property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun n u ↦ by
        simp only [toMul_zsmul, SubgroupClass.coe_zpow, RingHom.id_apply]
        rfl }
  have hinclTP : Function.Injective inclTP := fun u v huv ↦ by
    have h1 : ((Additive.toMul u : U) : (𝓞 K)ˣ) = ((Additive.toMul v : U) : (𝓞 K)ˣ) :=
      congrArg (fun x : Additive (totallyPositiveIntegerUnits (K := K)) ↦
        ((Additive.toMul x : totallyPositiveIntegerUnits (K := K)) : (𝓞 K)ˣ)) huv
    exact Additive.toMul.injective (Subtype.ext h1)
  have _ := noZeroSMulDivisors_additive_totallyPositiveIntegerUnits hs
  have hntfU : NoZeroSMulDivisors ℤ (Additive U) :=
    Function.Injective.noZeroSMulDivisors inclTP hinclTP (map_zero inclTP)
      (fun c x ↦ map_zsmul inclTP c x)
  have hdisc : DiscreteTopology (realLogSubmodule K U) := hU'.2.2.1
  have hlat : IsZLattice ℝ (realLogSubmodule K U) := hU.isZLattice
  have hrank_range : Module.finrank ℤ (LinearMap.range f) = nrRealPlaces K := by
    rw [hrange, ZLattice.rank ℝ (realLogSubmodule K U), Module.finrank_fintype_fun_eq_card]
  have hrank_sum := LinearMap.finrank_range_add_finrank_ker f
  have hrank_ker : Module.finrank ℤ (LinearMap.ker f) = 0 := by
    rw [hrank_range, hU'.2.1] at hrank_sum
    omega
  have hfin_ker : Module.Finite ℤ (LinearMap.ker f) :=
    Module.Finite.iff_fg.mpr (isNoetherian_def.mp inferInstance _)
  have hdivU : Module.IsTorsionFree ℤ (Additive U) :=
    { isSMulRegular := fun {n} hn u v huv ↦ by
        change n • u = n • v at huv
        have hsub : n • (u - v) = 0 := by
          have : n • (u - v) = n • u - n • v := smul_sub n u v
          rw [this, huv, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hn.ne_zero) }
  have hker_bot : LinearMap.ker f = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    exact hrank_ker
  have hf_inj : Function.Injective f := LinearMap.ker_eq_bot.mp hker_bot
  intro u v huv
  exact Additive.ofMul.injective (hf_inj huv)

/-- Only finitely many elements of an admissible subgroup `U` have real-log image inside any
closed ball `Metric.closedBall 0 r`. -/
theorem finite_preimage_closedBall (hs : 0 < nrRealPlaces K) (hU : IsAdmissibleSubgroup K U)
    (r : ℝ) :
    Set.Finite { u : U |
      NumberField.Units.realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ)) ∈ Metric.closedBall 0 r } := by
  have hU' := (isAdmissibleSubgroup_iff _).mp hU
  let g : U → ({ w : InfinitePlace K // IsReal w } → ℝ) :=
    fun u ↦ NumberField.Units.realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ))
  have hg_inj : Function.Injective g := hU.injective_realLogProj hs
  have hdisc : DiscreteTopology (realLogSubmodule K U) := hU'.2.2.1
  have hclosed :
      IsClosed (realLogSubmodule K U : Set ({ w : InfinitePlace K // IsReal w } → ℝ)) := by
    have _ : DiscreteTopology (realLogSubmodule K U).toAddSubgroup := hdisc
    exact (realLogSubmodule K U).toAddSubgroup.isClosed_of_discreteTopology
  have hfin_inter :
      Set.Finite (Metric.closedBall (0 : { w : InfinitePlace K // IsReal w } → ℝ) r ∩
        (realLogSubmodule K U : Set ({ w : InfinitePlace K // IsReal w } → ℝ))) :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall hclosed
  refine hfin_inter.preimage hg_inj.injOn |>.subset fun u hu ↦ ?_
  refine ⟨hu, (mem_realLogSubmodule_iff).mpr ⟨u.val, u.property, rfl⟩⟩

/-- For any admissible subgroup `U`, there exists a radius `R : ℝ` such that every vector in
`{ w : InfinitePlace K // IsReal w } → ℝ` can be translated by the real-log image of some element
of `U` into `Metric.closedBall 0 R`. -/
theorem exists_add_mem_closedBall (hU : IsAdmissibleSubgroup K U) :
    ∃ R : ℝ, ∀ y : ({ w : InfinitePlace K // IsReal w } → ℝ),
      ∃ u : U, y + NumberField.Units.realLogProj K (Additive.ofMul (u : (𝓞 K)ˣ)) ∈
        Metric.closedBall 0 R := by
  have hU' := (isAdmissibleSubgroup_iff _).mp hU
  let V := { w : InfinitePlace K // IsReal w } → ℝ
  let L := realLogSubmodule K U
  have hdisc : DiscreteTopology L := hU'.2.2.1
  have hlat : IsZLattice ℝ L := hU.isZLattice
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b₀ := Module.Free.chooseBasis ℤ L
  let b := b₀.ofZLatticeBasis ℝ
  refine ⟨∑ i, ‖b i‖, fun y ↦ ?_⟩
  have hfloor_mem : -(ZSpan.floor b y : V) ∈ L :=
    Submodule.neg_mem L ((b₀.ofZLatticeBasis_span ℝ).le (Submodule.coe_mem (ZSpan.floor b y)))
  obtain ⟨u, huU, hu_eq⟩ := (mem_realLogSubmodule_iff).mp hfloor_mem
  refine ⟨⟨u, huU⟩, ?_⟩
  rw [mem_closedBall_zero_iff]
  have hsum : y + NumberField.Units.realLogProj K (Additive.ofMul u) = ZSpan.fract b y := by
    rw [hu_eq, ZSpan.fract_apply, sub_eq_add_neg]
  rw [hsum]
  exact ZSpan.norm_fract_le b y

end IsAdmissibleSubgroup

/-! ### Existence of Admissible Unit Subgroups -/

/-- Any number field with at least one real infinite place and at least one complex infinite place
admits an admissible unit subgroup. -/
theorem exists_isAdmissibleSubgroup (K : Type*) [Field K] [NumberField K]
    (hs : 0 < nrRealPlaces K) (ht : 0 < nrComplexPlaces K) :
    ∃ U : Subgroup (𝓞 K)ˣ, IsAdmissibleSubgroup K U := by
  classical
  let V := { w : InfinitePlace K // IsReal w } → ℝ
  let H : Submodule ℝ (InfinitePlace K → ℝ) :=
    { carrier := { x | ∑ w : InfinitePlace K, x w = 0 }
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib]
        rw [hx, hy, add_zero]
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [hx, mul_zero] }
  have hH_le_full : H ≤ Submodule.span ℝ (Set.range (NumberField.Units.fullLogMap K)) := by
    intro x hx
    have hx_sum : ∑ w : InfinitePlace K, x w = 0 := hx
    let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
    let y : NumberField.Units.dirichletUnitTheorem.logSpace K := fun w ↦ x w.val
    have hy_span :
        y ∈ Submodule.span ℝ (NumberField.Units.unitLattice K :
          Set (NumberField.Units.dirichletUnitTheorem.logSpace K)) := by
      rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top K]
      exact Submodule.mem_top
    have hlat_sub :
        (NumberField.Units.unitLattice K :
          Set (NumberField.Units.dirichletUnitTheorem.logSpace K)) ⊆
          Set.range (NumberField.Units.logEmbedding K) := by
      rintro z ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (Submodule.span_mono hlat_sub hy_span)
    let z : InfinitePlace K → ℝ := c.sum (fun u a ↦ a • NumberField.Units.fullLogMap K u)
    have hz_span : z ∈ Submodule.span ℝ (Set.range (NumberField.Units.fullLogMap K)) :=
      Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩
    have hz_ne : ∀ w : { w : InfinitePlace K // w ≠ w₀ }, z w.val = x w.val := by
      intro w
      have hyw := congrFun hc w
      change (∑ u ∈ c.support, c u • NumberField.Units.fullLogMap K u) w.val = x w.val
      have hyw' : (∑ u ∈ c.support, c u • NumberField.Units.logEmbedding K u) w = y w := hyw
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyw' ⊢
      refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) hyw'
      rw [← ofMul_toMul u, NumberField.Units.fullLogMap_apply,
        NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
    have hz_sum : ∑ w : InfinitePlace K, z w = 0 := by
      change
        ∑ w : InfinitePlace K, (∑ u ∈ c.support, c u • NumberField.Units.fullLogMap K u) w = 0
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [← Finset.mul_sum, ← ofMul_toMul u, NumberField.Units.sum_fullLogMap, mul_zero]
    have hzx : z = x := by
      ext w
      by_cases hw : w = w₀
      · subst hw
        have h1 := Fintype.sum_eq_add_sum_subtype_ne z w₀
        have h2 := Fintype.sum_eq_add_sum_subtype_ne x w₀
        rw [hz_sum] at h1
        rw [hx_sum] at h2
        have hsub :
            (∑ i : { i : InfinitePlace K // i ≠ w₀ }, z i.val) =
              ∑ i : { i : InfinitePlace K // i ≠ w₀ }, x i.val :=
          Finset.sum_congr rfl fun i _ ↦ hz_ne i
        linarith
      · exact hz_ne ⟨w, hw⟩
    rwa [hzx] at hz_span
  let S : Set (InfinitePlace K → ℝ) :=
    { NumberField.Units.fullLogMap K (Additive.ofMul u) |
      u ∈ totallyPositiveIntegerUnits (K := K) }
  have hH_le_S : H ≤ Submodule.span ℝ S := by
    refine hH_le_full.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨u, rfl⟩
    set u₀ := Additive.toMul u
    have hu2 : u₀ ^ 2 ∈ totallyPositiveIntegerUnits := sq_mem_totallyPositiveIntegerUnits u₀
    have hlog2 :
        NumberField.Units.fullLogMap K (Additive.ofMul (u₀ ^ 2)) =
          (2 : ℝ) • NumberField.Units.fullLogMap K u := by
      have hof : Additive.ofMul (u₀ ^ 2) = (2 : ℕ) • u := by
        simp [u₀]
      rw [hof, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
    have hmem2 : NumberField.Units.fullLogMap K (Additive.ofMul (u₀ ^ 2)) ∈ Submodule.span ℝ S :=
      Submodule.subset_span ⟨u₀ ^ 2, hu2, rfl⟩
    have hsmul := Submodule.smul_mem (Submodule.span ℝ S) (2⁻¹ : ℝ) hmem2
    rwa [hlog2, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hsmul
  let res : (InfinitePlace K → ℝ) →ₗ[ℝ] V :=
    { toFun := fun x w ↦ x w.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T : Set V :=
    { NumberField.Units.realLogProj K (Additive.ofMul u) |
      u ∈ totallyPositiveIntegerUnits (K := K) }
  have hres_S : res '' S ⊆ T := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    ext w
    simp [res, NumberField.Units.fullLogMap_apply, NumberField.Units.realLogProj_apply,
      w.property.mult_eq_one]
  have hspan_T : Submodule.span ℝ T = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨wc⟩ := Fintype.card_pos_iff.mp ht
    have hwc_not_real : ¬ wc.val.IsReal := not_isReal_iff_isComplex.mpr wc.property
    let x : InfinitePlace K → ℝ := fun w ↦
      if hw : w.IsReal then v ⟨w, hw⟩
      else if w = wc.val then -(∑ r : { w : InfinitePlace K // IsReal w }, v r)
      else 0
    have hx_res : res x = v := by
      ext w
      have hw : w.val.IsReal := w.property
      simp [res, x, hw]
    have hx_H : x ∈ H := by
      change ∑ w : InfinitePlace K, x w = 0
      rw [← Fintype.sum_subtype_add_sum_subtype (IsReal (K := K)) x]
      have h1 : (∑ w : { w : InfinitePlace K // IsReal w }, x w.val) =
          ∑ w : { w : InfinitePlace K // IsReal w }, v w :=
        Finset.sum_congr rfl fun w _ ↦ by
          have hw : w.val.IsReal := w.property
          simp [x, hw]
      have h2 : (∑ w : { w : InfinitePlace K // ¬ IsReal w }, x w.val) =
          -(∑ r : { w : InfinitePlace K // IsReal w }, v r) := by
        rw [Finset.sum_eq_single ⟨wc.val, hwc_not_real⟩]
        · simp [x, hwc_not_real]
        · intro w _ hne
          have hne1 : ¬ w.val.IsReal := w.property
          have hne' : w.val ≠ wc.val := fun h ↦ hne (Subtype.ext h)
          simp [x, hne1, hne']
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [h1, h2, add_neg_cancel]
    have hx_span : x ∈ Submodule.span ℝ S := hH_le_S hx_H
    rw [← hx_res]
    exact Submodule.span_mono hres_S (Submodule.map_span res S ▸ Submodule.mem_map_of_mem hx_span)
  obtain ⟨t, ht_sub, ht_span, ht_lin⟩ := exists_linearIndependent ℝ T
  let e : Module.Basis t ℝ V :=
    Module.Basis.mk ht_lin (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span, hspan_T])
  have hfin_t : Finite t := ht_lin.finite
  let _ : Fintype t := Fintype.ofFinite t
  have hcard_t : Fintype.card t = nrRealPlaces K := by
    rw [← Module.finrank_eq_card_basis e, Module.finrank_fintype_fun_eq_card]
  let idxEquiv : t ≃ Fin (nrRealPlaces K) := Fintype.equivFinOfCardEq hcard_t
  let b : Module.Basis (Fin (nrRealPlaces K)) ℝ V := e.reindex idxEquiv
  have hb_mem : ∀ i, b i ∈ T := fun i ↦ by
    have h1 : b i = (idxEquiv.symm i : V) := by
      simp [b, e]
    rw [h1]
    exact ht_sub (idxEquiv.symm i).property
  choose u hu_mem hu_log using hb_mem
  let U : Subgroup (𝓞 K)ˣ := Subgroup.closure (Set.range u)
  refine ⟨U, ?_⟩
  rw [isAdmissibleSubgroup_iff]
  have hU_tp : U ≤ totallyPositiveIntegerUnits :=
    (Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr hu_mem)
  have hsub_eq : realLogSubmodule K U = Submodule.span ℤ (Set.range b) := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨v, hvU, rfl⟩ := mem_realLogSubmodule_iff.mp hx
      refine Subgroup.closure_induction
        (p := fun y _ ↦ NumberField.Units.realLogProj K (Additive.ofMul y) ∈
          Submodule.span ℤ (Set.range b))
        (mem := fun y hy ↦ by
          obtain ⟨i, rfl⟩ := hy
          rw [hu_log i]
          exact Submodule.subset_span ⟨i, rfl⟩)
        (one := by simp [zero_mem])
        (mul := fun a c _ _ ha hc ↦ by
          rw [ofMul_mul, map_add]
          exact add_mem ha hc)
        (inv := fun a _ ha ↦ by
          rw [ofMul_inv, map_neg]
          exact neg_mem ha)
        hvU
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← hu_log i]
      exact mem_realLogSubmodule_iff.mpr ⟨u i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  have hdisc : DiscreteTopology (realLogSubmodule K U) := by
    rw [hsub_eq]
    infer_instance
  have hspan_real : Submodule.span ℝ (realLogSubmodule K U : Set V) = ⊤ := by
    rw [hsub_eq]
    exact ZSpan.span_top b
  have hfinrank : Module.finrank ℤ (Additive U) = nrRealPlaces K := by
    let gen : Fin (nrRealPlaces K) → Additive U :=
      fun i ↦ Additive.ofMul ⟨u i, Subgroup.subset_closure ⟨i, rfl⟩⟩
    let g : (Fin (nrRealPlaces K) → ℤ) →ₗ[ℤ] Additive U :=
      { toFun := fun c ↦ ∑ i, c i • gen i
        map_add' := fun c d ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hg_surj : Function.Surjective g := by
      intro v
      have hv_mem : (Additive.toMul v).val ∈ U := (Additive.toMul v).property
      suffices ∃ c : Fin (nrRealPlaces K) → ℤ,
          g c = Additive.ofMul ⟨(Additive.toMul v).val, hv_mem⟩ by
        obtain ⟨c, hc⟩ := this
        exact ⟨c, hc.trans (by simp)⟩
      refine Subgroup.closure_induction
        (p := fun x hx ↦ ∃ c : Fin (nrRealPlaces K) → ℤ, g c = Additive.ofMul ⟨x, hx⟩)
        (mem := fun y hy ↦ by
          obtain ⟨i, rfl⟩ := hy
          refine ⟨Pi.single i 1, ?_⟩
          simp only [g, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul])
        (one := ⟨0, by simp [g]; rfl⟩)
        (mul := fun a c _ _ ha hc ↦ by
          obtain ⟨ca, hca⟩ := ha
          obtain ⟨cc, hcc⟩ := hc
          refine ⟨ca + cc, ?_⟩
          rw [map_add, hca, hcc]
          rfl)
        (inv := fun a _ ha ↦ by
          obtain ⟨ca, hca⟩ := ha
          refine ⟨-ca, ?_⟩
          rw [map_neg, hca]
          rfl)
        hv_mem
    have hfinU : Module.Finite ℤ (Additive U) := Module.Finite.of_surjective g hg_surj
    have hfin_le : Module.finrank ℤ (Additive U) ≤ nrRealPlaces K := by
      simpa [Module.finrank_fintype_fun_eq_card] using
        LinearMap.finrank_le_finrank_of_surjective hg_surj
    let projU : Additive U →ₗ[ℤ] V :=
      { toFun := fun v ↦
          NumberField.Units.realLogProj K (Additive.ofMul ((Additive.toMul v : U) : (𝓞 K)ˣ))
        map_add' := fun a b ↦ by
          simp only [toMul_add, Subgroup.coe_mul, ofMul_mul, map_add]
        map_smul' := fun n a ↦ by
          simp only [toMul_zsmul, SubgroupClass.coe_zpow, ofMul_zpow, map_zsmul,
            RingHom.id_apply] }
    have hrange_projU : LinearMap.range projU = realLogSubmodule K U := by
      ext x
      rw [LinearMap.mem_range, mem_realLogSubmodule_iff]
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨(Additive.toMul v : U), (Additive.toMul v).property, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨Additive.ofMul ⟨v, hv⟩, rfl⟩
    have hlat : IsZLattice ℝ (realLogSubmodule K U) :=
      @IsZLattice.mk _ _ _ _ _ _ hdisc hspan_real
    have hrank_range : Module.finrank ℤ (LinearMap.range projU) = nrRealPlaces K := by
      rw [hrange_projU, ZLattice.rank ℝ (realLogSubmodule K U), Module.finrank_fintype_fun_eq_card]
    have hrank_sum := LinearMap.finrank_range_add_finrank_ker projU
    have hrank_ker : Module.finrank ℤ (LinearMap.ker projU) = 0 := by
      rw [hrank_range] at hrank_sum
      omega
    let inclTP : Additive U →ₗ[ℤ] Additive (totallyPositiveIntegerUnits (K := K)) :=
      { toFun := fun v ↦
          Additive.ofMul ⟨((Additive.toMul v : U) : (𝓞 K)ˣ), hU_tp (Additive.toMul v).property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun n v ↦ by
          simp only [toMul_zsmul, SubgroupClass.coe_zpow, RingHom.id_apply]
          rfl }
    have hinclTP : Function.Injective inclTP := fun v₁ v₂ hv ↦ by
      have h1 : ((Additive.toMul v₁ : U) : (𝓞 K)ˣ) = ((Additive.toMul v₂ : U) : (𝓞 K)ˣ) :=
        congrArg (fun x : Additive (totallyPositiveIntegerUnits (K := K)) ↦
          ((Additive.toMul x : totallyPositiveIntegerUnits (K := K)) : (𝓞 K)ˣ)) hv
      exact Additive.toMul.injective (Subtype.ext h1)
    have _ := noZeroSMulDivisors_additive_totallyPositiveIntegerUnits hs
    have hntfU : NoZeroSMulDivisors ℤ (Additive U) :=
      Function.Injective.noZeroSMulDivisors inclTP hinclTP (map_zero inclTP)
        (fun c x ↦ map_zsmul inclTP c x)
    have hdivU : Module.IsTorsionFree ℤ (Additive U) :=
      { isSMulRegular := fun {n} hn v₁ v₂ hv ↦ by
          change n • v₁ = n • v₂ at hv
          have hsub : n • (v₁ - v₂) = 0 := by
            have : n • (v₁ - v₂) = n • v₁ - n • v₂ := smul_sub n v₁ v₂
            rw [this, hv, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hn.ne_zero) }
    have hfin_ker : Module.Finite ℤ (LinearMap.ker projU) :=
      Module.Finite.iff_fg.mpr (isNoetherian_def.mp inferInstance _)
    have hker_bot : LinearMap.ker projU = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      exact hrank_ker
    have hproj_inj : Function.Injective projU := LinearMap.ker_eq_bot.mp hker_bot
    have equivProj : Additive U ≃ₗ[ℤ] LinearMap.range projU :=
      LinearEquiv.ofBijective projU.rangeRestrict
        ⟨fun v₁ v₂ hv ↦ hproj_inj (congrArg Subtype.val hv), fun ⟨_, v, rfl⟩ ↦ ⟨v, rfl⟩⟩
    rw [equivProj.finrank_eq, hrank_range]
  exact ⟨hU_tp, hfinrank, hdisc, hspan_real⟩

/-! ### Existence of Number Fields of Arbitrary Mixed Signature -/

section SignatureExistence

open Polynomial

private theorem natDegree_iterate_derivative_le {F : Type*} [Field F] (f : F[X]) (k : ℕ) :
    (derivative^[k] f).natDegree ≤ f.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_derivative_le _).trans (by omega)

private theorem iterate_derivative_add {R : Type*} [CommRing R] (f g : R[X]) (k : ℕ) :
    derivative^[k] (f + g) = derivative^[k] f + derivative^[k] g := by
  induction k generalizing f g with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply, derivative_add, ih]

private theorem iterate_derivative_C_mul {R : Type*} [CommRing R] (c : R) (f : R[X]) (k : ℕ) :
    derivative^[k] (C c * f) = C c * derivative^[k] f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply, derivative_C_mul, ih]

private theorem card_roots_toFinset_le_iterate_derivative (f : ℝ[X]) (k : ℕ) :
    f.roots.toFinset.card ≤ (derivative^[k] f).roots.toFinset.card + k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact f.card_roots_toFinset_le_derivative.trans (by have := ih (derivative f); omega)

private theorem int_prod_Icc_sign_and_abs (s k : ℕ) (hk : k ≤ s) :
    ∃ A : ℤ, 1 ≤ A ∧
      (∏ j ∈ Finset.Icc 1 s, (2 * (k : ℤ) + 1 - 2 * (j : ℤ))) = (-1 : ℤ) ^ (s - k) * A := by
  classical
  let f : ℕ → ℤ := fun j ↦ 2 * (k : ℤ) + 1 - 2 * (j : ℤ)
  have hprod_pos : 1 ≤ ∏ j ∈ Finset.Icc 1 s, |f j| := by
    induction Finset.Icc 1 s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have hne : f a ≠ 0 := by
        dsimp only [f]
        omega
      exact one_le_mul_of_one_le_of_one_le (Int.one_le_abs hne) ih
  refine ⟨∏ j ∈ Finset.Icc 1 s, |f j|, hprod_pos, ?_⟩
  have hsplit :
      (∏ j ∈ Finset.Icc 1 s, f j) =
        (∏ j ∈ Finset.Icc 1 s, if f j < 0 then (-1 : ℤ) else 1) *
          ∏ j ∈ Finset.Icc 1 s, |f j| := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with hlt
    · rw [abs_of_neg hlt, neg_one_mul, neg_neg]
    · rw [abs_of_nonneg (not_lt.mp hlt), one_mul]
  rw [hsplit]
  congr 1
  have hfilter :
      Finset.filter (fun j ↦ f j < 0) (Finset.Icc 1 s) = Finset.Icc (k + 1) s := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, f]
    omega
  have hprod_ite :
      (∏ j ∈ Finset.Icc 1 s, if f j < 0 then (-1 : ℤ) else 1) =
        (-1 : ℤ) ^ (Finset.filter (fun j ↦ f j < 0) (Finset.Icc 1 s)).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [hprod_ite, hfilter, Nat.card_Icc]
  congr 1
  omega

/-- For any positive integers `s` and `t`, there exists a number field `K` with `s` real places
and `t` complex places. -/
theorem exists_numberField_with_signature (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      nrRealPlaces K = s ∧ nrComplexPlaces K = t := by
  classical
  let P : ℤ[X] := ∏ j ∈ Finset.Icc 1 s, (X - C (2 * (j : ℤ)))
  have hP_monic : P.Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  have hP_deg : P.natDegree = s := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  let Pℝ : ℝ[X] := P.map (algebraMap ℤ ℝ)
  have hPℝ_monic : Pℝ.Monic := hP_monic.map _
  have hPℝ_deg : Pℝ.natDegree = s := (hP_monic.natDegree_map (algebraMap ℤ ℝ)).trans hP_deg
  let R : ℤ[X] := X ^ 2 * derivative P + C (2 * (t : ℤ)) * X * P
  let Rℝ : ℝ[X] := R.map (algebraMap ℤ ℝ)
  have hRℝ_eq : Rℝ = X ^ 2 * derivative Pℝ + C (2 * (t : ℝ)) * X * Pℝ := by
    simp only [Rℝ, R, Pℝ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, derivative_map]
    simp
  let E : ℝ[X] := derivative^[s - 1] Rℝ
  have hE_deg : E.natDegree ≤ 2 := by
    have hd1 : (X ^ 2 * derivative Pℝ).natDegree ≤ s + 1 := by
      refine natDegree_mul_le.trans ?_
      have hdP : (derivative Pℝ).natDegree ≤ s - 1 := by
        rw [← hPℝ_deg]
        exact natDegree_derivative_le Pℝ
      have hx2 : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := natDegree_X_pow_le 2
      omega
    have hd2 : (C (2 * (t : ℝ)) * X * Pℝ).natDegree ≤ s + 1 := by
      refine natDegree_mul_le.trans ?_
      have hcx : (C (2 * (t : ℝ)) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega
    have hRℝ_deg : Rℝ.natDegree ≤ s + 1 := by
      rw [hRℝ_eq]
      exact (natDegree_add_le _ _).trans (max_le hd1 hd2)
    exact (natDegree_iterate_derivative_le Rℝ (s - 1)).trans (by omega)
  have hE_coeff2 : 1 ≤ E.coeff 2 := by
    rw [coeff_iterate_derivative]
    have hidx : 2 + (s - 1) = s + 1 := by omega
    rw [hidx]
    have hcoeff_R : Rℝ.coeff (s + 1) = (s : ℝ) + 2 * (t : ℝ) := by
      rw [hRℝ_eq, coeff_add]
      have hc1 : (X ^ 2 * derivative Pℝ).coeff (s + 1) = (s : ℝ) := by
        have hs1 : s + 1 = (s - 1) + 2 := by omega
        rw [hs1, mul_comm, coeff_mul_X_pow, coeff_derivative]
        have hdeg_eq : s - 1 + 1 = Pℝ.natDegree := by omega
        rw [hdeg_eq, ← leadingCoeff, hPℝ_monic.leadingCoeff, one_mul]
        have hs_nat : (s - 1 : ℕ) + 1 = s := by omega
        exact_mod_cast hs_nat
      have hc2 : (C (2 * (t : ℝ)) * X * Pℝ).coeff (s + 1) = 2 * (t : ℝ) := by
        rw [mul_assoc, coeff_C_mul, mul_comm X Pℝ, coeff_mul_X, ← hPℝ_deg]
        change 2 * ↑t * Pℝ.leadingCoeff = 2 * ↑t
        rw [hPℝ_monic.leadingCoeff, mul_one]
      rw [hc1, hc2]
    have hdesc : 1 ≤ ((s + 1).descFactorial (s - 1) : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos).mpr (by omega : s - 1 ≤ s + 1)
    have hst : (1 : ℝ) ≤ (s : ℝ) + 2 * (t : ℝ) := by
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    rw [hcoeff_R, nsmul_eq_mul]
    nlinarith
  have hE_lower : ∀ x : ℝ, -(|E.coeff 1| ^ 2 + |E.coeff 0|) ≤ E.eval x := by
    intro x
    have heval : E.eval x = E.coeff 0 + E.coeff 1 * x + E.coeff 2 * x ^ 2 := by
      have hlt : E.natDegree < 3 := lt_of_le_of_lt hE_deg (by decide)
      rw [eval_eq_sum_range' hlt]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, mul_one, pow_one]
    have hx2 : x ^ 2 ≤ E.coeff 2 * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) hE_coeff2
    have h0 : -|E.coeff 0| ≤ E.coeff 0 := neg_abs_le (E.coeff 0)
    have h1 : -|E.coeff 1| * |x| ≤ E.coeff 1 * x := by
      rw [neg_mul, ← abs_mul]
      exact neg_abs_le (E.coeff 1 * x)
    have hquad : -(|E.coeff 1| ^ 2) ≤ x ^ 2 - |E.coeff 1| * |x| := by
      nlinarith [sq_nonneg (|x| - |E.coeff 1|), abs_nonneg x, abs_nonneg (E.coeff 1), sq_abs x]
    linarith
  let N : ℕ := Nat.ceil (|E.coeff 1| ^ 2 + |E.coeff 0|) + 2
  let M : ℤ := 2 * (N : ℤ)
  have hM_ge4 : (4 : ℤ) ≤ M := by
    have hN2 : 2 ≤ N := Nat.le_add_left 2 _
    omega
  let Q : ℤ[X] := P * (X ^ 2 + C M) ^ t - C 2
  have hG_monic : (X ^ 2 + C M : ℤ[X]).Monic := monic_X_pow_add_C M (by decide)
  have hG_deg : (X ^ 2 + C M : ℤ[X]).natDegree = 2 := natDegree_X_pow_add_C
  have hGt_monic : ((X ^ 2 + C M) ^ t : ℤ[X]).Monic := hG_monic.pow t
  have hGt_deg : ((X ^ 2 + C M) ^ t : ℤ[X]).natDegree = 2 * t := by
    rw [hG_monic.natDegree_pow, hG_deg, mul_comm]
  have hPG_monic : (P * (X ^ 2 + C M) ^ t).Monic := hP_monic.mul hGt_monic
  have hPG_deg : (P * (X ^ 2 + C M) ^ t).natDegree = s + 2 * t := by
    rw [hP_monic.natDegree_mul' hGt_monic.ne_zero, hP_deg, hGt_deg]
  have hQ_monic : Q.Monic := by
    refine Monic.sub_of_left hPG_monic ?_
    rw [degree_C (by decide : (2 : ℤ) ≠ 0), degree_eq_natDegree hPG_monic.ne_zero, hPG_deg]
    exact_mod_cast (by omega : 0 < s + 2 * t)
  have hQ_deg : Q.natDegree = s + 2 * t := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hPG_deg
    · rw [natDegree_C, hPG_deg]
      omega
  have hQ_irr : Irreducible Q := by
    refine irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)}) ?_ ?_ ?_ ?_ ?_
      (Monic.isPrimitive hQ_monic)
    · exact (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    · rw [hQ_monic.leadingCoeff, Ideal.mem_span_singleton]
      omega
    · intro n hn
      have hn_nat : n < s + 2 * t := by
        rw [degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hn
        exact Nat.cast_lt.mp hn
      let φ₂ := Int.castRingHom (ZMod 2)
      have hmap2 : Q.map φ₂ = X ^ (s + 2 * t) := by
        have h22 : φ₂ 2 = 0 := by decide
        have hM2 : φ₂ M = 0 := by
          rw [show M = 2 * (N : ℤ) from rfl, map_mul, h22, zero_mul]
        have hj2 : ∀ j : ℕ, φ₂ (2 * (j : ℤ)) = 0 := fun j ↦ by
          rw [map_mul, h22, zero_mul]
        simp only [Q, P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_add, Polynomial.map_prod, Polynomial.map_X, Polynomial.map_C, hM2,
          h22, map_zero, add_zero, sub_zero]
        have hprodX : (∏ j ∈ Finset.Icc 1 s, (X - C (φ₂ (2 * (j : ℤ))))) = X ^ s := by
          trans ∏ _j ∈ Finset.Icc 1 s, (X : (ZMod 2)[X])
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [hj2 j, map_zero, sub_zero]
          · simp [Finset.prod_const, Nat.card_Icc]
        rw [hprodX, ← pow_mul, ← pow_add]
      have hcoeff2 : (Q.coeff n : ZMod 2) = 0 := by
        change φ₂ (Q.coeff n) = 0
        rw [← coeff_map, hmap2, coeff_X_pow, ite_eq_right hn_nat.ne]
      rw [Ideal.mem_span_singleton]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.coeff n) 2).mp hcoeff2
    · rw [degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]
      exact_mod_cast (by omega : 0 < s + 2 * t)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have h0_eval : Q.coeff 0 =
          (∏ j ∈ Finset.Icc 1 s, (0 - 2 * (j : ℤ))) * (0 ^ 2 + M) ^ t - 2 := by
        rw [coeff_zero_eq_eval_zero]
        simp [Q, P, eval_prod]
      have hdvdP : (2 : ℤ) ∣ ∏ j ∈ Finset.Icc 1 s, (0 - 2 * (j : ℤ)) := by
        refine dvd_trans (by decide : (2 : ℤ) ∣ 0 - 2 * (1 : ℤ)) ?_
        exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)
      have hdvdG : (2 : ℤ) ∣ (0 ^ 2 + M) ^ t := by
        have h2M : (2 : ℤ) ∣ 0 ^ 2 + M := ⟨N, by omega⟩
        exact dvd_pow h2M ht.ne'
      have hdvd4 : (2 : ℤ) ^ 2 ∣ (∏ j ∈ Finset.Icc 1 s, (0 - 2 * (j : ℤ))) * (0 ^ 2 + M) ^ t := by
        rw [sq]
        exact mul_dvd_mul hdvdP hdvdG
      rw [h0_eval]
      rintro ⟨k₂, hk₂⟩
      rcases hdvd4 with ⟨k₁, hk₁⟩
      omega
  let Qℚ : ℚ[X] := Q.map (algebraMap ℤ ℚ)
  have hQℚ_irr : Irreducible Qℚ :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (Monic.isPrimitive hQ_monic)).mp hQ_irr
  have hQℚ_deg : Qℚ.natDegree = s + 2 * t := by
    rw [Monic.natDegree_map hQ_monic _, hQ_deg]
  let Qℝ : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have hQℝ_monic : Qℝ.Monic := hQ_monic.map _
  have hQℝ_eq : Qℝ = Pℝ * (X ^ 2 + C (M : ℝ)) ^ t - C 2 := by
    simp only [Qℝ, Q, Pℝ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hQℝ_odd_sign : ∀ k : ℕ, k ≤ s →
      (Even (s - k) → 0 < Qℝ.eval ((2 * k + 1 : ℕ) : ℝ)) ∧
      (Odd (s - k) → Qℝ.eval ((2 * k + 1 : ℕ) : ℝ) < 0) := by
    intro k hk
    obtain ⟨A, hA1, hPA⟩ := int_prod_Icc_sign_and_abs s k hk
    have hevalP : Pℝ.eval ((2 * k + 1 : ℕ) : ℝ) = (-1 : ℝ) ^ (s - k) * (A : ℝ) := by
      have hP_int : P.eval (2 * (k : ℤ) + 1) = (-1 : ℤ) ^ (s - k) * A := by
        simpa [P, eval_prod] using hPA
      have hx_eq : ((2 * k + 1 : ℕ) : ℝ) = algebraMap ℤ ℝ (2 * (k : ℤ) + 1) := by
        push_cast
        rfl
      rw [hx_eq, eval_map, eval₂_hom, hP_int]
      simp only [map_mul, map_pow, map_neg, map_one, eq_intCast]
    have hevalQ : Qℝ.eval ((2 * k + 1 : ℕ) : ℝ) =
        (-1 : ℝ) ^ (s - k) * (A : ℝ) * (((2 * k + 1 : ℕ) : ℝ) ^ 2 + (M : ℝ)) ^ t - 2 := by
      rw [hQℝ_eq]
      simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C]
      rw [hevalP, mul_assoc]
    have hA_real : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    have hB_real : (4 : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) ^ 2 + (M : ℝ)) ^ t := by
      have hbase : (4 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ 2 + (M : ℝ) := by
        have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
        nlinarith [sq_nonneg (((2 * k + 1 : ℕ) : ℝ))]
      calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ t := pow_le_pow_right₀ (by norm_num) ht
        _ ≤ (((2 * k + 1 : ℕ) : ℝ) ^ 2 + (M : ℝ)) ^ t := pow_le_pow_left₀ (by norm_num) hbase t
    have hAB : (4 : ℝ) ≤ (A : ℝ) * (((2 * k + 1 : ℕ) : ℝ) ^ 2 + (M : ℝ)) ^ t := by
      nlinarith
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · rw [heven.neg_one_pow, one_mul] at hevalQ
      linarith
    · rw [hodd.neg_one_pow, neg_one_mul] at hevalQ
      linarith
  have hroots_ge : s ≤ Qℝ.roots.toFinset.card := by
    have hex : ∀ k ∈ Finset.range s,
        ∃ r ∈ Set.Ioo (2 * (k : ℝ) + 1) (2 * ((k + 1 : ℕ) : ℝ) + 1), Qℝ.eval r = 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hle : (2 * (k : ℝ) + 1) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        linarith
      have h1 := hQℝ_odd_sign k hk.le
      have h2 := hQℝ_odd_sign (k + 1) hk
      have hpar : (Even (s - k) ∧ Odd (s - (k + 1))) ∨ (Odd (s - k) ∧ Even (s - (k + 1))) := by
        have hsub : s - k = (s - (k + 1)) + 1 := by omega
        rcases Nat.even_or_odd (s - (k + 1)) with he | ho
        · exact Or.inr ⟨hsub ▸ he.add_one, he⟩
        · exact Or.inl ⟨hsub ▸ ho.add_one, ho⟩
      rcases hpar with ⟨he1, ho2⟩ | ⟨ho1, he2⟩
      · have hy1 : (2 * k + 1 : ℕ) = (2 * (k : ℝ) + 1) := by push_cast; rfl
        have hy2 : (2 * (k + 1) + 1 : ℕ) = (2 * ((k + 1 : ℕ) : ℝ) + 1) := by push_cast; rfl
        have ha : 0 < Qℝ.eval (2 * (k : ℝ) + 1) := hy1 ▸ h1.1 he1
        have hb : Qℝ.eval (2 * ((k + 1 : ℕ) : ℝ) + 1) < 0 := hy2 ▸ h2.2 ho2
        exact intermediate_value_Ioo' hle Qℝ.continuous.continuousOn ⟨hb, ha⟩
      · have hy1 : (2 * k + 1 : ℕ) = (2 * (k : ℝ) + 1) := by push_cast; rfl
        have hy2 : (2 * (k + 1) + 1 : ℕ) = (2 * ((k + 1 : ℕ) : ℝ) + 1) := by push_cast; rfl
        have ha : Qℝ.eval (2 * (k : ℝ) + 1) < 0 := hy1 ▸ h1.2 ho1
        have hb : 0 < Qℝ.eval (2 * ((k + 1 : ℕ) : ℝ) + 1) := hy2 ▸ h2.1 he2
        exact intermediate_value_Ioo hle Qℝ.continuous.continuousOn ⟨ha, hb⟩
    choose r hr_mem hr_root using hex
    let rFin : Fin s → ℝ := fun i ↦ r i.val (Finset.mem_range.mpr i.isLt)
    have hr_inj : Function.Injective rFin := by
      intro i j hij
      by_contra hne
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hi := (hr_mem i.val (Finset.mem_range.mpr i.isLt)).2
        have hj := (hr_mem j.val (Finset.mem_range.mpr j.isLt)).1
        have hle : (2 * ((i.val + 1 : ℕ) : ℝ) + 1) ≤ 2 * (j.val : ℝ) + 1 := by
          have : i.val + 1 ≤ j.val := hlt
          exact_mod_cast (by omega : 2 * (i.val + 1) + 1 ≤ 2 * j.val + 1)
        have hlt_r : rFin i < rFin j := hi.trans (hle.trans_lt hj)
        exact hlt_r.ne hij
      · exact hne (Fin.ext heq)
      · have hj := (hr_mem j.val (Finset.mem_range.mpr j.isLt)).2
        have hi := (hr_mem i.val (Finset.mem_range.mpr i.isLt)).1
        have hle : (2 * ((j.val + 1 : ℕ) : ℝ) + 1) ≤ 2 * (i.val : ℝ) + 1 := by
          have : j.val + 1 ≤ i.val := hgt
          exact_mod_cast (by omega : 2 * (j.val + 1) + 1 ≤ 2 * i.val + 1)
        have hlt_r : rFin j < rFin i := hj.trans (hle.trans_lt hi)
        exact hlt_r.ne hij.symm
    have hr_sub : Finset.univ.image rFin ⊆ Qℝ.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      rw [Multiset.mem_toFinset, mem_roots hQℝ_monic.ne_zero, IsRoot]
      exact hr_root i.val (Finset.mem_range.mpr i.isLt)
    calc s = (Finset.univ : Finset (Fin s)).card := (Finset.card_fin s).symm
      _ = (Finset.univ.image rFin).card := (Finset.card_image_of_injective _ hr_inj).symm
      _ ≤ Qℝ.roots.toFinset.card := Finset.card_le_card hr_sub
  have hroots_le : Qℝ.roots.toFinset.card ≤ s := by
    let B : ℝ[X] := derivative Pℝ * (X ^ 2 + C (M : ℝ)) + C (2 * (t : ℝ)) * X * Pℝ
    have hdQ : derivative Qℝ = (X ^ 2 + C (M : ℝ)) ^ (t - 1) * B := by
      rw [hQℝ_eq, derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_pow]
      have hdX2M : derivative (X ^ 2 + C (M : ℝ)) = C 2 * X := by
        simp only [derivative_add, derivative_X_pow, Nat.cast_ofNat, derivative_C, add_zero]
        ring
      have hpow_t :
          (X ^ 2 + C (M : ℝ)) ^ t = (X ^ 2 + C (M : ℝ)) ^ (t - 1) * (X ^ 2 + C (M : ℝ)) := by
        rw [← pow_succ, Nat.sub_add_cancel ht]
      rw [hdX2M]
      conv_lhs =>
        lhs
        rw [hpow_t]
      simp only [B, map_mul]
      ring
    have hB_eq : B = C (M : ℝ) * derivative Pℝ + Rℝ := by
      rw [hRℝ_eq]
      simp only [B]
      ring
    have hDsB : derivative^[s - 1] B = C (M : ℝ) * C (s.factorial : ℝ) + E := by
      rw [hB_eq, iterate_derivative_add, iterate_derivative_C_mul,
        ← Function.iterate_succ_apply derivative (s - 1) Pℝ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hs]
      have hDsP : derivative^[s] Pℝ = C (s.factorial : ℝ) := by
        have hdeg0 : (derivative^[s] Pℝ).natDegree ≤ 0 :=
          (natDegree_iterate_derivative_le Pℝ s).trans (by omega)
        rw [eq_C_of_natDegree_le_zero hdeg0, coeff_iterate_derivative, zero_add,
          Nat.descFactorial_self, nsmul_eq_mul]
        have hcoeff : Pℝ.coeff s = 1 := by
          rw [← hPℝ_deg, ← leadingCoeff, hPℝ_monic.leadingCoeff]
        rw [hcoeff, mul_one]
      rw [hDsP]
    have hDsB_pos : ∀ x : ℝ, 0 < (derivative^[s - 1] B).eval x := by
      intro x
      rw [hDsB, eval_add, eval_mul, eval_C, eval_C]
      have hfact : (1 : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_pos s
      have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hMs : (M : ℝ) ≤ (M : ℝ) * (s.factorial : ℝ) := le_mul_of_one_le_right hM_pos.le hfact
      have hM_gt : |E.coeff 1| ^ 2 + |E.coeff 0| < (M : ℝ) := by
        have hceil : |E.coeff 1| ^ 2 + |E.coeff 0| ≤ Nat.ceil (|E.coeff 1| ^ 2 + |E.coeff 0|) :=
          Nat.le_ceil _
        have hN_real : (Nat.ceil (|E.coeff 1| ^ 2 + |E.coeff 0|) : ℝ) + 2 = N := by
          push_cast [N]
          rfl
        have hM_real : (M : ℝ) = 2 * (N : ℝ) := by
          push_cast [M]
          rfl
        have hnonneg : 0 ≤ |E.coeff 1| ^ 2 + |E.coeff 0| := by positivity
        linarith
      have hEx := hE_lower x
      linarith
    have hDsB_roots : (derivative^[s - 1] B).roots.toFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hne : derivative^[s - 1] B ≠ 0 := fun h0 ↦ by
        have h := hDsB_pos 0
        rw [h0, eval_zero] at h
        exact lt_irrefl 0 h
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot] at hx
      exact (hDsB_pos x).ne' hx
    have hB_roots : B.roots.toFinset.card ≤ s - 1 := by
      have h := card_roots_toFinset_le_iterate_derivative B (s - 1)
      omega
    have hdQ_roots : (derivative Qℝ).roots.toFinset = B.roots.toFinset := by
      have hXM_pos : ∀ x : ℝ, 0 < (x ^ 2 + (M : ℝ)) ^ (t - 1) := fun x ↦ by
        have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
        exact pow_pos (by nlinarith [sq_nonneg x]) _
      have hB_ne : B ≠ 0 := fun h0 ↦ by
        have h := hDsB_pos 0
        rw [h0] at h
        have hiter0 : (derivative^[s - 1] (0 : ℝ[X])) = 0 := by
          induction s - 1 with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_zero]
        rw [hiter0, eval_zero] at h
        exact lt_irrefl 0 h
      have hdQ_ne : derivative Qℝ ≠ 0 := by
        rw [hdQ]
        refine mul_ne_zero (pow_ne_zero _ fun h0 ↦ ?_) hB_ne
        have h := congrArg (eval 0) h0
        simp only [eval_add, eval_pow, eval_X, eval_C, eval_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add] at h
        have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
        linarith
      ext x
      rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hdQ_ne, mem_roots hB_ne,
        IsRoot, IsRoot, hdQ, eval_mul, eval_pow, eval_add, eval_pow, eval_X, eval_C,
        mul_eq_zero, or_iff_right (hXM_pos x).ne']
    have hQ_le := Qℝ.card_roots_toFinset_le_derivative
    rw [hdQ_roots] at hQ_le
    omega
  have hroots_eq : Qℝ.roots.toFinset.card = s := le_antisymm hroots_le hroots_ge
  have hFact : Fact (Irreducible Qℚ) := ⟨hQℚ_irr⟩
  let K : Type := AdjoinRoot Qℚ
  have hreal : nrRealPlaces K = s := by
    have hQℝ_map : Qℝ = Qℚ.map (algebraMap ℚ ℝ) := by
      simp only [Qℝ, Qℚ, Polynomial.map_map]
      rfl
    let eReal : { φ : K →+* ℂ // ComplexEmbedding.IsReal φ } ≃ Qℝ.roots.toFinset :=
      { toFun := fun φ ↦ ⟨ComplexEmbedding.IsReal.embedding φ.property (AdjoinRoot.root Qℚ), by
          rw [Multiset.mem_toFinset, mem_roots hQℝ_monic.ne_zero, IsRoot, hQℝ_map, eval_map]
          apply Complex.ofReal_injective
          rw [Complex.ofReal_zero]
          change Complex.ofRealHom (eval₂ (algebraMap ℚ ℝ)
            (ComplexEmbedding.IsReal.embedding φ.property (AdjoinRoot.root Qℚ)) Qℚ) = 0
          rw [hom_eval₂]
          have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = φ.val.comp (AdjoinRoot.of Qℚ) :=
            RingHom.ext_rat _ _
          rw [hcomp]
          change eval₂ (φ.val.comp (AdjoinRoot.of Qℚ))
            ((ComplexEmbedding.IsReal.embedding φ.property (AdjoinRoot.root Qℚ) : ℝ) : ℂ) Qℚ = 0
          rw [ComplexEmbedding.IsReal.coe_embedding_apply, ← hom_eval₂]
          have h0 : eval₂ (AdjoinRoot.of Qℚ) (AdjoinRoot.root Qℚ) Qℚ = 0 :=
            AdjoinRoot.eval₂_root Qℚ
          rw [h0, map_zero]⟩
        invFun := fun r ↦
          ⟨Complex.ofRealHom.comp (AdjoinRoot.lift (algebraMap ℚ ℝ) r.val (by
            have hr : eval (r : ℝ) (Qℚ.map (algebraMap ℚ ℝ)) = 0 := by
              have hr0 := r.property
              rw [Multiset.mem_toFinset, mem_roots hQℝ_monic.ne_zero, IsRoot] at hr0
              exact hQℝ_map ▸ hr0
            rwa [eval_map] at hr)),
            ComplexEmbedding.isReal_iff.mpr (AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) (by
              simp [Complex.conj_ofReal]))⟩
        left_inv := fun φ ↦ by
          ext1
          refine AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) ?_
          simp [ComplexEmbedding.IsReal.coe_embedding_apply]
        right_inv := fun r ↦ by
          ext1
          apply Complex.ofReal_injective
          dsimp
          rw [ComplexEmbedding.IsReal.coe_embedding_apply, RingHom.coe_comp, Function.comp_apply,
            AdjoinRoot.lift_root, Complex.ofRealHom_eq_coe] }
    rw [← InfinitePlace.card_real_embeddings K, Fintype.card_congr eReal, Fintype.card_coe,
      hroots_eq]
  refine ⟨K, inferInstance, inferInstance, hreal, ?_⟩
  have hdegK : Module.finrank ℚ K = s + 2 * t := by
    rw [← hQℚ_deg, ← AdjoinRoot.powerBasis_dim hQℚ_irr.ne_zero,
      (AdjoinRoot.powerBasis hQℚ_irr.ne_zero).finrank]
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank K
  omega

end SignatureExistence

/-! ### Concrete Cubic Witness (`Cubic23`, signature `(1, 1)`) -/

section Cubic23Witness

open Polynomial

private theorem monic_cubic23_int : (X ^ 3 - X ^ 2 + 1 : ℤ[X]).Monic := by
  have h1 : (X ^ 3 - X ^ 2 : ℤ[X]).Monic :=
    (monic_X_pow 3).sub_of_left (by rw [degree_X_pow, degree_X_pow]; decide)
  refine h1.add_of_left ?_
  have hdeg : (X ^ 3 - X ^ 2 : ℤ[X]).natDegree = 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; decide),
      natDegree_X_pow]
  rw [degree_eq_natDegree h1.ne_zero, hdeg, degree_one]
  decide

private theorem irreducible_cubic23_int :
    Irreducible (X ^ 3 - X ^ 2 + 1 : ℤ[X]) := by
  let fℤ : ℤ[X] := X ^ 3 - X ^ 2 + 1
  let φ₂ := Int.castRingHom (ZMod 2)
  let f₂ : (ZMod 2)[X] := fℤ.map φ₂
  have hf₂_natDeg : f₂.natDegree = 3 := by
    rw [Monic.natDegree_map monic_cubic23_int]
    have hdeg : (X ^ 3 - X ^ 2 : ℤ[X]).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; decide),
        natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg, natDegree_one]; decide), hdeg]
  have hf₂_irr : Irreducible f₂ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hf₂_natDeg]; decide) fun x hx ↦ ?_
    rw [IsRoot, eval_map] at hx
    simp only [fℤ, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at hx
    fin_cases x <;> revert hx <;> decide
  exact Monic.irreducible_of_irreducible_map φ₂ fℤ monic_cubic23_int hf₂_irr

/-- The defining cubic polynomial `X ^ 3 - X ^ 2 + 1` over `ℚ` of discriminant `-23`. -/
noncomputable def cubic23Poly : ℚ[X] :=
  X ^ 3 - X ^ 2 + 1

/-- Definitional expansion of `cubic23Poly`. -/
theorem cubic23Poly_def : cubic23Poly = X ^ 3 - X ^ 2 + 1 := by
  rfl

/-- Irreducibility of `cubic23Poly` (`X ^ 3 - X ^ 2 + 1`) over `ℚ`. -/
theorem irreducible_cubic23Poly :
    Irreducible cubic23Poly := by
  rw [cubic23Poly_def]
  have hmap : (X ^ 3 - X ^ 2 + 1 : ℚ[X]) = (X ^ 3 - X ^ 2 + 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
    simp
  rw [hmap]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Monic.isPrimitive monic_cubic23_int)).mp irreducible_cubic23_int

/-- `Fact` instance witnessing `Irreducible cubic23Poly` for `AdjoinRoot cubic23Poly`. -/
instance instFactIrreducibleCubic23Poly : Fact (Irreducible cubic23Poly) :=
  ⟨irreducible_cubic23Poly⟩

/-- Concrete cubic number field `ℚ[X] / (X ^ 3 - X ^ 2 + 1)` of discriminant `-23` and
signature `(1, 1)`. -/
abbrev Cubic23Field : Type := AdjoinRoot cubic23Poly

private theorem root_cubic23_eq_zero :
    AdjoinRoot.root cubic23Poly ^ 3 -
      AdjoinRoot.root cubic23Poly ^ 2 + 1 = 0 := by
  have hr : eval₂ (AdjoinRoot.of cubic23Poly) (AdjoinRoot.root cubic23Poly)
      (X ^ 3 - X ^ 2 + 1) = 0 :=
    AdjoinRoot.eval₂_root cubic23Poly
  simpa only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] using hr

/-- Canonical algebraic integer generator `θ` of `Cubic23Field`, satisfying
`θ ^ 3 - θ ^ 2 + 1 = 0`. -/
noncomputable def cubic23Gen : 𝓞 Cubic23Field :=
  ⟨AdjoinRoot.root cubic23Poly, by
    refine ⟨X ^ 3 - X ^ 2 + 1, monic_cubic23_int, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    exact root_cubic23_eq_zero⟩

/-- Minimal polynomial over `ℤ` of `cubic23Gen`. -/
theorem cubic23Gen_minpoly :
    minpoly ℤ cubic23Gen = X ^ 3 - X ^ 2 + 1 := by
  have hint : IsIntegral ℤ cubic23Gen := by
    refine ⟨X ^ 3 - X ^ 2 + 1, monic_cubic23_int, ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    exact Subtype.ext root_cubic23_eq_zero
  apply map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ Cubic23Field hint]
  have hcoe :
      algebraMap (𝓞 Cubic23Field) Cubic23Field cubic23Gen =
        AdjoinRoot.root cubic23Poly :=
    rfl
  rw [hcoe]
  have hmonℚ : cubic23Poly.Monic := by
    rw [cubic23Poly_def]
    have h1 : (X ^ 3 - X ^ 2 : ℚ[X]).Monic :=
      (monic_X_pow 3).sub_of_left (by rw [degree_X_pow, degree_X_pow]; decide)
    refine h1.add_of_left ?_
    have hdeg : (X ^ 3 - X ^ 2 : ℚ[X]).natDegree = 3 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X_pow]; decide),
        natDegree_X_pow]
    rw [degree_eq_natDegree h1.ne_zero, hdeg, degree_one]
    decide
  have hminℚ :
      minpoly ℚ (AdjoinRoot.root cubic23Poly) = cubic23Poly := by
    refine (minpoly.eq_of_irreducible_of_monic irreducible_cubic23Poly ?_ hmonℚ).symm
    exact AdjoinRoot.eval₂_root cubic23Poly
  rw [hminℚ, cubic23Poly_def]
  simp

/-- `cubic23Gen` generates `Cubic23Field` over `ℚ`. -/
theorem cubic23Gen_adjoin :
    Algebra.adjoin ℚ {(cubic23Gen : Cubic23Field)} = ⊤ :=
  AdjoinRoot.adjoinRoot_eq_top

/-- `Cubic23Field` has exactly one real infinite place. -/
theorem nrRealPlaces_cubic23Field : nrRealPlaces Cubic23Field = 1 :=
  TauCeti.NumberField.Cubic23.nrRealPlaces_eq_one cubic23Gen_minpoly cubic23Gen_adjoin

/-- `Cubic23Field` has exactly one complex infinite place. -/
theorem nrComplexPlaces_cubic23Field : nrComplexPlaces Cubic23Field = 1 :=
  TauCeti.NumberField.Cubic23.nrComplexPlaces_eq_one cubic23Gen_minpoly cubic23Gen_adjoin

/-- Explicit fundamental unit `θ ^ 2 - θ` of `𝓞 Cubic23Field`. -/
noncomputable def cubic23FundamentalUnit : (𝓞 Cubic23Field)ˣ :=
  (TauCeti.NumberField.Cubic23.isUnit_sq_sub cubic23Gen_minpoly).unit

private theorem cubic23FundamentalUnit_coe :
    (cubic23FundamentalUnit : 𝓞 Cubic23Field) = cubic23Gen ^ 2 - cubic23Gen :=
  IsUnit.unit_spec (TauCeti.NumberField.Cubic23.isUnit_sq_sub cubic23Gen_minpoly)

/-- The cyclic subgroup generated by `cubic23FundamentalUnit` is an admissible unit subgroup
of `Cubic23Field`. -/
theorem isAdmissibleSubgroup_zpowers_cubic23FundamentalUnit :
    IsAdmissibleSubgroup Cubic23Field (Subgroup.zpowers cubic23FundamentalUnit) := by
  classical
  rw [isAdmissibleSubgroup_iff]
  have hs1 : 0 < nrRealPlaces Cubic23Field := by
    rw [nrRealPlaces_cubic23Field]
    exact one_pos
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hs1
  have hIoo := TauCeti.NumberField.Cubic23.unit_value_mem_Ioo cubic23Gen_minpoly w₀.property
    cubic23FundamentalUnit_coe
  have hu_pos : ∀ w : { w : InfinitePlace Cubic23Field // IsReal w },
      0 < InfinitePlace.embedding_of_isReal w.property (cubic23FundamentalUnit : Cubic23Field) := by
    intro w
    have hIw := TauCeti.NumberField.Cubic23.unit_value_mem_Ioo cubic23Gen_minpoly w.property
      cubic23FundamentalUnit_coe
    have hvw := TauCeti.NumberField.Cubic23.unit_value_eq_sq_sub cubic23Gen_minpoly w.property
      cubic23FundamentalUnit_coe
    have hcoe : (cubic23FundamentalUnit : Cubic23Field) =
        (cubic23Gen : Cubic23Field) ^ 2 - (cubic23Gen : Cubic23Field) := by
      have h1 := congrArg (algebraMap (𝓞 Cubic23Field) Cubic23Field) cubic23FundamentalUnit_coe
      simpa using h1
    rw [hcoe, map_sub, map_pow, ← hvw]
    linarith [hIw.1]
  have htp : Subgroup.zpowers cubic23FundamentalUnit ≤ totallyPositiveIntegerUnits :=
    Subgroup.zpowers_le.2 (mem_totallyPositiveIntegerUnits.mpr
      (isTotallyPositive_iff.mpr fun w hw ↦ hu_pos ⟨w, hw⟩))
  have hu_zpow_inj : ∀ n : ℤ, cubic23FundamentalUnit ^ n = 1 → n = 0 := by
    intro n hn
    by_contra hn0
    have hnat : cubic23FundamentalUnit ^ n.natAbs = 1 := by
      rcases Int.natAbs_eq n with hpos | hneg
      · rw [← zpow_natCast, ← hpos, hn]
      · have hinv : cubic23FundamentalUnit ^ (-(n.natAbs : ℤ)) = 1 := by
          rw [← hneg, hn]
        rw [zpow_neg, inv_eq_one, zpow_natCast] at hinv
        exact hinv
    have h1 : (w₀.val (cubic23FundamentalUnit : Cubic23Field)) ^ n.natAbs = 1 := by
      rw [← map_pow, ← Units.coe_pow, hnat, Units.coe_one, map_one]
    have hgt1 : 1 < w₀.val (cubic23FundamentalUnit : Cubic23Field) := by linarith [hIoo.1]
    have hpow_gt : 1 < (w₀.val (cubic23FundamentalUnit : Cubic23Field)) ^ n.natAbs :=
      one_lt_pow₀ hgt1 (Int.natAbs_ne_zero.mpr hn0)
    exact hpow_gt.ne' h1
  have hfinrank :
      Module.finrank ℤ (Additive (Subgroup.zpowers cubic23FundamentalUnit)) =
        nrRealPlaces Cubic23Field := by
    let gen : Additive (Subgroup.zpowers cubic23FundamentalUnit) :=
      Additive.ofMul ⟨cubic23FundamentalUnit, Subgroup.mem_zpowers cubic23FundamentalUnit⟩
    let g : ℤ →ₗ[ℤ] Additive (Subgroup.zpowers cubic23FundamentalUnit) :=
      { toFun := fun n ↦ n • gen
        map_add' := fun a b ↦ add_smul a b gen
        map_smul' := fun a b ↦ by simp [mul_smul] }
    have hg_inj : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro n hn
      have hpow : cubic23FundamentalUnit ^ n = 1 := by
        have h1 : Additive.toMul (n • gen) = 1 := hn
        exact congrArg Subtype.val h1
      exact hu_zpow_inj n hpow
    have hg_surj : Function.Surjective g := by
      intro x
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (Additive.toMul x).property
      refine ⟨n, ?_⟩
      apply Additive.toMul.injective
      ext1
      exact hn
    have equivZ : ℤ ≃ₗ[ℤ] Additive (Subgroup.zpowers cubic23FundamentalUnit) :=
      LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
    rw [← equivZ.finrank_eq, Module.finrank_self, nrRealPlaces_cubic23Field]
  let V := { w : InfinitePlace Cubic23Field // IsReal w } → ℝ
  let v₀ : V := NumberField.Units.realLogProj Cubic23Field (Additive.ofMul cubic23FundamentalUnit)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hw0 := congrFun h0 w₀
    simp only [v₀, NumberField.Units.realLogProj_apply] at hw0
    have hgt1 : 1 < w₀.val (cubic23FundamentalUnit : Cubic23Field) := by linarith [hIoo.1]
    exact (Real.log_pos hgt1).ne' hw0
  have hV_dim : Module.finrank ℝ V = 1 := by
    rw [Module.finrank_fintype_fun_eq_card]
    convert nrRealPlaces_cubic23Field
  have hlin : LinearIndependent ℝ (fun _ : Unit ↦ v₀) :=
    linearIndependent_unique_iff.mpr hv₀_ne
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range (fun _ : Unit ↦ v₀)) := by
    rw [top_le_iff]
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun _ : Unit ↦ v₀))) = 1 := by
      rw [finrank_span_eq_card hlin, Fintype.card_unique]
    exact Submodule.eq_top_of_finrank_eq (hspan_dim.trans hV_dim.symm)
  let b : Module.Basis Unit ℝ V := Module.Basis.mk hlin hspan_top
  have hsub_eq :
      realLogSubmodule Cubic23Field (Subgroup.zpowers cubic23FundamentalUnit) =
        Submodule.span ℤ (Set.range b) := by
    have hrange_b : Set.range b = {v₀} := by
      ext x
      simp [b]
    rw [hrange_b]
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_realLogSubmodule_iff.mp hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      rw [ofMul_zpow, map_zsmul]
      exact Submodule.smul_mem _ n (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact mem_realLogSubmodule_iff.mpr
        ⟨cubic23FundamentalUnit, Subgroup.mem_zpowers cubic23FundamentalUnit, rfl⟩
  have hdisc :
      DiscreteTopology
        (realLogSubmodule Cubic23Field (Subgroup.zpowers cubic23FundamentalUnit)) := by
    rw [hsub_eq]
    infer_instance
  have hspan_real :
      Submodule.span ℝ
        (realLogSubmodule Cubic23Field (Subgroup.zpowers cubic23FundamentalUnit) : Set V) = ⊤ := by
    rw [hsub_eq]
    exact ZSpan.span_top b
  exact ⟨htp, hfinrank, hdisc, hspan_real⟩

end Cubic23Witness

end NumberField
