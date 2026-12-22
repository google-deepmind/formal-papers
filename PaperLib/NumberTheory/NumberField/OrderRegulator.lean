module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.NumberField.Units.Log.Covolume
public import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Units.PrimeDegree
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Dirichlet's Unit Theorem, Regulators of Orders, and Cusick's Cubic Bound

Let $K$ be a number field of unit rank $r = |\Sigma_\infty(K)| - 1$ and let $O$
(`TauCeti.GlobalNumberFields.NumberFieldOrder K`) be an order in $K$. This module develops the
unit-group structure, logarithmic covolumes, suborder index formulas, and T. W. Cusick's cubic
regulator bound $R(O) \ge \frac{1}{16}\bigl(\log(\Delta(O) / 4)\bigr)^2$:

1. **Order units**: `O.unitSubgroup ≤ (𝓞 K)ˣ` satisfies `mem_unitSubgroup_iff`, gives
   `O.unitsMulEquivUnitSubgroup : O.toSubalgebraˣ ≃* O.unitSubgroup`, and has finite index.
2. **Dirichlet's unit theorem for orders**: `O.logUnitLattice` is a discrete full `ℤ`-lattice of
   rank `rank K`; for totally real `K`, `O.toSubalgebraˣ ≃* Multiplicative (Fin (rank K) → ℤ) × ℤˣ`,
   giving `cubicUnitsMulEquiv` and `exists_cubic_fundamental_units` in degree `3`.
3. **Regulator and hyperplane covolume**: `O.regulator > 0`, `regulator_maximal`, totally real
   suborder and family index formulas, and `covolume = √(rank K + 1) * O.regulator` in
   `TauCeti.euclideanLogSpace K`.
4. **Cusick's cubic regulator bound** (`cusick_regulator_bound`): `4 < (O.discr : ℝ)` and
   `(1 / 16) * (log (O.discr / 4)) ^ 2 ≤ O.regulator`, with witnesses on `ℚ` and
   `AdjoinRoot (X ^ 3 - 4 * X - 1 : ℚ[X])` (`Δ = 229` and `Δ = 3664`).

## Main declarations

- `TauCeti.GlobalNumberFields.NumberFieldOrder.unitSubgroup`, `mem_unitSubgroup_iff`,
  `unitsMulEquivUnitSubgroup`, `instFiniteIndexUnitSubgroup`
- `TauCeti.GlobalNumberFields.NumberFieldOrder.logUnitLattice`, `finrank_logUnitLattice`,
  `unitsMulEquivProdIntUnits`, `exists_fundamental_units`, `cubicUnitsMulEquiv`,
  `exists_cubic_fundamental_units`
- `TauCeti.GlobalNumberFields.NumberFieldOrder.regulator`,
  `regulator_div_regulator_eq_relIndex`, `regulator_eq_relIndex_mul_regulator`,
  `regOfFamily_eq_index_mul_regulator`, `closure_eq_top_of_regOfFamily_lt_two_mul_regulator`,
  `euclideanLogUnitLattice`, `covolume_euclideanLogUnitLattice`, `regOfFamily_cubic_eq_abs_sub`
- `TauCeti.GlobalNumberFields.NumberFieldOrder.twenty_one_le_discr_of_cubic`,
  `log_norm_sq_ge_of_mem_unitSubgroup_of_cubic`, `cusick_regulator_bound`,
  `NumberField.OrderRegulator.regulator_maximal_rat`,
  `NumberField.OrderRegulator.CubicWitnessField`,
  `NumberField.OrderRegulator.cusick_bound_maximal_cubicWitnessField`,
  `NumberField.OrderRegulator.cusick_bound_intAddMulOrder_two`

## References

* Nguyen-Thi Dang, Nihar Gargava, Jialun Li, *Density of shapes of periodic tori in the cubic
  case*, arXiv:2502.12754 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

attribute [local instance 10] Classical.propDecidable

open MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units Polynomial
open NumberField.Units.dirichletUnitTheorem (logSpace w₀)
open scoped NumberField

namespace NumberField.Units
/-- A totally real cubic number field has Dirichlet unit rank `2`. -/
theorem rank_eq_two_of_isTotallyReal_of_finrank_eq_three {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] (hK : Module.finrank ℚ K = 3) :
    NumberField.Units.rank K = 2 := by
  have h := NumberField.Units.rank_add_nrComplexPlaces_add_one K
  have hc := IsTotallyReal.nrComplexPlaces_eq_zero K; omega
end NumberField.Units

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

/-! ### 1. Order units inside `(𝓞 K)ˣ` and finite index -/

section OrderUnits
variable {K : Type*} [Field K] [NumberField K]

/-- The subgroup of `(𝓞 K)ˣ` formed by the units of an order `O`. -/
def unitSubgroup (O : NumberFieldOrder K) : Subgroup (𝓞 K)ˣ :=
  (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range

/-- Defining characterization of `unitSubgroup` as the range of `Units.map`. -/
theorem unitSubgroup_def (O : NumberFieldOrder K) :
    O.unitSubgroup = (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range := by
  rw [unitSubgroup]

private lemma inv_mem_toRingOfIntegers_of_mem (O : NumberFieldOrder K) {u : (𝓞 K)ˣ}
    (hu : (u : 𝓞 K) ∈ O.toRingOfIntegers) : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ O.toRingOfIntegers := by
  let p := minpoly ℤ (u : 𝓞 K)
  have hexp : (u : 𝓞 K) * aeval (u : 𝓞 K) p.divX + algebraMap ℤ (𝓞 K) (p.coeff 0) = 0 := by
    have hdiv := congrArg (aeval (u : 𝓞 K)) (X_mul_divX_add p)
    rw [minpoly.aeval ℤ (u : 𝓞 K), map_add, map_mul, aeval_X, aeval_C] at hdiv; exact hdiv
  have hq : aeval (u : 𝓞 K) p.divX ∈ O.toRingOfIntegers := by
    have hmap := (aeval_algHom_apply O.toRingOfIntegers.val
      (⟨(u : 𝓞 K), hu⟩ : O.toRingOfIntegers) p.divX).symm
    simpa [hmap] using (aeval (⟨(u : 𝓞 K), hu⟩ : O.toRingOfIntegers) p.divX).property
  have hc2 : (algebraMap ℤ (𝓞 K) (p.coeff 0)) ^ 2 = 1 := by
    rcases TauCeti.NumberField.Units.coeff_zero_minpoly_eq_one_or_neg_one u with hc | hc <;>
      { dsimp [p]; rw [hc]; simp }
  let w : 𝓞 K := -(algebraMap ℤ (𝓞 K) (p.coeff 0) * aeval (u : 𝓞 K) p.divX)
  have hmul : (u : 𝓞 K) * w = 1 := by
    dsimp [w]; linear_combination -(algebraMap ℤ (𝓞 K) (p.coeff 0)) * hexp + hc2
  have hinv : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = w := by
    rw [← mul_one ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K), ← hmul, ← mul_assoc, u.inv_mul, one_mul]
  exact hinv ▸ O.toRingOfIntegers.neg_mem
    (O.toRingOfIntegers.mul_mem (O.toRingOfIntegers.algebraMap_mem _) hq)

@[simp, grind =] theorem mem_unitSubgroup_iff (O : NumberFieldOrder K) {u : (𝓞 K)ˣ} :
    u ∈ O.unitSubgroup ↔ ((u : 𝓞 K) : K) ∈ O.toSubalgebra := by
  rw [unitSubgroup_def]
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ O.mem_toRingOfIntegers.mp (w : O.toRingOfIntegers).property,
    fun hu ↦ ?_⟩
  have h₁ : (u : 𝓞 K) ∈ O.toRingOfIntegers := O.mem_toRingOfIntegers.mpr hu
  exact ⟨⟨⟨u, h₁⟩, ⟨(u⁻¹ : (𝓞 K)ˣ), O.inv_mem_toRingOfIntegers_of_mem h₁⟩,
    Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Units.ext rfl⟩

/-- Every order contains `-1` as an integral unit. -/
theorem neg_one_mem_unitSubgroup (O : NumberFieldOrder K) : (-1 : (𝓞 K)ˣ) ∈ O.unitSubgroup := by
  rw [mem_unitSubgroup_iff]; simp

/-- The unit subgroup of the maximal order is `(𝓞 K)ˣ`. -/
@[simp] theorem unitSubgroup_maximal : (maximalNumberFieldOrder K).unitSubgroup = ⊤ := by
  ext u
  simp only [mem_unitSubgroup_iff, maximalNumberFieldOrder_toSubalgebra, Subgroup.mem_top, iff_true]
  exact (u : 𝓞 K).property

/-- Inclusion of orders induces inclusion of their embedded unit subgroups. -/
theorem unitSubgroup_mono {O₁ O₂ : NumberFieldOrder K} (h : O₁.toSubalgebra ≤ O₂.toSubalgebra) :
    O₁.unitSubgroup ≤ O₂.unitSubgroup :=
  fun _ hu ↦ O₂.mem_unitSubgroup_iff.mpr (h (O₁.mem_unitSubgroup_iff.mp hu))

/-- The canonical multiplicative isomorphism `O.toSubalgebraˣ ≃* O.unitSubgroup`. -/
def unitsMulEquivUnitSubgroup (O : NumberFieldOrder K) : O.toSubalgebraˣ ≃* O.unitSubgroup where
  toFun u := ⟨⟨⟨(u : O.toSubalgebra), O.le_ringOfIntegers (u : O.toSubalgebra).property⟩,
    ⟨((u⁻¹ : O.toSubalgebraˣ) : O.toSubalgebra),
      O.le_ringOfIntegers ((u⁻¹ : O.toSubalgebraˣ) : O.toSubalgebra).property⟩,
    RingOfIntegers.ext <| by push_cast; exact congrArg Subtype.val u.mul_inv,
    RingOfIntegers.ext <| by push_cast; exact congrArg Subtype.val u.inv_mul⟩,
    O.mem_unitSubgroup_iff.mpr (u : O.toSubalgebra).property⟩
  invFun u := ⟨⟨((u : (𝓞 K)ˣ) : K), O.mem_unitSubgroup_iff.mp u.property⟩,
    ⟨((((u : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K),
      O.mem_unitSubgroup_iff.mp (O.unitSubgroup.inv_mem u.property)⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext (RingOfIntegers.ext rfl))
  map_mul' _ _ := Subtype.ext (Units.ext (RingOfIntegers.ext rfl))

@[simp, grind =]
theorem unitsMulEquivUnitSubgroup_apply (O : NumberFieldOrder K) (u : O.toSubalgebraˣ) :
    (((O.unitsMulEquivUnitSubgroup u : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : O.toSubalgebra) : K) := by
  simp [unitsMulEquivUnitSubgroup]

@[simp, grind =]
theorem unitsMulEquivUnitSubgroup_symm_apply (O : NumberFieldOrder K) (u : O.unitSubgroup) :
    (((O.unitsMulEquivUnitSubgroup.symm u : O.toSubalgebraˣ) : O.toSubalgebra) : K) =
      (((u : (𝓞 K)ˣ) : 𝓞 K) : K) := by simp [unitsMulEquivUnitSubgroup]

/-- `O.unitSubgroup` has finite index in `(𝓞 K)ˣ` modulo the nonzero conductor ideal. -/
instance instFiniteIndexUnitSubgroup (O : NumberFieldOrder K) : O.unitSubgroup.FiniteIndex := by
  have : Finite (𝓞 K ⧸ O.conductor) := Ideal.finiteQuotientOfFreeOfNeBot _ O.conductor_ne_bot
  let φ : (𝓞 K)ˣ →* (𝓞 K ⧸ O.conductor)ˣ := Units.map (Ideal.Quotient.mk O.conductor).toMonoidHom
  have : φ.ker.FiniteIndex := ⟨by rw [Subgroup.index_ker]; exact (Nat.card_pos (α := φ.range)).ne'⟩
  refine Subgroup.finiteIndex_of_le (H := φ.ker) fun u hu ↦ ?_
  have hmk : Ideal.Quotient.mk O.conductor (u : 𝓞 K) = Ideal.Quotient.mk O.conductor 1 := by
    simpa [φ] using congrArg Units.val (MonoidHom.mem_ker.mp hu)
  exact O.mem_unitSubgroup_iff.mpr (O.mem_toRingOfIntegers.mp
    (O.mem_toRingOfIntegers_of_sub_one_mem_conductor (Ideal.Quotient.eq.mp hmk)))

/-- The index `[(𝓞 K)ˣ : O.unitSubgroup]` is nonzero. -/
theorem unitSubgroup_index_ne_zero (O : NumberFieldOrder K) : O.unitSubgroup.index ≠ 0 :=
  Subgroup.index_ne_zero_of_finite
end OrderUnits

/-! ### 2. Dirichlet's unit theorem for general orders -/

section DirichletOrder
variable {K : Type*} [Field K] [NumberField K]

/-- The logarithmic unit lattice of `O` in `logSpace K`. -/
def logUnitLattice (O : NumberFieldOrder K) : Submodule ℤ (logSpace K) :=
  Submodule.map (logEmbedding K).toIntLinearMap O.unitSubgroup.toAddSubgroup.toIntSubmodule

/-- Defining equation of `logUnitLattice`. -/
theorem logUnitLattice_def (O : NumberFieldOrder K) :
    O.logUnitLattice = Submodule.map (logEmbedding K).toIntLinearMap
      O.unitSubgroup.toAddSubgroup.toIntSubmodule := by rw [logUnitLattice]

/-- Membership characterization of `O.logUnitLattice`. -/
theorem mem_logUnitLattice_iff (O : NumberFieldOrder K) {x : logSpace K} :
    x ∈ O.logUnitLattice ↔ ∃ u ∈ O.unitSubgroup, logEmbedding K (Additive.ofMul u) = x := by
  rw [logUnitLattice_def, Submodule.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨Additive.toMul a, ha, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨Additive.ofMul u, hu, h⟩⟩

private theorem logUnitLattice_toAddSubgroup (O : NumberFieldOrder K) :
    O.logUnitLattice.toAddSubgroup =
      AddSubgroup.map (logEmbedding K) O.unitSubgroup.toAddSubgroup := by
  ext x; simp [mem_logUnitLattice_iff, AddSubgroup.mem_map, Additive.ofMul.surjective.exists]

/-- `O.logUnitLattice` is contained in `NumberField.Units.unitLattice K`. -/
theorem logUnitLattice_le_unitLattice (O : NumberFieldOrder K) :
    O.logUnitLattice ≤ unitLattice K := by rw [logUnitLattice_def]; exact Submodule.map_mono le_top

/-- Inclusion of orders induces inclusion of their logarithmic unit lattices. -/
theorem logUnitLattice_mono {O₁ O₂ : NumberFieldOrder K} (h : O₁.toSubalgebra ≤ O₂.toSubalgebra) :
    O₁.logUnitLattice ≤ O₂.logUnitLattice := fun _ hx ↦ by
  obtain ⟨u, hu, rfl⟩ := O₁.mem_logUnitLattice_iff.mp hx
  exact O₂.mem_logUnitLattice_iff.mpr ⟨u, unitSubgroup_mono h hu, rfl⟩

/-- The logarithmic unit lattice of the maximal order is `NumberField.Units.unitLattice K`. -/
@[simp] theorem logUnitLattice_maximal :
    (maximalNumberFieldOrder K).logUnitLattice = unitLattice K := by
  rw [logUnitLattice_def, unitSubgroup_maximal]; rfl

/-- `O.logUnitLattice` is discrete in `logSpace K`. -/
instance instDiscreteTopologyLogUnitLattice (O : NumberFieldOrder K) :
    DiscreteTopology O.logUnitLattice :=
  SetLike.isDiscrete_iff_discreteTopology.mp <|
    (inferInstance : DiscreteTopology (unitLattice K)).isDiscrete.mono
      O.logUnitLattice_le_unitLattice

/-- `O.logUnitLattice` spans `logSpace K` over `ℝ`, hence is a full `ℤ`-lattice. -/
instance instIsZLatticeLogUnitLattice (O : NumberFieldOrder K) :
    IsZLattice ℝ O.logUnitLattice where
  span_top := by
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := unitLattice K), Submodule.span_le]
    rintro y ⟨a, -, rfl⟩; let u : (𝓞 K)ˣ := Additive.toMul a; let m : ℕ := O.unitSubgroup.index
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr O.unitSubgroup_index_ne_zero
    have hmem : logEmbedding K (Additive.ofMul (u ^ m)) ∈ O.logUnitLattice :=
      O.mem_logUnitLattice_iff.mpr ⟨u ^ m, Subgroup.pow_index_mem O.unitSubgroup u, rfl⟩
    have hpow : ∀ k : ℕ, logEmbedding K (Additive.ofMul (u ^ k)) = k • logEmbedding K a :=
      Nat.rec (by simp) fun k ih ↦ by rw [pow_succ, ofMul_mul, map_add, ih, succ_nsmul]; rfl
    have heq : logEmbedding K a = (m : ℝ)⁻¹ • logEmbedding K (Additive.ofMul (u ^ m)) := by
      rw [hpow m, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm0]
    change logEmbedding K a ∈ Submodule.span ℝ (O.logUnitLattice : Set (logSpace K))
    exact heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span hmem)

/-- The `ℤ`-rank of `O.logUnitLattice` equals `NumberField.Units.rank K`. -/
@[simp] theorem finrank_logUnitLattice (O : NumberFieldOrder K) :
    Module.finrank ℤ O.logUnitLattice = NumberField.Units.rank K := by
  rw [ZLattice.rank ℝ O.logUnitLattice, NumberField.Units.finrank_eq_rank]

private def prodIntUnitsToOrderUnits (O : NumberFieldOrder K) {n : ℕ}
    (v : Fin n → O.toSubalgebraˣ) : Multiplicative (Fin n → ℤ) × ℤˣ →* O.toSubalgebraˣ :=
  (MonoidHom.mk' (fun e ↦ ∏ i, v i ^ (Multiplicative.toAdd e : Fin n → ℤ) i) fun a b ↦ by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]).coprod
    (Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom)

private theorem prodIntUnitsToOrderUnits_apply (O : NumberFieldOrder K) {n : ℕ}
    (v : Fin n → O.toSubalgebraˣ) (e : Multiplicative (Fin n → ℤ)) (ε : ℤˣ) :
    prodIntUnitsToOrderUnits O v (e, ε) = (∏ i, v i ^ (Multiplicative.toAdd e : Fin n → ℤ) i) *
      Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom ε := by
  simp [prodIntUnitsToOrderUnits, MonoidHom.coprod_apply]

private theorem neg_one_mem_torsion_units : (-1 : (𝓞 K)ˣ) ∈ torsion K :=
  (NumberField.Units.mem_torsion K).mpr fun w ↦ by rw [← norm_embedding_eq]; simp

section TotallyReal
variable [IsTotallyReal K]

private theorem torsion_eq_one_or_neg_one_of_isTotallyReal (x : torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 :=
  TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
    (TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
      (IsTotallyReal.isReal (w₀ (K := K)))) x

/-- In a totally real number field, every torsion unit of `𝓞 K` belongs to `O.unitSubgroup`. -/
theorem torsion_le_unitSubgroup (O : NumberFieldOrder K) :
    torsion K ≤ O.unitSubgroup := fun u hu ↦ by
  rcases torsion_eq_one_or_neg_one_of_isTotallyReal ⟨u, hu⟩ with h | h
  · change u = 1 at h; rw [h]; exact O.unitSubgroup.one_mem
  · change u = -1 at h; rw [h]; exact O.neg_one_mem_unitSubgroup

private theorem torsion_eq_zpowers_neg_one : torsion K = Subgroup.zpowers (-1 : (𝓞 K)ˣ) := by
  refine le_antisymm (fun u hu ↦ ?_) (Subgroup.zpowers_le.mpr neg_one_mem_torsion_units)
  rcases torsion_eq_one_or_neg_one_of_isTotallyReal ⟨u, hu⟩ with h | h
  · change u = 1 at h; rw [h]; exact Subgroup.one_mem _
  · change u = -1 at h; rw [h]; exact Subgroup.mem_zpowers _

@[simp, grind =] theorem mem_torsion_units_iff (O : NumberFieldOrder K) {u : O.toSubalgebraˣ} :
    u ∈ CommGroup.torsion O.toSubalgebraˣ ↔ u = 1 ∨ u = -1 := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · rw [CommGroup.mem_torsion] at hu
    let φ : O.toSubalgebraˣ →* (𝓞 K)ˣ :=
      O.unitSubgroup.subtype.comp O.unitsMulEquivUnitSubgroup.toMonoidHom
    have hφ_inj : Function.Injective φ :=
      Subtype.val_injective.comp O.unitsMulEquivUnitSubgroup.injective
    obtain ⟨m, hm_pos, hm1⟩ := isOfFinOrder_iff_pow_eq_one.mp (MonoidHom.isOfFinOrder φ hu)
    have hu' : φ u ∈ torsion K := (NumberField.Units.mem_torsion K).mpr fun w ↦ by
      refine (pow_eq_one_iff_of_nonneg (apply_nonneg w _) hm_pos.ne').mp ?_
      rw [← norm_embedding_eq, ← norm_pow, ← map_pow, ← RingOfIntegers.coe_eq_algebraMap,
        ← map_pow, ← Units.val_pow_eq_pow_val, hm1]; simp
    rcases torsion_eq_one_or_neg_one_of_isTotallyReal ⟨φ u, hu'⟩ with h | h
    · exact Or.inl (hφ_inj (by change φ u = 1 at h; simpa [φ] using h))
    · change φ u = -1 at h; exact Or.inr (hφ_inj (h.trans (by ext; simp [φ])))
  · rintro (rfl | rfl)
    · exact (CommGroup.torsion _).one_mem
    · rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]; exact ⟨2, by norm_num, by simp⟩

/-- In a totally real number field, the torsion units of any order `O` are `{1, -1}`. -/
theorem coe_torsion_units_eq (O : NumberFieldOrder K) :
    (CommGroup.torsion O.toSubalgebraˣ : Set O.toSubalgebraˣ) = {1, -1} := by
  ext u; simp [mem_torsion_units_iff]

private theorem prodIntUnitsToOrderUnits_bijective (O : NumberFieldOrder K) {n : ℕ}
    (b : Module.Basis (Fin n) ℤ O.logUnitLattice) (v : Fin n → O.toSubalgebraˣ)
    (hv : ∀ i, logEmbedding K (Additive.ofMul (O.unitsMulEquivUnitSubgroup (v i) : (𝓞 K)ˣ)) =
      (b i : logSpace K)) : Function.Bijective (prodIntUnitsToOrderUnits O v) := by
  let φ : O.toSubalgebraˣ →* (𝓞 K)ˣ :=
    O.unitSubgroup.subtype.comp O.unitsMulEquivUnitSubgroup.toMonoidHom
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp O.unitsMulEquivUnitSubgroup.injective
  have hφ_int : ∀ ε : ℤˣ, φ (Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom ε) =
      Units.map (Int.castRingHom (𝓞 K)).toMonoidHom ε := fun ε ↦ by
    ext; rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [φ]
  have hlog_int : ∀ ε : ℤˣ,
      logEmbedding K (Additive.ofMul (Units.map (Int.castRingHom (𝓞 K)).toMonoidHom ε)) = 0 := by
    intro ε; rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · rw [dirichletUnitTheorem.logEmbedding_eq_zero_iff]
      simpa using (neg_one_mem_torsion_units (K := K))
  have hlog_prod : ∀ c : Fin n → ℤ,
      logEmbedding K (Additive.ofMul (φ (∏ i, v i ^ c i))) = ∑ i, c i • (b i : logSpace K) := by
    intro c; simp_rw [map_prod, map_zpow]
    have hadd : Additive.ofMul (∏ i, φ (v i) ^ c i) = ∑ i, c i • Additive.ofMul (φ (v i)) := by
      simp [ofMul_prod, ofMul_zpow]
    rw [hadd, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul]; dsimp [φ]; rw [hv i]
  constructor
  · rintro ⟨e₁, ε₁⟩ ⟨e₂, ε₂⟩ heq
    have hlog := congrArg (fun u ↦ logEmbedding K (Additive.ofMul (φ u))) heq
    simp only [prodIntUnitsToOrderUnits_apply, map_mul, ofMul_mul, map_add, hφ_int, hlog_int,
      add_zero, hlog_prod] at hlog
    have hb_eq : b.equivFun.symm (Multiplicative.toAdd e₁) =
        b.equivFun.symm (Multiplicative.toAdd e₂) := by
      rw [b.equivFun_symm_apply, b.equivFun_symm_apply]; apply Subtype.ext; push_cast; exact hlog
    obtain rfl : e₁ = e₂ := Multiplicative.toAdd.injective (b.equivFun.symm.injective hb_eq)
    exact Prod.ext rfl ((Units.map_injective (f := (Int.castRingHom O.toSubalgebra).toMonoidHom)
      Int.cast_injective) (mul_left_cancel heq))
  · intro u
    have hmem : logEmbedding K (Additive.ofMul (φ u)) ∈ O.logUnitLattice :=
      O.mem_logUnitLattice_iff.mpr ⟨φ u, (O.unitsMulEquivUnitSubgroup u).property, rfl⟩
    let c : Fin n → ℤ := fun i ↦ b.repr ⟨logEmbedding K (Additive.ofMul (φ u)), hmem⟩ i
    have hsum : ∑ i, c i • (b i : logSpace K) = logEmbedding K (Additive.ofMul (φ u)) := by
      have h := congrArg Subtype.val (b.sum_repr ⟨logEmbedding K (Additive.ofMul (φ u)), hmem⟩)
      push_cast at h; exact h
    let p : O.toSubalgebraˣ := ∏ i, v i ^ c i
    have hker : φ (p⁻¹ * u) ∈ torsion K := by
      rw [← dirichletUnitTheorem.logEmbedding_eq_zero_iff, map_mul, map_inv, ofMul_mul, ofMul_inv,
        map_add, map_neg, hlog_prod c, hsum, neg_add_cancel]
    rcases torsion_eq_one_or_neg_one_of_isTotallyReal ⟨φ (p⁻¹ * u), hker⟩ with h1 | h1
    · refine ⟨(Multiplicative.ofAdd c, 1), ?_⟩
      rw [prodIntUnitsToOrderUnits_apply, toAdd_ofAdd, map_one, mul_one]
      change φ (p⁻¹ * u) = 1 at h1
      exact eq_of_inv_mul_eq_one (hφ_inj (h1.trans (map_one φ).symm))
    · refine ⟨(Multiplicative.ofAdd c, -1), ?_⟩
      rw [prodIntUnitsToOrderUnits_apply, toAdd_ofAdd]; change φ (p⁻¹ * u) = -1 at h1
      have hneg1 : φ (Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom (-1)) = -1 := by
        rw [hφ_int]; ext; simp
      rw [← hφ_inj (h1.trans hneg1.symm), mul_inv_cancel_left]

private theorem exists_bijective_prodIntUnitsToOrderUnits (O : NumberFieldOrder K) {n : ℕ}
    (hn : NumberField.Units.rank K = n) :
    ∃ v : Fin n → O.toSubalgebraˣ, Function.Bijective (prodIntUnitsToOrderUnits O v) := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ O.logUnitLattice) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, O.finrank_logUnitLattice, hn]
  let b := (Module.Free.chooseBasis ℤ O.logUnitLattice).reindex (Fintype.equivFinOfCardEq hcard)
  have hex : ∀ i, ∃ v : O.toSubalgebraˣ,
      logEmbedding K (Additive.ofMul (O.unitsMulEquivUnitSubgroup v : (𝓞 K)ˣ)) =
        (b i : logSpace K) := fun i ↦ by
    obtain ⟨u, hu, hbu⟩ := O.mem_logUnitLattice_iff.mp (b i).property
    exact ⟨O.unitsMulEquivUnitSubgroup.symm ⟨u, hu⟩, by
      rw [show (O.unitsMulEquivUnitSubgroup (O.unitsMulEquivUnitSubgroup.symm ⟨u, hu⟩) : (𝓞 K)ˣ) = u
        from congrArg Subtype.val (O.unitsMulEquivUnitSubgroup.apply_symm_apply ⟨u, hu⟩), hbu]⟩
  choose v hv using hex; exact ⟨v, prodIntUnitsToOrderUnits_bijective O b v hv⟩

/-- **Dirichlet's unit theorem for totally real orders.** -/
def unitsMulEquivProdIntUnits (O : NumberFieldOrder K) :
    O.toSubalgebraˣ ≃* (Multiplicative (Fin (NumberField.Units.rank K) → ℤ) × ℤˣ) :=
  (MulEquiv.ofBijective _ (exists_bijective_prodIntUnitsToOrderUnits O rfl).choose_spec).symm

/-- **Dirichlet's unit theorem for totally real cubic orders (explicit equivalence).** -/
def cubicUnitsMulEquiv (O : NumberFieldOrder K) (hK : Module.finrank ℚ K = 3) :
    O.toSubalgebraˣ ≃* (Multiplicative (Fin 2 → ℤ) × ℤˣ) :=
  let ec := finCongr (rank_eq_two_of_isTotallyReal_of_finrank_eq_three hK)
  let eAdd : (Fin (NumberField.Units.rank K) → ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun f i ↦ f (ec.symm i), invFun := fun g j ↦ g (ec j)
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  O.unitsMulEquivProdIntUnits.trans (MulEquiv.prodCongr eAdd.toMultiplicative (MulEquiv.refl ℤˣ))

/-- **Dirichlet's unit theorem for totally real cubic orders.** -/
theorem nonempty_cubicUnitsMulEquiv (O : NumberFieldOrder K) (hK : Module.finrank ℚ K = 3) :
    Nonempty (O.toSubalgebraˣ ≃* (Multiplicative (Fin 2 → ℤ) × ℤˣ)) := ⟨O.cubicUnitsMulEquiv hK⟩

/-- **Fundamental units for totally real orders.** Every order `O` in a totally real number field
admits a family `v : Fin (NumberField.Units.rank K) → O.toSubalgebraˣ` generating
`O.toSubalgebraˣ` together with `-1`, such that every unit has a unique representation
`ε * ∏ i, v i ^ c i` with `ε : ℤˣ` and `c : Fin (NumberField.Units.rank K) → ℤ`. -/
theorem exists_fundamental_units (O : NumberFieldOrder K) :
    ∃ v : Fin (NumberField.Units.rank K) → O.toSubalgebraˣ,
      Subgroup.closure (Set.range v ∪ {-1}) = ⊤ ∧
      ∀ u : O.toSubalgebraˣ, ∃! p : ℤˣ × (Fin (NumberField.Units.rank K) → ℤ),
        u = Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom p.1 * ∏ i, v i ^ p.2 i := by
  obtain ⟨v, hbij⟩ := exists_bijective_prodIntUnitsToOrderUnits O rfl
  refine ⟨v, eq_top_iff.mpr fun u _ ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨⟨e, ε⟩, rfl⟩ := hbij.2 u
    rw [prodIntUnitsToOrderUnits_apply]
    refine mul_mem (prod_mem fun i _ ↦
      Subgroup.zpow_mem _ (Subgroup.subset_closure
        (Set.mem_union_left _ (Set.mem_range_self i))) _) ?_
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · have hneg : Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom (-1 : ℤˣ) = -1 := by
        ext; simp
      exact hneg ▸ Subgroup.subset_closure (by simp)
  · obtain ⟨⟨e, ε⟩, heu⟩ := hbij.2 u
    refine ⟨(ε, Multiplicative.toAdd e), ?_, ?_⟩
    · rw [← heu, prodIntUnitsToOrderUnits_apply, mul_comm]
    · rintro ⟨ε', c'⟩ h'
      have heq : prodIntUnitsToOrderUnits O v (Multiplicative.ofAdd c', ε') =
          prodIntUnitsToOrderUnits O v (e, ε) := by
        rw [heu, h', prodIntUnitsToOrderUnits_apply]
        simp only [toAdd_ofAdd]
        exact mul_comm _ _
      obtain ⟨he_eq, hε_eq⟩ := Prod.mk.inj (hbij.1 heq)
      exact Prod.ext hε_eq (congrArg (⇑Multiplicative.toAdd) he_eq)

/-- **Fundamental units for totally real cubic orders.** Every order `O` in a totally real cubic
field admits `α β : O.toSubalgebraˣ` generating `O.toSubalgebraˣ` with `-1` and unique `ε α^m β^n`
representations. -/
theorem exists_cubic_fundamental_units (O : NumberFieldOrder K) (hK : Module.finrank ℚ K = 3) :
    ∃ α β : O.toSubalgebraˣ, Subgroup.closure {α, β, -1} = ⊤ ∧ ∀ u : O.toSubalgebraˣ,
      ∃! p : ℤˣ × ℤ × ℤ, u = Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom p.1 *
        α ^ p.2.1 * β ^ p.2.2 := by
  obtain ⟨v, hbij⟩ := exists_bijective_prodIntUnitsToOrderUnits O
    (rank_eq_two_of_isTotallyReal_of_finrank_eq_three hK)
  refine ⟨v 0, v 1, eq_top_iff.mpr fun u _ ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨⟨e, ε⟩, rfl⟩ := hbij.2 u; rw [prodIntUnitsToOrderUnits_apply, Fin.prod_univ_two]
    refine mul_mem (mul_mem (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)) ?_
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · have hneg : Units.map (Int.castRingHom O.toSubalgebra).toMonoidHom (-1 : ℤˣ) = -1 := by
        ext; simp
      exact hneg ▸ Subgroup.subset_closure (by simp)
  · obtain ⟨⟨e, ε⟩, heu⟩ := hbij.2 u
    refine ⟨(ε, (Multiplicative.toAdd e : Fin 2 → ℤ) 0, (Multiplicative.toAdd e : Fin 2 → ℤ) 1),
      by rw [← heu, prodIntUnitsToOrderUnits_apply, Fin.prod_univ_two]; ac_rfl, ?_⟩
    rintro ⟨ε', m', n'⟩ h'
    have heq : prodIntUnitsToOrderUnits O v (Multiplicative.ofAdd ![m', n'], ε') =
        prodIntUnitsToOrderUnits O v (e, ε) := by
      rw [heu, h', prodIntUnitsToOrderUnits_apply, Fin.prod_univ_two]
      simp only [toAdd_ofAdd, Matrix.cons_val_zero, Matrix.cons_val_one]; ac_rfl
    obtain ⟨he_eq, hε_eq⟩ := Prod.mk.inj (hbij.1 heq)
    have hadd : (![m', n'] : Fin 2 → ℤ) = Multiplicative.toAdd e :=
      congrArg (⇑Multiplicative.toAdd) he_eq
    simp [hε_eq, show m' = (Multiplicative.toAdd e : Fin 2 → ℤ) 0 from congrFun hadd 0,
      show n' = (Multiplicative.toAdd e : Fin 2 → ℤ) 1 from congrFun hadd 1]
end TotallyReal
end DirichletOrder

/-! ### 3. Regulator of an order, suborder index formulas, and Euclidean hyperplane covolume -/

section Regulator
variable {K : Type*} [Field K] [NumberField K]

/-- The regulator of an order `O`, defined as the covolume of `O.logUnitLattice` in `logSpace K`. -/
def regulator (O : NumberFieldOrder K) : ℝ := ZLattice.covolume O.logUnitLattice

/-- Defining equation of `NumberFieldOrder.regulator`. -/
theorem regulator_def (O : NumberFieldOrder K) :
    O.regulator = ZLattice.covolume O.logUnitLattice := by rw [regulator]

/-- The regulator of every order in a number field is strictly positive. -/
theorem regulator_pos (O : NumberFieldOrder K) : 0 < O.regulator := by
  rw [regulator_def]; exact ZLattice.covolume_pos O.logUnitLattice volume

/-- The regulator of an order is nonzero. -/
theorem regulator_ne_zero (O : NumberFieldOrder K) : O.regulator ≠ 0 := O.regulator_pos.ne'

/-- The regulator of the maximal order equals `NumberField.Units.regulator K`. -/
@[simp] theorem regulator_maximal :
    (maximalNumberFieldOrder K).regulator = NumberField.Units.regulator K := by
  rw [regulator_def, logUnitLattice_maximal]; rfl

/-- For suborders `O₁ ≤ O₂` in a number field, the ratio of regulators equals the relative index
`[O₂.unitSubgroup ⊔ torsion K : O₁.unitSubgroup ⊔ torsion K]`. -/
theorem regulator_div_regulator_eq_relIndex {O₁ O₂ : NumberFieldOrder K}
    (h : O₁.toSubalgebra ≤ O₂.toSubalgebra) : O₁.regulator / O₂.regulator =
      ((O₁.unitSubgroup ⊔ torsion K).relIndex (O₂.unitSubgroup ⊔ torsion K) : ℝ) := by
  rw [regulator_def, regulator_def, ZLattice.covolume_div_covolume_eq_relIndex O₁.logUnitLattice
    O₂.logUnitLattice (logUnitLattice_mono h), O₁.logUnitLattice_toAddSubgroup,
    O₂.logUnitLattice_toAddSubgroup, AddSubgroup.relIndex_map_map,
    dirichletUnitTheorem.logEmbedding_ker, ← OrderIso.map_sup, ← OrderIso.map_sup,
    ← Subgroup.relIndex_toAddSubgroup]

section TotallyRealIndex
variable [IsTotallyReal K]

/-- **Suborder regulator index formula** on totally real number fields. -/
theorem regulator_eq_relIndex_mul_regulator {O₁ O₂ : NumberFieldOrder K}
    (h : O₁.toSubalgebra ≤ O₂.toSubalgebra) :
    O₁.regulator = (O₁.unitSubgroup.relIndex O₂.unitSubgroup : ℝ) * O₂.regulator := by
  have hdiv := regulator_div_regulator_eq_relIndex h
  rw [sup_eq_left.mpr O₁.torsion_le_unitSubgroup,
    sup_eq_left.mpr O₂.torsion_le_unitSubgroup] at hdiv
  exact (div_eq_iff O₂.regulator_ne_zero).mp hdiv

/-- In a totally real number field, `O.regulator = [(𝓞 K)ˣ : O.unitSubgroup] * regulator K`. -/
theorem regulator_eq_index_mul_regulator (O : NumberFieldOrder K) :
    O.regulator = (O.unitSubgroup.index : ℝ) * NumberField.Units.regulator K := by
  have hle : O.toSubalgebra ≤ (maximalNumberFieldOrder K).toSubalgebra :=
    maximalNumberFieldOrder_toSubalgebra K ▸ O.le_ringOfIntegers
  simpa [unitSubgroup_maximal, Subgroup.relIndex_top_right] using
    regulator_eq_relIndex_mul_regulator hle

/-- **Family regulator index formula for orders** on totally real number fields (with both sides
`0` when `u` is not of maximal rank). -/
theorem regOfFamily_eq_index_mul_regulator (O : NumberFieldOrder K)
    (u : Fin (NumberField.Units.rank K) → O.toSubalgebraˣ) :
    regOfFamily (fun i ↦ (O.unitsMulEquivUnitSubgroup (u i) : (𝓞 K)ˣ)) =
      ((Subgroup.closure (Set.range u) ⊔
          Subgroup.zpowers (-1 : O.toSubalgebraˣ)).index : ℝ) * O.regulator := by
  let u' : Fin (NumberField.Units.rank K) → (𝓞 K)ˣ :=
    fun i ↦ (O.unitsMulEquivUnitSubgroup (u i) : (𝓞 K)ˣ)
  let H : Subgroup (𝓞 K)ˣ := Subgroup.closure (Set.range u') ⊔ torsion K
  have hHO : H ≤ O.unitSubgroup := sup_le (Subgroup.closure_le _ |>.mpr <| by
    rintro _ ⟨i, rfl⟩; exact (O.unitsMulEquivUnitSubgroup (u i)).property) O.torsion_le_unitSubgroup
  have hregK : regOfFamily u' = (H.index : ℝ) * NumberField.Units.regulator K :=
    (div_eq_iff (NumberField.Units.regulator_ne_zero K)).mp (regOfFamily_div_regulator u')
  let e : O.toSubalgebraˣ ≃* O.unitSubgroup := O.unitsMulEquivUnitSubgroup
  let ψ : O.toSubalgebraˣ →* (𝓞 K)ˣ := O.unitSubgroup.subtype.comp (e : O.toSubalgebraˣ →* _)
  let S : Subgroup O.toSubalgebraˣ :=
    Subgroup.closure (Set.range u) ⊔ Subgroup.zpowers (-1 : O.toSubalgebraˣ)
  have hmap : Subgroup.map ψ S = H := by
    dsimp [S, H, ψ]; rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp,
      torsion_eq_zpowers_neg_one (K := K), MonoidHom.map_zpowers]
    have hneg : (O.unitSubgroup.subtype.comp (e : O.toSubalgebraˣ →* _)) (-1) = -1 := by
      ext; simp [e]
    rw [hneg]; rfl
  have hcomap : H.subgroupOf O.unitSubgroup = Subgroup.map (e : O.toSubalgebraˣ →* _) S := by
    ext ⟨x, hx⟩; rw [Subgroup.mem_subgroupOf, Subgroup.mem_map, ← hmap]
    exact ⟨fun ⟨w, hwS, hw⟩ ↦ ⟨w, hwS, Subtype.ext hw⟩,
      fun ⟨w, hwS, hw⟩ ↦ ⟨w, hwS, congrArg Subtype.val hw⟩⟩
  have hrel : H.relIndex O.unitSubgroup = S.index := by
    rw [Subgroup.relIndex, hcomap]; exact Subgroup.index_map_equiv S e
  calc regOfFamily u' = (H.index : ℝ) * NumberField.Units.regulator K := hregK
    _ = ((H.relIndex O.unitSubgroup * O.unitSubgroup.index : ℕ) : ℝ) *
          NumberField.Units.regulator K := by rw [Subgroup.relIndex_mul_index hHO]
    _ = (H.relIndex O.unitSubgroup : ℝ) *
          ((O.unitSubgroup.index : ℝ) * NumberField.Units.regulator K) := by push_cast; ring
    _ = (S.index : ℝ) * O.regulator := by rw [hrel, ← O.regulator_eq_index_mul_regulator]

/-- **Regulator generation criterion for orders.** If `regOfFamily u' < 2 * O.regulator` for a
maximal-rank family `u`, then `Set.range u ∪ {-1}` generates `O.toSubalgebraˣ`. -/
theorem closure_eq_top_of_regOfFamily_lt_two_mul_regulator
    (O : NumberFieldOrder K) {u : Fin (NumberField.Units.rank K) → O.toSubalgebraˣ}
    (hu : IsMaxRank (fun i ↦ (O.unitsMulEquivUnitSubgroup (u i) : (𝓞 K)ˣ)))
    (hlt : regOfFamily (fun i ↦ (O.unitsMulEquivUnitSubgroup (u i) : (𝓞 K)ˣ)) <
      2 * O.regulator) : Subgroup.closure (Set.range u ∪ {-1}) = ⊤ := by
  have heq := O.regOfFamily_eq_index_mul_regulator u; have hpos := regOfFamily_pos hu
  set idx := (Subgroup.closure (Set.range u) ⊔ Subgroup.zpowers (-1 : O.toSubalgebraˣ)).index
  rw [heq] at hpos hlt
  have hidx_pos : 0 < idx := by by_contra h0; simp [show idx = 0 by omega] at hpos
  have hidx_lt : idx < 2 := by
    exact_mod_cast (lt_of_mul_lt_mul_right hlt O.regulator_pos.le : (idx : ℝ) < 2)
  rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure]
  exact Subgroup.index_eq_one.mp (show idx = 1 by omega)
end TotallyRealIndex

/-! ### Euclidean sum-zero hyperplane lattice and cubic `2 × 2` determinant -/

/-- The full weighted logarithmic unit lattice of `O` in `TauCeti.euclideanLogSpace K`. -/
def euclideanLogUnitLattice (O : NumberFieldOrder K) : Submodule ℤ (TauCeti.euclideanLogSpace K) :=
  ZLattice.comap ℝ O.logUnitLattice (TauCeti.euclideanLogCoordinates K).toLinearMap

/-- Defining equation of `euclideanLogUnitLattice`. -/
theorem euclideanLogUnitLattice_def (O : NumberFieldOrder K) :
    O.euclideanLogUnitLattice =
      ZLattice.comap ℝ O.logUnitLattice (TauCeti.euclideanLogCoordinates K).toLinearMap := by
  rw [euclideanLogUnitLattice]

@[simp, grind =] theorem mem_euclideanLogUnitLattice_iff (O : NumberFieldOrder K)
    {x : TauCeti.euclideanLogSpace K} :
    x ∈ O.euclideanLogUnitLattice ↔ TauCeti.euclideanLogCoordinates K x ∈ O.logUnitLattice := by
  rw [euclideanLogUnitLattice_def, ← SetLike.mem_coe, ZLattice.coe_comap]; rfl

/-- `O.euclideanLogUnitLattice` is discrete in `TauCeti.euclideanLogSpace K`. -/
instance instDiscreteTopologyEuclideanLogUnitLattice (O : NumberFieldOrder K) :
    DiscreteTopology O.euclideanLogUnitLattice := by unfold euclideanLogUnitLattice; infer_instance

/-- `O.euclideanLogUnitLattice` is a full `ℤ`-lattice in `TauCeti.euclideanLogSpace K`. -/
instance instIsZLatticeEuclideanLogUnitLattice (O : NumberFieldOrder K) :
    IsZLattice ℝ O.euclideanLogUnitLattice := by unfold euclideanLogUnitLattice; infer_instance

/-- **Euclidean hyperplane covolume of an order**: `covolume = √(rank K + 1) * O.regulator`. -/
theorem covolume_euclideanLogUnitLattice (O : NumberFieldOrder K) :
    ZLattice.covolume O.euclideanLogUnitLattice =
      Real.sqrt (NumberField.Units.rank K + 1) * O.regulator := by
  have hmem_max : ∀ x : TauCeti.euclideanLogSpace K, x ∈ TauCeti.euclideanUnitLattice K ↔
      TauCeti.euclideanLogCoordinates K x ∈ unitLattice K := fun x ↦ by
    rw [TauCeti.mem_euclideanUnitLattice_iff, TauCeti.fullUnitLattice_eq_comap]
    simp only [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toContinuousLinearEquiv,
      TauCeti.euclideanLogCoordinates_eq_unitLogCoordinates]
  have hle : O.euclideanLogUnitLattice ≤ TauCeti.euclideanUnitLattice K := fun x hx ↦
    (hmem_max x).mpr (O.logUnitLattice_le_unitLattice (O.mem_euclideanLogUnitLattice_iff.mp hx))
  let f := (TauCeti.euclideanLogCoordinates K).toLinearEquiv.toAddEquiv
  have hc₁ : O.euclideanLogUnitLattice.toAddSubgroup =
      O.logUnitLattice.toAddSubgroup.comap f.toAddMonoidHom := by
    ext x; exact O.mem_euclideanLogUnitLattice_iff
  have hc₂ : (TauCeti.euclideanUnitLattice K).toAddSubgroup =
      (unitLattice K).toAddSubgroup.comap f.toAddMonoidHom := by ext x; exact hmem_max x
  have hrel : O.euclideanLogUnitLattice.toAddSubgroup.relIndex
      (TauCeti.euclideanUnitLattice K).toAddSubgroup =
      O.logUnitLattice.toAddSubgroup.relIndex (unitLattice K).toAddSubgroup := by
    rw [hc₁, hc₂, AddSubgroup.comap_equiv_eq_map_symm', AddSubgroup.comap_equiv_eq_map_symm',
      AddSubgroup.relIndex_map_map_of_injective _ _ f.symm.injective]
  have hdiv₁ := ZLattice.covolume_div_covolume_eq_relIndex' O.euclideanLogUnitLattice
    (TauCeti.euclideanUnitLattice K) hle
  have hdiv₂ : O.regulator / NumberField.Units.regulator K =
      (O.logUnitLattice.toAddSubgroup.relIndex (unitLattice K).toAddSubgroup : ℝ) := by
    rw [← regulator_maximal, regulator_def, regulator_def,
      ZLattice.covolume_div_covolume_eq_relIndex O.logUnitLattice
        (maximalNumberFieldOrder K).logUnitLattice
        (logUnitLattice_maximal (K := K) ▸ O.logUnitLattice_le_unitLattice),
      logUnitLattice_maximal]
  rw [hrel, ← hdiv₂, TauCeti.covolume_euclideanUnitLattice] at hdiv₁
  have hpos : 0 < Real.sqrt (NumberField.Units.rank K + 1) * NumberField.Units.regulator K :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (NumberField.Units.regulator_pos K)
  rw [div_eq_iff hpos.ne'] at hdiv₁
  calc ZLattice.covolume O.euclideanLogUnitLattice = O.regulator / NumberField.Units.regulator K *
          (Real.sqrt (NumberField.Units.rank K + 1) * NumberField.Units.regulator K) := hdiv₁
    _ = Real.sqrt (NumberField.Units.rank K + 1) * O.regulator := by
          field_simp [NumberField.Units.regulator_ne_zero K]

/-- For an order `O` in a totally real cubic field, the Euclidean covolume equals
`√3 * O.regulator`. -/
theorem covolume_euclideanLogUnitLattice_of_cubic [IsTotallyReal K] (O : NumberFieldOrder K)
    (hK : Module.finrank ℚ K = 3) :
    ZLattice.covolume O.euclideanLogUnitLattice = Real.sqrt 3 * O.regulator := by
  rw [O.covolume_euclideanLogUnitLattice, rank_eq_two_of_isTotallyReal_of_finrank_eq_three hK]
  norm_num

private def realEmbeddingEquivInfinitePlace [IsTotallyReal K] :
    (K →+* ℝ) ≃ InfinitePlace K where
  toFun τ := InfinitePlace.mk (Complex.ofRealHom.comp τ)
  invFun w := embedding_of_isReal (IsTotallyReal.isReal w)
  left_inv τ := by
    let φ : K →+* ℂ := Complex.ofRealHom.comp τ
    have hconj : ComplexEmbedding.conjugate φ = φ := by
      ext x; simp [φ, ComplexEmbedding.conjugate_coe_eq]
    have hemb : embedding (InfinitePlace.mk φ) = φ := by
      rcases mk_eq_iff.mp (mk_embedding (InfinitePlace.mk φ)) with h | h
      · exact h
      · have hc := congrArg ComplexEmbedding.conjugate h
        rwa [ComplexEmbedding.involutive_conjugate K _, hconj] at hc
    ext x; apply Complex.ofReal_injective; dsimp only; rw [embedding_of_isReal_apply, hemb]; rfl
  right_inv w := by
    dsimp only
    have heq : Complex.ofRealHom.comp (embedding_of_isReal (IsTotallyReal.isReal w)) =
        embedding w := RingHom.ext fun x ↦ embedding_of_isReal_apply (IsTotallyReal.isReal w) x
    rw [heq, mk_embedding]

omit [NumberField K] in
private theorem realEmbeddingEquivInfinitePlace_apply [IsTotallyReal K] (τ : K →+* ℝ) (x : K) :
    realEmbeddingEquivInfinitePlace τ x = |τ x| := by
  change InfinitePlace.mk (Complex.ofRealHom.comp τ) x = |τ x|
  rw [InfinitePlace.apply]; simp [Complex.norm_real]

/-- **Cubic `2 × 2` determinant formula for `regOfFamily`.** -/
theorem regOfFamily_cubic_eq_abs_sub [IsTotallyReal K] (O : NumberFieldOrder K)
    (hK : Module.finrank ℚ K = 3) (σ : Fin 3 ≃ (K →+* ℝ)) (u₁ u₂ : O.toSubalgebraˣ) :
    regOfFamily (![(O.unitsMulEquivUnitSubgroup u₁ : (𝓞 K)ˣ),
        (O.unitsMulEquivUnitSubgroup u₂ : (𝓞 K)ˣ)] ∘
        finCongr (rank_eq_two_of_isTotallyReal_of_finrank_eq_three hK)) =
      |Real.log |σ 0 ((u₁ : O.toSubalgebra) : K)| * Real.log |σ 1 ((u₂ : O.toSubalgebra) : K)| -
        (Real.log |σ 0 ((u₂ : O.toSubalgebra) : K)| *
          Real.log |σ 1 ((u₁ : O.toSubalgebra) : K)|)| := by
  let wEquiv : Fin 3 ≃ InfinitePlace K := σ.trans realEmbeddingEquivInfinitePlace
  have hr : NumberField.Units.rank K = 2 := rank_eq_two_of_isTotallyReal_of_finrank_eq_three hK
  let f : Fin 2 → {w : InfinitePlace K // w ≠ wEquiv 2} :=
    fun i ↦ ⟨wEquiv i.castSucc, fun h ↦ absurd (wEquiv.injective h) (by fin_cases i <;> decide)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ Fin.castSucc_injective 2 (wEquiv.injective (congrArg Subtype.val hij)),
      fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := wEquiv.surjective w; fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact absurd rfl hw
  let eFin2 : {w : InfinitePlace K // w ≠ wEquiv 2} ≃ Fin 2 := (Equiv.ofBijective f hf_bij).symm
  let e : {w : InfinitePlace K // w ≠ wEquiv 2} ≃ Fin (NumberField.Units.rank K) :=
    eFin2.trans (finCongr hr.symm)
  rw [regOfFamily_eq_det _ (wEquiv 2) e]; congr 1
  let uPair : Fin 2 → O.toSubalgebraˣ := ![u₁, u₂]
  let M := Matrix.of fun i w : {w : InfinitePlace K // w ≠ wEquiv 2} ↦ (w.val.mult : ℝ) *
    Real.log (w.val (((![(O.unitsMulEquivUnitSubgroup u₁ : (𝓞 K)ˣ),
      (O.unitsMulEquivUnitSubgroup u₂ : (𝓞 K)ˣ)] ∘ finCongr hr) (e i) : (𝓞 K)ˣ) : K))
  have hdet_eq : M.det = (Matrix.reindex eFin2 eFin2 M).det := by
    convert (Matrix.det_reindex_self eFin2 M).symm
  have hentry : ∀ i j : Fin 2, (Matrix.reindex eFin2 eFin2 M) i j =
      Real.log |σ j.castSucc ((uPair i : O.toSubalgebra) : K)| := fun i j ↦ by
    have hi : finCongr hr (e (eFin2.symm i)) = i := by simp [e, eFin2.apply_symm_apply]
    have hj : (eFin2.symm j).val = wEquiv j.castSucc := rfl
    change M (eFin2.symm i) (eFin2.symm j) = _; dsimp only [M, Matrix.of_apply, Function.comp_apply]
    rw [hi, hj, IsTotallyReal.mult_eq, Nat.cast_one, one_mul]
    fin_cases i <;> simp [uPair, wEquiv, realEmbeddingEquivInfinitePlace_apply]
  change M.det = _; rw [hdet_eq, Matrix.det_fin_two, hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  simp only [uPair, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero, Fin.castSucc_one]
  ring
end Regulator

/-! ### 4. Cusick's 1984 regulator lower bound for totally real cubic orders -/

section CusickBound
private lemma abs_vandermonde_three_le_of_nonneg {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁)
    (h12 : |s₂| ≤ |s₁|) (h23 : |s₃| ≤ |s₂|) :
    |(s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃)| ≤ (|s₁| + |s₂|) * (|s₁| - |s₃|) * (|s₂| + |s₃|) := by
  rw [abs_of_nonneg hs₁] at h12 ⊢; rw [abs_mul, abs_mul]
  rcases le_or_gt 0 s₂ with hs₂ | hs₂ <;> rcases le_or_gt 0 s₃ with hs₃ | hs₃
  · rw [abs_of_nonneg hs₂] at h12 h23 ⊢; rw [abs_of_nonneg hs₃] at h23 ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have hp : (s₁ - s₂) * (s₂ - s₃) ≤ (s₁ + s₂) * (s₂ + s₃) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ s₁ - s₃)]
  · rw [abs_of_nonneg hs₂] at h12 h23 ⊢; rw [abs_of_neg hs₃] at h23 ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have h1 : (s₁ - s₂) * (s₁ - s₃) ≤ (s₁ + s₂) * (s₁ - -s₃) := by
      nlinarith [mul_nonneg hs₁ (by linarith : 0 ≤ s₂ - -s₃)]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  · rw [abs_of_neg hs₂] at h12 h23 ⊢; rw [abs_of_nonneg hs₃] at h23 ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_neg hs₂] at h12 h23 ⊢; rw [abs_of_neg hs₃] at h23 ⊢
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h1 : (s₁ - s₃) * -(s₂ - s₃) ≤ (s₁ - -s₃) * (-s₂ + -s₃) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ -s₃) (by linarith : 0 ≤ s₁ - -s₂)]
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s₁ + -s₂)]

private lemma abs_vandermonde_three_le_of_abs_ge {s₁ s₂ s₃ : ℝ}
    (h12 : |s₂| ≤ |s₁|) (h23 : |s₃| ≤ |s₂|) :
    |(s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃)| ≤ (|s₁| + |s₂|) * (|s₁| - |s₃|) * (|s₂| + |s₃|) := by
  rcases le_or_gt 0 s₁ with hs₁ | hs₁
  · exact abs_vandermonde_three_le_of_nonneg hs₁ h12 h23
  · have h := abs_vandermonde_three_le_of_nonneg (s₁ := -s₁) (s₂ := -s₂) (s₃ := -s₃)
      (by linarith) (by simpa using h12) (by simpa using h23)
    simpa only [abs_neg, show (-s₁ - -s₂) * (-s₁ - -s₃) * (-s₂ - -s₃) =
      -((s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃)) by ring] using h

private lemma vandermonde_sq_le_four_mul_exp_of_sorted (s₁ s₂ s₃ : ℝ)
    (hs₃ : 0 < |s₃|) (h12 : |s₂| ≤ |s₁|) (h23 : |s₃| ≤ |s₂|) (hprod : |s₁| * |s₂| * |s₃| = 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ((s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃)) ^ 2 ≤ 4 * Real.exp (2 * δ) ∧
      δ ^ 2 ≤ 2 * ((Real.log |s₁|) ^ 2 + (Real.log |s₂|) ^ 2 + (Real.log |s₃|) ^ 2) := by
  let a₁ := |s₁|; let a₂ := |s₂|; let a₃ := |s₃|
  have ha₂ : 0 < a₂ := lt_of_lt_of_le hs₃ h23; have ha₁ : 0 < a₁ := lt_of_lt_of_le ha₂ h12
  let y₁ := Real.log a₁; let y₂ := Real.log a₂; let y₃ := Real.log a₃
  refine ⟨y₁ - y₃, sub_nonneg.mpr (Real.log_le_log hs₃ (le_trans h23 h12)), ?_,
    by nlinarith [sq_nonneg (y₁ + y₃), sq_nonneg y₂]⟩
  have hnonneg : 0 ≤ (a₁ - a₂) * (a₂ - a₃) * (a₁ - a₃) + 2 * a₂ * a₃ ^ 2 := by
    have : 0 ≤ a₁ - a₂ := sub_nonneg.mpr h12; have : 0 ≤ a₂ - a₃ := sub_nonneg.mpr h23
    have : 0 ≤ a₁ - a₃ := by linarith
    positivity
  have hlt2 : (a₁ + a₂) * (a₁ - a₃) * (a₂ + a₃) ≤ 2 * (a₁ / a₃) := by
    rw [mul_div_assoc', le_div_iff₀ hs₃]
    have hpoly : 2 * a₁ - (a₁ + a₂) * (a₁ - a₃) * (a₂ + a₃) * a₃ =
        2 * a₁ * (1 - a₁ * a₂ * a₃) +
          a₃ * ((a₁ - a₂) * (a₂ - a₃) * (a₁ - a₃) + 2 * a₂ * a₃ ^ 2) := by ring
    have h10 : 2 * a₁ * (1 - a₁ * a₂ * a₃) = 0 := by rw [hprod, sub_self, mul_zero]
    linarith [hpoly, h10, mul_nonneg hs₃.le hnonneg]
  have hexp : a₁ / a₃ = Real.exp (y₁ - y₃) := by
    rw [Real.exp_sub, Real.exp_log ha₁, Real.exp_log hs₃]
  have habs_le := (abs_vandermonde_three_le_of_abs_ge h12 h23).trans (hexp ▸ hlt2)
  have hsq : ((s₁ - s₂) * (s₁ - s₃) * (s₂ - s₃)) ^ 2 ≤ (2 * Real.exp (y₁ - y₃)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  refine hsq.trans_eq ?_; rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]; ring

private lemma vandermonde_sq_bound_of_prod_abs_eq_one {r₀ r₁ r₂ : ℝ}
    (h0 : r₀ ≠ 0) (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) (hprod : |r₀| * |r₁| * |r₂| = 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ((r₀ - r₁) * (r₀ - r₂) * (r₁ - r₂)) ^ 2 ≤ 4 * Real.exp (2 * δ) ∧
      δ ^ 2 ≤ 2 * ((Real.log |r₀|) ^ 2 + (Real.log |r₁|) ^ 2 + (Real.log |r₂|) ^ 2) := by
  let P (a b c : ℝ) : Prop := ∃ δ : ℝ, 0 ≤ δ ∧
    ((a - b) * (a - c) * (b - c)) ^ 2 ≤ 4 * Real.exp (2 * δ) ∧
    δ ^ 2 ≤ 2 * ((Real.log |a|) ^ 2 + (Real.log |b|) ^ 2 + (Real.log |c|) ^ 2)
  have hs₁₂ : ∀ {a b c}, P a b c → P b a c := fun ⟨δ, h0, h1, h2⟩ ↦
    ⟨δ, h0, by convert h1 using 1; ring, by linarith⟩
  have hs₂₃ : ∀ {a b c}, P a b c → P a c b := fun ⟨δ, h0, h1, h2⟩ ↦
    ⟨δ, h0, by convert h1 using 1; ring, by linarith⟩
  have hp0 := abs_pos.mpr h0; have hp1 := abs_pos.mpr h1; have hp2 := abs_pos.mpr h2
  rcases le_total |r₁| |r₀| with h10 | h01
  · rcases le_total |r₂| |r₁| with h21 | h12
    · exact vandermonde_sq_le_four_mul_exp_of_sorted r₀ r₁ r₂ hp2 h10 h21 hprod
    · rcases le_total |r₂| |r₀| with h20 | h02
      · exact hs₂₃ (vandermonde_sq_le_four_mul_exp_of_sorted r₀ r₂ r₁ hp1 h20 h12
          (by linear_combination hprod))
      · exact hs₂₃ (hs₁₂ (vandermonde_sq_le_four_mul_exp_of_sorted r₂ r₀ r₁ hp1 h02 h10
          (by linear_combination hprod)))
  · rcases le_total |r₂| |r₀| with h20 | h02
    · exact hs₁₂ (vandermonde_sq_le_four_mul_exp_of_sorted r₁ r₀ r₂ hp2 h01 h20
        (by linear_combination hprod))
    · rcases le_total |r₂| |r₁| with h21 | h12
      · exact hs₁₂ (hs₂₃ (vandermonde_sq_le_four_mul_exp_of_sorted r₁ r₂ r₀ hp0 h21 h02
          (by linear_combination hprod)))
      · exact hs₁₂ (hs₂₃ (hs₁₂ (vandermonde_sq_le_four_mul_exp_of_sorted r₂ r₁ r₀ hp0 h12 h01
          (by linear_combination hprod))))

/-- **Hermite's rank-`2` lattice minimum bound.** -/
private theorem exists_nonzero_mem_rank_two_zlattice_norm_pow_four_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hdim : Module.finrank ℝ E = 2) :
    ∃ w₁ ∈ L, w₁ ≠ 0 ∧ (3 / 4 : ℝ) * ‖w₁‖ ^ 4 ≤ ZLattice.covolume L ^ 2 := by
  let V := ZLattice.covolume L; have hV2pos : 0 < V ^ 2 := sq_pos_of_pos (ZLattice.covolume_pos L _)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hdim]
  let b : Module.Basis (Fin 2) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcard)
  have hb_det :
      ‖(b 0 : E)‖ ^ 2 * ‖(b 1 : E)‖ ^ 2 - (@inner ℝ E _ (b 0 : E) (b 1 : E)) ^ 2 = V ^ 2 := by
    have hg := (ZLattice.covolume_sq_eq_det_gram L b).symm; rw [Matrix.det_fin_two] at hg
    simpa [Matrix.gram_apply, real_inner_self_eq_norm_sq, real_inner_comm, sq] using hg
  let S : Set (E × E) :=
    {p | p.1 ∈ L ∧ p.2 ∈ L ∧ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - (@inner ℝ E _ p.1 p.2) ^ 2 = V ^ 2}
  let R : ℝ := ‖(b 0 : E)‖ + ‖(b 1 : E)‖; let T : Set (E × E) := {p ∈ S | ‖p.1‖ + ‖p.2‖ ≤ R}
  have hT_ne : T.Nonempty :=
    ⟨((b 0 : E), (b 1 : E)), ⟨(b 0).property, (b 1).property, hb_det⟩, le_rfl⟩
  have hB_fin := L.toAddSubgroup.finite_inter (Metric.isBounded_closedBall (x := (0 : E)) (r := R))
  have hT_fin : T.Finite := (hB_fin.prod hB_fin).subset <| by
    rintro ⟨v₁, v₂⟩ ⟨⟨hv₁, hv₂, -⟩, hsum⟩
    exact ⟨⟨by simpa using (by linarith [norm_nonneg v₂] : ‖v₁‖ ≤ R), hv₁⟩,
      ⟨by simpa using (by linarith [norm_nonneg v₁] : ‖v₂‖ ≤ R), hv₂⟩⟩
  obtain ⟨p₀, ⟨hp₀S, hp₀R⟩, hp₀_min⟩ := Set.exists_min_image T (fun p ↦ ‖p.1‖ + ‖p.2‖) hT_fin hT_ne
  have hp₀_all : ∀ p ∈ S, ‖p₀.1‖ + ‖p₀.2‖ ≤ ‖p.1‖ + ‖p.2‖ := fun p hpS ↦
    (le_or_gt (‖p.1‖ + ‖p.2‖) R).elim (fun hle ↦ hp₀_min p ⟨hpS, hle⟩) (fun hgt ↦ hp₀R.trans hgt.le)
  have hex_ordered : ∃ w₁ w₂ : E, (w₁, w₂) ∈ S ∧ ‖w₁‖ ≤ ‖w₂‖ ∧
      ∀ p ∈ S, ‖w₁‖ + ‖w₂‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    rcases le_total ‖p₀.1‖ ‖p₀.2‖ with hle | hge
    · exact ⟨p₀.1, p₀.2, hp₀S, hle, hp₀_all⟩
    · refine ⟨p₀.2, p₀.1, ⟨hp₀S.2.1, hp₀S.1, by rw [mul_comm, real_inner_comm]; exact hp₀S.2.2⟩,
        hge, fun p hpS ↦ by rw [add_comm]; exact hp₀_all p hpS⟩
  obtain ⟨w₁, w₂, ⟨hw₁L, hw₂L, hw_det⟩, hw_le, hw_min⟩ := hex_ordered
  have hw₁_ne : w₁ ≠ 0 := by
    rintro rfl
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      inner_zero_left, sub_zero] at hw_det; linarith
  have hw₁_sq_pos : 0 < ‖w₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₁_ne)
  set q : ℤ := ⌊@inner ℝ E _ w₁ w₂ / ‖w₁‖ ^ 2 + 1 / 2⌋; let w₂' : E := w₂ - (q : ℝ) • w₁
  have hw₂'L : w₂' ∈ L := by
    simpa [w₂', Int.cast_smul_eq_zsmul] using L.sub_mem hw₂L (L.smul_mem q hw₁L)
  have hinner' : @inner ℝ E _ w₁ w₂' = @inner ℝ E _ w₁ w₂ - (q : ℝ) * ‖w₁‖ ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_sq' : ‖w₂'‖ ^ 2 =
      ‖w₂‖ ^ 2 - 2 * (q : ℝ) * @inner ℝ E _ w₁ w₂ + (q : ℝ) ^ 2 * ‖w₁‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      real_inner_comm w₂ w₁]; nlinarith [sq_abs (q : ℝ)]
  have hw'_det : ‖w₁‖ ^ 2 * ‖w₂'‖ ^ 2 - (@inner ℝ E _ w₁ w₂') ^ 2 = V ^ 2 := by
    rw [hnorm_sq', hinner']; linear_combination hw_det
  have hw₁_le_w₂' : ‖w₁‖ ≤ ‖w₂'‖ := by linarith [hw_min (w₁, w₂') ⟨hw₁L, hw₂'L, hw'_det⟩]
  have hq_lo : (q : ℝ) ≤ @inner ℝ E _ w₁ w₂ / ‖w₁‖ ^ 2 + 1 / 2 := Int.floor_le _
  have hq_hi : @inner ℝ E _ w₁ w₂ / ‖w₁‖ ^ 2 + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hinner_lo : -(1 / 2 : ℝ) * ‖w₁‖ ^ 2 ≤ @inner ℝ E _ w₁ w₂' := by
    have h2 := mul_le_mul_of_nonneg_right
      (by linarith : -(1 / 2 : ℝ) ≤ @inner ℝ E _ w₁ w₂ / ‖w₁‖ ^ 2 - (q : ℝ)) hw₁_sq_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hw₁_sq_pos.ne'] at h2; linarith [hinner']
  have hinner_hi : @inner ℝ E _ w₁ w₂' ≤ (1 / 2 : ℝ) * ‖w₁‖ ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right
      (by linarith : @inner ℝ E _ w₁ w₂ / ‖w₁‖ ^ 2 - (q : ℝ) ≤ 1 / 2) hw₁_sq_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hw₁_sq_pos.ne'] at h2; linarith [hinner']
  have hnorm_prod : ‖w₁‖ ^ 4 ≤ ‖w₁‖ ^ 2 * ‖w₂'‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg w₁) hw₁_le_w₂' 2]
  exact ⟨w₁, hw₁L, hw₁_ne, by nlinarith⟩

section CubicField
variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- Every order `O` in a totally real cubic number field `K` has discriminant `O.discr ≥ 21`. -/
theorem twenty_one_le_discr_of_cubic (O : NumberFieldOrder K) (hK : Module.finrank ℚ K = 3) :
    (21 : ℤ) ≤ O.discr := by
  have hpos : 0 < NumberField.discr K := Int.sign_eq_one_iff_pos.mp <| by
    rw [NumberField.sign_discr, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero]
  have hmink := NumberField.abs_discr_ge' K
  rw [hK, IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, pow_zero, one_mul,
    abs_of_pos hpos] at hmink
  have h21K : (21 : ℤ) ≤ NumberField.discr K := by
    have hgt20 : (20 : ℝ) < (NumberField.discr K : ℝ) := by
      norm_num [Nat.factorial] at hmink; linarith
    have hgt20Z : (20 : ℤ) < NumberField.discr K := by exact_mod_cast hgt20
    omega
  rw [O.discr_eq_index_sq_mul]
  have h1 : (1 : ℤ) ≤ (O.index : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero O.index_ne_zero
  nlinarith

/-- Every order `O` in a totally real cubic number field `K` satisfies `4 < (O.discr : ℝ)`. -/
theorem four_lt_discr_of_cubic (O : NumberFieldOrder K) (hK : Module.finrank ℚ K = 3) :
    (4 : ℝ) < (O.discr : ℝ) := by
  have h21 : (21 : ℝ) ≤ (O.discr : ℝ) := by exact_mod_cast O.twenty_one_le_discr_of_cubic hK
  linarith

private lemma nonempty_fin_three_equiv_realEmbedding (hK : Module.finrank ℚ K = 3) :
    Nonempty (Fin 3 ≃ (K →+* ℝ)) := by
  have hcard : Fintype.card (InfinitePlace K) = 3 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, ← IsTotallyReal.finrank,
      IsTotallyReal.nrComplexPlaces_eq_zero, hK]
  let : Fintype (K →+* ℝ) := Fintype.ofEquiv (InfinitePlace K)
    (realEmbeddingEquivInfinitePlace (K := K)).symm
  have hcard' : Fintype.card (K →+* ℝ) = 3 := by
    rw [Fintype.card_congr (realEmbeddingEquivInfinitePlace (K := K)), hcard]
  exact ⟨(Fintype.equivFinOfCardEq hcard').symm⟩

omit [Field K] [NumberField K] [IsTotallyReal K] in
private lemma prod_fin_three_ioi_sq {m : ℕ} (hm : m = 3) (g : Fin 3 → ℂ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (g (finCongr hm j) - g (finCongr hm i)) ^ 2) =
      ((g 0 - g 1) * (g 0 - g 2) * (g 1 - g 2)) ^ 2 := by
  subst hm
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [Fin.prod_univ_three, h0, h1, h2]; simp; ring

/-- **Logarithmic length lower bound for non-torsion order units.** -/
theorem log_norm_sq_ge_of_mem_unitSubgroup_of_cubic (O : NumberFieldOrder K)
    (hK : Module.finrank ℚ K = 3) (σ : Fin 3 ≃ (K →+* ℝ)) {u : (𝓞 K)ˣ}
    (hu : u ∈ O.unitSubgroup) (hnt : u ∉ torsion K) :
    (1 / 8 : ℝ) * (Real.log ((O.discr : ℝ) / 4)) ^ 2 ≤
      ∑ i : Fin 3, (Real.log |σ i (u : K)|) ^ 2 := by
  have hp3 : Nat.Prime (Module.finrank ℚ K) := by rw [hK]; norm_num
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨(u : 𝓞 K), TauCeti.NumberField.Units.adjoin_eq_top_of_finrank_prime hp3 hnt⟩
  have hadj_le : θ.adjoin ≤ O.toRingOfIntegers := by
    rw [TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff]; exact O.mem_toRingOfIntegers.mpr (O.mem_unitSubgroup_iff.mp hu)
  have hdvd : O.index ∣ θ.index := by
    rw [O.index_eq_addSubgroup_index, θ.index_def.trans (AddSubgroup.index_eq_card _).symm]
    exact AddSubgroup.index_dvd_of_le hadj_le
  have hidx_le : (O.index : ℤ) ≤ (θ.index : ℤ) :=
    Int.ofNat_le.mpr (Nat.le_of_dvd θ.index_pos hdvd)
  have hKpos : 0 < NumberField.discr K := Int.sign_eq_one_iff_pos.mp <| by
    rw [NumberField.sign_discr, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero]
  have hdiscr_le : O.discr ≤ (minpoly ℤ (u : 𝓞 K)).discr := by
    rw [O.discr_eq_index_sq_mul, θ.discr_minpoly_eq_index_sq_mul_discr]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hidx_le 2) hKpos.le
  let φ : Fin 3 → (K →ₐ[ℚ] ℂ) := fun i ↦ (Complex.ofRealHom.comp (σ i)).toRatAlgHom
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ σ.injective (RingHom.ext fun x ↦
      Complex.ofReal_injective (AlgHom.congr_fun hij x)), ?_⟩
    rw [Fintype.card_fin, AlgHom.card ℚ K ℂ, hK]
  let eℂ : Fin 3 ≃ (K →ₐ[ℚ] ℂ) := Equiv.ofBijective φ hφ_bij
  have hdim : θ.powerBasis.dim = 3 := by rw [← θ.powerBasis.finrank, hK]
  have hvandℝ : ((minpoly ℤ (u : 𝓞 K)).discr : ℝ) =
      ((σ 0 (u : K) - σ 1 (u : K)) * (σ 0 (u : K) - σ 2 (u : K)) *
        (σ 1 (u : K) - σ 2 (u : K))) ^ 2 := by
    apply Complex.ofReal_injective
    have hpb := congrArg (algebraMap ℚ ℂ) θ.discr_powerBasis_eq_minpoly_discr
    rw [← IsScalarTower.algebraMap_apply ℤ ℚ ℂ, eq_intCast] at hpb
    have hprod_pb := Algebra.discr_powerBasis_eq_prod ℚ ℂ θ.powerBasis ((finCongr hdim).trans eℂ)
    have hgen_θ : θ.powerBasis.gen = (u : K) := θ.powerBasis_gen
    rw [Complex.ofReal_intCast]; change ((minpoly ℤ θ.val).discr : ℂ) = _
    rw [← hpb, hprod_pb, hgen_θ]
    have hg' : ∀ i : Fin θ.powerBasis.dim, ((finCongr hdim).trans eℂ) i (u : K) =
        (σ (finCongr hdim i) (u : K) : ℂ) := fun _ ↦ rfl
    simp_rw [hg']; rw [prod_fin_three_ioi_sq hdim (fun k ↦ (σ k (u : K) : ℂ))]; push_cast; ring
  have hprod : |σ 0 (u : K)| * |σ 1 (u : K)| * |σ 2 (u : K)| = 1 := by
    have hp := Units.prod_norm_embedding_eq_one u
    rw [← Equiv.prod_comp (eℂ.trans (RingHom.equivRatAlgHom K ℂ).symm), Fin.prod_univ_three] at hp
    simpa [eℂ, φ, RingHom.equivRatAlgHom_symm_apply, Complex.norm_real, mul_assoc] using hp
  have hne : ∀ i : Fin 3, σ i (u : K) ≠ 0 := fun i ↦ (map_ne_zero (σ i)).mpr (Units.coe_ne_zero u)
  obtain ⟨δ, -, hδ_exp, hδ_sq⟩ := vandermonde_sq_bound_of_prod_abs_eq_one
    (hne 0) (hne 1) (hne 2) hprod
  have hD_le : (O.discr : ℝ) ≤ 4 * Real.exp (2 * δ) :=
    ((Int.cast_le.mpr hdiscr_le).trans_eq hvandℝ).trans hδ_exp
  have h4 := O.four_lt_discr_of_cubic hK
  have hD4_le : (O.discr : ℝ) / 4 ≤ Real.exp (2 * δ) := by linarith
  have hlog_pos : 0 < Real.log ((O.discr : ℝ) / 4) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((O.discr : ℝ) / 4) ≤ 2 * δ := by
    simpa [Real.log_exp] using Real.log_le_log (by linarith) hD4_le
  have hlog_sq : (Real.log ((O.discr : ℝ) / 4)) ^ 2 ≤ 4 * δ ^ 2 := by
    linarith [pow_le_pow_left₀ hlog_pos.le hlog_le 2]
  rw [Fin.sum_univ_three]; linarith

/-- **Cusick's regulator lower bound for totally real cubic orders** (T. W. Cusick, 1984). -/
theorem cusick_regulator_bound (O : NumberFieldOrder K) (hK : Module.finrank ℚ K = 3) :
    (4 : ℝ) < (O.discr : ℝ) ∧
      (1 / 16 : ℝ) * (Real.log ((O.discr : ℝ) / 4)) ^ 2 ≤ O.regulator := by
  refine ⟨O.four_lt_discr_of_cubic hK, ?_⟩
  have hr : NumberField.Units.rank K = 2 := rank_eq_two_of_isTotallyReal_of_finrank_eq_three hK
  have hdim : Module.finrank ℝ (TauCeti.euclideanLogSpace K) = 2 := by
    rw [(TauCeti.euclideanLogCoordinates K).toLinearEquiv.finrank_eq,
      NumberField.Units.finrank_eq_rank, hr]
  obtain ⟨w₁, hw₁L, hw₁_ne, hw₁_bound⟩ :=
    exists_nonzero_mem_rank_two_zlattice_norm_pow_four_le O.euclideanLogUnitLattice hdim
  rw [O.covolume_euclideanLogUnitLattice_of_cubic hK, mul_pow,
    Real.sq_sqrt (by norm_num)] at hw₁_bound
  have hw₁_sq_le : ‖w₁‖ ^ 2 ≤ 2 * O.regulator := by
    have habs := abs_le_of_sq_le_sq' (by linarith : (‖w₁‖ ^ 2 / 2) ^ 2 ≤ O.regulator ^ 2)
      O.regulator_pos.le
    linarith [habs.2]
  obtain ⟨u, huO, hu_log⟩ := O.mem_logUnitLattice_iff.mp
    (O.mem_euclideanLogUnitLattice_iff.mp hw₁L)
  have hnt : u ∉ torsion K := fun hut ↦ hw₁_ne <|
    (TauCeti.euclideanLogCoordinates K).map_eq_zero_iff.mp
      ((dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr hut).symm.trans hu_log).symm
  have hw₁_eq_emb : TauCeti.euclideanLogSpaceEquiv K w₁ =
      TauCeti.unitLogEmbedding K (Additive.ofMul u) :=
    (TauCeti.unitLogCoordinates K).injective <| by
      rw [TauCeti.unitLogCoordinates_embedding,
        ← TauCeti.euclideanLogCoordinates_eq_unitLogCoordinates, hu_log]
  have hw₁_val : ∀ w : InfinitePlace K, w₁.val w = Real.log (w (u : K)) := fun w ↦ by
    simpa [TauCeti.euclideanLogSpaceEquiv_apply, TauCeti.unitLogEmbedding_apply,
      IsTotallyReal.mult_eq] using congrArg (fun z ↦ z.val w) hw₁_eq_emb
  obtain ⟨σ⟩ := nonempty_fin_three_equiv_realEmbedding (K := K) hK
  have hnorm_eq : ‖w₁‖ ^ 2 = ∑ i : Fin 3, (Real.log |σ i (u : K)|) ^ 2 := by
    rw [← Submodule.norm_coe, PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs, sq_abs, hw₁_val]
    rw [← Equiv.sum_comp (σ.trans realEmbeddingEquivInfinitePlace)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [realEmbeddingEquivInfinitePlace_apply]
  linarith [O.log_norm_sq_ge_of_mem_unitSubgroup_of_cubic hK σ huO hnt]
end CubicField
end CusickBound
end TauCeti.GlobalNumberFields.NumberFieldOrder

/-! ### 5. Domain-authentic witnesses (`ℚ` and `AdjoinRoot (X ^ 3 - 4 * X - 1)`) -/

namespace NumberField.OrderRegulator
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder

section Witnesses
/-- The regulator of the maximal order `ℤ` of `ℚ` equals `1`. -/
theorem regulator_maximal_rat : (maximalNumberFieldOrder ℚ).regulator = 1 := by
  rw [regulator_maximal, NumberField.Units.regulator_rat_eq_one]

/-- The unit group of the maximal order of `ℚ` is multiplicatively isomorphic to `ℤˣ`. -/
theorem nonempty_units_maximal_rat_mulEquiv :
    Nonempty ((maximalNumberFieldOrder ℚ).toSubalgebraˣ ≃* ℤˣ) := by
  have hr := NumberField.Units.rank_eq_zero_of_finrank_eq_one ℚ (Module.finrank_self ℚ)
  let e₁ := (maximalNumberFieldOrder ℚ).unitsMulEquivProdIntUnits
  have hsub : Subsingleton (Multiplicative (Fin (NumberField.Units.rank ℚ) → ℤ)) := by
    rw [hr]; infer_instance
  let e₂ : Multiplicative (Fin (NumberField.Units.rank ℚ) → ℤ) × ℤˣ ≃* ℤˣ :=
    { toFun := Prod.snd
      invFun := fun ε ↦ (1, ε)
      left_inv := fun p ↦ Prod.ext (hsub.elim 1 p.1) rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨e₁.trans e₂⟩

/-- The polynomial `X ^ 3 - 4 * X - 1` is irreducible over `ℚ` (no root modulo `3`). -/
theorem irreducible_cubicWitnessPoly : Irreducible (X ^ 3 - 4 * X - 1 : ℚ[X]) := by
  have h := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    (g := (X ^ 3 - 4 * X - 1 : ℤ[X])) (by monicity!) (by compute_degree!) fun m hm ↦ by
      have h3 := congrArg (Int.cast : ℤ → ZMod 3) hm
      push_cast [eval_sub, eval_pow, eval_X, eval_mul, eval_one, eval_ofNat] at h3
      generalize (m : ZMod 3) = y at h3; revert y; decide
  simpa using h

/-- Concrete totally real cubic witness field `ℚ[X] / (X ^ 3 - 4 * X - 1)` (`Δ = 229`). -/
def CubicWitnessField : Type := AdjoinRoot (X ^ 3 - 4 * X - 1 : ℚ[X])

/-- Field instance on `CubicWitnessField`. -/
scoped instance instFieldCubicWitnessField : Field CubicWitnessField :=
  let _ : Fact (Irreducible (X ^ 3 - 4 * X - 1 : ℚ[X])) := ⟨irreducible_cubicWitnessPoly⟩
  inferInstanceAs (Field (AdjoinRoot (X ^ 3 - 4 * X - 1 : ℚ[X])))

/-- Characteristic-zero instance on `CubicWitnessField`. -/
scoped instance instCharZeroCubicWitnessField : CharZero CubicWitnessField :=
  let _ : Fact (Irreducible (X ^ 3 - 4 * X - 1 : ℚ[X])) := ⟨irreducible_cubicWitnessPoly⟩
  inferInstanceAs (CharZero (AdjoinRoot (X ^ 3 - 4 * X - 1 : ℚ[X])))

private def cubicWitnessAlgEquiv :
    AdjoinRoot (X ^ 3 - 4 * X - 1 : ℚ[X]) ≃ₐ[ℚ] CubicWitnessField :=
  let _ : Fact (Irreducible (X ^ 3 - 4 * X - 1 : ℚ[X])) := ⟨irreducible_cubicWitnessPoly⟩
  AlgEquiv.ofCommutes (RingEquiv.refl _) fun _ ↦ rfl

/-- `CubicWitnessField` has degree `3` over `ℚ`. -/
theorem finrank_cubicWitnessField : Module.finrank ℚ CubicWitnessField = 3 := by
  have hf : (X ^ 3 - 4 * X - 1 : ℚ[X]) ≠ 0 := irreducible_cubicWitnessPoly.ne_zero
  rw [← cubicWitnessAlgEquiv.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hf).finrank,
    AdjoinRoot.powerBasis_dim]
  compute_degree!

/-- `CubicWitnessField` is an algebraic number field. -/
scoped instance instNumberFieldCubicWitnessField : NumberField CubicWitnessField :=
  have : Module.Finite ℚ (AdjoinRoot (X ^ 3 - 4 * X - 1 : ℚ[X])) :=
    (AdjoinRoot.powerBasis irreducible_cubicWitnessPoly.ne_zero).finite
  have : FiniteDimensional ℚ CubicWitnessField :=
    Module.Finite.equiv cubicWitnessAlgEquiv.toLinearEquiv
  ⟨⟩

/-- The field discriminant of `CubicWitnessField` is the prime `229`. -/
theorem discr_cubicWitnessField : _root_.NumberField.discr CubicWitnessField = 229 := by
  let α : CubicWitnessField := cubicWitnessAlgEquiv (AdjoinRoot.root (X ^ 3 - 4 * X - 1 : ℚ[X]))
  let pℤ : ℤ[X] := X ^ 3 - 4 * X - 1
  have hpℤ_monic : pℤ.Monic := by dsimp [pℤ]; monicity!
  have haeval_ℚ : aeval α (X ^ 3 - 4 * X - 1 : ℚ[X]) = 0 := by
    dsimp [α]
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have haeval_ℤ : aeval α pℤ = 0 := by
    have hmap : pℤ.map (algebraMap ℤ ℚ) = (X ^ 3 - 4 * X - 1 : ℚ[X]) := by simp [pℤ]
    rw [← Polynomial.aeval_map_algebraMap ℚ α pℤ, hmap, haeval_ℚ]
  let θ₀ : 𝓞 CubicWitnessField := ⟨α, pℤ, hpℤ_monic, haeval_ℤ⟩
  have hmin_ℚ : minpoly ℚ α = X ^ 3 - 4 * X - 1 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_cubicWitnessPoly haeval_ℚ (by monicity!)).symm
  have hmin_ℤ : minpoly ℤ θ₀ = pℤ := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← _root_.NumberField.RingOfIntegers.minpoly_rat_coe θ₀]
    change minpoly ℚ α = _; rw [hmin_ℚ]; simp [pℤ]
  have hgen : Algebra.adjoin ℚ {(θ₀ : CubicWitnessField)} = ⊤ := by
    let pb := AdjoinRoot.powerBasis irreducible_cubicWitnessPoly.ne_zero
    rw [eq_top_iff]; intro x _
    have himg : cubicWitnessAlgEquiv (cubicWitnessAlgEquiv.symm x) ∈
        (Algebra.adjoin ℚ ({pb.gen} : Set _)).map cubicWitnessAlgEquiv.toAlgHom :=
      Subalgebra.mem_map.mpr
        ⟨cubicWitnessAlgEquiv.symm x, by rw [pb.adjoin_gen_eq_top]; trivial, rfl⟩
    rwa [cubicWitnessAlgEquiv.apply_symm_apply, AlgHom.map_adjoin, Set.image_singleton,
      AdjoinRoot.powerBasis_gen] at himg
  let θ : TauCeti.NumberField.IntegralPrimitiveElement CubicWitnessField := ⟨θ₀, hgen⟩
  have hp_discr : pℤ.discr = 229 := by
    dsimp [pℤ]; rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num)]
    norm_num [coeff_sub, coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]
  have hsf : Squarefree (minpoly ℤ θ.val).discr := by
    rw [hmin_ℤ, hp_discr]; exact Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 229).squarefree
  have hd := θ.discr_minpoly_eq_index_sq_mul_discr
  rw [hmin_ℤ, hp_discr, θ.index_eq_one_of_squarefree_discr hsf] at hd; norm_num at hd; exact hd.symm

/-- `CubicWitnessField` is totally real, as a cubic field of positive discriminant `229`. -/
scoped instance instIsTotallyRealCubicWitnessField : IsTotallyReal CubicWitnessField :=
  IsTotallyReal.of_zero_lt_discr
    (by rw [discr_cubicWitnessField]; norm_num) (by rw [finrank_cubicWitnessField]; norm_num)

/-- Cusick's bound instantiated on the maximal order of `CubicWitnessField` (`Δ = 229`). -/
theorem cusick_bound_maximal_cubicWitnessField :
    (1 / 16 : ℝ) * (Real.log (229 / 4 : ℝ)) ^ 2 ≤
      (maximalNumberFieldOrder CubicWitnessField).regulator := by
  have h := (maximalNumberFieldOrder CubicWitnessField).cusick_regulator_bound
    finrank_cubicWitnessField
  simpa [discr_maximal, discr_cubicWitnessField] using h.2

/-- Non-maximal cubic order witness: on `ℤ + 2 𝓞 CubicWitnessField` (`Δ = 3664`), the unit group
decomposes as `ℤ² × ℤˣ` and `(1 / 16) * (log 916)² ≤ R`. -/
theorem cusick_bound_intAddMulOrder_two :
    (intAddMulOrder CubicWitnessField 2).discr = 3664 ∧
      Nonempty ((intAddMulOrder CubicWitnessField 2).toSubalgebraˣ ≃*
        (Multiplicative (Fin 2 → ℤ) × ℤˣ)) ∧
      (1 / 16 : ℝ) * (Real.log 916) ^ 2 ≤ (intAddMulOrder CubicWitnessField 2).regulator := by
  have hdiscr : (intAddMulOrder CubicWitnessField 2).discr = 3664 := by
    rw [discr_intAddMulOrder, finrank_cubicWitnessField, discr_cubicWitnessField]; norm_num
  refine ⟨hdiscr,
    (intAddMulOrder CubicWitnessField 2).nonempty_cubicUnitsMulEquiv finrank_cubicWitnessField, ?_⟩
  have h := (intAddMulOrder CubicWitnessField 2).cusick_regulator_bound finrank_cubicWitnessField
  have h916 : (((intAddMulOrder CubicWitnessField 2).discr : ℝ) / 4) = 916 := by
    rw [hdiscr]; norm_num
  simpa [h916] using h.2
end Witnesses
end NumberField.OrderRegulator
