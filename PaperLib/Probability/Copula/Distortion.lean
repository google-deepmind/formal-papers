module

public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall
public import PaperLib.Statistics.Dependence.Copula.SurvivalSklar

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Copula Distortions, Unit-Interval Pseudo-Products, and Kendall Distribution Functions

This module develops order-automorphism distortions on `unitInterval`, strict unit-interval
pseudo-products (strict triangular norms), the Durante–Foschi–Sarkoci extremal tail-dependence
distortion laws for bivariate copulas, and bivariate Kendall distribution functions with their
Sklar/survival-Sklar invariance, canonical closed forms, and recovery of population Kendall's tau.

## Main declarations

* `unitInterval.rpowOrderIso`, `unitInterval.continuous_orderIso`,
  `ProbabilityTheory.unitPseudoProd`, `ProbabilityTheory.unitPseudoProd_comm`,
  `ProbabilityTheory.unitPseudoProd_assoc`, `ProbabilityTheory.continuous_unitPseudoProd`,
  `ProbabilityTheory.unitPseudoProd_comp_rpowOrderIso`, `ProbabilityTheory.unitPseudoProd_refl`:
  power order automorphisms of `unitInterval`, automatic continuity and endpoint preservation of
  order automorphisms, and commutative associative jointly continuous unit-interval pseudo-products
  with power-rescaling invariance.
* `ProbabilityTheory.Copula.distortFun`, `ProbabilityTheory.Copula.isCopula_distortFun_iff`,
  `ProbabilityTheory.Copula.distort`,
  `ProbabilityTheory.Copula.hasLowerTailDep_of_diag_distort_rpow`,
  `ProbabilityTheory.Copula.hasUpperTailDep_of_diag_distort_rpow`,
  `ProbabilityTheory.Copula.hasLowerTailDep_zero_of_diag_distort_exp`,
  `ProbabilityTheory.Copula.hasLowerTailDep_distort_rpow`,
  `ProbabilityTheory.Copula.hasUpperTailDep_distort_rpow`,
  `ProbabilityTheory.Copula.hasLowerTailDep_zero_distort_exp`: multiplicative copula distortions
  and the Durante–Foschi–Sarkoci power-law lower/upper tail transformation and exponential lower
  tail annihilation theorems.
* `ProbabilityTheory.kendallFun`, `ProbabilityTheory.survivalKendallFun`,
  `ProbabilityTheory.Copula.kendallFun`,
  `ProbabilityTheory.map_prodMap_cdf_eq_measure_sklarCopula`,
  `ProbabilityTheory.map_prodMap_survivalFun_eq_measure_survivalCopula`,
  `ProbabilityTheory.kendallFun_eq_sklarCopula`,
  `ProbabilityTheory.survivalKendallFun_eq_survivalCopula`,
  `ProbabilityTheory.Copula.kendallFun_frechetUpper`,
  `ProbabilityTheory.Copula.kendallFun_indep`,
  `ProbabilityTheory.kendallTau_eq_three_sub_four_mul_integral_kendallFun`,
  `ProbabilityTheory.kendallTau_eq_three_sub_four_mul_integral_survivalKendallFun`: Kendall and
  survival Kendall distribution functions, atomless Sklar and survival-Sklar invariance, explicit
  evaluations for comonotonicity and independence, and integral recovery of Kendall's tau.

## References

* Sabrina Mulinacci, Massimo Ricci, *Kaminsky Type Functional Equations and Bivariate Residual
  Lifetimes Distributions*, arXiv:2508.05079 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### 1. Unit-Interval Order Automorphisms and Pseudo-Products -/

namespace unitInterval

/-- The **power order automorphism** `x ↦ x ^ β` of `unitInterval` (`[0, 1]`) for `β > 0`, with
inverse `x ↦ x ^ (1 / β)`. -/
def rpowOrderIso (β : ℝ) (hβ : 0 < β) : unitInterval ≃o unitInterval where
  toFun x := ⟨(x : ℝ) ^ β, Real.rpow_nonneg x.property.1 β, Real.rpow_le_one x.property.1
      x.property.2 hβ.le⟩
  invFun x := ⟨(x : ℝ) ^ (1 / β), Real.rpow_nonneg x.property.1 (1 / β),
    Real.rpow_le_one x.property.1 x.property.2 (one_div_pos.mpr hβ).le⟩
  left_inv x := by
    ext
    dsimp only
    rw [← Real.rpow_mul x.property.1, mul_one_div_cancel hβ.ne', Real.rpow_one]
  right_inv x := by
    ext
    dsimp only
    rw [← Real.rpow_mul x.property.1, one_div_mul_cancel hβ.ne', Real.rpow_one]
  map_rel_iff' {x y} := by
    change (x : ℝ) ^ β ≤ (y : ℝ) ^ β ↔ (x : ℝ) ≤ (y : ℝ)
    exact Real.rpow_le_rpow_iff x.property.1 y.property.1 hβ

/-- Real coercion of `unitInterval.rpowOrderIso β hβ x`. -/
@[simp, grind =]
theorem rpowOrderIso_apply (β : ℝ) (hβ : 0 < β) (x : unitInterval) :
    (rpowOrderIso β hβ x : ℝ) = (x : ℝ) ^ β := (rfl)

/-- Real coercion of `(unitInterval.rpowOrderIso β hβ).symm x`. -/
@[simp, grind =]
theorem rpowOrderIso_symm_apply (β : ℝ) (hβ : 0 < β) (x : unitInterval) :
    ((rpowOrderIso β hβ).symm x : ℝ) = (x : ℝ) ^ (1 / β) := (rfl)

/-- Inverse identification `(unitInterval.rpowOrderIso β hβ).symm = rpowOrderIso (1 / β) _`. -/
theorem rpowOrderIso_symm (β : ℝ) (hβ : 0 < β) :
    (rpowOrderIso β hβ).symm = rpowOrderIso (1 / β) (one_div_pos.mpr hβ) := by
  ext x; rfl

/-- `unitInterval.rpowOrderIso β hβ` fixes `0`. -/
theorem rpowOrderIso_zero (β : ℝ) (hβ : 0 < β) : rpowOrderIso β hβ 0 = 0 := by
  ext; simp [Real.zero_rpow hβ.ne']

/-- `unitInterval.rpowOrderIso β hβ` fixes `1`. -/
theorem rpowOrderIso_one (β : ℝ) (hβ : 0 < β) : rpowOrderIso β hβ 1 = 1 := by
  ext; simp

/-- Every order automorphism `h : unitInterval ≃o unitInterval` is continuous in the subspace
topology on `unitInterval`. -/
@[continuity, fun_prop]
theorem continuous_orderIso (h : unitInterval ≃o unitInterval) : Continuous h := by
  let _ : OrderTopology unitInterval := orderTopology_of_ordConnected (t := Set.Icc (0 : ℝ) 1)
  exact h.continuous

/-- The inverse of an order automorphism `h : unitInterval ≃o unitInterval` is continuous. -/
@[continuity, fun_prop]
theorem continuous_orderIso_symm (h : unitInterval ≃o unitInterval) : Continuous h.symm :=
  continuous_orderIso h.symm

/-- Every order automorphism of `unitInterval` fixes the bottom endpoint `0`. -/
@[simp, grind =]
theorem orderIso_map_zero (h : unitInterval ≃o unitInterval) : h 0 = 0 := by
  refine le_antisymm ?_ unitInterval.nonneg'
  simpa only [h.apply_symm_apply] using h.monotone (unitInterval.nonneg' (t := h.symm 0))

/-- Every order automorphism of `unitInterval` fixes the top endpoint `1`. -/
@[simp, grind =]
theorem orderIso_map_one (h : unitInterval ≃o unitInterval) : h 1 = 1 := by
  refine le_antisymm unitInterval.le_one' ?_
  simpa only [h.apply_symm_apply] using h.monotone (unitInterval.le_one' (t := h.symm 1))

/-- An order automorphism of `unitInterval` maps `x` to `0` iff `x = 0`. -/
@[simp, grind =]
theorem orderIso_eq_zero_iff (h : unitInterval ≃o unitInterval) {x : unitInterval} :
    h x = 0 ↔ x = 0 := by
  conv_lhs => rw [← orderIso_map_zero h]
  exact h.injective.eq_iff

/-- An order automorphism of `unitInterval` maps `x` to `1` iff `x = 1`. -/
@[simp, grind =]
theorem orderIso_eq_one_iff (h : unitInterval ≃o unitInterval) {x : unitInterval} :
    h x = 1 ↔ x = 1 := by
  conv_lhs => rw [← orderIso_map_one h]
  exact h.injective.eq_iff

/-- An order automorphism of `unitInterval` preserves strict positivity `0 < x`. -/
@[simp, grind =]
theorem orderIso_pos_iff (h : unitInterval ≃o unitInterval) {x : unitInterval} :
    0 < h x ↔ 0 < x := by
  conv_lhs => rw [← orderIso_map_zero h]
  exact h.lt_iff_lt

/-- An order automorphism of `unitInterval` preserves `x < 1`. -/
@[simp, grind =]
theorem orderIso_lt_one_iff (h : unitInterval ≃o unitInterval) {x : unitInterval} :
    h x < 1 ↔ x < 1 := by
  conv_lhs => rw [← orderIso_map_one h]
  exact h.lt_iff_lt

end unitInterval

namespace ProbabilityTheory

/-- The **unit-interval pseudo-product** (strict triangular norm) generated by an order
automorphism `h : unitInterval ≃o unitInterval`, defined by `a ⊙_h b = h(h⁻¹(a) * h⁻¹(b))`. -/
def unitPseudoProd (h : unitInterval ≃o unitInterval) (a b : unitInterval) : unitInterval :=
  h ⟨(h.symm a : ℝ) * (h.symm b : ℝ), unitInterval.mul_mem (h.symm a).property (h.symm b).property⟩

/-- Definitional unfolding of `ProbabilityTheory.unitPseudoProd`. -/
theorem unitPseudoProd_def (h : unitInterval ≃o unitInterval) (a b : unitInterval) :
    unitPseudoProd h a b =
      h ⟨(h.symm a : ℝ) * (h.symm b : ℝ), unitInterval.mul_mem (h.symm a).property
          (h.symm b).property⟩ :=
  (rfl)

/-- Multiplication-level unfolding `unitPseudoProd h a b = h (h.symm a * h.symm b)`. -/
theorem unitPseudoProd_eq_apply_mul (h : unitInterval ≃o unitInterval) (a b : unitInterval) :
    unitPseudoProd h a b = h (h.symm a * h.symm b) := (rfl)

/-- Real coercion of `ProbabilityTheory.unitPseudoProd`. -/
@[simp, grind =]
theorem coe_unitPseudoProd (h : unitInterval ≃o unitInterval) (a b : unitInterval) :
    (unitPseudoProd h a b : ℝ) =
      (h ⟨(h.symm a : ℝ) * (h.symm b : ℝ), unitInterval.mul_mem (h.symm a).property
          (h.symm b).property⟩ : ℝ) :=
  (rfl)

/-- Commutativity of `unitPseudoProd h`. -/
theorem unitPseudoProd_comm (h : unitInterval ≃o unitInterval) (a b : unitInterval) :
    unitPseudoProd h a b = unitPseudoProd h b a := by
  rw [unitPseudoProd_eq_apply_mul, unitPseudoProd_eq_apply_mul, mul_comm]

/-- Associativity of `unitPseudoProd h`. -/
theorem unitPseudoProd_assoc (h : unitInterval ≃o unitInterval) (a b c : unitInterval) :
    unitPseudoProd h (unitPseudoProd h a b) c = unitPseudoProd h a (unitPseudoProd h b c) := by
  simp only [unitPseudoProd_eq_apply_mul, h.symm_apply_apply, mul_assoc]

/-- Right neutral element `1` for `unitPseudoProd h`. -/
@[simp, grind =]
theorem unitPseudoProd_one_right (h : unitInterval ≃o unitInterval) (a : unitInterval) :
    unitPseudoProd h a 1 = a := by
  rw [unitPseudoProd_eq_apply_mul, unitInterval.orderIso_map_one, mul_one, h.apply_symm_apply]

/-- Left neutral element `1` for `unitPseudoProd h`. -/
@[simp, grind =]
theorem unitPseudoProd_one_left (h : unitInterval ≃o unitInterval) (a : unitInterval) :
    unitPseudoProd h 1 a = a := by
  rw [unitPseudoProd_comm, unitPseudoProd_one_right]

/-- Right absorbing element `0` for `unitPseudoProd h`. -/
@[simp, grind =]
theorem unitPseudoProd_zero_right (h : unitInterval ≃o unitInterval) (a : unitInterval) :
    unitPseudoProd h a 0 = 0 := by
  rw [unitPseudoProd_eq_apply_mul, unitInterval.orderIso_map_zero, mul_zero,
    unitInterval.orderIso_map_zero]

/-- Left absorbing element `0` for `unitPseudoProd h`. -/
@[simp, grind =]
theorem unitPseudoProd_zero_left (h : unitInterval ≃o unitInterval) (a : unitInterval) :
    unitPseudoProd h 0 a = 0 := by
  rw [unitPseudoProd_comm, unitPseudoProd_zero_right]

/-- Left strict monotonicity of `unitPseudoProd h` for any positive right factor `0 < b`. -/
theorem unitPseudoProd_strictMono_left (h : unitInterval ≃o unitInterval) {b : unitInterval}
    (hb : 0 < b) : StrictMono (fun a ↦ unitPseudoProd h a b) := by
  intro a₁ a₂ ha
  dsimp only
  rw [unitPseudoProd_eq_apply_mul, unitPseudoProd_eq_apply_mul, h.lt_iff_lt]
  have hb' : 0 < (h.symm b : ℝ) :=
    unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff h.symm).mpr hb)
  have ha' : (h.symm a₁ : ℝ) < (h.symm a₂ : ℝ) :=
    Subtype.coe_lt_coe.mpr (h.symm.lt_iff_lt.mpr ha)
  exact Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_right ha' hb')

/-- Right strict monotonicity of `unitPseudoProd h` for any positive left factor `0 < a`. -/
theorem unitPseudoProd_strictMono_right (h : unitInterval ≃o unitInterval) {a : unitInterval}
    (ha : 0 < a) : StrictMono (fun b ↦ unitPseudoProd h a b) := by
  intro b₁ b₂ hb
  dsimp only
  rw [unitPseudoProd_comm h a b₁, unitPseudoProd_comm h a b₂]
  exact unitPseudoProd_strictMono_left h ha hb

/-- Archimedean strict diagonal inequality `unitPseudoProd h a a < a` for `a ∈ Set.Ioo 0 1`. -/
theorem unitPseudoProd_self_lt (h : unitInterval ≃o unitInterval) {a : unitInterval}
    (ha : a ∈ Set.Ioo (0 : unitInterval) 1) : unitPseudoProd h a a < a := by
  calc unitPseudoProd h a a < unitPseudoProd h a 1 :=
        unitPseudoProd_strictMono_right h ha.1 ha.2
    _ = a := unitPseudoProd_one_right h a

/-- Joint continuity of `unitPseudoProd h` on `unitInterval × unitInterval`. -/
@[continuity, fun_prop]
theorem continuous_unitPseudoProd (h : unitInterval ≃o unitInterval) :
    Continuous (fun p : unitInterval × unitInterval ↦ unitPseudoProd h p.1 p.2) := by
  have h1 : Continuous h := unitInterval.continuous_orderIso h
  have h2 : Continuous h.symm := unitInterval.continuous_orderIso_symm h
  exact h1.comp ((h2.comp continuous_fst).mul (h2.comp continuous_snd))

/-- **Power-rescaling invariance of `unitPseudoProd`**: replacing `h` by `x ↦ h(x ^ β)` (`β > 0`),
i.e. `(unitInterval.rpowOrderIso β hβ).trans h`, leaves `unitPseudoProd` unchanged. -/
theorem unitPseudoProd_comp_rpowOrderIso (h : unitInterval ≃o unitInterval) (β : ℝ) (hβ : 0 < β)
    (a b : unitInterval) :
    unitPseudoProd ((unitInterval.rpowOrderIso β hβ).trans h) a b = unitPseudoProd h a b := by
  rw [unitPseudoProd_eq_apply_mul, unitPseudoProd_eq_apply_mul, OrderIso.trans_apply]
  congr 1
  ext
  simp only [unitInterval.rpowOrderIso_apply, Set.Icc.coe_mul, OrderIso.symm_trans_apply,
    unitInterval.rpowOrderIso_symm_apply]
  rw [← Real.mul_rpow (h.symm a).property.1 (h.symm b).property.1,
    ← Real.rpow_mul (mul_nonneg (h.symm a).property.1 (h.symm b).property.1),
    one_div_mul_cancel hβ.ne', Real.rpow_one]

/-- Standard-product witness: `unitPseudoProd (OrderIso.refl unitInterval) a b = a * b`. -/
@[simp, grind =]
theorem unitPseudoProd_refl (a b : unitInterval) :
    unitPseudoProd (OrderIso.refl unitInterval) a b = a * b := (rfl)

/-! ### 2. Distorted Copulas and Durante–Foschi–Sarkoci Tail Dependence Theorems -/

namespace Copula

/-- The **multiplicative distortion function** `C_ψ(u, v) = ψ(C(ψ⁻¹(u), ψ⁻¹(v)))` of a bivariate
copula `C` by an order automorphism `ψ : unitInterval ≃o unitInterval`. -/
def distortFun (ψ : unitInterval ≃o unitInterval) (C : Copula)
    (u v : unitInterval) : unitInterval :=
  ψ ⟨C (ψ.symm u) (ψ.symm v), C.nonneg (ψ.symm u) (ψ.symm v), C.le_one (ψ.symm u) (ψ.symm v)⟩

/-- Definitional unfolding of `ProbabilityTheory.Copula.distortFun`. -/
theorem distortFun_def (ψ : unitInterval ≃o unitInterval) (C : Copula) (u v : unitInterval) :
    distortFun ψ C u v =
      ψ ⟨C (ψ.symm u) (ψ.symm v), C.nonneg (ψ.symm u) (ψ.symm v),
        C.le_one (ψ.symm u) (ψ.symm v)⟩ := (rfl)

/-- Coercion of `Copula.distortFun` to `ℝ`. -/
@[simp, grind =]
theorem coe_distortFun (ψ : unitInterval ≃o unitInterval) (C : Copula) (u v : unitInterval) :
    (distortFun ψ C u v : ℝ) =
      (ψ ⟨C (ψ.symm u) (ψ.symm v), C.nonneg (ψ.symm u) (ψ.symm v),
        C.le_one (ψ.symm u) (ψ.symm v)⟩ : ℝ) := (rfl)

/-- Groundedness of `Copula.distortFun` along `v = 0`. -/
@[simp, grind =]
theorem distortFun_zero_right (ψ : unitInterval ≃o unitInterval) (C : Copula) (u : unitInterval) :
    distortFun ψ C u 0 = 0 := by
  rw [distortFun_def]
  have hz : (⟨C (ψ.symm u) (ψ.symm 0), C.nonneg _ _, C.le_one _ _⟩ : unitInterval) = 0 := by
    ext; simp
  rw [hz, unitInterval.orderIso_map_zero]

/-- Groundedness of `Copula.distortFun` along `u = 0`. -/
@[simp, grind =]
theorem distortFun_zero_left (ψ : unitInterval ≃o unitInterval) (C : Copula) (v : unitInterval) :
    distortFun ψ C 0 v = 0 := by
  rw [distortFun_def]
  have hz : (⟨C (ψ.symm 0) (ψ.symm v), C.nonneg _ _, C.le_one _ _⟩ : unitInterval) = 0 := by
    ext; simp
  rw [hz, unitInterval.orderIso_map_zero]

/-- Uniform first marginal of `Copula.distortFun` along `v = 1`. -/
@[simp, grind =]
theorem distortFun_one_right (ψ : unitInterval ≃o unitInterval) (C : Copula) (u : unitInterval) :
    distortFun ψ C u 1 = u := by
  rw [distortFun_def]
  have h1 : (⟨C (ψ.symm u) (ψ.symm 1), C.nonneg _ _, C.le_one _ _⟩ : unitInterval) = ψ.symm u := by
    ext; simp
  rw [h1, ψ.apply_symm_apply]

/-- Uniform second marginal of `Copula.distortFun` along `u = 1`. -/
@[simp, grind =]
theorem distortFun_one_left (ψ : unitInterval ≃o unitInterval) (C : Copula) (v : unitInterval) :
    distortFun ψ C 1 v = v := by
  rw [distortFun_def]
  have h1 : (⟨C (ψ.symm 1) (ψ.symm v), C.nonneg _ _, C.le_one _ _⟩ : unitInterval) = ψ.symm v := by
    ext; simp
  rw [h1, ψ.apply_symm_apply]

/-- `u v ↦ (Copula.distortFun ψ C u v : ℝ)` is a bivariate copula if and only if it is
2-increasing on `unitInterval × unitInterval`. -/
theorem isCopula_distortFun_iff (ψ : unitInterval ≃o unitInterval) (C : Copula) :
    IsCopula (fun u v ↦ (distortFun ψ C u v : ℝ)) ↔
      ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
        0 ≤ (distortFun ψ C u₂ v₂ : ℝ) - (distortFun ψ C u₂ v₁ : ℝ) -
          (distortFun ψ C u₁ v₂ : ℝ) + (distortFun ψ C u₁ v₁ : ℝ) := by
  rw [isCopula_iff]
  simp only [distortFun_zero_right, Set.Icc.coe_zero, implies_true, distortFun_zero_left,
    distortFun_one_right, distortFun_one_left, true_and]

/-- Distorting the independence copula `Copula.indep` by `ψ` yields `unitPseudoProd ψ`. -/
@[simp, grind =]
theorem distortFun_indep (ψ : unitInterval ≃o unitInterval) (u v : unitInterval) :
    distortFun ψ Copula.indep u v = unitPseudoProd ψ u v := by
  rw [distortFun_def, unitPseudoProd_def]
  congr 1; ext; simp

/-- Bundled **multiplicatively distorted copula** `Copula.distort ψ C hrect` associated with an
order automorphism `ψ : unitInterval ≃o unitInterval` and a 2-increasing distortion function. -/
def distort (ψ : unitInterval ≃o unitInterval) (C : Copula)
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (distortFun ψ C u₂ v₂ : ℝ) - (distortFun ψ C u₂ v₁ : ℝ) -
        (distortFun ψ C u₁ v₂ : ℝ) + (distortFun ψ C u₁ v₁ : ℝ)) : Copula :=
  Copula.ofIsCopula (fun u v ↦ (distortFun ψ C u v : ℝ))
    ((isCopula_distortFun_iff ψ C).mpr hrect)

/-- Pointwise evaluation of `Copula.distort`. -/
@[simp, grind =]
theorem distort_apply (ψ : unitInterval ≃o unitInterval) (C : Copula)
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (distortFun ψ C u₂ v₂ : ℝ) - (distortFun ψ C u₂ v₁ : ℝ) -
        (distortFun ψ C u₁ v₂ : ℝ) + (distortFun ψ C u₁ v₁ : ℝ))
    (u v : unitInterval) :
    distort ψ C hrect u v = (distortFun ψ C u v : ℝ) := by
  rw [distort, ofIsCopula_apply]

/-- Every order automorphism `ψ` leaves the comonotonicity copula `Copula.frechetUpper` invariant
under `Copula.distortFun`. -/
theorem distortFun_frechetUpper (ψ : unitInterval ≃o unitInterval) (u v : unitInterval) :
    (distortFun ψ Copula.frechetUpper u v : ℝ) = Copula.frechetUpper u v := by
  have hmin : (⟨Copula.frechetUpper (ψ.symm u) (ψ.symm v),
      Copula.frechetUpper.nonneg _ _, Copula.frechetUpper.le_one _ _⟩ : unitInterval) =
        min (ψ.symm u) (ψ.symm v) := by
    ext; simp [frechetUpper_apply]
  rw [coe_distortFun, hmin, ψ.monotone.map_min, ψ.apply_symm_apply, ψ.apply_symm_apply,
    frechetUpper_apply]
  rfl

/-- Concrete bundled witness: distorting `Copula.frechetUpper` by any order automorphism `ψ` yields
`Copula.frechetUpper`. -/
theorem distort_frechetUpper (ψ : unitInterval ≃o unitInterval) :
    distort ψ Copula.frechetUpper (fun u₁ u₂ v₁ v₂ hu hv ↦ by
      simp only [distortFun_frechetUpper]
      rw [← rectVol_def]
      exact Copula.frechetUpper.rectVol_nonneg hu hv) = Copula.frechetUpper := by
  ext u v; rw [distort_apply, distortFun_frechetUpper]

private lemma tendsto_symm_projIcc_nhdsWithin_zero (ψ : unitInterval ≃o unitInterval) :
    Tendsto (fun u : ℝ ↦ (ψ.symm (Set.projIcc 0 1 zero_le_one u) : ℝ))
      (𝓝[Set.Ioo 0 1] 0) (𝓝[Set.Ioo 0 1] 0) := by
  let f : ℝ → ℝ := fun u ↦ (ψ.symm (Set.projIcc 0 1 zero_le_one u) : ℝ)
  have hf_cont : Continuous f :=
    continuous_subtypeVal.comp
      ((unitInterval.continuous_orderIso_symm ψ).comp continuous_projIcc)
  have hf0 : f 0 = 0 := by simp [f]
  have hmaps : Set.MapsTo f (Set.Ioo 0 1) (Set.Ioo 0 1) := by
    intro u ⟨hu0, hu1⟩
    let u' : unitInterval := ⟨u, hu0.le, hu1.le⟩
    have hp : Set.projIcc 0 1 zero_le_one u = u' := Set.projIcc_of_mem zero_le_one u'.property
    change (ψ.symm (Set.projIcc 0 1 zero_le_one u) : ℝ) ∈ Set.Ioo 0 1
    rw [hp]
    exact ⟨unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff ψ.symm).mpr hu0),
      unitInterval.coe_lt_one.mpr ((unitInterval.orderIso_lt_one_iff ψ.symm).mpr hu1)⟩
  exact (hf0 ▸ hf_cont.tendsto 0).inf (tendsto_principal_principal.mpr hmaps)

private lemma tendsto_symm_projIcc_nhdsWithin_one (ψ : unitInterval ≃o unitInterval) :
    Tendsto (fun u : ℝ ↦ (ψ.symm (Set.projIcc 0 1 zero_le_one u) : ℝ))
      (𝓝[Set.Ioo 0 1] 1) (𝓝[Set.Ioo 0 1] 1) := by
  let f : ℝ → ℝ := fun u ↦ (ψ.symm (Set.projIcc 0 1 zero_le_one u) : ℝ)
  have hf_cont : Continuous f :=
    continuous_subtypeVal.comp
      ((unitInterval.continuous_orderIso_symm ψ).comp continuous_projIcc)
  have hf1 : f 1 = 1 := by simp [f]
  have hmaps : Set.MapsTo f (Set.Ioo 0 1) (Set.Ioo 0 1) := by
    intro u ⟨hu0, hu1⟩
    let u' : unitInterval := ⟨u, hu0.le, hu1.le⟩
    have hp : Set.projIcc 0 1 zero_le_one u = u' := Set.projIcc_of_mem zero_le_one u'.property
    change (ψ.symm (Set.projIcc 0 1 zero_le_one u) : ℝ) ∈ Set.Ioo 0 1
    rw [hp]
    exact ⟨unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff ψ.symm).mpr hu0),
      unitInterval.coe_lt_one.mpr ((unitInterval.orderIso_lt_one_iff ψ.symm).mpr hu1)⟩
  exact (hf1 ▸ hf_cont.tendsto 1).inf (tendsto_principal_principal.mpr hmaps)

private lemma hasLowerTailDep_of_diag_distort_tendsto (ψ : unitInterval ≃o unitInterval)
    {C C' : Copula} {ℓ : ℝ}
    (hdiag : ∀ u : unitInterval,
      C' u u = (ψ ⟨C (ψ.symm u) (ψ.symm u), C.nonneg _ _, C.le_one _ _⟩ : ℝ))
    (hQL : Tendsto (fun x : ℝ ↦ (ψ (Set.projIcc 0 1 zero_le_one (C.cdf x x)) : ℝ) /
        (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)) (𝓝[Set.Ioo 0 1] 0) (𝓝 ℓ)) :
    C'.HasLowerTailDep ℓ := by
  rw [hasLowerTailDep_iff]
  refine (hQL.comp (tendsto_symm_projIcc_nhdsWithin_zero ψ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu0, hu1⟩
  let u' : unitInterval := ⟨u, hu0.le, hu1.le⟩
  let x' : unitInterval := ψ.symm u'
  have hp_u : Set.projIcc 0 1 zero_le_one u = u' := Set.projIcc_of_mem zero_le_one u'.property
  have hp_x : Set.projIcc 0 1 zero_le_one (x' : ℝ) = x' :=
      Set.projIcc_of_mem zero_le_one x'.property
  have hC_coe : C.cdf (x' : ℝ) (x' : ℝ) = C x' x' := C.cdf_coe x' x'
  have hp_C : Set.projIcc 0 1 zero_le_one (C x' x') =
      ⟨C x' x', C.nonneg x' x', C.le_one x' x'⟩ :=
    Set.projIcc_of_mem zero_le_one ⟨C.nonneg x' x', C.le_one x' x'⟩
  dsimp only [Function.comp_apply]
  rw [C'.lowerTailQuotient_of_mem_Ioo ⟨hu0, hu1⟩, hp_u, hC_coe, hp_x, hp_C, ψ.apply_symm_apply,
    hdiag u']

/-- **Durante–Foschi–Sarkoci power-law lower tail distortion theorem**: if `ψ` is regularly varying
at `0⁺` as `b * x ^ α` (`b > 0`, `α > 0`), `C'` satisfies the diagonal distortion identity
`C'(u, u) = ψ(C(ψ⁻¹(u), ψ⁻¹(u)))` on `unitInterval`, and `C` has lower tail-dependence coefficient
`c`, then `C'` has lower tail-dependence coefficient `c ^ α`. -/
theorem hasLowerTailDep_of_diag_distort_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ) / (b * x ^ α))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C C' : Copula}
    (hdiag : ∀ u : unitInterval,
      C' u u = (ψ ⟨C (ψ.symm u) (ψ.symm u), C.nonneg _ _, C.le_one _ _⟩ : ℝ))
    (hC : C.HasLowerTailDep c) :
    C'.HasLowerTailDep (c ^ α) := by
  let ψR : ℝ → ℝ := fun x ↦ (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)
  let R : ℝ → ℝ := fun x ↦ ψR x / (b * x ^ α)
  let QL : ℝ → ℝ := fun x ↦ ψR (C.cdf x x) / ψR x
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := hC.mem_Icc
  refine hasLowerTailDep_of_diag_distort_tendsto ψ hdiag ?_
  change Tendsto QL (𝓝[Set.Ioo 0 1] 0) (𝓝 (c ^ α))
  have hqpow : Tendsto (fun x : ℝ ↦ (C.lowerTailQuotient x) ^ α)
      (𝓝[Set.Ioo 0 1] 0) (𝓝 (c ^ α)) :=
    (Real.continuousAt_rpow_const c α (Or.inr hα.le)).tendsto.comp (hasLowerTailDep_iff.mp hC)
  rcases eq_or_lt_of_le hc_mem.1 with rfl | hc_pos
  · rw [Real.zero_rpow hα.ne'] at hqpow ⊢
    have hR_bds : ∀ᶠ y in 𝓝[Set.Ioo 0 1] 0, 1 / 2 ≤ R y ∧ R y ≤ 2 := by
      have h1 : ∀ᶠ y in 𝓝[Set.Ioo 0 1] 0, 1 / 2 < R y :=
        hlim.eventually (Ioi_mem_nhds (by norm_num))
      have h2 : ∀ᶠ y in 𝓝[Set.Ioo 0 1] 0, R y < 2 :=
        hlim.eventually (Iio_mem_nhds (by norm_num))
      filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1.le, hy2.le⟩
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hR_bds hqpow ⊢
    obtain ⟨η, hη0, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp hR_bds
    let δ : ℝ := min η 1
    have hδ0 : 0 < δ := lt_min hη0 zero_lt_one
    have hmemδ : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ0
    have hsq : Tendsto (fun x : ℝ ↦ 4 * (C.lowerTailQuotient x) ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa using hqpow.const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [hmemδ] with x _
      exact div_nonneg (ψ _).property.1 (ψ _).property.1
    · filter_upwards [hmemδ] with x ⟨hx0, hxδ⟩
      have hx1 : x < 1 := hxδ.trans_le (min_le_right η 1)
      have hxη : x < η := hxδ.trans_le (min_le_left η 1)
      have hx_ball : x ∈ Metric.ball (0 : ℝ) η ∩ Set.Ioi 0 := by
        refine ⟨?_, hx0⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxη
      have ⟨hRx_lo, _⟩ := hη_sub hx_ball
      have hbx_pos : 0 < b * x ^ α := mul_pos hb (Real.rpow_pos_of_pos hx0 α)
      have hψx_lo : (1 / 2) * (b * x ^ α) ≤ ψR x := (le_div_iff₀ hbx_pos).mp hRx_lo
      let x' : unitInterval := ⟨x, hx0.le, hx1.le⟩
      have hCxx_eq : C.cdf x x = C x' x' := C.cdf_of_mem_Icc x'.property x'.property
      have hCxx_nn : 0 ≤ C.cdf x x := hCxx_eq ▸ C.nonneg x' x'
      have hCxx_le : C.cdf x x ≤ x := hCxx_eq ▸ C.le_left x' x'
      rcases eq_or_lt_of_le hCxx_nn with hC0 | hCpos
      · have hψ0 : ψR (C.cdf x x) = 0 := by simp [ψR, ← hC0]
        have hq_nn : 0 ≤ 4 * (C.lowerTailQuotient x) ^ α :=
          mul_nonneg (by norm_num)
            (Real.rpow_nonneg (C.lowerTailQuotient_mem_Icc ⟨hx0, hx1⟩).1 α)
        simpa [QL, hψ0] using hq_nn
      · have hC_ball : C.cdf x x ∈ Metric.ball (0 : ℝ) η ∩ Set.Ioi 0 := by
          refine ⟨?_, hCpos⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hCpos]
          exact hCxx_le.trans_lt hxη
        have ⟨_, hRC_hi⟩ := hη_sub hC_ball
        have hbC_pos : 0 < b * (C.cdf x x) ^ α := mul_pos hb (Real.rpow_pos_of_pos hCpos α)
        have hψC_hi : ψR (C.cdf x x) ≤ 2 * (b * (C.cdf x x) ^ α) :=
          (div_le_iff₀ hbC_pos).mp hRC_hi
        calc QL x = ψR (C.cdf x x) / ψR x := rfl
          _ ≤ (2 * (b * (C.cdf x x) ^ α)) / ((1 / 2) * (b * x ^ α)) :=
              div_le_div₀ (by positivity) hψC_hi (by positivity) hψx_lo
          _ = 4 * ((C.cdf x x) ^ α / x ^ α) := by
              field_simp [hb.ne', (Real.rpow_pos_of_pos hx0 α).ne']; ring
          _ = 4 * (C.lowerTailQuotient x) ^ α := by
              rw [← Real.div_rpow hCpos.le hx0.le, C.lowerTailQuotient_def]
  · have hpos_q : ∀ᶠ x in 𝓝[Set.Ioo 0 1] 0, c / 2 < C.lowerTailQuotient x :=
      (hasLowerTailDep_iff.mp hC).eventually (Ioi_mem_nhds (half_lt_self hc_pos))
    have hC_tend : Tendsto (fun x : ℝ ↦ C.cdf x x) (𝓝[Set.Ioo 0 1] 0) (𝓝[Set.Ioo 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[Set.Ioo 0 1] 0) (𝓝 0) :=
          continuousAt_id.continuousWithinAt.tendsto
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hid ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          rw [C.cdf_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ ⟨hx.1.le, hx.2.le⟩]
          exact C.nonneg _ _
        · filter_upwards [self_mem_nhdsWithin] with x hx
          rw [C.cdf_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ ⟨hx.1.le, hx.2.le⟩]
          exact C.le_left _ _
      · filter_upwards [self_mem_nhdsWithin, hpos_q] with x ⟨hx0, hx1⟩ hqx
        rw [C.lowerTailQuotient_def] at hqx
        have hCpos : 0 < C.cdf x x := by
          have := mul_lt_mul_of_pos_right hqx hx0
          rw [div_mul_cancel₀ _ hx0.ne'] at this
          linarith [mul_pos (half_pos hc_pos) hx0]
        have hCle : C.cdf x x ≤ x := by
          rw [C.cdf_of_mem_Icc ⟨hx0.le, hx1.le⟩ ⟨hx0.le, hx1.le⟩]
          exact C.le_left _ _
        exact ⟨hCpos, hCle.trans_lt hx1⟩
    have hRC : Tendsto (fun x : ℝ ↦ R (C.cdf x x)) (𝓝[Set.Ioo 0 1] 0) (𝓝 1) :=
      hlim.comp hC_tend
    have hprod : Tendsto (fun x : ℝ ↦ R (C.cdf x x) * (C.lowerTailQuotient x) ^ α / R x)
        (𝓝[Set.Ioo 0 1] 0) (𝓝 (1 * c ^ α / 1)) :=
      (hRC.mul hqpow).div hlim one_ne_zero
    rw [one_mul, div_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hpos_q] with x ⟨hx0, hx1⟩ hqx
    rw [C.lowerTailQuotient_def] at hqx ⊢
    have hCpos : 0 < C.cdf x x := by
      have := mul_lt_mul_of_pos_right hqx hx0
      rw [div_mul_cancel₀ _ hx0.ne'] at this
      linarith [mul_pos (half_pos hc_pos) hx0]
    have hx_pow : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx0 α).ne'
    have hC_pow : (C.cdf x x) ^ α ≠ 0 := (Real.rpow_pos_of_pos hCpos α).ne'
    have hψx_ne : ψR x ≠ 0 := by
      let x' : unitInterval := ⟨x, hx0.le, hx1.le⟩
      have hp : Set.projIcc 0 1 zero_le_one x = x' := Set.projIcc_of_mem zero_le_one x'.property
      change (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ) ≠ 0
      rw [hp]
      exact (unitInterval.coe_pos.mpr ((unitInterval.orderIso_pos_iff ψ).mpr hx0)).ne'
    dsimp only [R, QL]
    rw [Real.div_rpow hCpos.le hx0.le]
    field_simp [hb.ne', hx_pow, hC_pow, hψx_ne]

/-- **Durante–Foschi–Sarkoci power-law upper tail distortion theorem**: if `1 - ψ(x)` is regularly
varying at `1⁻` as `b * (1 - x) ^ α` (`b > 0`, `α > 0`), `C'` satisfies
`C'(u, u) = ψ(C(ψ⁻¹(u), ψ⁻¹(u)))` on `unitInterval`, and `C` has upper tail-dependence coefficient
`c`, then `C'` has upper tail-dependence coefficient `2 - (2 - c) ^ α`. -/
theorem hasUpperTailDep_of_diag_distort_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (1 - (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)) /
        (b * (1 - x) ^ α)) (𝓝[Set.Ioo 0 1] 1) (𝓝 1))
    {C C' : Copula}
    (hdiag : ∀ u : unitInterval,
      C' u u = (ψ ⟨C (ψ.symm u) (ψ.symm u), C.nonneg _ _, C.le_one _ _⟩ : ℝ))
    (hC : C.HasUpperTailDep c) :
    C'.HasUpperTailDep (2 - (2 - c) ^ α) := by
  let ψR : ℝ → ℝ := fun x ↦ (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)
  let R : ℝ → ℝ := fun x ↦ (1 - ψR x) / (b * (1 - x) ^ α)
  let QU : ℝ → ℝ := fun x ↦ 2 - (1 - ψR (C.cdf x x)) / (1 - ψR x)
  have h1subC_tend : Tendsto (fun x : ℝ ↦ (1 - C.cdf x x) / (1 - x))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - c)) := by
    have hsub : Tendsto (fun x : ℝ ↦ 2 - C.upperTailQuotient x)
        (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - c)) :=
      tendsto_const_nhds.sub (hasUpperTailDep_iff.mp hC)
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x ⟨_, hx1⟩
    rw [C.upperTailQuotient_def]
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne'
    field_simp [hne]; ring
  have hqpow : Tendsto (fun x : ℝ ↦ ((1 - C.cdf x x) / (1 - x)) ^ α)
      (𝓝[Set.Ioo 0 1] 1) (𝓝 ((2 - c) ^ α)) :=
    (Real.continuousAt_rpow_const (2 - c) α (Or.inr hα.le)).tendsto.comp h1subC_tend
  have hhalf_mem : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[Set.Ioo (0 : ℝ) 1] 1 :=
    mem_nhdsWithin.mpr ⟨Set.Ioi (1 / 2), isOpen_Ioi, by norm_num,
      fun x ⟨hx_gt, _, hx1⟩ ↦ ⟨hx_gt, hx1⟩⟩
  have hC_tend1 : Tendsto (fun x : ℝ ↦ C.cdf x x) (𝓝[Set.Ioo 0 1] 1) (𝓝[Set.Ioo 0 1] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hlo : Tendsto (fun x : ℝ ↦ 2 * x - 1) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) := by
        have hc1 : ContinuousAt (fun x : ℝ ↦ 2 * x - 1) 1 := by fun_prop
        have ht1 := hc1.continuousWithinAt (s := Set.Ioo (0 : ℝ) 1) |>.tendsto
        rwa [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at ht1
      have hhi : Tendsto (fun x : ℝ ↦ x) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) :=
        continuousAt_id.continuousWithinAt.tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
        let x' : unitInterval := ⟨x, hx0.le, hx1.le⟩
        rw [C.cdf_of_mem_Icc x'.property x'.property]
        have h := C.max_two_mul_sub_one_le_diagSection x'
        rw [diagSection_apply] at h
        exact (le_max_left (2 * x - 1) 0).trans h
      · filter_upwards [self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
        let x' : unitInterval := ⟨x, hx0.le, hx1.le⟩
        rw [C.cdf_of_mem_Icc x'.property x'.property]
        exact C.le_left x' x'
    · filter_upwards [hhalf_mem] with x ⟨hx_half, hx1⟩
      have hx0 : 0 < x := by linarith
      let x' : unitInterval := ⟨x, hx0.le, hx1.le⟩
      rw [C.cdf_of_mem_Icc x'.property x'.property]
      have hlo : 2 * x - 1 ≤ C x' x' := by
        have h := C.max_two_mul_sub_one_le_diagSection x'
        rw [diagSection_apply] at h
        exact (le_max_left (2 * x - 1) 0).trans h
      have hhi : C x' x' ≤ x := C.le_left x' x'
      exact ⟨by linarith, hhi.trans_lt hx1⟩
  have hRC : Tendsto (fun x : ℝ ↦ R (C.cdf x x)) (𝓝[Set.Ioo 0 1] 1) (𝓝 1) :=
    hlim.comp hC_tend1
  have hQU : Tendsto QU (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - (2 - c) ^ α)) := by
    have hprod : Tendsto (fun x : ℝ ↦ 2 - R (C.cdf x x) * ((1 - C.cdf x x) / (1 - x)) ^ α / R x)
        (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - 1 * (2 - c) ^ α / 1)) :=
      tendsto_const_nhds.sub ((hRC.mul hqpow).div hlim one_ne_zero)
    rw [one_mul, div_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [hhalf_mem] with x ⟨hx_half, hx1⟩
    have hx0 : 0 < x := by linarith
    let x' : unitInterval := ⟨x, hx0.le, hx1.le⟩
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    have hCle : C.cdf x x ≤ x := by
      rw [C.cdf_of_mem_Icc x'.property x'.property]; exact C.le_left x' x'
    have h1C_pos : 0 < 1 - C.cdf x x := by linarith
    have h1x_pow : (1 - x) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1x_pos α).ne'
    have h1C_pow : (1 - C.cdf x x) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1C_pos α).ne'
    have h1ψx_ne : 1 - ψR x ≠ 0 := by
      have hp : Set.projIcc 0 1 zero_le_one x = x' := Set.projIcc_of_mem zero_le_one x'.property
      have hlt : ψ x' < 1 := (unitInterval.orderIso_lt_one_iff ψ).mpr hx1
      have hlt' : ψR x < 1 := by
        change (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ) < 1
        rw [hp]; exact unitInterval.coe_lt_one.mpr hlt
      exact (sub_pos.mpr hlt').ne'
    dsimp only [QU, R]
    rw [Real.div_rpow h1C_pos.le h1x_pos.le]
    congr 1
    field_simp [hb.ne', h1x_pow, h1C_pow, h1ψx_ne]
  rw [hasUpperTailDep_iff]
  refine (hQU.comp (tendsto_symm_projIcc_nhdsWithin_one ψ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu0, hu1⟩
  let u' : unitInterval := ⟨u, hu0.le, hu1.le⟩
  let x' : unitInterval := ψ.symm u'
  have hp_u : Set.projIcc 0 1 zero_le_one u = u' := Set.projIcc_of_mem zero_le_one u'.property
  have hp_x : Set.projIcc 0 1 zero_le_one (x' : ℝ) = x' :=
      Set.projIcc_of_mem zero_le_one x'.property
  have hC_coe : C.cdf (x' : ℝ) (x' : ℝ) = C x' x' := C.cdf_coe x' x'
  have hp_C : Set.projIcc 0 1 zero_le_one (C x' x') =
      ⟨C x' x', C.nonneg x' x', C.le_one x' x'⟩ :=
    Set.projIcc_of_mem zero_le_one ⟨C.nonneg x' x', C.le_one x' x'⟩
  have h1u_ne : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.ne'
  dsimp only [Function.comp_apply, QU, ψR]
  rw [C'.upperTailQuotient_of_mem_Ioo ⟨hu0, hu1⟩, hp_u, hC_coe, hp_x, hp_C, ψ.apply_symm_apply,
    hdiag u']
  change 2 - (1 - (ψ ⟨C x' x', C.nonneg x' x', C.le_one x' x'⟩ : ℝ)) / (1 - u) =
    (1 - 2 * u + (ψ ⟨C x' x', C.nonneg x' x', C.le_one x' x'⟩ : ℝ)) / (1 - u)
  field_simp [h1u_ne]; ring

/-- **Durante–Foschi–Sarkoci exponential lower tail annihilation theorem**: if `ψ(x)` decays
as `d * exp(-a * x ^ (-β))` (`a, d, β > 0`) as `x → 0⁺`, `C'` satisfies
`C'(u, u) = ψ(C(ψ⁻¹(u), ψ⁻¹(u)))`, and `C` has lower tail-dependence coefficient `c < 1`, then
`C'` has lower tail-dependence coefficient `0`. -/
theorem hasLowerTailDep_zero_of_diag_distort_exp (ψ : unitInterval ≃o unitInterval)
    {a d β c : ℝ} (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ) /
        (d * Real.exp (-a * x ^ (-β)))) (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C C' : Copula}
    (hdiag : ∀ u : unitInterval,
      C' u u = (ψ ⟨C (ψ.symm u) (ψ.symm u), C.nonneg _ _, C.le_one _ _⟩ : ℝ))
    (hC : C.HasLowerTailDep c) (hc : c < 1) :
    C'.HasLowerTailDep 0 := by
  let ψR : ℝ → ℝ := fun x ↦ (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)
  let E : ℝ → ℝ := fun x ↦ d * Real.exp (-a * x ^ (-β))
  let S : ℝ → ℝ := fun x ↦ ψR x / E x
  let QL : ℝ → ℝ := fun x ↦ ψR (C.cdf x x) / ψR x
  have hc0 : 0 ≤ c := hC.mem_Icc.1
  have hcβ_lt : c ^ β < 1 := Real.rpow_lt_one hc0 hc hβ
  let γ : ℝ := (1 - c ^ β) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  refine hasLowerTailDep_of_diag_distort_tendsto ψ hdiag ?_
  change Tendsto QL (𝓝[Set.Ioo 0 1] 0) (𝓝 0)
  have hS_bds : ∀ᶠ y in 𝓝[Set.Ioo 0 1] 0, 1 / 2 ≤ S y ∧ S y ≤ 2 := by
    have h1 : ∀ᶠ y in 𝓝[Set.Ioo 0 1] 0, 1 / 2 < S y :=
      hlim.eventually (Ioi_mem_nhds (by norm_num))
    have h2 : ∀ᶠ y in 𝓝[Set.Ioo 0 1] 0, S y < 2 :=
      hlim.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1.le, hy2.le⟩
  have hqβ : Tendsto (fun x : ℝ ↦ 1 - (C.lowerTailQuotient x) ^ β)
      (𝓝[Set.Ioo 0 1] 0) (𝓝 (1 - c ^ β)) :=
    tendsto_const_nhds.sub
      ((Real.continuousAt_rpow_const c β (Or.inr hβ.le)).tendsto.comp
        (hasLowerTailDep_iff.mp hC))
  have hq_ge : ∀ᶠ x in 𝓝[Set.Ioo 0 1] 0, γ ≤ 1 - (C.lowerTailQuotient x) ^ β := by
    refine (hqβ.eventually (Ioi_mem_nhds (by dsimp only [γ]; linarith))).mono fun _ h ↦ h.le
  rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hS_bds hq_ge ⊢
  obtain ⟨η, hη0, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp hS_bds
  let δ : ℝ := min η 1
  have hδ0 : 0 < δ := lt_min hη0 zero_lt_one
  have hmemδ : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ0
  have hexp_zero : Tendsto (fun x : ℝ ↦ 4 * Real.exp (-(a * γ) * x ^ (-β)))
      (𝓝[>] 0) (𝓝 0) := by
    have hrpow_top : Tendsto (fun x : ℝ ↦ x ^ (-β)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hβ)
    have hneg_bot : Tendsto (fun x : ℝ ↦ -(a * γ) * x ^ (-β)) (𝓝[>] 0) atBot := by
      have hpos : 0 < a * γ := mul_pos ha hγ_pos
      have h1 := tendsto_neg_atTop_atBot.comp (hrpow_top.const_mul_atTop hpos)
      refine h1.congr fun x ↦ ?_
      simp only [Function.comp_apply, neg_mul]
    simpa using (Real.tendsto_exp_atBot.comp hneg_bot).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · filter_upwards [hmemδ] with x _
    exact div_nonneg (ψ _).property.1 (ψ _).property.1
  · filter_upwards [hmemδ, hq_ge] with x ⟨hx0, hxδ⟩ hqγ
    have hx1 : x < 1 := hxδ.trans_le (min_le_right η 1)
    have hxη : x < η := hxδ.trans_le (min_le_left η 1)
    have hx_ball : x ∈ Metric.ball (0 : ℝ) η ∩ Set.Ioi 0 := by
      refine ⟨?_, hx0⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxη
    have ⟨hSx_lo, _⟩ := hη_sub hx_ball
    have hEx_pos : 0 < E x := mul_pos hd (Real.exp_pos _)
    have hψx_lo : (1 / 2) * E x ≤ ψR x := (le_div_iff₀ hEx_pos).mp hSx_lo
    let x' : unitInterval := ⟨x, hx0.le, hx1.le⟩
    have hCxx_eq : C.cdf x x = C x' x' := C.cdf_of_mem_Icc x'.property x'.property
    have hCxx_nn : 0 ≤ C.cdf x x := hCxx_eq ▸ C.nonneg x' x'
    have hCxx_le : C.cdf x x ≤ x := hCxx_eq ▸ C.le_left x' x'
    rcases eq_or_lt_of_le hCxx_nn with hC0 | hCpos
    · have hψ0 : ψR (C.cdf x x) = 0 := by simp [ψR, ← hC0]
      have hbd_nn : 0 ≤ 4 * Real.exp (-(a * γ) * x ^ (-β)) :=
        mul_nonneg (by norm_num) (Real.exp_pos _).le
      simpa [QL, hψ0] using hbd_nn
    · have hC_ball : C.cdf x x ∈ Metric.ball (0 : ℝ) η ∩ Set.Ioi 0 := by
        refine ⟨?_, hCpos⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hCpos]
        exact hCxx_le.trans_lt hxη
      have ⟨_, hSC_hi⟩ := hη_sub hC_ball
      have hEC_pos : 0 < E (C.cdf x x) := mul_pos hd (Real.exp_pos _)
      have hψC_hi : ψR (C.cdf x x) ≤ 2 * E (C.cdf x x) := (div_le_iff₀ hEC_pos).mp hSC_hi
      have hmul_pow : (C.cdf x x) ^ (-β) * (C.lowerTailQuotient x) ^ β = x ^ (-β) := by
        rw [C.lowerTailQuotient_def, Real.div_rpow hCpos.le hx0.le,
          mul_div_assoc', ← Real.rpow_add hCpos, neg_add_cancel, Real.rpow_zero, one_div,
          Real.rpow_neg hx0.le]
      have hexp_eq : -a * (C.cdf x x) ^ (-β) - (-a * x ^ (-β)) =
          -a * (C.cdf x x) ^ (-β) * (1 - (C.lowerTailQuotient x) ^ β) := by
        calc -a * (C.cdf x x) ^ (-β) - (-a * x ^ (-β))
            = -a * ((C.cdf x x) ^ (-β) -
                (C.cdf x x) ^ (-β) * (C.lowerTailQuotient x) ^ β) := by
              rw [hmul_pow]; ring
          _ = -a * (C.cdf x x) ^ (-β) * (1 - (C.lowerTailQuotient x) ^ β) := by ring
      have hrpow_ge : x ^ (-β) ≤ (C.cdf x x) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hCpos hCxx_le (neg_nonpos.mpr hβ.le)
      have hC_negβ_pos : 0 ≤ (C.cdf x x) ^ (-β) := Real.rpow_nonneg hCpos.le _
      have hexp_le : -a * (C.cdf x x) ^ (-β) * (1 - (C.lowerTailQuotient x) ^ β) ≤
          -(a * γ) * x ^ (-β) := by
        have h1 : a * γ * (C.cdf x x) ^ (-β) ≤
            a * (C.cdf x x) ^ (-β) * (1 - (C.lowerTailQuotient x) ^ β) := by
          have := mul_le_mul_of_nonneg_left hqγ (mul_nonneg ha.le hC_negβ_pos)
          linarith
        have h2 : a * γ * x ^ (-β) ≤ a * γ * (C.cdf x x) ^ (-β) :=
          mul_le_mul_of_nonneg_left hrpow_ge (mul_pos ha hγ_pos).le
        linarith
      calc QL x = ψR (C.cdf x x) / ψR x := rfl
        _ ≤ (2 * E (C.cdf x x)) / ((1 / 2) * E x) :=
            div_le_div₀ (by positivity) hψC_hi (by positivity) hψx_lo
        _ = 4 * (Real.exp (-a * (C.cdf x x) ^ (-β)) / Real.exp (-a * x ^ (-β))) := by
            dsimp only [E]
            field_simp [hd.ne', (Real.exp_pos _).ne']; ring
        _ = 4 * Real.exp (-a * (C.cdf x x) ^ (-β) - (-a * x ^ (-β))) := by
            rw [← Real.exp_sub]
        _ ≤ 4 * Real.exp (-(a * γ) * x ^ (-β)) := by
            rw [hexp_eq]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

/-- Power-law lower tail distortion corollary for a bundled distorted copula `Copula.distort`. -/
theorem hasLowerTailDep_distort_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ) / (b * x ^ α))
      (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C : Copula}
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (distortFun ψ C u₂ v₂ : ℝ) - (distortFun ψ C u₂ v₁ : ℝ) -
        (distortFun ψ C u₁ v₂ : ℝ) + (distortFun ψ C u₁ v₁ : ℝ))
    (hC : C.HasLowerTailDep c) :
    (distort ψ C hrect).HasLowerTailDep (c ^ α) :=
  hasLowerTailDep_of_diag_distort_rpow ψ hb hα hlim (fun u ↦ distort_apply ψ C hrect u u) hC

/-- Power-law upper tail distortion corollary for a bundled distorted copula `Copula.distort`. -/
theorem hasUpperTailDep_distort_rpow (ψ : unitInterval ≃o unitInterval)
    {b α c : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hlim : Tendsto (fun x : ℝ ↦ (1 - (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ)) /
        (b * (1 - x) ^ α)) (𝓝[Set.Ioo 0 1] 1) (𝓝 1))
    {C : Copula}
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (distortFun ψ C u₂ v₂ : ℝ) - (distortFun ψ C u₂ v₁ : ℝ) -
        (distortFun ψ C u₁ v₂ : ℝ) + (distortFun ψ C u₁ v₁ : ℝ))
    (hC : C.HasUpperTailDep c) :
    (distort ψ C hrect).HasUpperTailDep (2 - (2 - c) ^ α) :=
  hasUpperTailDep_of_diag_distort_rpow ψ hb hα hlim (fun u ↦ distort_apply ψ C hrect u u) hC

/-- Exponential lower tail annihilation corollary for `Copula.distort`. -/
theorem hasLowerTailDep_zero_distort_exp (ψ : unitInterval ≃o unitInterval)
    {a d β c : ℝ} (ha : 0 < a) (hd : 0 < d) (hβ : 0 < β)
    (hlim : Tendsto (fun x : ℝ ↦ (ψ (Set.projIcc 0 1 zero_le_one x) : ℝ) /
        (d * Real.exp (-a * x ^ (-β)))) (𝓝[Set.Ioo 0 1] 0) (𝓝 1))
    {C : Copula}
    (hrect : ∀ ⦃u₁ u₂ v₁ v₂ : unitInterval⦄, u₁ ≤ u₂ → v₁ ≤ v₂ →
      0 ≤ (distortFun ψ C u₂ v₂ : ℝ) - (distortFun ψ C u₂ v₁ : ℝ) -
        (distortFun ψ C u₁ v₂ : ℝ) + (distortFun ψ C u₁ v₁ : ℝ))
    (hC : C.HasLowerTailDep c) (hc : c < 1) :
    (distort ψ C hrect).HasLowerTailDep 0 :=
  hasLowerTailDep_zero_of_diag_distort_exp ψ ha hd hβ hlim
    (fun u ↦ distort_apply ψ C hrect u u) hC hc

end Copula

/-! ### 3. Kendall Distribution Functions and Recovery of Kendall's Tau -/

section KendallDistribution

/-- Joint Borel measurability of `p ↦ jointCdf π p.1 p.2` for an `SFinite` measure `π` on
`ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_jointCdf (π : Measure (ℝ × ℝ)) [SFinite π] :
    Measurable (fun p : ℝ × ℝ ↦ jointCdf π p.1 p.2) := by
  let E : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.2.1 ≤ q.1.1 ∧ q.2.2 ≤ q.1.2}
  have hE : MeasurableSet E :=
    (measurableSet_le (measurable_fst.comp measurable_snd)
      (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd)
        (measurable_snd.comp measurable_fst))
  have heq : (fun p : ℝ × ℝ ↦ jointCdf π p.1 p.2) =
      fun p : ℝ × ℝ ↦ (π (Prod.mk p ⁻¹' E)).toReal := by
    ext ⟨x, y⟩
    rw [jointCdf_def, measureReal_def]
    congr 2
  rw [heq]
  exact (measurable_measure_prodMk_left hE).ennreal_toReal

/-- Joint Borel measurability of `p ↦ jointSurvival π p.1 p.2` for an `SFinite` measure `π` on
`ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_jointSurvival (π : Measure (ℝ × ℝ)) [SFinite π] :
    Measurable (fun p : ℝ × ℝ ↦ jointSurvival π p.1 p.2) := by
  let E : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {q | q.1.1 < q.2.1 ∧ q.1.2 < q.2.2}
  have hE : MeasurableSet E :=
    (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have heq : (fun p : ℝ × ℝ ↦ jointSurvival π p.1 p.2) =
      fun p : ℝ × ℝ ↦ (π (Prod.mk p ⁻¹' E)).toReal := by
    ext ⟨x, y⟩
    rw [jointSurvival_def, measureReal_def]
    congr 2
  rw [heq]
  exact (measurable_measure_prodMk_left hE).ennreal_toReal

/-- **Kendall's distribution function** `K_π(t) = π({(x, y) | jointCdf π x y ≤ t})` of a planar
measure `π` on `ℝ × ℝ`. -/
def kendallFun (π : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  π.real {p : ℝ × ℝ | jointCdf π p.1 p.2 ≤ t}

/-- Definitional unfolding of `ProbabilityTheory.kendallFun`. -/
theorem kendallFun_def (π : Measure (ℝ × ℝ)) (t : ℝ) :
    kendallFun π t = π.real {p : ℝ × ℝ | jointCdf π p.1 p.2 ≤ t} := (rfl)

/-- **Survival Kendall distribution function**
`K̄_π(t) = π({(x, y) | jointSurvival π x y ≤ t})` of a planar measure `π` on `ℝ × ℝ`. -/
def survivalKendallFun (π : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  π.real {p : ℝ × ℝ | jointSurvival π p.1 p.2 ≤ t}

/-- Definitional unfolding of `ProbabilityTheory.survivalKendallFun`. -/
theorem survivalKendallFun_def (π : Measure (ℝ × ℝ)) (t : ℝ) :
    survivalKendallFun π t = π.real {p : ℝ × ℝ | jointSurvival π p.1 p.2 ≤ t} := (rfl)

/-- **Copula Kendall distribution function** `C.kendallFun t = kendallFun C.measure t`. -/
def Copula.kendallFun (C : Copula) (t : ℝ) : ℝ :=
  ProbabilityTheory.kendallFun C.measure t

/-- Definitional unfolding of `ProbabilityTheory.Copula.kendallFun`. -/
theorem Copula.kendallFun_def (C : Copula) (t : ℝ) :
    C.kendallFun t = ProbabilityTheory.kendallFun C.measure t := (rfl)

/-- Pointwise evaluation `C.kendallFun t = C.measure.real {p | C.cdf p.1 p.2 ≤ t}`. -/
@[simp, grind =]
theorem Copula.kendallFun_apply (C : Copula) (t : ℝ) :
    C.kendallFun t = C.measure.real {p : ℝ × ℝ | C.cdf p.1 p.2 ≤ t} := by
  simp only [Copula.kendallFun_def, ProbabilityTheory.kendallFun_def, C.jointCdf_measure]

/-- Monotonicity of `kendallFun π` for any finite planar measure `π`. -/
theorem monotone_kendallFun (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    Monotone (kendallFun π) :=
  fun _ _ h ↦ measureReal_mono fun _ hp ↦ le_trans hp h

/-- Monotonicity of `survivalKendallFun π` for any finite planar measure `π`. -/
theorem monotone_survivalKendallFun (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    Monotone (survivalKendallFun π) :=
  fun _ _ h ↦ measureReal_mono fun _ hp ↦ le_trans hp h

/-- Monotonicity of `Copula.kendallFun C` for any bivariate copula `C`. -/
theorem Copula.monotone_kendallFun (C : Copula) : Monotone C.kendallFun :=
  ProbabilityTheory.monotone_kendallFun C.measure

/-- Nonnegativity of `kendallFun π t`. -/
theorem kendallFun_nonneg (π : Measure (ℝ × ℝ)) (t : ℝ) : 0 ≤ kendallFun π t :=
  measureReal_nonneg

/-- Nonnegativity of `survivalKendallFun π t`. -/
theorem survivalKendallFun_nonneg (π : Measure (ℝ × ℝ)) (t : ℝ) : 0 ≤ survivalKendallFun π t :=
  measureReal_nonneg

/-- For a probability measure `π` on `ℝ × ℝ`, `kendallFun π t ∈ [0, 1]`. -/
theorem kendallFun_mem_Icc (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (t : ℝ) :
    kendallFun π t ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For a probability measure `π` on `ℝ × ℝ`, `survivalKendallFun π t ∈ [0, 1]`. -/
theorem survivalKendallFun_mem_Icc (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (t : ℝ) :
    survivalKendallFun π t ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For every bivariate copula `C`, `C.kendallFun t ∈ [0, 1]`. -/
theorem Copula.kendallFun_mem_Icc (C : Copula) (t : ℝ) : C.kendallFun t ∈ Set.Icc 0 1 :=
  ProbabilityTheory.kendallFun_mem_Icc C.measure t

/-- `kendallFun π t = 0` for `t < 0`. -/
theorem kendallFun_of_lt_zero (π : Measure (ℝ × ℝ)) {t : ℝ} (ht : t < 0) :
    kendallFun π t = 0 := by
  rw [kendallFun_def]
  have hemp : {p : ℝ × ℝ | jointCdf π p.1 p.2 ≤ t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp ↦ (jointCdf_nonneg π p.1 p.2).not_gt (hp.trans_lt ht)
  rw [hemp, measureReal_empty]

/-- `survivalKendallFun π t = 0` for `t < 0`. -/
theorem survivalKendallFun_of_lt_zero (π : Measure (ℝ × ℝ)) {t : ℝ} (ht : t < 0) :
    survivalKendallFun π t = 0 := by
  rw [survivalKendallFun_def]
  have hemp : {p : ℝ × ℝ | jointSurvival π p.1 p.2 ≤ t} = ∅ :=
    Set.eq_empty_of_forall_notMem fun p hp ↦ by
      have hnn : 0 ≤ jointSurvival π p.1 p.2 := by rw [jointSurvival_def]; exact measureReal_nonneg
      exact hnn.not_gt (hp.trans_lt ht)
  rw [hemp, measureReal_empty]

/-- `C.kendallFun t = 0` for `t < 0`. -/
theorem Copula.kendallFun_of_lt_zero (C : Copula) {t : ℝ} (ht : t < 0) :
    C.kendallFun t = 0 :=
  ProbabilityTheory.kendallFun_of_lt_zero C.measure ht

/-- For a probability measure `π` on `ℝ × ℝ`, `kendallFun π t = 1` whenever `1 ≤ t`. -/
theorem kendallFun_of_one_le (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] {t : ℝ} (ht : 1 ≤ t) :
    kendallFun π t = 1 := by
  rw [kendallFun_def]
  have huniv : {p : ℝ × ℝ | jointCdf π p.1 p.2 ≤ t} = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ (jointCdf_le_one π p.1 p.2).trans ht
  rw [huniv, probReal_univ]

/-- For a probability measure `π` on `ℝ × ℝ`, `survivalKendallFun π t = 1` whenever `1 ≤ t`. -/
theorem survivalKendallFun_of_one_le (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] {t : ℝ}
    (ht : 1 ≤ t) : survivalKendallFun π t = 1 := by
  rw [survivalKendallFun_def]
  have huniv : {p : ℝ × ℝ | jointSurvival π p.1 p.2 ≤ t} = Set.univ :=
    Set.eq_univ_of_forall fun p ↦ by
      have hle1 : jointSurvival π p.1 p.2 ≤ 1 := by
        rw [jointSurvival_def]; exact measureReal_le_one
      exact hle1.trans ht
  rw [huniv, probReal_univ]

/-- For any bivariate copula `C`, `C.kendallFun t = 1` whenever `1 ≤ t`. -/
theorem Copula.kendallFun_of_one_le (C : Copula) {t : ℝ} (ht : 1 ≤ t) :
    C.kendallFun t = 1 :=
  ProbabilityTheory.kendallFun_of_one_le C.measure ht

/-- **Bivariate probability-integral transform**: for any probability measure `π` on `ℝ × ℝ` with
atomless marginals, pushing `π` forward by `Prod.map (cdf π.fst) (cdf π.snd)` yields the canonical
copula measure `(sklarCopula π).measure`. -/
theorem map_prodMap_cdf_eq_measure_sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    π.map (Prod.map (cdf π.fst) (cdf π.snd)) = (sklarCopula π).measure := by
  have hmeas : Measurable (Prod.map (cdf π.fst) (cdf π.snd)) :=
    (monotone_cdf π.fst).measurable.prodMap (monotone_cdf π.snd).measurable
  have : IsProbabilityMeasure (π.map (Prod.map (cdf π.fst) (cdf π.snd))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [Copula.eq_measure_iff_jointCdf]
  intro x y
  rw [jointCdf_def, map_measureReal_apply hmeas (measurableSet_Iic.prod measurableSet_Iic)]
  by_cases hx0 : x < 0
  · have hemp : Prod.map (cdf π.fst) (cdf π.snd) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun (z : ℝ × ℝ) hz ↦
        (cdf_nonneg π.fst z.1).not_gt ((Set.mem_Iic.mp hz.1).trans_lt hx0)
    rw [hemp, measureReal_empty, (sklarCopula π).cdf_of_nonpos_left hx0.le y]
  by_cases hy0 : y < 0
  · have hemp : Prod.map (cdf π.fst) (cdf π.snd) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun (z : ℝ × ℝ) hz ↦
        (cdf_nonneg π.snd z.2).not_gt ((Set.mem_Iic.mp hz.2).trans_lt hy0)
    rw [hemp, measureReal_empty, (sklarCopula π).cdf_of_nonpos_right x hy0.le]
  push Not at hx0 hy0
  have hclamp {c r : ℝ} (hr : 0 ≤ r) (hc : c ≤ 1) :
      c ≤ r ↔ c ≤ (Set.projIcc 0 1 zero_le_one r : ℝ) := by
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [Set.projIcc_of_mem zero_le_one ⟨hr, hr1⟩]
    · rw [Set.projIcc_of_right_le zero_le_one hr1.le]
      exact ⟨fun _ ↦ hc, fun _ ↦ hc.trans hr1.le⟩
  have hset : Prod.map (cdf π.fst) (cdf π.snd) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
      {z : ℝ × ℝ | cdf π.fst z.1 ≤ Set.projIcc 0 1 zero_le_one x ∧
        cdf π.snd z.2 ≤ Set.projIcc 0 1 zero_le_one y} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_Iic, Prod.map_fst, Prod.map_snd, Set.mem_ofPred_eq]
    rw [hclamp hx0 (cdf_le_one π.fst z.1), hclamp hy0 (cdf_le_one π.snd z.2)]
  rw [hset, Copula.cdf_def, ← sklarCopula_apply]

/-- **Bivariate survival probability-integral transform**: for any probability measure `π` on
`ℝ × ℝ` with atomless marginals, pushing `π` forward by
`Prod.map (survivalFun π.fst) (survivalFun π.snd)` yields `(survivalCopula π).measure`. -/
theorem map_prodMap_survivalFun_eq_measure_survivalCopula (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    π.map (Prod.map (survivalFun π.fst) (survivalFun π.snd)) = (survivalCopula π).measure := by
  let σ : Measure (ℝ × ℝ) := π.map (Prod.map Neg.neg Neg.neg)
  let _ : NullSingletonClass σ.fst :=
    nullSingletonClass_fst_map_prodMap π measurable_neg neg_injective measurable_neg
  let _ : NullSingletonClass σ.snd :=
    nullSingletonClass_snd_map_prodMap π measurable_neg measurable_neg neg_injective
  have hanti : StrictAnti (Neg.neg : ℝ → ℝ) := fun _ _ h ↦ neg_lt_neg h
  have hsk : sklarCopula σ = survivalCopula π :=
    sklarCopula_map_prodMap_of_strictAnti π hanti hanti
  have hfst : σ.fst = π.fst.map Neg.neg := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst
      (measurable_neg.prodMap measurable_neg), Measure.map_map measurable_neg measurable_fst]; rfl
  have hsnd : σ.snd = π.snd.map Neg.neg := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd
      (measurable_neg.prodMap measurable_neg), Measure.map_map measurable_neg measurable_snd]; rfl
  have hcdf_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (x : ℝ) :
      cdf (μ.map Neg.neg) (-x) = survivalFun μ x := by
    rw [μ.cdf_map Neg.neg measurable_neg.aemeasurable, survivalFun_eq_measureReal_Ioi]
    have hpre : Neg.neg ⁻¹' Set.Iic (-x) = Set.Ici x := by ext z; simp
    rw [hpre]
    refine (measureReal_eq_measureReal_of_null_sdiff Set.Ioi_subset_Ici_self ?_).symm
    have hsdiff : Set.Ici x \ Set.Ioi x = {x} := by ext z; simp [le_antisymm_iff]
    rw [hsdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero]
  have hcomp : Prod.map (cdf σ.fst) (cdf σ.snd) ∘ Prod.map Neg.neg Neg.neg =
      Prod.map (survivalFun π.fst) (survivalFun π.snd) := by
    ext ⟨x, y⟩ <;> simp [hfst, hsnd, hcdf_neg]
  have hmeasF : Measurable (Prod.map (cdf σ.fst) (cdf σ.snd)) :=
    (monotone_cdf σ.fst).measurable.prodMap (monotone_cdf σ.snd).measurable
  have hmap : σ.map (Prod.map (cdf σ.fst) (cdf σ.snd)) =
      π.map (Prod.map (survivalFun π.fst) (survivalFun π.snd)) := by
    rw [Measure.map_map hmeasF (measurable_neg.prodMap measurable_neg), hcomp]
  rw [← hmap, map_prodMap_cdf_eq_measure_sklarCopula σ, hsk]

/-- **Sklar invariance of Kendall's distribution function**: when `π` has atomless marginals,
`kendallFun π t = (sklarCopula π).kendallFun t` for all `t : ℝ`. -/
theorem kendallFun_eq_sklarCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (t : ℝ) :
    kendallFun π t = (sklarCopula π).kendallFun t := by
  let Φ : ℝ × ℝ → ℝ × ℝ := Prod.map (cdf π.fst) (cdf π.snd)
  have hΦ : Measurable Φ :=
    (monotone_cdf π.fst).measurable.prodMap (monotone_cdf π.snd).measurable
  have hS : MeasurableSet {p : ℝ × ℝ | (sklarCopula π).cdf p.1 p.2 ≤ t} :=
    measurableSet_le (sklarCopula π).continuous_uncurry_cdf.measurable measurable_const
  rw [Copula.kendallFun_apply, ← map_prodMap_cdf_eq_measure_sklarCopula π,
    map_measureReal_apply hΦ hS, kendallFun_def]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_preimage, Set.mem_ofPred_eq, Φ, Prod.map_apply, jointCdf_eq_sklarCopula_cdf]

/-- **Survival-Sklar invariance of the survival Kendall distribution function**: when `π` has
atomless marginals, `survivalKendallFun π t = (survivalCopula π).kendallFun t` for all `t : ℝ`. -/
theorem survivalKendallFun_eq_survivalCopula (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] (t : ℝ) :
    survivalKendallFun π t = (survivalCopula π).kendallFun t := by
  let Ψ : ℝ × ℝ → ℝ × ℝ := Prod.map (survivalFun π.fst) (survivalFun π.snd)
  have hΨ : Measurable Ψ :=
    (antitone_survivalFun π.fst).measurable.prodMap (antitone_survivalFun π.snd).measurable
  have hS : MeasurableSet {p : ℝ × ℝ | (survivalCopula π).cdf p.1 p.2 ≤ t} :=
    measurableSet_le (survivalCopula π).continuous_uncurry_cdf.measurable measurable_const
  rw [Copula.kendallFun_apply, ← map_prodMap_survivalFun_eq_measure_survivalCopula π,
    map_measureReal_apply hΨ hS, survivalKendallFun_def]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_preimage, Set.mem_ofPred_eq, Ψ, Prod.map_apply,
    jointSurvival_eq_survivalCopula_cdf]

/-- **Comonotonicity Kendall distribution function**: for every `t ∈ [0, 1]`,
`Copula.frechetUpper.kendallFun t = t`. -/
theorem Copula.kendallFun_frechetUpper {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Copula.frechetUpper.kendallFun t = t := by
  have hmeas : Measurable (fun u : ℝ ↦ (u, u)) := measurable_id.prodMk measurable_id
  have hS : MeasurableSet {p : ℝ × ℝ | Copula.frechetUpper.cdf p.1 p.2 ≤ t} :=
    measurableSet_le Copula.frechetUpper.continuous_uncurry_cdf.measurable measurable_const
  rw [Copula.kendallFun_apply, Copula.measure_frechetUpper, map_measureReal_apply hmeas hS]
  have hae : ((fun u : ℝ ↦ (u, u)) ⁻¹' {p : ℝ × ℝ | Copula.frechetUpper.cdf p.1 p.2 ≤ t})
      =ᵐ[unitUniformMeasure] Set.Iic t := by
    filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
    simp only [mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic,
      Copula.cdf_of_mem_Icc Copula.frechetUpper hu hu, Copula.frechetUpper_apply, min_self]
  rw [measureReal_congr hae, measureReal_Iic_unitUniformMeasure_of_mem_Icc ht]

/-- At `t = 0`, the independence copula satisfies `Copula.indep.kendallFun 0 = 0`. -/
theorem Copula.kendallFun_indep_zero : Copula.indep.kendallFun 0 = 0 := by
  rw [Copula.kendallFun_apply, Copula.measure_indep]
  have hae : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ae_mem_Ioo_unitUniformMeasure).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_Ioo_unitUniformMeasure)
  have hnull : (unitUniformMeasure.prod unitUniformMeasure)
      {p : ℝ × ℝ | Copula.indep.cdf p.1 p.2 ≤ 0} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with ⟨u, v⟩ ⟨hu, hv⟩ hle
    change Copula.indep.cdf u v ≤ 0 at hle
    rw [Copula.cdf_of_mem_Icc Copula.indep ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩,
      Copula.indep_apply] at hle
    exact (mul_pos hu.1 hv.1).not_ge hle
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- **Independence Kendall distribution function**: for every `t ∈ (0, 1]`,
`Copula.indep.kendallFun t = t - t * Real.log t`. -/
theorem Copula.kendallFun_indep {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Copula.indep.kendallFun t = t - t * Real.log t := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | Copula.indep.cdf p.1 p.2 ≤ t}
  have hS : MeasurableSet S :=
    measurableSet_le Copula.indep.continuous_uncurry_cdf.measurable measurable_const
  rw [Copula.kendallFun_apply, Copula.measure_indep, ← integral_indicator_one hS]
  rw [integral_prod (S.indicator (1 : ℝ × ℝ → ℝ)) ((integrable_const (1 : ℝ)).indicator hS),
    integral_unitUniformMeasure]
  have hslice : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (∫ v, S.indicator (1 : ℝ × ℝ → ℝ) (u, v) ∂unitUniformMeasure) = min 1 (t / u) := by
    intro u ⟨hu0, hu1⟩
    have hind : (fun v : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (u, v)) =
        (Prod.mk u ⁻¹' S).indicator (1 : ℝ → ℝ) := by
      ext v; by_cases h : (u, v) ∈ S <;> simp [h]
    rw [hind, integral_indicator_one (measurable_prodMk_left hS)]
    have hae : (Prod.mk u ⁻¹' S) =ᵐ[unitUniformMeasure] Set.Iic (t / u) := by
      filter_upwards [ae_mem_Icc_unitUniformMeasure] with v hv
      simp only [mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, S,
        Copula.cdf_of_mem_Icc Copula.indep ⟨hu0.le, hu1⟩ hv, Copula.indep_apply]
      rw [le_div_iff₀ hu0, mul_comm]
    rw [measureReal_congr hae, measureReal_Iic_unitUniformMeasure, min_comm,
      max_eq_right (le_min zero_le_one (div_nonneg ht.1.le hu0.le))]
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hslice,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ min 1 (t / u)) volume 0 t := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
    rw [uIoc_of_le ht.1.le]
    intro u ⟨hu0, hut⟩
    exact (min_eq_left ((one_le_div hu0).mpr hut)).symm
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ min 1 (t / u)) volume t 1 := by
    have hinv : IntervalIntegrable (fun u : ℝ ↦ t / u) volume t 1 := by
      have hc : ContinuousOn (fun u : ℝ ↦ t / u) (Set.uIcc t 1) := by
        rw [uIcc_of_le ht.2]
        exact continuousOn_const.div continuousOn_id fun u hu ↦ (ht.1.trans_le hu.1).ne'
      exact hc.intervalIntegrable
    refine hinv.congr ?_
    rw [uIoc_of_le ht.2]
    intro u ⟨hut, _⟩
    exact (min_eq_right ((div_le_one (ht.1.trans hut)).mpr hut.le)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : (∫ u in (0 : ℝ)..t, min 1 (t / u)) = t := by
    have hcongr : (∫ u in (0 : ℝ)..t, min 1 (t / u)) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1.le]
      exact .of_forall fun u ⟨hu0, hut⟩ ↦ min_eq_left ((one_le_div hu0).mpr hut)
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hI2 : (∫ u in t..1, min 1 (t / u)) = -t * Real.log t := by
    have hcongr : (∫ u in t..1, min 1 (t / u)) = ∫ u in t..1, t * (1 / u) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.2]
      exact .of_forall fun u ⟨hut, _⟩ ↦ by
        rw [min_eq_right ((div_le_one (ht.1.trans hut)).mpr hut.le), mul_one_div]
    have h0not : (0 : ℝ) ∉ Set.uIcc t 1 := by
      rw [uIcc_of_le ht.2]; intro ⟨h0, _⟩; linarith [ht.1]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_one_div h0not, one_div,
      Real.log_inv]
    ring
  rw [hI1, hI2]; ring

private lemma integral_eq_one_sub_integral_sublevel (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] {W : ℝ × ℝ → ℝ} (hW_meas : Measurable W)
    (hW0 : ∀ p, 0 ≤ W p) (hW1 : ∀ p, W p ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ π.real {p : ℝ × ℝ | W p ≤ t}) volume 0 1 ∧
      (∫ p, W p ∂π) = 1 - ∫ t in (0 : ℝ)..1, π.real {p : ℝ × ℝ | W p ≤ t} := by
  have hW_int : Integrable W π :=
    Integrable.of_bound hW_meas.aestronglyMeasurable 1
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hW0 p)]; exact hW1 p)
  let G : ℝ → ℝ := fun t ↦ π.real {p : ℝ × ℝ | W p ≤ t}
  have hG_mono : Monotone G := fun _ _ h ↦ measureReal_mono fun _ hp ↦ hp.trans h
  have hG_int : IntervalIntegrable G volume 0 1 := hG_mono.intervalIntegrable
  refine ⟨hG_int, ?_⟩
  rw [hW_int.integral_eq_integral_meas_lt (.of_forall hW0)]
  have htrunc : (∫ t in Set.Ioi (0 : ℝ), π.real {p : ℝ × ℝ | t < W p}) =
      ∫ t in Set.Ioc (0 : ℝ) 1, π.real {p : ℝ × ℝ | t < W p} := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      nullMeasurableSet_Ioi Ioc_subset_Ioi_self (.of_forall fun t ht ↦ ?_)
    have ht1 : 1 < t := not_le.mp fun hle ↦ ht.2 ⟨ht.1, hle⟩
    have hemp : {p : ℝ × ℝ | t < W p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ (hW1 p).not_gt (ht1.trans hp)
    rw [hemp, measureReal_empty]
  rw [htrunc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcompl : ∀ t : ℝ, π.real {p : ℝ × ℝ | t < W p} = 1 - G t := fun t ↦ by
    have hc : {p : ℝ × ℝ | t < W p} = {p : ℝ × ℝ | W p ≤ t}ᶜ := by ext p; simp
    rw [hc, probReal_compl_eq_one_sub (measurableSet_le hW_meas measurable_const)]
  simp_rw [hcompl]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hG_int,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- **Recovery of Kendall's tau from `kendallFun`**: for any planar probability measure `π` with
atomless marginals, `kendallTau π = 3 - 4 * ∫ t in (0 : ℝ)..1, kendallFun π t`. -/
theorem kendallTau_eq_three_sub_four_mul_integral_kendallFun (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    kendallTau π = 3 - 4 * ∫ t in (0 : ℝ)..1, kendallFun π t := by
  have ⟨_, heq⟩ := integral_eq_one_sub_integral_sublevel π (measurable_uncurry_jointCdf π)
    (fun p ↦ jointCdf_nonneg π p.1 p.2) (fun p ↦ jointCdf_le_one π p.1 p.2)
  rw [kendallTau_eq_four_mul_integral_jointCdf_sub_one π, heq]
  simp only [kendallFun_def]
  ring

/-- **Recovery of Kendall's tau from `survivalKendallFun`**: for any planar probability measure `π`
with atomless marginals, `kendallTau π = 3 - 4 * ∫ t in (0 : ℝ)..1, survivalKendallFun π t`. -/
theorem kendallTau_eq_three_sub_four_mul_integral_survivalKendallFun (π : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    kendallTau π = 3 - 4 * ∫ t in (0 : ℝ)..1, survivalKendallFun π t := by
  have ⟨_, heq⟩ := integral_eq_one_sub_integral_sublevel π (measurable_uncurry_jointSurvival π)
    (fun p ↦ by rw [jointSurvival_def]; exact measureReal_nonneg)
    (fun p ↦ by rw [jointSurvival_def]; exact measureReal_le_one)
  rw [kendallTau_eq_four_mul_integral_jointSurvival_sub_one π, heq]
  simp only [survivalKendallFun_def]
  ring

/-- **Copula-level Kendall's tau integral formula**: for every bivariate copula `C`,
`kendallTau C.measure = 3 - 4 * ∫ t in (0 : ℝ)..1, C.kendallFun t`. -/
theorem Copula.kendallTau_measure_eq_three_sub_four_mul_integral_kendallFun (C : Copula) :
    kendallTau C.measure = 3 - 4 * ∫ t in (0 : ℝ)..1, C.kendallFun t :=
  kendallTau_eq_three_sub_four_mul_integral_kendallFun C.measure

/-- Explicit comonotonicity benchmark witness:
`kendallTau Copula.frechetUpper.measure = 1` and `3 - 4 * ∫ t in (0 : ℝ)..1, t = 1`. -/
theorem Copula.kendallTau_measure_frechetUpper_eq_one :
    kendallTau Copula.frechetUpper.measure = 1 ∧
      3 - 4 * (∫ t in (0 : ℝ)..1, t) = 1 := by
  have hcongr : (∫ t in (0 : ℝ)..1, Copula.frechetUpper.kendallFun t) =
      ∫ t in (0 : ℝ)..1, t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact Copula.kendallFun_frechetUpper ht
  have hint : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by simp
  refine ⟨?_, by rw [hint]; norm_num⟩
  rw [Copula.kendallTau_measure_eq_three_sub_four_mul_integral_kendallFun, hcongr, hint]
  norm_num

/-- Explicit integral evaluation `∫ t in (0 : ℝ)..1, (t - t * Real.log t) = 3 / 4`. -/
theorem integral_sub_mul_log_zero_one :
    (∫ t in (0 : ℝ)..1, (t - t * Real.log t)) = 3 / 4 := by
  let F : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * (t * (t * Real.log t))
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact ((continuous_const.mul (continuous_pow 2)).sub
      (continuous_const.mul (continuous_id.mul Real.continuous_mul_log)))
  have hfg_cont : Continuous (fun t : ℝ ↦ t - t * Real.log t) :=
    continuous_id.sub Real.continuous_mul_log
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (t - t * Real.log t) t := by
    intro t ⟨ht0, _⟩
    have hd1 : HasDerivAt (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ 2)
        ((3 / 4 : ℝ) * (2 * t ^ (2 - 1))) t := (hasDerivAt_pow 2 t).const_mul (3 / 4)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * (x * Real.log x))
        (1 * (t * Real.log t) + t * (Real.log t + 1)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_mul_log ht0.ne')
    have hd : HasDerivAt F
        ((3 / 4 : ℝ) * (2 * t ^ (2 - 1)) -
          (1 / 2 : ℝ) * (1 * (t * Real.log t) + t * (Real.log t + 1))) t :=
      hd1.sub (hd2.const_mul (1 / 2))
    convert hd using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont.continuousOn
    hderiv (hfg_cont.intervalIntegrable 0 1)]
  simp [F]

/-- Explicit independence benchmark witness:
`kendallTau Copula.indep.measure = 0` and
`3 - 4 * ∫ t in (0 : ℝ)..1, (t - t * Real.log t) = 0`. -/
theorem Copula.kendallTau_measure_indep_eq_zero :
    kendallTau Copula.indep.measure = 0 ∧
      3 - 4 * (∫ t in (0 : ℝ)..1, (t - t * Real.log t)) = 0 := by
  have hcongr : (∫ t in (0 : ℝ)..1, Copula.indep.kendallFun t) =
      ∫ t in (0 : ℝ)..1, (t - t * Real.log t) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le zero_le_one]
    exact .of_forall fun t ht ↦ Copula.kendallFun_indep ht
  refine ⟨?_, by rw [integral_sub_mul_log_zero_one]; norm_num⟩
  rw [Copula.kendallTau_measure_eq_three_sub_four_mul_integral_kendallFun, hcongr,
    integral_sub_mul_log_zero_one]
  norm_num

end KendallDistribution

end ProbabilityTheory
